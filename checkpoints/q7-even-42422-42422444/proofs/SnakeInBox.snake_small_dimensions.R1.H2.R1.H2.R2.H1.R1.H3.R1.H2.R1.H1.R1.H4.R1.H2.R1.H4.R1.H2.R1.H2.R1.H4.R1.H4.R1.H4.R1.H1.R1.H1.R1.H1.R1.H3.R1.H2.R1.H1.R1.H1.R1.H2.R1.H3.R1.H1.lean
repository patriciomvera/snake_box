import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 130856380121176) (lf 57349)) (node (lf 1008911880453079184) (lf 8412679153700431380508) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165251) (lf 1080980466318524500) (lf 13893165251) (lf 13893165251)) (node (lf 1630361895557480490) (lf 6493947549655459119124) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 352267) (lf 14362001415) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1103478676735262756) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 117654858416139) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 131955086458956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8191327264458147414166) (lf 675614716265152520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 8191237162221244547104) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 963886874261880856) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 8855355995265201438784) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 8191029985643268849676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 972878686393663536) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 100064618266648) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 15033172008) (lf 15235113123) (lf 15235113123)) (node (lf 14497120392) (lf 1117010363385987158) (lf 14497120392) (lf 14497120392)) (node (lf 7449960551) (lf 7305649324896429572116) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552835717) (lf 1106026) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 8855355984270085161004) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 16443113520) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 855785094336987158) (lf 25233924214) (lf 25233924214))) (node (node (lf 85771907383428) (lf 131948912394251) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638307680295) (lf 136353804124246) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 7969732104954111623176) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 93469494558756) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489084564) (lf 131948912263192) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624206496) (lf 1026926275271098432) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913040483) (lf 720652911562194956) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 999903583229689918) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 10470088732) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 112157300195368) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1080987063388291168) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 101165002522644) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302663) (lf 1008906378532012043) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 1103512765085892696) (lf 119311307530437) (lf 119311307530437)) (node (lf 210014640521278) (lf 999881586957221910) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84023517546408279781031942) (lf 11543085080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 15435907174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 999900281473581064) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 130852890460196) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 1116978477548240924) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 7969786150348663422988) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 1507408) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 11543085067) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 136347495645224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097415308) (lf 16442818572) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 118757188632596) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 112156226453515) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 116561118134336) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 5903624711100845686792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 7969732118148251156512) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 14362001432) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752142506) (lf 9150503894947532996662) (lf 12752142506) (lf 12752142506)) (node (lf 6510338079) (lf 122054918258696) (lf 6510338079) (lf 6510338079)) (node (lf 3293509) (lf 122056931524646) (lf 3293509) (lf 3293509))) (node (node (lf 53328528744465) (lf 131951865233436) (lf 53328528744465) (lf 53328528744465)) (node (lf 13758931077) (lf 963886875604074580) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941383) (lf 8781559983183671934988) (lf 135805726941383) (lf 135805726941383)) (node (lf 3482023) (lf 8191327255104513048646) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 11543085096) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 1035945568885227606) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 6125039689778361270292) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 1106010) (lf 1400971) (lf 1400971)) (node (lf 3020251173) (lf 131952938975276) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 1103503965503078436) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 8781388851895389683734) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 125351037190155) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564880016) (lf 123159530176596) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798001593970114710) (lf 5903651732698609958920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 972865486348484640) (lf 3326231) (lf 3326231))) (node (node (lf 2214830093) (lf 116555346771992) (lf 2214830093) (lf 2214830093)) (node (lf 864796144030826654) (lf 9150539929242110165056) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457250336) (lf 6493947545257412608012) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424597) (lf 104465416306736) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 116557292929048) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 16107044904) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 123152416637018) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 8191093040436098662420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046280383705464964) (lf 16107044875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 954857686116761644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 134703731900490) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437720) (lf 999900282413105174) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954848892909928580) (lf 774704900767711256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 868442) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 7305658325498614562824) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260711) (lf 96768029491236) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 1080987063388209176) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1080969471202246720) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8191102043237306908684) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 327687) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 116554273030184) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 9150666049822886068324) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990128) (lf 7969849205141493235732) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695903) (lf 954868683179196480) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 5682227753418909384712) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 122055857782806) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 954857684640038936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 16643981418) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 882780299124572168) (lf 15101304989) (lf 15101304989)) (node (lf 3424567) (lf 96768163708966) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 8264916049926136627228) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150469) (lf 8855446073854818779212) (lf 55530505150469) (lf 55530505150469)) (node (lf 1099008066820260004) (lf 909828289194442764) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391851) (lf 1071978769453793374) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 12214255623) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1117015860944044072) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 134702523645972) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 130851816718356) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 112157300195339) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 125357211287616) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 828743704423596040) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 91270202834976) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454856) (lf 15435874328) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 532525) (lf 8265105215404137693238) (lf 532525) (lf 532525)) (node (lf 105784551419033653416149022) (lf 7231790286609372577804) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 96768432144426) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 8264961085922410414108) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 1035944469373599828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 130851279847436) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424627) (lf 130855172161606) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 117656804573195) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 1080958476085461032) (lf 11208532131) (lf 11208532131)) (node (lf 14564253893) (lf 8412724221582542372950) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 8191075026037589147668) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 7822284272944942678060) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 134701315129382) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130775) (lf 8191102048734865047574) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 9329000538) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 131955623329876) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603545) (lf 720650712538939400) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277083) (lf 118757993938976) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682651) (lf 1008923970718318616) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 8486466149786613104704) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 7969687071156861091852) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359063) (lf 972874282441506864) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 125353386082328) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1008911876090232872) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1080989262411497562) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235950) (lf 8191102047635353419796) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187979) (lf 16643981323) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 8265105209906579554348) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 16443228222) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136905573990584) (lf 7453367393773962166294) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 30238650343447) (lf 1116978477548142616) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 126458870415456) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 6494019600652427411464) (lf 16711885013) (lf 16711885013)) (node (lf 3408169) (lf 104464611000356) (lf 3408169) (lf 3408169))) (node (node (lf 6375612447) (lf 136347495776280) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 954875278302806092) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 765688907835981836) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 13289062470) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 105557411561479) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1117009263874179112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 1103472077786349576) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 108861583835156) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 105559156588555) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 12214550582) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 6272523563778688778248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 720660608143589402) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551422750854) (lf 1035922479140667416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 7896071254737473241142) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008927826794610844) (lf 909801896888844296) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309887) (lf 999900283486847014) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 112160655638556) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 9150611993433217990732) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 12349177868) (lf 1892455) (lf 1892455)) (node (lf 3539307) (lf 999906875724660804) (lf 3539307) (lf 3539307)))) (node (node (node (lf 22541666230281) (lf 12885426187) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333091880732491784) (lf 136347495776296) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 1103473178237517846) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 6125039690877872898070) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 136352327729216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804250415255) (lf 8191020976244990836744) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 909828290536620064) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 954868679756480536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 100062672404534) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 81373255860236) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244363) (lf 111062083518506) (lf 3244363) (lf 3244363))) (node (node (lf 106113677893777) (lf 8412580074508629049372) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172895966150788) (lf 8486511196778003169364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 6493929535256949604372) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408249) (lf 122059347443786) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 196615) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 13690830888) (lf 11476983971) (lf 11476983971)) (node (lf 14497136836) (lf 9150593984532266614870) (lf 14497136836) (lf 14497136836)) (node (lf 62129856929839) (lf 6272631656766815633428) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479126669) (lf 15301640203) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 864785693569187884) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 16443064362) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 7010555464011580047382) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509573) (lf 1080987063388209163) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 6272631650169745866760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 7305658340891777351716) (lf 3178785) (lf 3178785))) (node (node (lf 88521223348365) (lf 1080981565829988376) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 1026926274868363328) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095008) (lf 6125039685380314759180) (lf 123709958095008) (lf 123709958095008)) (node (lf 3539287) (lf 122057602613296) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 9329000472) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 963882476215304232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263322349706) (lf 1026943867457142880) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 7969786154746709934100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 954863185621057590) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1026915279752085548) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 134704670638160) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16376496348) (lf 909809593470238742) (lf 16376496348) (lf 16376496348))) (node (node (lf 84022336846697872777953286) (lf 6040125464) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 126459138850916) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 96766150443016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 11006509092) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 918820090991149084) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 8412679180088710447180) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 8781415867995595816972) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424613) (lf 999910180299456586) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 117656804573224) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 125351037190184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 1103478675124649996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 999880487445594132) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 1035933476472012864) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 12214681654) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 630578719991365640) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 972878684917268506) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 12214255640) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644571321) (lf 8486367065097252634678) (lf 16644571321) (lf 16644571321)) (node (lf 6510338139) (lf 999873890375827464) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 972868784883367974) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 123155772080156) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 9150666036628746534988) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012120989734) (lf 909804095912099852) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375473) (lf 909835981749305414) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79174032212100) (lf 13691347020) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 1103472079396962336) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 8191075027137100775446) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1026938371845161046) (lf 3422740499) (lf 3422740499)) (node (lf 106114751766673) (lf 123158993305676) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068487) (lf 6124994647185017716744) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 8191210140623480274976) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 112156226453528) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 1008906379203444790) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122609909481630) (lf 828744804203675660) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457357) (lf 130853293113386) (lf 3457357) (lf 3457357))) (node (node (lf 864779649745649808) (lf 954848888949997596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027664488512300269574) (lf 8855464092651374805076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 58830516477995) (lf 8191029990041315360788) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 14898937936) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 130856782774366) (lf 155653)) (node (lf 1008911880453062800) (lf 8486466129995403804700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14430036163) (lf 1117009263874359380) (lf 14430036163) (lf 14430036163)) (node (lf 16175177957) (lf 7969687075554907602964) (lf 16175177957) (lf 16175177957))) (node (node (lf 614411) (lf 14362402902) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 134702523777060) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 7969732112650693017622) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 1080981565829988363) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880044) (lf 136353133035596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061571222) (lf 7969669054559328321544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 107762877497376) (lf 3211543) (lf 3211543))) (node (node (lf 1946378261) (lf 1008922871206674456) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372703) (lf 7896161332227578953792) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 82472767504396) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 12349472816) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 105562176487448) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 15301640232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 7453223277486374420500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552966797) (lf 868363) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 9150503889449974857772) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 134702926594110) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 891813891356016662) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 954848892909928580) (lf 136348502524010) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680279) (lf 15033172058) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384981) (lf 8191093033839028895752) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084556) (lf 136347495645208) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115221553312) (lf 8855464081656258527296) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 7969714092754625363980) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 12752191550) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 4630683653) (lf 4630683653)) (node (lf 56627600613411) (lf 1080976068271767592) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388872717) (lf 9150666047623862812768) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723467824) (lf 972878684514615316) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1035922479409578028) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 16443490398) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014103650366) (lf 10066984982) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171532435) (lf 819749693805658136) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 131956831289446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 12349145096) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 94568469331996) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150531) (lf 1035940071327088716) (lf 55530505150531) (lf 55530505150531)) (node (lf 195719848296484) (lf 8191147079233580695564) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424615) (lf 999917876880851032) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 1035922481624170540) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 1035951066443415592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 1103464382010146836) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8781623037976501747732) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 112159514902604) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 117660629778496) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151126) (lf 6051198663690790535176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 8191093047033168429088) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 737304) (lf 48929945329673) (lf 48929945329673)) (node (lf 12752142490) (lf 8486457137089800208438) (lf 12752142490) (lf 12752142490)) (node (lf 6376087639) (lf 130851011411976) (lf 6376087639) (lf 6376087639)) (node (lf 3342661) (lf 130853024677926) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293657) (lf 136349911810076) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369674949) (lf 8855401042256591503444) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 9395896332) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506545) (lf 118760544075846) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 3422855203) (lf 94564040146984) (lf 3422855203) (lf 3422855203)) (node (lf 15503909063) (lf 117654858448982) (lf 15503909063) (lf 15503909063)) (node (lf 15906676909) (lf 828750302298767380) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 737291) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 136350985551916) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 16443015204) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798647) (lf 6494001593950499291158) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 126452897726554) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564863632) (lf 125358553464916) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1777753) (lf 84671522357256) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 999887084515360800) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 1080980466318344216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 963875879414054976) (lf 1581121) (lf 1581121)) (node (lf 1585320401054597152) (lf 7010456379322219577356) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473749) (lf 8191237171017337569328) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 117656804573208) (lf 1597579) (lf 1597579)) (node (lf 10773096719422698307588) (lf 16643981352) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99739700883462732043010058) (lf 1080987063388209242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 90169885884436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046286980976582794) (lf 16107266160) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 8855392013067104190508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 16443179088) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 12349259798) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558702747780) (lf 10469212184) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107957927) (lf 16107044954) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 7969741112153366380552) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 855785095276511268) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 1117015860944044056) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 9150666030031676768320) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 91268860657676) (lf 6913024067) (lf 6913024067)) (node (lf 3375457) (lf 13154844740) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074084997) (lf 1105960) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920055308) (lf 1117019159479009382) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990128) (lf 104463537258516) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695919) (lf 963875882433953856) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 112162400469046) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 5903588682303826657288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 130851950936086) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 963864884028997656) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 136355548954736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 8191237149027105013768) (lf 14832804045) (lf 14832804045)) (node (lf 3178813) (lf 8781442903887011250214) (lf 3178813) (lf 3178813))) (node (node (lf 14966579355) (lf 8412490002516081475612) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 9150593979034708475980) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099004218327990436) (lf 101164465651724) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3441003) (lf 15973417070) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 126450951569448) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449747535) (lf 1103500665894404116) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 828747003898052630) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 1080976068271767563) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446953) (lf 126456722931776) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653084887) (lf 7010429355525432049672) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260685) (lf 855785095008075808) (lf 3260685) (lf 3260685))) (node (node (lf 10330573015638421438472) (lf 868376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 532509) (lf 9150548930943806783542) (lf 532509) (lf 532509)) (node (lf 123710025162959) (lf 7453151215494289850380) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 909828291207708714) (lf 3260743) (lf 3260743))) (node (node (lf 106113677910173) (lf 8412535038512355262492) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 116555346821204) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 5903633724897170210836) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506547) (lf 999910174259544138) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523915) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 13356277897) (lf 8486511197877514797142) (lf 13356277897) (lf 13356277897)) (node (lf 62129856929895) (lf 87970862596116) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 15033171979) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 864785692495446060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553901350691461298487312) (lf 1103503965637296166) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 91269531746326) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074131) (lf 131948912263179) (lf 46730922074131) (lf 46730922074131)) (node (lf 1378131176212152338) (lf 136353669906516) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 66526963769431) (lf 7969714090555602108424) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 122056528871456) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 1026938369496236056) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 963875880487796800) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 8191048000041778364428) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408215) (lf 11811815472) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 105560230330408) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 1117018059967332442) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 91269397528596) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 16644137080) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 963864885371519020) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 16443277380) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 882787995705966614) (lf 2007277) (lf 2007277))) (node (node (lf 47830836387863) (lf 327704) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505339063) (lf 15033253984) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 828759097586614280) (lf 16711950553) (lf 16711950553)) (node (lf 3457321) (lf 108862657576996) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 1117024657037197336) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 8855392030659290234956) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 7969759128750899150860) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 1071965575314260038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 105562176487464) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 1008923970718318632) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886871693) (lf 1103478674856214536) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 909808493958610964) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1008911876090232843) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 6493884492663606050824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3482023) (lf 7969714100451206758426) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 94565113888792) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 864791190053584950) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 7969903241739952013320) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 12349390886) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 116558702215196) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 8855473095452583051340) (lf 14295802051) (lf 14295802051)) (node (lf 61029808136231) (lf 7453340366678639755276) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 13153992772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79790579942186610048679940) (lf 13690830855) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 1117024657037197352) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 134702523662358) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 828750302432985110) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 116555346771979) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 116561923440716) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 81372987424776) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 972878685319921696) (lf 3211535) (lf 3211535))) (node (node (lf 10671595675) (lf 963875879145439256) (lf 10671595675) (lf 10671595675)) (node (lf 4362592311) (lf 1080963973643976758) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 6051207673089068548108) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342667) (lf 11409162282) (lf 3342667) (lf 3342667))) (node (node (lf 123705863938193) (lf 9150449837458353291292) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 828744804740546580) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 130855440597066) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 1105944) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 14227767336) (lf 12013854883) (lf 12013854883)) (node (lf 118760544960648) (lf 1026938369899003990) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584211047) (lf 6493992585651732906004) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552868493) (lf 15436144742) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1103489672657010736) (lf 6107603027) (lf 6107603027)) (node (lf 1117028512710705334) (lf 7969786155846221561878) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10182728842672787832836) (lf 125351439925259) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 6493992579054663139336) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 7969741127546529169444) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682645) (lf 1117010363385823256) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115288670369) (lf 105560230543424) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958062240) (lf 6272613637970259607564) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359067) (lf 130853695766576) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 131950455947288) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 112156226453544) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 8855464099248444571744) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 96766955749396) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 963870384875814966) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 1035922479141044268) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 2007120) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7449862207) (lf 8191264178321450680342) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517438318590189256710) (lf 123151745089560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 15301689444) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 855785093397463048) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 8191327236412815376420) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 954848888546983964) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8486466156383682871372) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 828759097855049740) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 13557497930) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 136348502523944) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 126450683035688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062962225558880396) (lf 134702523580428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1666396739890462770) (lf 9932767252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 1080969472745799744) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 76974940848136) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 999900282681540634) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 12885426200) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259563) (lf 864791191127326774) (lf 12819259563) (lf 12819259563)) (node (lf 53332690034719) (lf 9127460872) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178821) (lf 11140726822) (lf 3178821) (lf 3178821))) (node (node (lf 53328528777241) (lf 125354795368476) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 963886874530332756) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 7969903243938975268876) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408241) (lf 8191264204709729747014) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 14228185172) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 116559775957036) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 134702523744288) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 87970996813846) (lf 991351) (lf 991351))) (node (node (lf 5570224147) (lf 1026938369496236043) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607917) (lf 125358016593996) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 6493929528659879837704) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 104464342564896) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 1035940071326973976) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 8855446061760190873654) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 7231799293808627335180) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 855785096081817648) (lf 3490125) (lf 3490125))) (node (node (lf 1008894837821505680) (lf 8412670146501176623132) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 1035944469642133588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 82473304375316) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 15972810832) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1008892084881145884) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 9150666041026793046100) (lf 15503777987) (lf 15503777987)) (node (lf 16175177933) (lf 84672327663636) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155211) (lf 14362001419) (lf 1155211) (lf 1155211)) (node (lf 3288703019) (lf 126455380754476) (lf 3288703019) (lf 3288703019)) (node (lf 1071978770998051014) (lf 1103486373316771876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974935) (lf 8191093041535610290198) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 1117010364392734806) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 117661971955796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 8191029983444245594120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 108862389141536) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1026937269984591896) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 954868681233039424) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 6051225687487578062860) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375445) (lf 1071957878195994672) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 105557411430411) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 15435874344) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1026943867054456922) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 738671708118220820) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 1138794) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 7896161321232462676012) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 134703329247300) (lf 6107586579) (lf 6107586579)) (node (lf 25233924184) (lf 909828289865531414) (lf 25233924184) (lf 25233924184))) (node (node (lf 116558702747794) (lf 136348770959466) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307581975) (lf 15301640282) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043093) (lf 90169080578056) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211559) (lf 7305703376888051138596) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 1026943867054456856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 1035933474525855808) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 7969732107153134878732) (lf 6778806339) (lf 6778806339)) (node (lf 3244383) (lf 909834889216999492) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 1117004865827602472) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920104516) (lf 1080989262411546724) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192107185) (lf 999900282278887444) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695879) (lf 1080963973643681803) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 1080958476085968940) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 16443621486) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 8191327228716233981974) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 864785690750451736) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 136354877866086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 104462731952136) (lf 15101305045) (lf 15101305045)) (node (lf 3277107) (lf 7305703377987562766374) (lf 3277107) (lf 3277107))) (node (node (lf 14966595743) (lf 7527046286976412385308) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 112157300310092) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 96766418878476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457383) (lf 14497022040) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 94567328989228) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 123152416636968) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1103472078591655956) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 122055723565076) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 1026932871938015243) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672361) (lf 12885639232) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215052822) (lf 6124985639985762959368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178765) (lf 90170691190816) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 15033171992) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752076954) (lf 8855392018564662329398) (lf 12752076954) (lf 12752076954)) (node (lf 6376087631) (lf 6051198665889813790732) (lf 6376087631) (lf 6376087631)) (node (lf 3162439) (lf 828759099868315690) (lf 3162439) (lf 3162439))) (node (node (lf 87045020344130017658339344) (lf 7822239228152575868956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295801989) (lf 9150548947436481200212) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 118756651761676) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 122059079008326) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1026915279751708712) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 1080981565830021206) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 720657309608706068) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 1138778) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 7822239236948668891180) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192721) (lf 1103475378334548006) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 828753600967917590) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 9060565082) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 6051252706886319079432) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522841) (lf 10738073632) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397525) (lf 1117009263874179096) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592305) (lf 8265105220901695832128) (lf 4362592305) (lf 4362592305)) (node (lf 123710025212121) (lf 7453178237092054122508) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490133) (lf 108863462883376) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 9060433944) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1008906378532012072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 1117015860944044122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 6494001592850987663380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980775231620) (lf 16643981319) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 9150539918246993887276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 134704671424600) (lf 14430134467) (lf 14430134467)) (node (lf 1121531563521802424) (lf 1071957876451164182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1237015) (lf 918820090991050776) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 16643981402) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272277) (lf 8191102041038283653128) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 972878685588357156) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 1080989262411497496) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 954875277229064268) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 7010528436916257636364) (lf 6913024035) (lf 6913024035)) (node (lf 3408225) (lf 972886383511928902) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 327691) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 116555346772008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 9150666050922397696102) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175186096) (lf 7453367392674450538516) (lf 16175186096) (lf 16175186096))) (node (node (lf 7600842271574581133446) (lf 105559156588551) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 6051162634893771505672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 1008900880973791256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 7527136373262611120182) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 107761266884616) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 891813892429758502) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918561476612) (lf 1026932872340865100) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074083391570215076) (lf 972878683977744396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457387) (lf 108864402407486) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 12885426183) (lf 1122313) (lf 1122313)) (node (lf 1333088032240467976) (lf 1080990361923141672) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5302214727) (lf 16442884116) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 84672461881366) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 11879456905) (lf 11879456905)) (node (lf 62125695639569) (lf 12885770304) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610110881943) (lf 666607517010395144) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 882806692772347936) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 16107044888) (lf 1269787) (lf 1269787)) (node (lf 368669) (lf 1026920777310224438) (lf 368669) (lf 368669)) (node (lf 123710025162911) (lf 666609716033650700) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 12349423658) (lf 3342663) (lf 3342663))) (node (node (lf 123705863954589) (lf 7896071240443822080028) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 1080980466318393428) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 6051207677487115059220) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3252619) (lf 13556645962) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 85770966892568) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 14564253833) (lf 1008923971389489238) (lf 14564253833) (lf 14564253833)) (node (lf 7584211051) (lf 8781370836397368541204) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017446539126980612) (lf 15033524320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078771728) (lf 16443031590) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781975) (lf 6494019608349008805910) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509587) (lf 1026943867054456839) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499315) (lf 14362034262) (lf 1499315) (lf 1499315)) (node (lf 53332287348761) (lf 8191075019440519381000) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326235) (lf 130852622024736) (lf 3326235) (lf 3326235))) (node (node (lf 121506572230805) (lf 1035945568885194776) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691389105) (lf 8855401031261475225664) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095064) (lf 8781343810401557757964) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424599) (lf 8191327243009885143088) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 126452897726488) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 1116998268757737512) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263389532298) (lf 126450951569498) (lf 113263389532298) (lf 113263389532298)) (node (lf 131957436039342) (lf 6494019607249497178132) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302673) (lf 864791193073483830) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 9150548925446248644652) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 16443293766) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 107762206408726) (lf 2007261) (lf 2007261))) (node (node (lf 47832447000599) (lf 105557411561496) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 131956428636256) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570708) (lf 7305703361494888349704) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195179) (lf 8191264186018032074788) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 10469310492) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9150539935839179931724) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8191120057635816423436) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 111063023091786) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 112155286634503) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 1117010363385823272) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 134702523547656) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 111060607123476) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1026926274868150279) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 125356540198966) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 7231754255613330292744) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 7453250302382673575962) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 1080958476085461016) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644513974) (lf 8265006136212335362102) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 111059801817096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506497) (lf 8191237165519779430438) (lf 3506497) (lf 3506497))) (node (node (lf 53328528793629) (lf 117658213859356) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369543875) (lf 1080976068272013388) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219142) (lf 8191246158425383026700) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309935) (lf 8191327254005001420868) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 13691314252) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994466657705893576714) (lf 100067101294636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 16442900502) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 720658409120333846) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1080980466318344203) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 117661435084876) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 5903633718300100444168) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 999900283084193824) (lf 3244303) (lf 3244303))) (node (node (lf 10537361555) (lf 1080969471201902616) (lf 10537361555) (lf 10537361555)) (node (lf 4228309039) (lf 8412724203990356328502) (lf 4228309039) (lf 4228309039)) (node (lf 123160269275294) (lf 6272568601973985820684) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375437) (lf 118758665027626) (lf 3375437) (lf 3375437))) (node (node (lf 123708011454621) (lf 8486421093999130017820) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 9150593983432754987092) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801099) (lf 675621313334919188) (lf 61030076801099) (lf 61030076801099)) (node (lf 3449251) (lf 999917870841004112) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 196619) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 14362001448) (lf 15235080355) (lf 15235080355)) (node (lf 13289160840) (lf 9150621006130030886998) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 828752501322055700) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 918828888023990316) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704933443) (lf 134701986218032) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 8191147084731138834454) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 1080989262411497483) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 14362165334) (lf 1466515) (lf 1466515)) (node (lf 66526426865689) (lf 828752500516749320) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 123151745499160) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624272048) (lf 1080969471202115648) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709823844512) (lf 828750301761896460) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391835) (lf 891817192172601406) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 136348502523928) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1008918473160097832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 882806691967041556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 100061598367751) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 94565114265644) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 1103503968992739416) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 210014640652382) (lf 111060741341206) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546404981246148614) (lf 7113867288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 131956697071716) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 891813890416492552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326251) (lf 118758262374436) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 1008892084880736284) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 963882477557563468) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 7453277316283856453644) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506533) (lf 118759604551760) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 7114276904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 1103492968776024076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023669) (lf 1071938082557263892) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 1080969471201902603) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688745) (lf 136351656640566) (lf 62125695688745) (lf 62125695688745)) (node (lf 47834326425623) (lf 5534689829625983565832) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 12349292570) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 13690830872) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819194011) (lf 8486421108292781178934) (lf 12819194011) (lf 12819194011)) (node (lf 6510338135) (lf 8191327221019652587528) (lf 6510338135) (lf 6510338135)) (node (lf 3195205) (lf 8191327237512327004198) (lf 3195205) (lf 3195205))) (node (node (lf 53328528777233) (lf 126454307012636) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867589) (lf 8265105231896812109908) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526567) (lf 8191264172823892541452) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441009) (lf 8781560015069509140550) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 117659287601196) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 16442982432) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 6125057705276382412822) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 1035945571099918422) (lf 3422773267) (lf 3422773267)) (node (lf 132503030833297) (lf 126457528238156) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 828744803935240200) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 882793493264105504) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 1080976068271767576) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 1080963973644107830) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018385) (lf 7453160222693544607756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 891813893100847152) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453079196) (lf 963856088204754972) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504854511622) (lf 8855473099850629562452) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630363545429098538) (lf 6051225691885624573972) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 122060286967896) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 14430101703) (lf 1026938369496268886) (lf 14430101703) (lf 14430101703)) (node (lf 16175177901) (lf 6051252713483388846100) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 14362435670) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 11543593004) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 1103500666968145956) (lf 62128917192783) (lf 62128917192783)) (node (lf 974903) (lf 90170020102166) (lf 974903) (lf 974903))) (node (node (lf 10403111059) (lf 123154631229530) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 14227816532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798002144061472918) (lf 82472499068936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 8191264183819008819232) (lf 3277079) (lf 3277079))) (node (node (lf 2214830101) (lf 1035944469373550616) (lf 2214830101) (lf 2214830101)) (node (lf 12819292319) (lf 8855392024062220468288) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315872) (lf 6125012663782550487052) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391829) (lf 8191210149419573297200) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 112159246352408) (lf 1204363) (lf 1204363)) (node (lf 55528088969251) (lf 868392) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979639883) (lf 1035951066443415642) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 7969732111551181389844) (lf 7449960495) (lf 7449960495))) (node (node (lf 7526974222789667537028) (lf 16107044871) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 954857685043019820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 134703463465030) (lf 14430150867) (lf 14430150867)) (node (lf 136905775325369) (lf 972878684648833046) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 116558232961156) (lf 85764591550488) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503578662) (lf 15435874394) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272279) (lf 828753600028393480) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489035404) (lf 1035951066443415576) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294659) (lf 8855473088855513284672) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 90169349013516) (lf 6778806307) (lf 6778806307)) (node (lf 3277151) (lf 107764488208452) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 963856091224653852) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 963886874261880872) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104460) (lf 1117018059967381604) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175186156) (lf 12349243412) (lf 16175186156) (lf 16175186156))) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 9150666019036560490540) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 5460866824533992112136) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 118757322850326) (lf 3195139) (lf 3195139))) (node (node (lf 118209782210711) (lf 918828887084204056) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 16107044970) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 7453367386077380771848) (lf 15101305037) (lf 15101305037)) (node (lf 3309875) (lf 7969786164642314584102) (lf 3309875) (lf 3309875))) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1008918473831350348) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 882806691430170636) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359083) (lf 14899675230) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 1080987063388209192) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 1103478675661520916) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 8781650059574266019860) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1035940073810214988) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 6493920521460625080328) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7969741125347505913888) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421454868) (lf 15301640216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11946770586) (lf 963870381855916086) (lf 11946770586) (lf 11946770586)) (node (lf 6376087583) (lf 6124985642184786214924) (lf 6376087583) (lf 6376087583)) (node (lf 3211591) (lf 7969786166841337839658) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 7896026204447548293148) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369543813) (lf 1008922871206723668) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 8781650055176219508748) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 8781650087062056714310) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 105562176487435) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 1035922479140667432) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489704943750) (lf 1117010363385856086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080994217999302828) (lf 7969714097152671875092) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703013) (lf 819749697295401004) (lf 3288703013) (lf 3288703013)) (node (lf 12396644407632502292496) (lf 1103478676869480486) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 7969741119849947774998) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 7114276875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 14227947604) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882133) (lf 828750301493461000) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 8191327234213792120864) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 117653784674328) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 8412679173491640680512) (lf 4362592289) (lf 4362592289)) (node (lf 123710025212065) (lf 693631313797922828) (lf 123710025212065) (lf 123710025212065)) (node (lf 3539285) (lf 7969903263730184568880) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 123154362794008) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 105559156588584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813212455107) (lf 125351439925338) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436235982) (lf 7969741118750436147220) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 963864884297777196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 2007224) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521802424) (lf 7305766419586253045782) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47830433718291) (lf 963856087935844376) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091751) (lf 125359358771296) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 91268592222216) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375401) (lf 12349374500) (lf 3375401) (lf 3375401))) (node (node (lf 4228128799) (lf 1117019159478976536) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 8412670172889455689804) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7453250294686092181516) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 999907981276201030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 100064618266664) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1080980466318344232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 1117024657037197418) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175169712) (lf 882786896194338836) (lf 16175169712) (lf 16175169712))) (node (node (lf 1187857) (lf 105562176700480) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 6124949611188743929864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326211) (lf 6125039693076896153626) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419851398) (lf 1026915279751708696) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12886417590) (lf 7822284278442500816950) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 8191246156226359771144) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 972878685722574886) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 105563585773596) (lf 14966579351) (lf 14966579351)) (node (lf 11953940561512599404548) (lf 8855464088253328293964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820014244) (lf 999900281742016524) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506539) (lf 118760007204926) (lf 3506539) (lf 3506539)))) (node (node (node (lf 22541666164741) (lf 12886007872) (lf 22541666164741) (lf 22541666164741)) (node (lf 1333091880732508168) (lf 131948912394280) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989323) (lf 1103472078725873686) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 6051252714582900473878) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 963886877550231636) (lf 11879587985) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 131954281152576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441649815) (lf 7969660047360073564168) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326221) (lf 891813892027105312) (lf 3326221) (lf 3326221))) (node (node (lf 10404098780955983101962) (lf 16643981336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 173727132516380) (lf 1035927976699183158) (lf 173727132516380) (lf 173727132516380)) (node (lf 123160269340878) (lf 7969660049559096819724) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162443) (lf 108863060230186) (lf 3162443) (lf 3162443))) (node (node (lf 123708011454623) (lf 8265006121918684200988) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 6124994653782087483412) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375481) (lf 118760812511306) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 9060024344) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 12885426216) (lf 15235063971) (lf 15235063971)) (node (lf 14564237449) (lf 8855446079352376918102) (lf 14564237449) (lf 14564237449)) (node (lf 62129856929871) (lf 6125057704176870785044) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 8486367059599694495788) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1103478677137915946) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 93468555034646) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 123152416636939) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 87970057289736) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391773) (lf 828753601907441700) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 117654858416152) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389089) (lf 9150548936441364922432) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 6051252709085342334988) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490135) (lf 118759067680816) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 9060565016) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 954875276826345512) (lf 125355869642914) (lf 125355869642914)) (node (lf 112163810721930) (lf 136347495776346) (lf 112163810721930) (lf 112163810721930)) (node (lf 1080995317645164718) (lf 93468420816916) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 918834384642424839) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 1008900880974168108) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 16443326538) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1941725) (lf 108861718052886) (lf 1941725) (lf 1941725))) (node (node (lf 47832446984211) (lf 112155286634520) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 136354475212896) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 7969786148149640167432) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 111061680865316) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 864776894657396764) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 963882476483821644) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 93467883945996) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 972888582535184458) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 116553870016519) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 123151745499176) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464516) (lf 16442785800) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 972858889278717972) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1026926277217255488) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 7453115184498247565320) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 882806692369694746) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 1116987273641295896) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 8412580088802280210486) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034767) (lf 972852292208951304) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522881) (lf 7969903258232626429990) (lf 3522881) (lf 3522881))) (node (node (lf 53328528793625) (lf 10469720092) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111747289283) (lf 1117004865827848268) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219110) (lf 108861046964236) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342703) (lf 130855037943876) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740061023700435124228) (lf 13690830859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 16442933274) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7969714098252183502870) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 117656804606038) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 13690945612) (lf 132504104607919) (lf 132504104607919)) (node (lf 118211661586583) (lf 6051207670890045292552) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 12349341728) (lf 3260687) (lf 3260687))) (node (node (lf 711654513434574986) (lf 1116998268757737496) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228309023) (lf 8486511180285328752694) (lf 4228309023) (lf 4228309023)) (node (lf 1008928926440472734) (lf 6493929530858903093260) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391821) (lf 122057199960106) (lf 3391821) (lf 3391821))) (node (node (lf 123708011454609) (lf 7896161312436369653788) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 1026937270387376212) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 7969669061156398088212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 14496235600) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138823) (lf 1138712) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 737320) (lf 12013887651) (lf 12013887651)) (node (lf 14497136776) (lf 1080981565830152278) (lf 14497136776) (lf 14497136776)) (node (lf 7584210991) (lf 7231862348601457147924) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093893) (lf 868359) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 918828889097732140) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1103500667773452336) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161176) (lf 96767089967126) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670533) (lf 1117019160485757030) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 7305649318299359805448) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 7969759141945038684196) (lf 3227941) (lf 3227941))) (node (node (lf 720662262378037388) (lf 7114276888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272032) (lf 9150593972437638709312) (lf 106115624272032) (lf 106115624272032)) (node (lf 1859683) (lf 7453205258689818394636) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 972881985465417790) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 85764591550471) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 1035940071326973992) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921869) (lf 8855473106447699329120) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 891813891221798932) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695883) (lf 100064618561590) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1080958476085837868) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 16443441240) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 210014640652350) (lf 972859988790345750) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84023517546408279848181766) (lf 131948911853592) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505322647) (lf 136354743648356) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224209946) (lf 972878683709308936) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 122056797306916) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 85769020833820) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 8855401037858544992332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 792710505600253964) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359079) (lf 122058139484240) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 131948912263208) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 134699570298892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 8191327227616722354196) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 112163071557696) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 8191327230915257237530) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 14227767320) (lf 18143619751945) (lf 18143619751945)) (node (lf 12013887643) (lf 8855355989767643299894) (lf 12013887643) (lf 12013887643)) (node (lf 6510338127) (lf 118756383326216) (lf 6510338127) (lf 6510338127)) (node (lf 3227973) (lf 118758396592166) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293661) (lf 10469851164) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369609413) (lf 8486466160781729382484) (lf 15369609413) (lf 15369609413)) (node (lf 127008828350631) (lf 111060070252556) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457393) (lf 13288210502) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 14228217940) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 11543461932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1103473179177041956) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 6272631657866327261206) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 117656804737110) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 13691076684) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 7305586267904576503816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277077) (lf 7969876233336327274528) (lf 3277077) (lf 3277077))) (node (node (lf 2214830107) (lf 1117004865827602456) (lf 2214830107) (lf 2214830107)) (node (lf 12953575583) (lf 918839884214009920) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 675616915288408076) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 101166881570864) (lf 3211601) (lf 3211601))) (node (node (lf 8265006124671624773776) (lf 8265105201110486532124) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 9150621005030519259220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 6125012668180596998164) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 8781650096957661364312) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173e33a85ce8b9719d42e545cd8cea1732269c67709a5133e33b84ce899719dc26544d18cee1342355c6730d551ab633986aca01f021c8074177810e05da8a7c68f20f940260349008a29b0704864c0672191452e03f80f502f605ba8a4c6090d71451e30682a8a197011c03390caa28b183422b440f80d6103a3a8c7a90ea12abe2ae8aae8ee71d4c3b9514381e6054c09c5141805e0fc289fc1c1019944f6108823aa277084411c51398816141237bc2d30c7102be37b80aea26f011c03290caa26b012c81a51338a4e1672898c04b20a501e60768078976f137c5db40798046006c03c50dfa1be025237fc7d30dfd1d963b286d8a25f30a42ae8c0aa17f0aec85f512d81120b1c0664435811610d2895c2fd0199435605790d5027510e6045843894db29b43108a6ea25301a416480cc8f931f2440088070d79449e05c8308a24b00dc04a512388ca01741d583fa8de302bc37887fd0efa124203ac05d000e01d237dc6fb015d448602e8159027515ce2c0857283cb05640f2511f8de202ba11fc23f04991f9e40087e70cb544763be848e80e70174132803b00e5446e02e8074a233160424a474f8fa61d3a867c7050e1d1b1e00980af219e1b1a39dc7a90e75445e1ca8358a22b0b3431c511380ce073c276814aa21f06d403f910e8ebf1fb43af511184260aaa3b6c7530ed9443e1bc816f0ea21ea438950dfa1be02ba886c0510536442e10982348de71bcc057510987360d622b9c0af092a15cc3785107859a191a37ec03900ba03640bd80750dfa046a882c3950695431e10890c6a2071a741ac46e98dba1ba2880c4a10aaa14f285bc069216d43fe24d84b684eb020413a50fd84d61ccc3fb41e580ba03640d681e502721c1438d50b180ca0124858505180ca012482846ef8f061d4c37746ed8e761ea437650d9810a03a414f90d8a1f725ac587811713bd43e616482588e671f8439950f7816a03045d450f58936147485250b7859242da879c67b0d4143c6403879d90021e72877c58720ba1a8a3f9c7f50fe51be637c80aea1db1e5c3d9880c8f0f20043c350eb83ea0e82874c6850aba1b0285dc0e72175200e4028803213d1bf637e87ff0db5437607290dca1cf084411a50c180ce073486047278fda1c9a36ec7ed0db92e9e02f80af21aa05025d2cba50c362e9a373c7ff0dcd439680987b4a1b3014405247258102018410690d904ee1c9439ac7ff0e69438e0fa83a2a1c3018486c50df8de21ff437250dd810a011c05246f58dea02ba86dc0af07f61bd43b4c7ed0ed14366106824c87ff0eac26f83fea1af10fc4be474381ee1d0a178c2f1015d2ea602480788e871d0c05747058fda1c125d3cba90c422e9a86ac7050fda1bd23a1c6f70e0e04e2178c6f905e21b363668742a17702140cc90ba8e031ff438050c785aa01a419782588e231f4c3884723a18e1c8a869c2d5068d43463fe87228ecb1ff43b250cf8ffe1bca85ec0df03ca1c6605790bd0e31433605a8300a197039403c50c981fe0522863c7fd0db1410604590408e571b3439550c5900e430e40087c8a1830cc40a4423f8e5602bc36686f8846f08dc00d823ea17f0834125474185de02bc3a090bd8ffa1bc285dc04f014942e603482d5216f084412c47df80d20b54108825a8da71b4c3ef50b58cf61b5c35f50b3803a00c411a50b181d601e2857c47f0af1405e33d9016a15b19ec855c50b0d4542a633b83dd0a96132a853c21b043a19c2836c54f20d91aa633985310d51429625c86d58f1a1a8c36a87f88daf1b5c40150a383b6161a850c09908c1427e33d86c08daf1b5c3f786a2a13b032c2bb509b8d2619cc1a686aca13319ec35150978b0e12643d787890971425610980510471424e34386c0a1231eac2c3508f8b0a42363c388010f59422e250853ca113126c25c5087893241aa842c6910ce614ac35447e98fd2196a3c4c7f50f111c2e36a870aa1071e143cdc8050f3542063cd88050fdd41fe0778300a0fb19cc35446d183ea1672194c6d10e920ca283dc65b0f3e1fd43f450798f0a1e464028790a0ef0d8c1b2831b04fd41d68388670a0e70bfc17b80cca0e300b401785b8a0df0884169827ea0db07c404c81a2a0d71a3428a9069826a138a833c65f204d4196167827ea0c71af431f8803100a1f62830c69f20bf161482ec7f30fea1eba82dc6750b8e1adc2655059893212da82bc21504260d9a82ac36306ce022410982d104fd414e032905181da01e2218c3b50861413e0458479076a10e2826c0ff0241412e090802d0475412605c80c903f5411e3b587078fa61c1a822c0bf018a00ca821c215042e19c2820c47b087140fe03586a90d1e1a44207503d8c8e193c166903b8906033281cc54708b940de0e285708d5f1a3c35745898ab2162281ac0eb2067019403c42038a8e11820fec203016a07f2358c5330d6140c630686b8a05f19cc358502d818e07fa2b9c7fd0ef9141e16686368863022c23c84308a03141c33385008adf15cc064856ea0571a0428f86a2a0531984813c54f0d71409621285fea0471a842df90218fe21ede40087b6a03f198480ec60d2037151c35c5019884a150280bc6a10d7e40563f79013900a200a808c67f0a2e1a8a807c10d02ed403634086a2970f2e1c1b48aaaa01712a42558032a01308641678260a00f1554802c4a10a75) (ReplayFast.packedGroup 6 0x1dba7eac2c1037a1bd2780c04f24d13bfe77f857d0b063c0277fcfd50b023bfa935c57d0b063c1a934c0e9052e02a2933c6830d7d499607781c30199498e0779261838a033292fc2c704fd49766e8803f1c8d200e40187eea4b7168c8115259893614f292bd0210d4149562018032a48b019c92245c18b4617026b4c43f087a35a2929d1a30bf94946320924f8da61fda926c7890f95460e8c183f8a49743c429e52498d2214a4923c34f0d5949160358500a08f119c82383fca48710fc049524180aa049a91fc7110dd6024a91ec1b301ee05ba91dc2cb060148e63748090a46f022416880cca1ab017c86a52358b6a48ce34b86708137026c1554151838e041c0a8523185920c12917c5fd245b0dc4915c27306c148a63d1880d0f421f1430a85fb244f194435e522585460c2e07480a886070c2c05b8302a4470dec910c31506c115962b286250d79487e2a780a3034d487621e8584a43748542ae87852433404c35e50978a1a425a90bc5a10b7d485624c850d0971484e2eb92118f4e1ed2904c4992411483e286920d8aba43a42c3920b8f622032904c50d21d212e4903c789101148162a284caa4071a4c355412b8cf643d2092c12b00320492900c6150d7d47fe1ee84d2a3fb171c1e084b6a3f719ac2e351f985a20e228fbc5bd23eb1ecc3e551f38c06193a8e2d1c5089147c63bc8448a3df15642c351ed8f0e1edc2de8655096d47ae2b18542a3d312643c384b6a3cf19d435c51e5814611828f1c6110d79478634c8508a3bf1a641a251dda38a472a8edc3e323b3129c26751d787c6134a8eac789096d474e3e28600a3a3129c26651cf87d217328e6c50b0b29472e30a85fea39307d41cf51c786e20d8a8e2c7a90ee9470e3d68584a0b70f8c82d51c18ab214fa3bfc3cf0e8e1dfa8dfc7f10d4546f60f1858aa3770f042de51b9823e13428dbc5b30b6200ca8dac519096e0f0423051b3810602042ff512b85ea44aa8d8c1f303da03328d7c52d0b2946b617d83a0a3570bec32551a9842609fa8d3c08300fa46828d2c0830102465a8d1c7f30f9546862448446a33f074c1d0519da202466e3cf91998fe61a8a8cbc5a30c01465624d8540a327021407380cca323006411a518f80a6029a8c6c43508720ebc1014f878dce1d9a74cc1bd03763a6274ecf8703723a726dfc0dd01a2036c6df50478eca01da1ffc05f09be0ffc8238140a31700fc02f80d323121f84380c7010dc946260c28090a30f19d411d51858a92069a8c1c765223546062a381770032029a8bfc047014d117e306845ea2fb02e405b8634a2f7071c0a4517981ae010422180949fd7070c1004fd9807601da2f0c5e108d211cc7ec45e19fd6119c7ed45db805e040c082840f0bb6178433851778b7219c28bac54b22e719dc35c51718a9a1ae28b7d137033d45b62a780a8876f0ee41db8670a2d70b2c0778399060145a624d853aa2cf415c11d4073840e01cc391824aa2cb1ba4049516380aa41328b0c1cf0291457e1668300a27f019c89f515d85421ae28adc6050d7145661c49157862a0d9a8aac6070559454e1bf80cca077074481d51438a46129c85443a7874e0fe281dc2d920751bb601b80d10dd9449606f8185007e0a1c37641e78b06079a890c6730d71447e82b8234a2331bfc36550df875a103a152c2a50d7142fe2a586b8a0cf1c8c85f504b8dba01da81fc04b20652ea61ef860920ce171a376c0910dda09da1d9c3b3006520160ce86b887630ecc1d886709003012481947ff8f6216123fec1270a9a068a1a4c14b0d320d0a1a0c3410cd20d2239cc7390feb1d3c1bc47ed80fa437a11fc061047d1fae234911887ff11bc1ff46fd81ea1bf23f4c673207d1f9602a904a8fc306b48a147d7835a44823eac07d22491c9615d87248fa7015411a46b18ce61ac203bc05d00ed05be03f816e84970184125409580fa025213bc08104ed05c603f817087f7018c1fd409180fa0242216c08308590fe603183f887fb018c1fe424f80c2093a128c06104a10936030824c8283017c0a0413b80be04ea09ec05f027904fe02f813e8273017c09c442b810610aa049c07d01251f3624484448f8f019c5d447c38fea1fa23dcc7f50f851e563fa87948e931fd43a447b38fea1ee23bbc8010eed1c5e40087168d931fb4364471f8fda1c7a3b7c7fd223d1b163fe86c48eb31ff43b747578eb21d5a39fc7590e7d1c363ac870c8f631ecc3d847a38f661e8a3cbc7b30f2d1e363d9878c8ef71ecc3bd47c58fc21f323dfc7e10f891de63f087788f771f843dd4745900a1d123d4c8050f8d1e9e40287be8ea71d4c3eb47838ea61e0a3b1c7530ec51b3e3d486ce8ebb1ea43ea47218f521c82189c7d306251d2e3e987a68e8f1ffc3ae471d8ffe1c7232dc7eb0cb51d163f2865a86df1d2c1b743138e8a0c4a367c7470625004e36780128d971b2c00946c98d92004a362c6c5002542fe03090bea29706ac8a550f980d243e28a8c68f0d5141be044906ea0cb022483246af8ce61aba056c085015902a604280a88b9319d42e4425980d20962219c08b086510de045843684c301a4130425d80d2097212dc06904b5097e034825e84ff022413f44cd8cee13320a4c0670291053e033814e82a3019c0a840a7810a029a052c085014902ae04280aa829b019c0a6414b80ce052a2e3c6750b8d)) (q (ReplayFast.packedGroup 6 0xd2a9a8c36b05dd4d3e1328f24a69b151c8ad534b8cd61342009c78300254d2603580690d2a17ba9a3c20704954d1630d85d4a68701ac033866b0cca14229a0c61b06e6499a99fc6690a114cf633f86a2a1c30aec870407384ca01ca99cc80321e54bfe30386b883d3056c0d681e89aa335442208cd882771a7c3a287ee80171dac3b487070dea002c09d52f98b5e17228f2c66b0cca14122f8d2f91a5d17b62f886650bd938c606080b30401345622a86b89a131a5497f4ccb8cf61af2664c60d23c9331e6648ce1198e05f466f4cc99992332c0c08d08999306140bd8cc8909f1ec42c34817818202cc100889a902b3d142958f450a62345440a881702aa0564060884f016608040108015024e384a68ac8170182213c059881504023d1406280671a2a15dc73c4d1580ce008400a815f0a62049c6fd48178182213c0598201018a019468a88151e8a14c471848159e8a213c285867300d6019441788230a5614c420e882b10520f0424c84b70f161e143c387bb0f361eb42c381df102a205c0358065083a0f0441180c3016601a499c83df10624cec184883b05d63d2469c82650b854cee2a7915aa673209c41692b1106d213e427881aa66f180c2e3531f879e1d1c36d53198b4216f2696c2fb0745226e03380652631213e7a280c5018214ac298884f0ae234b2427d3351e8a14ac298931f10961a9c44d884e9a2b15dc68a484f80ce01944278d069137008400a812700ce099c4278e9f1bf60e6c0af8e7a909f008400a8127109e01a40328e3302aa34ba427c84f0042005409380650046226c97f823b266e33cc692815304c6345c1cd8d38a66f05541328e2a9137226c427406f80de1b1a98fc6ab263e3f1a99ac693069a1aaa999c23b2663182c35c4f4580d6019420f4e7d89b639f278ccf1904d23d1244dc86b048e226a997c26304ca34da996c37106954cae7418d2102b23b82994c26702c6386a993ccfb02ae339a773ce8f02b23b9a992c1631bdd4c8e0ae8e7ca64301ac03384a70a094c7e06280c10d2215da6a7c0c5018215d2682c06b00ce01946ae8d0509b6353a98ecd3f02b633f298ccd01263233a403380652637054c67e531980ce34040328d0e9a0334040ac815f1be5340670581551ce533b6680815319d94c5e0ac8ef4a62b019c0328d05262a3452718c0c1018a15dc0108015024e019c0328e311a0a4c560a98cf09c63019c718815f1bf14c4e6a08ea902aa3912718c155004200540938e649a5b01a40338065004200546968e9102aa049c71853119ec23f967f285d32005486690c87aaa61f01ac7d7530d8ffe1b02985c6bd0fff1ffc40653098c4220da97cc2631a714b9697c906a9df70c9477d4df582b2057c6fa4897a5ca206a42fc89710bd4c1e18a834a90b301ac03380651d4634f40ac8eee909f205c42c8135109d4c1613382651e454c0e30585cea60309946ad52ff80d601a497ec5af0bdd3df603580651a7a099c7be52fb802a008c11d52f98f221eaa36fc01b04b101d636f876b00ea0fe297bc31506c54bd6093812125e71534265504b891e412c3c0477188ca10f421583cd0ebf1d7c3b852f1819202e4100475d817202dc31c473d875e10ca39ad0a704b11cb60529027015105060d980f702811c96073818f01491bce25682e9877a19c2171c01b0241094615d825084ef015c1f884c7083d08fe04185f7041a09dc11f824d0e4a1cb417487530c5109de17182770e7a1cd43a986f305da18a2171c2e505c61d7431452ef83ee1662976d1b125ad4bae3e287a0a5d3052c1a552e792ce276c08b8b0aa5cb210408b887a912f225c114884aa5c7388471384db1bd94b863f887b70b794b7e33e869ea5bb129c34c8670a5b714c485452d98b4616f296bc5490b3148de0e19236a5ab156496a86550ca61f263e485faa5ab156491492caa5a716bc2e352d18d3213fa967c615259b168c8fb85faa597156429d52c98c2616a42fd52c78c1a028c15552c587aa0f9c019514180324502056c05301594b0e3d987dca583091c7a952bf8f22138a759c117252935fe11485c28d5b14ac3564d7b9d6635fc21e8d7a9d6710fc2208eb2a57b0aec3b752bb8d1e1aaa95cc1351d5147561e091d4a53f151c94f52b78cb64ad63c684b6a56702140138017010e049c0d252b1884a401a957c54f08b94ab61e384b6a557110c21e8dc8a53f181494f52a9810a005c044802904760ab2953c08501120aac153860b25154a9629684caa5471adc1555299810a021c94c51398d2a44e2950c5450a4247423aec75d0df13596703817d1ac94a7e045808508b94a76114929b8b4616fa94cc54903ea068a94bc4250bf53926212853a908b211440f811710fd33ae675815d064a38ba675cceb02ba392294ac4990a2212e283cc68d026a144408b84e320f212e2949c4250c011ff60428027002e021c3fe819ea5231adc0d1528f8aa614f2946c60705554a2e00b802904750ca61948808a5131e343fc900ca50f156429e47d5806e446c37487d4a50b021404386b7034645340d246ad8d221ab2941c7c310114a0605e80b10609368e0c08da2a4ff0b3c10c825aa4fb0b24938527b80a602a210fc21f044219c293cc67104420d9a93bc55524eb1e743d68586a4e7020415986f8a4e3084412d526f8b2215da936c0ef07360c02934c08308de) (q (ReplayFast.packedGroup 6 0xef400e827b055e171c11d4bfd8c2a18845fe4bdb8ab215745ed5441877600bc33986910a121bcc18a8148a87f18549a2542da85a50f623e8646a1031a7c24d9080a877126c965543795ca2b845738af1282f126c965867b282d5086019831d27bf12bc33853bf88fa10bc06480b9018a50449df81f90b314efe3259411209e108c9df93dea82b126ca1b9194a77f0a5c230912104f609e413991e727aa50541b88389286a4f849e193bf06d6275ca1289e2a82b0f049ea9439063a0d8c0b6900f020e5054a1093e1278650eaa10d4350a120d6412c836b0d2a5082a1dc36b13ae278ca18d431232950e65948b331692126c28c92cb286f420c25b53df852e118413d808b27bd304e2b18c12a86b12bc0a291e0a86747b43f854318cf6466aa17c059047550b69c18439075e0bf400e942ba09e50a6819841c9dfb3bf424d900d210342049654ef99652277c5768b331df22b62a13c0e30de150962ac9338a8470dac4ec5421936a277496089cca83f1e6c3d54ef98ab2077c1b98ef8a83b045c87a541b803a08eaa0ad41515c150668ca9417a1021a82a09c27327a24f54a0a836b13ae504c4ed541595ca2ba4a09d19523a7168c8e987a0a8230bec327540f88fa192a976c2d125d9503636a84bea817146425f540985f20abaa03c0c70401417682e86a4a7d74fac9da480390061a8aa02c6150dad500e2ae8586a803084c2e653ff8f1a1fe484c53fd8a6616529fdc61521694fe602c8460a7ef27841b58aeea7eb43a458e53f38f8a4fc640586bea7df2b9c4e78ae32412061c90743ed87da4fb611985cca7d71f0c3e553e98c36499a9f3c1bf01994f9617d9382a7c70fb423053e193b20dac57353df87c200ca8fad1f50b7d4f7633d9022a7b70b4c3264e419c82382c2c08e44a7b32ba49ebc36b13b54f564e993d386d62b829e8c9df06d62bb29e7c1e312554f361698648a7970d541cf49818a2626029e4c21304754f1e63e8cc30b0232ea9e2ce0f1cae160472f53458c422d0a7e8c2d30c693bfe8e589e09dfb142c77e857d0b063bfc25a8e109dfb4d147e8857f1df94f0e28c850d16414f061a88caca77f2bc45768ae9234742642d191a30c014d1625a8e590afe3832420c84106d621ba825c0dd2095486e341934480eb037403a477187521dc27eac0611fa9411e342921a87ff037482341bb83760ffa2edc4810bb544961599124a5bb19b41b152d58c2a4b52937c67725b949961659264a0f3126483c51eb838a49ba8c0c5492301462601f91889d3b12848f54e999d323a729c1c6050c9d1fae07087ea8dfb057c37e52a58a8a4a9210dc21b27054d9e0e593669993153c66453bd8382052a918c0ed24614eee1b99092a2f7041c8bd47e180be1f829dcc1cb201d4ede0658432a76b16a430053b38cde0d9a9d8c6b7235d4ebe2448584a75b0d741d0490181062404803890ea75719a41b053a785b60e829d2c52d0b394e863f986a08fa307d496b454384220962223c31506850a4e3e888a90526020c03e80811116150c43b93a10f421de4223863d0f8a4e9a9d0c88b274a224c9d0887d0a5a1adc03f80830a7e4ea62a985948a874e94449888b274221f429686b700fe020c30490a91132228c24b8595234a154c3e787a30a854e8603f8083232a1e843e293a100fe020c8ca87a10f8a1de43e888a9052601f404084470c7a4e9e81288a2a74b222c03f8083274a1e848e053a58fa222a43bc87c5234e4e8643b860911324694451538fa336401a3e8c6b700fe020c03e86050c06228c43b8899234a1f3c3bd87a308920f041e3887d2742224c4458541200e125c442873f8a46132a149c07d01024e3c45486070c0621844518899234a1f4439f8293045221329d0c07f01060f041e3887d0a5a4e8426553a389964e46333907ca71f228c30a938f272221829d0c4970a82222a9c8d39111624e7e0418081273b472c9cdc7cb27331fcc8795391909a1adc03e808127224e4c3e887cf0e7e1dec149836d0452210c44c860910ee469c449939783ea4e56299859ca727020c04091caa7230da4438538f8c16181c44c88a9114646949c6d0c30fb619029c5c229242d4e26164825ea70f08a4398c26d242e1edc3985385805a006411d5383865609729c0c21104b94dfe8d186a2a6fb190c92786a4a6f719bc1a3537987361d22873c04b21cd4dde241937583a215d2128c20d04a14dce7dd8fcb0bee3db2769c3c70b81368e1b68a8a9b2336446d18ed2935b1514266497d935a25f41e3898aa6e303bc2cd536f8d2e16bc2f4536d81da0c228bfc367052a4152857c4f3215d272e10382c10495271e072917e938b27144e583c7138d1fb606b846b0fd94dae33883b126d316dc01946d78cf61b5a9a7d1b10ad6052a832c21920c93c6678c8267269d4d9e23d8574a6cb26d44e1822913b51d2607781f904020c0418486578a924bfa318c1cd071118be31780cb0c610c9e30d86bf10121d243dc83270cae175a909c5a1242e186c90953638592096a9b0c05301492fd628885150a2e2fd2970c67d0b424b84350482f905e01ac033850d0a3220ac41e85010aa620528b6c0b3002a45b4052535f8a9613429aec6610cba142236bc6d70d7949ce11a85cc8e7709d439d9272a6b712c43384d91830a05ec6c8535984ce216a9abc7b10ea94d5633393538cde) (ReplayFast.packedGroup 6 0x426277fc08b258a171c2e783bd046600ca77ec9d106d62b7a70ad42d0865364e96285c69b1318443244451878e4162226c315246904a620c804d083d026e0948451089a026c0648d92813704ac0948451089a3624a3e809b0c8d36261b0866d0b8d11468f381288137022c23e82d9013504a60958d890252114415582ad05ea4e1470a8ef90192072421c905728353be60bb91589c2b0d841b2831b237208ea094c12b1b1204a42cc86b91b1e198c1b3948d03f104a60958d8902524f526cacd950392073499f83669b2b0d841b28669038e14226c7c1bf03860d92094cd8f019210e4017801d02520ebc1dd91210256362482784231b2a0dc40e181c9039a0e1c1b386690a124f849f7939d28860dac77e89cc9b2b032421c83af22423624211836106ca0c3418a948f1df24f846ca85a3273a510c33d849b20f650ea6cacb25167e3bf456a4d8f8256363c1b386630d71363e890812b1b12413c0b68177005e0c7421c836101960e24a1a93d508464f849e1939d2862510a6c4c2fb05520aaca078451054a10e4331802f06ce15961b081c902ed026e895809b019904ae0958eff0aca151c8f345658aca108c6c4888b1146224c96a88a89b1350f46c7844d1b12364e21c83bd0b8d363e6c493bf08720ef41d794949b1750f421c4d899b12159403f84232825362613c856500fe01f413984232822407ca24912108a250ac6c78d951b160be46c4863d1151362e2b2807d00fe504413c901f224211446ca8d9328fa09ec70a802f003a362a70ad41104f2407c21c80c91c29362e03f807d011600cc21780cd06fe1aec6c5542ba856523605a948ca857108c13994112892448422691b92855527e34a85f2a93b022c80584cb099a0ebca4dc11d006552662b1853aa92f03241c454958b9a0a6c23054938c2a52462b186d6a91f06fc0ff948d82ee02e40178438980f157460351b9803200740bb80c908710fae2a583eb2371522e080812091ff157447f51c38f3a470a2b2c12b0ac952261ef8cc8a8fb0094a3e54878cd617a2a3fc49b28fd52161ac8c82a9072d2ca2e8b36825751e4139842328e604aca439489290a2c2ca418b10a91318042d191cb1679521e59294831655521624d80a30a9e108c3e587cf0f121e8c8ca816d034a0444a3a84bca90751d496754198d0e0dcc35f412b8146153c2118b29161e44845a4867b025605b4a0c412b834a0444095896aa3a72cfc8e98b36a8e751cc3235481805e0074093547f8d461fc43c3879d09724654088816d034951f60628438a8f70ef421c54798a9e479a8dac49b0a9e50ec3cf8789236951de3d1880d0d7951d61e08cc8a8e711f4a38c439075e3322a37c547224151ae2a38594a7d716a434193eaa88f1e343de5439a5d61502a16c3bd075e171a72ec221042617222b2c273084650b472e8eff0cea159480d93f1960e511c5874565a7e215929bfc67d26fe4b229f8c67528d650e480d93f0a8db27741b58aeaa887510c4eb53f1a8ca472c3e587f328da4b549f88b30a8db2c8c593851925bd50e633a901b287151ae5a4945d20362cda2b2c675169610ec5a389e120361592a34d44b27334e6440454678d2a17a29f8c6830c424ed4a3387c506e24fc2a33c49b0b521a0c9da87cb0f9e1f0c3d1830d28a64652a32c3df25a5159659a8b2b114e19ec28c855928761e8c3ce880d0f5a332c2b285870b0a189c0ea81dd0de1518e1a2945f838e041c0bb544d86e62b62a1cd44d2872516e1e092d2a8b3126c3e587cf0f121e8ca2f4eff9cba50b482784231dfd4e764f1836b15e13bfe13994490a8e1ae4331865d1dfd468e1bd92f6a03f11f431a4effa892407ca2c8eff16224e745894effa03e518c8d189e327363bfa8d1d01f28b6468c8e586150cf61f3c3e287a310164654a2a86bea3472c948d1850b0a1e13fc58a545b965a126c8e587cb0f9e1e243d191950a76060c2b184b928b62c82a31cb2b13c22cf424d85a30c021f2c3e787890f46465429d81830ac612e458f945b8a1613faa2ccb491652277c587867b0936516434f87f10f0e1e74a2f54598a16143c27f8b1ca8935164a24945b166e4e7459a53a1a7421f2aa2dd45b28ba14648d192d5164951863f99098a8bf46540c184b8a8bb4b54596545b96562cf48e9d1d3287551665a48b291666505c58754578fe21a92926d24d09711bce3798438a8ab0dc4a29c16d06c5399e2d78e669cbb397405c8673285a413c35c8451089a514c13c841d20660c2402582aea8a7397423e80c9017250b470a545182da0dc43e1830d06c551365998b47161e2ca45a08559287643c4a25c6830c361af270ac6730d72151c13d8279209e09cc211944d266a385499a944a9c2b50fc2ff87cf0f463854a24cb07288f2c4496a8b089c2b50fc842812503f6511c70a94492876045c4b1544fa42e190413185d6a89b19cc35c854704f609e4827842328992fee5fd8c00a89b2ccc5a38b0f1652126c2ac92cb0f46203499a8ad90d0e1af430d8b41289709642f6544386d62b9272ed42d0ce61ae42288e5c9ccf1a3c2f44e5d9cba10e400e83af077a09ec13c904f0b8e08ec157830901da10725fdc61b17f5397621c801d075e413ca2182f92851385670a8e670b023972a24c9d725aa2782a23cad312ca2c5c4ec8b091646158c83c5445a066106aa21c439075e)))) (q (q (ReplayFast.packedGroup 6 0x47dca1854cf86ce0d8c168827ea99b026ca65c60522e9529e18a926ea1571fcc8554c118ac630426d1cda313c5523e1e08724a90f408434f547f8c064b4aa3ec6950ce151ce1148a20a85b0c541c28360a8531f2c3dc85d6a4e7016402a84d0a1f315643cf880923821136a2a909e8137113404d8b0e9b2b180c939409b9b2a362c302947d209e022c87c8d8b0c0a026c3399027089a4f526cacd8b0c0a026c3398d950d71503e3109431218a499aa00c6030c8d4bb633983150d2619c28d5d2ed04fd417e5838b0920be2c32095c603086a10dc23e91ab24e5026e04d812b0c0a4f94a3e904f011643e69c7847d087200c401783bd21f2031c1be82d306c20d94331902702ed43e6302863904fe488c32782ff21f24efc33485eea77f033413f837f06c14e3e30286468257026c226904f084610d421b80cb08fa00c41de925704fe488c92b8b07162619eca1689d30fa22c242ac93ef161a1cb434a812b1609495e30391aaa0bf15649f74effa0be42623d9d48709fd1c9692b92d88257144c9c7409b8256113404d8b0b0c061ecc9df409b889a2c4c33d812b0b463bfc30285470b32500404d8724a803181433d80cb0172503c04d83009dff11340958b13160e413c2118435086e032c064847d005e0eec1de8eff161a50a4a008563160a1a54a624effa8621f2c9ea87f30a92473496f412b889a2c1c584904f08461564095860328fe3bfc9399473087151fe301904f084610d4a39c47d286a4fbc586412b889a2c245838559162619ec57084231616168c9f78b0d28e6026c1b48a7a8137181c04d812b01460ab41129022a8e711345838559209e10d421b80cb019211f41de940128531a5c2f4540195c22b341c4837306a23e829f7d431218a50da95ad4a7150d1ef695a87bca77f180ca6652efa77e523a850c54f214146e60cb82ac889b46e422652ad95d60da454251b98c0a362e21b8435209e0ebc00e80b928511cb612c85f2889b113439686732372277c81394ca8e5b1cb495687b324e610e421b8d8b27dd4ab68dc844d0e5a4ab44ef8a870fa2529a956d1b9089a1cb45948b49084619ec24d89df167615242ca850b0d4651fc3f880a30f0e4ab457f52ed8b66500283dc67b29a91cb6226842316522d24a0b8b32889b1cb4339904f0c8e441c23e863908721a3c01883bb077a113412c85ee9df3126c2d486210d0650c4a6787cb100e1f0c83d86be9b2b153c04d4d8b8fa24bba3d9c6750d7215242a38435086e032c064847d281e00bc1de83af23563be414a85cc8e5b362c3d994cb0a8e1664a1e8725a8fa022c21c918d003a039c3968725014a198c1b392ed06c5362ea65947301351ece3d98d951b15533e2d4849b0f3a430c3f39195299e4ed2a6cc27306cd535e8da92c728761564a0b87a3168a51e64069436a58f4b1c57354378c421a0c35e4d958f66365477fd47901353656a3e8437006200bc77f47b3a3721ecc6ca9436a0530f1c8f64d95884640a459f8b2d166e474c2d1849b28761564139879f0f46488c4068add21261a1c1b88d950f8540a682784232996535ca6d94dd13b22a04814854f0d721974a6c850b0a1e13fc58b54dd8936168c33d943b0ab21e7c3d087a30f861f14406830d232e48b484f54db964629fc28c94d98b4642643f887b7218616fc1449196a9af19ec2118b25165e5356a1d85590f4620348f1d1e30c8d53461149022a86f1ecc21191b5286e4b1ca0b947586d22a2a963c369150146d6572908186d229fa3d9c7b305f6503c21a809b02564b1a83dc3711b2b0c341b047b38846365404d812b20f6028c59f8b2d166e0ab4a1d82250f3e1ecca3a85c0a0f719ec211809b0256028c156822520f646d492d8b2ea0f7496c5924d95a09e108c21a843701960eec83d8b3f16062cb459b849b23a65344139850b1b2a4f0a83dd07b165e2be4591849b29a214744b2507b8cf61464a6a85a321022bdc1e3907aa9ab146433d9081164953461e384b70f161eec3bc87c51da611248cb8225011a09cc15651b9a9a246e4a1554d38f3650eaa68d1b902f2026c21a847d23564f42a67c273299d533693993ef087153260b68364a5df022c2a392ef0d72166406580c9281e198c1cc907706c205dc016827ea5df10e400e8547231a4bbc05254598cba197c2f451b982f2108ca65809b299a168c8dc836d14fe1f3ca2c87a30a1651aca6454cf82da0c341b354cd82f2532c04d836d1506362e9398d8aa99750f421a54c994fe50ec5404ef982ee3be41b254c794f60db44e954c582921422a61c273232d530618a922306f61a4c1a69065068552fe1b689cca97b0da456f54bb8aba1af2a5cc36d13b552de35b93fca96b1e9c3f754b38b4219f481154b18452286a883d1070c9d445688a864ea95f19b482a54ad862a1a5c1a354ab8d2241f2a54c0c703f1529e1b48aeca94b0da454154a38f1e1c340b554a1826a1e3c3868166a92b18845a2548f93860da44e751b9a37217eaa46c53320f9512682c8b1ca88719f435042e987760ba2a1ad2f90bda19349b790b6a4e700c400e9272a7df032c05c93eea86316a431085faa77f0dac9df542d86da29eaa15c36d150d504e1b48a86a7df0c04a0753bf86da29da939c3bd075e49ca9d5c051014d36569688d9509fe0e249d5533f8c422baa8dcc6110c8d41ee2de901fa042) (ReplayFast.packedGroup 6 0x644a0a844504224f0c935956b2a9521e61b48ac885a716bc9f5428d975207c414682d31ed621fc43c956f0a322c042ac940490f319d430186b91cba21e4212907aa0bf0c3c88c811a90f3146443c88751596563c2ac816d25124a1c87f87a307822034a3f943715f921fe0f8887f15e621ec212855920be4fc4a3f86032b1e0f9c1ea816d2a4255648e083610f460dc4406909e9ed72c3c45288a115fe544424d85191ed62d1c24485852a0a1eb43d58b410f0e1e7480985af097243fc8fe9287213e04441e086b702da0dc42e5950903493dae28c86032b1e41ec0b692870f3e1e743c487ad243a43fa169cba903e20a3495a955f0a320b4c33690ab07824cdc7b550aba1fe52f43c2842529a50b4e0f88ba92abe0b4c7b5d5351df3544ca5e42d38c0655c40b692870f3e1e2487f94bd07821094a3f94d6851b07c4584849b16662be421292c7051a550c59a86151ed653ccab182d306e2503c8558b3126ee4faa169cb33112a0d9483b836320ca0b4c18686690bd63be459850ab8cf62ccca0786bf1662202485593b2a9e72ccc0b6817302ea54fc3d087a324521f144068553286253cc8e58b3106e209cc34a840b22170d8433794c49ed72ccc8d1922302da09cca9f92eb23950a369638b331502224457c88950c0604acac7816d2a7e1e843bc87c528622cc4a3f92f907820f9c88584492ad20a3432783951ed5563e3019571295e0c6c18e92c4aafb1a54abe4e5da3460dec72e9222ab1b519cac5c2d704b15626205841e8e6f0824364873704e9561e109925e8d8b1b143ad83ceab0b16bc2e555838f3a4a1a9f5c40b28cd3be624d8ef904e64faa9d9d56308161a542f784ff20ca4ecaac0c60325f155fe30185ceaafb102c2f746d58d021b5487f557b82de1c443655055aac64154a6785cd00361adcabcc1a1034a039c054557789364062abac4892ae7185431f4e5d9cba064492f83a0aae3558c82a85c8a46719d42d79232aadf1094a0b528789364a1aa93c5b30b62549a929d2530d414f8e2a78609013e4f8aab6c2e52a0555ae34a857509e6120c2f95569a21608d4ab3c31b06c10c9e3438326aacb185480b53f582ea05cc04385b30b6241149fa9526aac719b42d994ceaac3049ca9d555f94f655761b48ae0aab743a48498b6aa9f702eca7d401f810e007ca9655599cba54f2aabcff71e2216047fe5555aa420d82a9ed53d2a4d554e0438029299d026e04d8456aaa3052c1a041f187c607c2aa7c8951122549aaa6c6030cea4be468486952086549aaa5c6751a1253c2a88c5591651507e212941ea7471554a888585084a1ebc3ca93a2a38744042aa91c2aa930da453a53a3963a25ac56c93a32a8f128483554bda97a29e2aa2c5a90c2617f2a98c6810cfe2b3aa0fc585283e14faa7fca7d06d22b8a9d1cb290aaa2c720f8c1f10a9a4e8aa7cc55d0ab22c520f8c54d2a1607c29fac575268507c60f8811f29f24fd2a4dcb1f16022cac9588b46a7eb53fc5d481f12906524ca4d837127e9526e08f811d06c60d84043949b2a6146662129198aa872c8c58b8af916662cd4a7bc42529ed53e6336831b29f1526e2d985b10b5e526c822840f00ca1072aa0ca1706d22822a9ec0c304fd524ea2e89650a2e2c5a9fad483292642643f7901327ea4fec8748b1eaa6b2a24a99c36915dd54c688585caa8bb147c289896083e32ea42a684d10cde54f40f8816d28b907c6a6781a1034a006c0f880a8a8bb53fca9e854d09a6134433584970a162ea42e385cb2a6254cc856945caa672c8c58b8af916662cd4a9f84250ac648a2a98c7f10ff21e743d8953f2a6a54c4a998371091254242c581d3034d54fe5918af920322ccaa99caff2a662bdaa9ec54d09a613443378ba929fe54ec0b69483092e142ca979456aa7754641b181c3034154e61b083a12a6f0b1c0748304aa6b1fbc80987f10f3a4fd4a9990e9162954ce880901915e954c658f9101165551765a58b49165a2c0c212945ca9072d245968b03084a520aa49cb23162e2ccc59b9493166954be3ce952f06d22bb456f901915c954be5438a79203229faa96c36306ca0224a90552b92ae145455a5529810e02241b247fd816202ec10087fcaa4f5484019952582ea533aa91c0b90ae1548618d831d0065547e06580b90609547609a951b884a3aeaa8cc1a1034a039c10055178c2a332aa8ac675063616cc338473f894e153439f5513884a4b529d1c531274554462aa91c3200d1d0e02f8742a9e31a54a78550f8b5218849179266a993194c1b885fd0a7a09cca64550d8aba144c3ff8ccaaa17129c39f550980a202a4912950783e20e82a82c67b0c36418a5c5c55d1715130633384c120f94ba61bd831525d1526e2a6866b0b6616c4a4d84d0a95f171ca5785ceaa07494487955018c3618faa7fc54d29fb180c8f354fb818e074483b54f9846a172aa32c60928c953de2508563245214ea2a0c16d0a8152662509498a9eb1a4c18a836106c641940b9817525d153ce30a85fb0ca21afaa78c03306364daaa77c55d214553b63cf879520d553ae1d78436a9d31e543cf54e78d461fe43d885590b09539602780a4a333466487c54e38c0a4482a15d42b13bd301e2ac8c06a9c30b2432454cda0d625ba6c5d4cd1b1551d6a3a8af0a9bf1a5c2db8670a9b7158c2ac8c18a9ab41941b051f78b46)) (q (ReplayFast.packedGroup 6 0x53b6ac185590d7a201c40490c30f2a563c1448a7d14ea551c4a053bf8ab25304ac182371d0a439458f8adb026a25b2872c6150d7a439494d51199266285409a8a1ca0db05440a6814f250a41b4016831d018e03249df4b6796e25304a7c8b2916ce2cac913911914fe45445939437100e1edc9c58a1ea23344643c98787162a2c1c57b94778a1a1142913c54f29c52d9ea7c94c10c2a2d9c40388090f6e430c3ca958f223229fc1449151242e2c9a5b3ce5d16cd4466a7c8b15160e2b4484389628d87563c86286c29ed7489c2fe4b71aa7e2dc48da90851ed652f42ac8369256a53fc21293ef200e2a143d1879d229e20343d6850b21d20e3c2c34f6b95be4ad4a7f85a3084a1a1425090070f3e1e843d187c30f8a20341868601245a43a274dc11102cd302e329853c96e304aca61854f29c62dc4577854f29c60da45444b71a8ee2a1ca3b94ed1ed6153c5b886910ce6558c30a85a30ab244644a08a7503c6146c18a858718161eb40b68e9aaac7450c53d54c98ab2168c30a86c329921af2a76ca7f28ef0da47b5524d85d619027b5ca7715da153c5b88ae50ab249342d1861522322b2418a8f6b23e9446624d84b30ab21a1c72e88070f3a1f9c943830d02da4462926d14315c147d62d18641050a0a3c8fa958e9d371e7492c4c0baaa6558c1b39279022209cc24b924d2b1d2e2e0aa8e9a96e353b40b6854f29c62e2ca9a8369155e29fcacb8a7c96cf2dc46058b670c2a53d41b886c296e31a1487486bd06e21854a7a8b7097172bbc5c58ae529fe4ad434291010c2a51daacbc68522021e8c40693bb21d21af41b8861529ea2a3aacac6850c2a486690c8586ab2715642ae8c0c955f156455755838d0a1a1c56754edab0619a418a831d29d956462ac855d131d2e2e2ac8b8aa9db53b4923556383425644a8c54ed8ffa153c298956329da564606381c320ed4fce9f9958eab07153ca7195830ce649e4347856f0c5e53e495a943f2005563e2d185fcab07153ca9d94cf006200b425884c3272149e693c94ceaae308a44995387848e4e1aab5c5a90d16184cab4c2470bad558e2a794ed2a3208040938199017200741f0843908b1446688c94ceaac353a4271457188f615c2aacc47d05d210e2aa6d1952a974bac2fd5543a7664962a9fc12b298752945744b85884a0f1c87f94150f1605b43e294c306cd2af65cd836915792aa65c28369155154be1a786acaa4f1e6c3da550d8c9e44c420e5509876e103aa82c5030a0a11fc2ba4ebb95a62c5c4b281350ac63aea8fec01b005a47f28f8d1f10f4153b60d081a3009e049aa57c2d70e69526e2e3805904694e8e8358940a74341ac4ad519d8cfe46729bec67d27424b22985c2eb26f94b96085814c953f2a7c1b48b7ea1574b942c24e91a9d2401a146c42308ad07c62568403077d04ae0958b33215604ac1468b2903e23a44301908511fe2c3c4528b1d2b1e05b4ac193e29d2307c457f8b0f168e122495a94c1210a25ac58e851b274504ae0958b23215604ac14681f1160e2bdc446888926162cac301958f210a05b458a856f29f2143424c93e30f0e54bc25b94c107822b440a88963143e51fc2e7813527022c9c1238e90a7c7201c8f1530b8c2a12248da94c1210a2b444b194f90d0e146c985507b85ce0b945174ef9957e0da45ce412b9df204ac9f1907aa7eb19043ed94670fb141ee30483df0b8e16cc2d8954e82573be41468af9084a4b1ca60908515a6259458b95430ade158c09a812b293641ea77ccba9051a3be40f890850ade53e49fa856f29824fc45798b05159a257c095907b084a04d4a4dc1511d754fd6a7c94c10936526c9fa812b20f605b4943879f0f2a52bc565895d20d62bd2a57c4251fe1526e96a84251596257457a8e5d21da41aa9fac96d163e2b6ca76949a9df33be4855c3df27c6182414694af0b8e021c9fa952720ab53e440a4ef9851a07c4aaf90550cd219b477c953520fa4cdc28583c12155415682a850d210a53fa82ac559215641541e08807286e3be4956947f2a6953ce23d8434a9af0b9432054d3895a19c2a62c6152a05520e21194798782115a82ac49b0f0e1e7425b84b9250e0f04088816d20a9519e86190132a1d4fc65798b07161e10949f853eb803600b409353b38f3e1e2487f51e38d0a15748f153778aba512a3f1c7b10fc5282e1758a0aa5bf12842aa906aa5130f0487f526b8c2a5062917d065243b0cbc1b048ff91fe20528fec1272af147e61b391f906c5447e3d19478a233006c0169560a2170f9c2e5507baac6180ca5785c900b2447a7b5c7db0fb2430c80986bd0d8619449174e5d8c2a1a1c35e487f88f610ca3bcc61505ce540a146cba903e20a3457b8b0716462cb48da851916521de459586150912543458a887f164e16bc34a840b0bde519c83282d70c6a120c9118e5d01920d9c337831d298939762d7840b28ce120c34a817302ea442c1b893fa90ff540492792de8ef314644468889165219d430186b91cba2b443bc8b2728fe0f041f383d52ab254841b08371201a1fc43f78787202612dc87484972a9a2c523bcc67b0c4216a450f86a3048e11163fb87bf0bad0a361468b4917522c0c2128a8b166e07c458988af116619d4a4185592876180cac793ef06d21e840b6817302ea2d1457887790b5e51fc97c812b0d720f041f383d5258a) (q (ReplayFast.packedGroup 6 0x25a207ed0c50d8603f4251896a8c53126c22644a38ab219ec44f88a321321fbc3fc87f3089a404c3d890f90946427c35e85870b0a119416281e103ae1bec3b987530c5111363f887ef0f3a404c226853c81fb4dac07e90c50d8623fc33d8559280a2a2438994cb233229e2389c5590cf629ec95f871323455186544933b14f14dae9b590c50d8619ec2ac9405274628a4a65919914314f2e266818d24f14f0e13990c32b1d4dae07e90c50d8619ec2ac93a327864dac50a53c3a3461c4c50d53a38452549a9b5c559280a19ec9d08a1b109a2124a6e8b85084e4dac35153a18b4653429b5c7f10fde1fe43ce90130f624a1c84f85870b0a06ac1ba80e10de14afe2ac91f58cf6466e34f87ef0ff2404c3d8909f0b0e0dc40e993ca90df1e1c9f140fd8d8603f428f89410d8603f428f836912b521b628994fe8c4f1464aae40fda56a431436180fd14ee25040f1867b0ab243ba1f5ca771282078c53a900d0ff21ec48f740fd81fa189c2538677218a1b0ca8e955311fe1564a02836915de0fac34c927902da21b484f837106b24392436c8070f3a21b48e043eb92b621bc253854d0cee2b2481587f10fde1fcc861901321f2543c2118425255a2b7c34a860507d64dac22b486d884a450c56f4627a18a1b0c33d85590c4e0da453d88038d9e0dc41b1871382da466a367c67b1005189e2ac94050cf62b84436887115de53745c2842715be153c19087ad100e16142c3909f0d7a06bc07086270de10c86570849b0f0e1e7419084b681fb431436191f5063e168ca7c867b29fe474c25081792a4a43a40b688071012533c3f38795040a03f427186cf0e2648f28fad0c50d8621e487851d386e20d8c88fc16d18e143c653e8a750aaa128480687ef0f224e8a43cc8792a620da4571855509421a7c3f787912741046e53b811b06e629d280fd01f0b7d431664986c29e6b0adc071874099272ca42d18a7f0cf6534450f4b71a1d2518440446f3a57e1fba361c8ff02560b7c33b8c93223e129c5b886c32446468c34c823702e6087c13f80cb0aea1bcc2ac8b49151628ac1148757218a3cd2361c677094e15645a48add0d0e1b0c0b690f104e60d841b886c1100e1e748e0842522862c0a878cb490b462b742ac855721e22d2c3e794cb0f462c0c8cec42523811b0e5a4836306ce49e41b882730d2a5254361511f992623fca8e8b71233a488c8d1906502da05cc97486970ab22d245908b45223e44028cecc9305be23fc8ce816d0ab22c84a92910106e21e841b087c504e643c28cec55906c60d9c1b882732ab6201c86190f196922b742d186010aae43162128b4b29962c0a649c8ff165931c6289919c915b148c8e84629885a122421e92e10c510c8e21290f886430f0404dc6050136115c2a984230a750b7e16f88ff166e558419083150cc60c3447f8b4915ba168c3438b2d093615643e1879f0f96202429d94c9084a2d2c99d8b0286432dc4ab088ff169223fc09585a30642468c0b6922304e62cb48e99287084a1e8458187c50bfa184430a938f16950c862d188ff025605e456e8b2d0d0e126c2ac90c502da4a1c45686cb0f3e1e843d183710f861f14406836106420c8ca878e5d0d7a09cc8328b45169618448e9842516064cec32f8c71192613eca4f50c58ab2168c1b1836706e209cc8e985570d8610945a58611271e2c0a5b8c8ff23ea2a2a3fdc4ad0b6a51f23abc61516e11bfe25692348d97156494390f12125155e30a8e5d218a17f216fc8ff02562cfa08dc51914fe2a1c430885d14ee29d424d85a30d0240343f887f90ff61e1c3f387b10eae43fc25c830f06220f1c1e283cb0d921b2c3c086ff0236078c1c985870b16156c2ab80e309220b7c37a525986d22b928fac36911fe2bc28cdd19b24b1417e8fa87db0f6e430c94d82892b1d408681086a48e770acc39d4ebba8e6549a456cb21165a22c44568b4915ba4f0c24c85552202168c34694ed2a863aec3cf83c5079604dc3c487c320be4852ab0c8ff1625549e34f9021a0424a6aa8dc51d0a1e2642a76c68d026a155475d54d5884a3ee22e0d5270b81530613986009da7511c7694ebbaac214f247fc12b11fe2cbc47f8ebb16654b1e1b895248e9702bc3a585689d77421475d50e5862a53542234ebb91fe4b1c2b794ed164643946c594c115f210948368ebaa1cb530487254eda58e530447f854f29c643965918a81162e2cd487285630c2a0a24a76951aa1cb2c5c59a95830ac64392a92c6850942158c92586c0a9331094a4c551d805a5492a8dcad31cba2cd2a76d0c52b1d4b1e47f92c6a77f05b40d05285a50a541288cd143161d2dc6114929b258647d247fd08511fd2d9e285907c91ff2dc409588ff180e2c94a608b1916762b544b384a120d61e4c3cb879d101a4b2c72e8425167a489c57d48ff96e204ac2b78b6711fe4464a60906d0ab22c745438ad912d604d411b8a2704523a1288cd4c120da15649df94ed1b1644641148a7d14f229d4a8e8940a233286488c951aa77f53048368559277e362c11b8f352ac6565e2128af4aac73a1479a8425159604d44ae506d82a20534016831d299d23fe5b3856f16e2558c47f8673204e53048368559163a2b644b581351d91558e5b3856f16e204ac2ac88150a9e538c3399027298241b4a76854f29c64efaa76d4ed0c2a551e54482291451) (ReplayFast.packedGroup 6 0x2b6a8cdc6810d46126c2fa844c970f2e1c59550f19d7629ea834d51d013607d4911837b07420b1c13f953920bf006c09391849d771c4c5884b87a7f61e5c1b893a686434ad4aaf8321062a0c340958ebb0b460da453f8a7509362e1a7b5c1351d4d3aeeaaf8321062a0c340958ae50936168c5648b878d0204ea190d2b5170e04acaaf832114fe2e1453c809b14fe152433d8c378d463086302849b0fe211343c3855321fe362ca3c432186d204ac5c3955f15ca2e1456f809b0a9219ec35183210fe12e4e1658388970f54d40958b871726504a5cdd22d2b1d2e4e9fd838d0f2d2e1e576871314ed2dae34b85ea8f2f185492890988f131284834465b87824b82095c12b16d6026c2a4865b0f1251d232dc315061a026ca3a8b1316922c8456e85a309321a3432d87970fa225bc2a9906896d7026c334948c95530d3c3554a9f83ea15249ca4a2f8a66491a4c9c60f0d71248e1148a448f1307d4899412b82561e24a3a88ff813620ce0fa854922651e2604d85298d2214a483e45f9a492026a095c12b0f1220cc47f8c2117ae30dc24c83c70ac612dc3c2879b0a7a05b42fc48ff96062e14596483382562c4c3c4c09b0a924e5c3c4479fa96229ea3c4c5f902da20cc5948aa90f122e4c1b48ab28f13126c2b1853d0f3e1e2487f83c7153d20ce8da883311fe2e0c1b48aa4906717e40b6883311ff2e14a5e488d8d265232419c833258e53d2419c56309422b8429e87a3101a4eec1b48a8c8bf3026c2a491fd299d04aeaa9809b0a9204aca3a81f50bf218142cc88330af2031423d845d10db026c302854903ea16644198099207920ce0b994fa8bf32d245968b210d0a17e430a8b4a900704d43e1c68521da1af2313c6850d0e2daa2fac5530fa10fae347948c8257026c2a4939707d604ac04d85f5155104ae04d83eb025617d62fa8693093615249fe93950aa607148fc857902da063c23d853d08b247543cf412b81361524a718b870bea19e434786150bf22a940958bde8bf3158c2d286bd02da201c9e183668beb523404d45a58d0a158c250924b0d790fae04d8549272e0faa251c0b90af10fae04d854929c642045ce8b9b15261d5c51742df95da04ac5754221893612845f2412b8c26417a07ec54d099903d697590188137026c07a812b165d03d6095809b16760884334866f01ea026c09582df07d6153407e850b0a3e474426593211066047c1e9952081fb04ac07e8221062a03d404d87c287d704ac110830d01ea026c1f58b251616156424d85a485bf04ac110830d01ea026c16f8b25163219ec60386a309421fc43f7879d21861f9c80984a3200d169633d86a3282e1fc43f790c30fce404c251c5f90bea3daa110c12b0c4e03f42a6955301ea026c2d2837b2446128c253926f044209fc16388030a16132c1e983e52a79200e592867b0ab21a8c3fc87b1233e161a2d2c12b01ea026c2d2812b013603d407e87c3964a23fc95f44a3825603d404d82df164a2c6433f85550942128a16fc51305bd189e07a809b02560fac59285590cf6200c58545a58a3e259a1f5c51916150b7e28f899282370dcca9240fd813654fa07ac12b013623fc59f409b81362ccc07a80fd0cde153408d850b099a047c265809b06360f4caa7411b8236026c75d8a80823723fc04d8b3681eb0b7c04d80fd062a2a0456986812991026e07e831d063619bc47f809b01ea15341f5850b099a132c08f811b0a3e0f4c41b88392a41046e492892302350fae04d80fd062a23fc5a48a872a220da48fa8aec81eb026c16f80f50a322c3a07ac0fd05be026c33d830d02f2228c44f8b0f1652544424d90990fe21fbc3c3879d0fce47b480984b9250e16942d383cb213e03d40da957a813721b4a6680fd063a0c6c334866f07d6026c28f881f0f85026e43683eb0136533407e8315063a0c6c33788ff23ea15342ac8889111a148c31343eba99a43c428c83eb14f543c6a6680fd0cc60c348788a7f14f61564a6e9405084a5182878c5a30cf64e8c50f887914351d4e16280f5221d0fae33d8752813721b4a6680fd01361ff418a831d063619a433787c3236a0fac33d93a306d2285a3e1c54d0a164c84313c4cd0996047c08dc3d30065026e07e94cd062a05e404d811b14f5026e07e94cd061a496431385a30cf61564a02836915de2b8424d94dd0f864adc212879f0782026ca5e486d81fa21b4a7c8315299a54c447f945d233521e624d813a90db533407e831510da29fc53e851321e121b6a6680fd062a49644368878aa8717ec975853ea99b03f447f8b2d062a2b7445788b3299a0b7c2a685a30ab21a1c8a18b03084a4fbc5a287c90c2222b418e831b0cda19a408f803329e310342f454eda286183aa66c8ff01fa0c3418a85a315ba2c843468b2d0aaa12843f387932999534634a867126d316d49b4532d8c0a0f7422b51f78f22404c250856309c61b04096932c81fb03f48fb8b329d7719ec75d51f781fa2a048fb867b29934e84510409b8a9e026aa4ac563156151ce2b1844ca6d70f5c26851f781fa23fc59b51998d0a04d49dd90eda1da138a862d3992a2d1b0e28f85131295128e22686a281fb1b0c07e851f12d6431436180fd0a3e1464285951d2aa6128ca2e4753a742286a389c61520bd128e4af881b0cee153425391d12286132c08f895d07820f4c21291f729e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4e8e04b9408a733031c0648634a72f05141a34bdb89e22f6a9a7c6670cd2043a00fc087011202ec05e9159003d4cfe07280a8a63719b43328344a30b07d48c253058d2e17ba963c5b304621722616c0b7280d2d6ea6d8b5b18594afe2d99152a56f00cc0ba952c8fdb01043f652af8d32534a947cb0921fe2c8a925c1c323f149269d9943aa48f3cbc6e8828b1ed948b6a958ac09a033404687931b19d147fe1f48460a3fb1a549ef51f7810e02241b351538c0617227b3c75d0c993c7e04591529b8315d49b38db383a20d8a6d2cda51ece37041458f269b4b369414182911b6536966d282871e3d47d605880bd060147466ca8432a31b032c8c651b586e2405a8cfc1c70295466e02c85c6a19b031c86651918eba457a8c6c0b906013e3e336821529353d5e01691909aa73d5c6a982671f1d45863cd91c0a2a70ebc019506da0da383c67781591bed453617d82aea0db344c681815f1ced344e0a981551a2540e68d183549a5b0d546964fbd868e0d0c0e6814a9e8734fc7c082671e9d128e05a84a29e2f353c9224ebb85aa096a6e6c2d90c710d261a483409a3b1a5c278867095232a4468e93051e2d34ce1a38c0f821619c25f3c69912a92f6e34c93de89e30c5c5ed44e989e213a433841e581e60792548cbe715212f6e18c8032837703cc0dd42c385ae096a11fc2c3047d2d6e2ae8c0e954b2f6c5524b5996b618845ac4c23a67e2bb25f3c26904c6349a5cdd02f05bf1a4c1a741f383e60b7a5cbcd431f06099c7a94b898d3212bc18c8670970715348058033023a13325b3c0a3255d2ad63378342955b258c2b1896095570bac5104aa597ba158c5f34991ab2226742b1899095233d0c9828d32951b015c0934a2f8a924482081c103020a19c2313c67b0c4d117e2a7845e932f0d641a149938202068a4aac3592aa125161b986ca92874e64665471386fa454a368c5490d710b7e4a28b8883e7255428789550a3a25ca0f6c09b0a92004c28586d10026142c04d854905be0c54aa9951d0e26181499d859d0b2a19740f981ed1286063c1b394cf06c6419413e802320764d3c325926d068d1c4e009850b23361c4a4a5cb9b24011c4e95a894b0e262a2453b86152a060e3480b47138e2654ca4a5c2df1296004ca3a869916cd252e95a8013129617e475d850f0e262c7a4c4c47f083d252e4a594748aaf155c287851d132d25c628b898a92ab2e0c28b89709297004c28590f105bd10be2179038929330144d98511184525165cb851112ed0b7e009850b0136152416f8605267616742ca866303da47e40c7894388ba10be8c6842f20810b7e009850b013630dc16f801312924ad44a5851d128625544a283732ac9252e4c98a9112962a324a4c9492569252e1b9901692931c4ca9a45f98bf2143c28e894a8bf32a9428b89488aaf2f8428b898885bf51d416f92b50bf2168c04d8549145e4e549fe866903da154c2bc80cb07120d841398a890aae29d216fc09b145e1a3c1b482df2a69264e30a8aaa82572ab455a851112ad004e04d812b1326004a346c68d094210942b1878929d214ea4c9c52d10db026c190c5490da1004e09583210026026c2a4866f10da132c266869d062a0d4c18d811f07ba0c740bc83d3208a10cc7db89930c7616747de818d033245342328ed91b9a3a9c91e80d7087e1c543c18490932719dc2a48992a0d314148b084fe802721b40958013233e026c33b906903da152435c93b10af211fc0f98879883e118e0949032802721b4095809b236a0c842a491d1013619dc99d85490d7218eca8e869d0af641a40f6887906a641b48fc89ad09a6390c9d88ea7031e12a485783e501e615e47de805f1b9a10dc8228fad08c601f406b803f1f6e08141d5801309294756a798d8aa33f19dc04d85492542129c34c919ea3a34a8443c859ca36b04ac33b809b0a92264c436812b2337026c61bc54907ba42a426984a90a9216742ca819920821162436c12b0a5a026a307c273186d0c86095867701361524190860f2676466c337866906360c54266811f248e08f41a98f2d115e21b4a4e8fb716921094596519f924649e28cdd47501360c840958549233626b426084d2a337026c834887921e31a4c83e5069813615242ce460f8c1e51d243cc1ed031a47e2307c3210c1e19a418a92468c1f026c2a48321025621e42ce809b0a92448430790f129ea0e1c349867720d24f2a878c09b0a9253b4890506987ba4ff426990af181b42c420d4879813604ac2a491210642183c60688790b3917062e09018986f108c3004c21816e02d41c44c0d813647e4a7d81ed25ad2e1e1ac8346924706342ce4879831a47fa436c923154514be2d185fa8643026c095852f28e904ee34291f6825704ec04d832102562c3c33d869f0fe21e1c3ce8b29093612e408881f50a9206840b6928f25ad1e262b187888277168c095886d061a2e1c09d867b10f229fa09dc13b21e12e1e8348a7a8277126c2d1867b02752e1624d8499181921b6190812b170e21b461b8a7b14fe29d45c2809b0a9229e4610900c986f41a4878867b27462e1450c867b0136152461b50f18cf64e8c50f486daa3a026c94c81f50a92488c1bd83a105ee0bfc13f801b0046049c0d3886d015141a633d93a314352e1e190809b02562e1c54485f528092e1e83490f1013607d45c3919b0e26) (ReplayFast.packedGroup 6 0x187630382a88abf18742af86bca62b03fc0a6530f85ae097a984c1cd029d4c1e2aa8586a587119424852b98d22149483e4b718a262dc28d7c545235d4a0e08b84bea3a7126428793ff0971443e33e86210d79415694186c09fcb528c25f412b8bf204aa7f0c63f258616f273cd0171cf2540a7d7c6150e4a14bc79ac43d0c7d39e61b894089c23402c2654df988d206f479a4d058f7e202a39cc4af0a09083630a867b0b5243cc80b89432ada1fc43fb81bd21861efc36985d500c6083213ac20f0e7209d25f3c0e308d21d023ddc5a30f761f14a2e85be92ab18548da83a105b6540a48fc50f289d230e033952d020e00ca42dc5d31f61204e1b1866306ca0224813860d20ed1d0e13c809a8de7086c207950900620cdc12e44eb88da0eac1fc44dd82b23a0a122cf4f064a3e7a121c0db00ed04ce03782430266220c122869d018201a4010835925d20d521fbc3e30c164b4a122c50b11224cf43f79013018a03042bb82450a16224406280c10aee4cf43f7901300d601a4033855d21d21b5c7d78f5106e2184442d83410bda230a122c0690aba204c8744133848a22441fb813309ba04d406280c10aee224403394db29d23aa226ec4eb02660314060857700de224437994db118e1d0c45d806900ce13741cb93069177019c98a88bb1c2205646fc48bb82aa057c73c47439122030405980670402237c98a81e31c22055473c46f387ee2242275c2431122008400a81270e8614c4a6d43298d0a0ca487444dd80ce137495c88c689bb01a40338315068d04ce448883d02662052122c2451209090e06280c10aee01bc4488243102a137448286f309d5204e4098f508de71bcc45d8fe529d91bce034806709d60dc498344eb9fca1b3a26ec243018a03042bb84dd018a03042bb8d05102a2244059806900ce13ac41e85151eba3b140ac8f0f04020e6c9ac8f9489d701ac0338ea91f86136c7d744dd8d0a224428980691eba019c762806b1fc213743798d05123e056406c81ad105a144c34286cf058213aa48fc891121b144c038c68521dd01be448806f00e2205434881330a2a220a038c89100de22bc28f881a80df01c40378743902a22ba037c06f00e21a6c44880c3018222bc3498691071253341b98fcf0d2201bc44880c10166008400a85310d4e049c100889b02651a6e44888df102a1a44097c55d119501c60378021002a1a74097855300e2208c34d88cb0d3249142918353024e205a34dc06f00e204bc4488555119d01c609788910d3a01bc038886b1122030c06080b306e60e24100881b06a6078c77540718d3201c2275c6a30ff21ec43f787910fe21e742508c71200e1614271807f08ca1d0a124c2490bad04be34e806f018201a401086cf06e22f9c34d889100de04bc36780b30182080434e8069004200541a988591136049c486869509d6078c46c852310b63d3a275cef509d63bca486c8cb06e622ea34dc06f025e02cc06082010d3a0314033806509aa15dc34d835310233aa498b8d408d371354060806f0d3a01a401086cf06e22552097c06f10461b3c1b99309104101be82a80c5299203042bb891f112201bc34e838b0cf2016c097881110561a8c36786d70ff20b143d885870b0a075c0f0846b015e1bec3a7876d0d36242e18f83788d371a6c2e883fd06aa4c3a097c69d071619e48e990110d9e1b5c3f782c50f22242c34b890d0f1204ba486c067293a22fa485c6cf0dae0b1434e838b0cf21a6c18f812f12161884486412fa0221fe43d890a30fde1e442508c7109c604bc88751d38cd2474c41653098d2e20d498486d6a3a7474c3675055a99201bc82a8890a9db01a40338f5d064a3b12a4ec35525714b861b886ce81f703ec07984b891f34b8447c50558a263f9628f882a923f532412148f78932138242dc5d30dad1bce36783250de64cf2409c067064a3aa21fbc55d1029091640a824380e22242099c55d105501bea64889120aa01ba038c55d0ab223da037d4c9018a03040348067120a01c40378e8d0aee5272037c07110b620f4a6480671d5624144098891018a0304035806500b604d40978133118e1a5c48f857729b6090c1228d4100de3eba038d4c911220314060806900e215dca6d8f6080e3532444880c50186030403583550d2e247c2bb94db0c723f92037c3f507ee01c403754e9863e0d52a71c61b1f9153761f19336a9b7157448254cd8aba22eaa64d4c9018a030429194cca9a7146487754c9818a0304a6494cd8aea4912a64c691115e142c33c8669112221ec35188892963156431453218a464c82927d24f0d41527603580691e9a137c7a8549b82aa054c68b547980d2019ca30c66d0cca0d1a0b4c0dd01c205a2a2ed58f044a09cc154544fa13247a43f8540985b60e729fec5a1100e202440587b70f721b4ca27534b8c164d2c2e6420d8c3619f496485a90bfa5404a81846f0bae0834071873aa77b180c996c3e325a54ca62a393fca4271a0c909445f8146117a963c5472729473e2a5932c87db18341f651898c12473a8c1c0d3231133ae30592c68faf03fc9de445b82aa33aa005c05f00151166132932880eb116c35b84588007056403a87070fae003c0019182a7bf1b4404d53cb85f20bcc06653c38a5a165a931c2cd24c5445688a8646a767390c69f81551d4d424e2ac9092a74f488c1bd82950741)) (q (ReplayFast.packedGroup 6 0x12245514bdd97ea2f9428e851f17b9269e4d38bf099d3022c23d926098333c846e28da7050636da5f2cbf518322fd428d8be498133fe431e8f98933730242ae8c26931b564c6154981930226ac4c6850d133515c60e5857093074ecc4c18df302c633f24c1c15d02ae33a24c0c9812a36260a4c0c51913014c76a1885a9285114fe21292290a7d3f862d08fe09a1f4c74687560587ba380ab01c60b0b9958062509472abff0da455855fd8a1e1142afdc65d0d7157e61e0891eabef44c432750278c1a026a7b4c60d16cd1af65ad86bc9e5319b433283428ee711a40de876e8e2b049468046eb81d20144054902721b110ae735817d1af1001e23480d7087e14e40b887150e221dcc375842b000e024a5dbc539176d3c867908f6905163ca2790c291050e3c82227c44f24f5577e29583588e4700f4aef4721843242dc156422d84ca081c01d95df045a1c84370424f849e00ec391400fa14e096a006c04d2065002e23381ad02b6136c005800d001d002e0ad81ad09b6002a934c1b124d157d62418578800b099caf78005049557ce08483628bcf177c2f386708ae706c42b955f188d60b1437a55ef84ce090a005c00b07f157b635b864eabd311ccaf455eb8e121db41fe55e989be0ff289fc481081d10b6077913e867701a419d86710762042c80584b087f711941d4842c87570eac1fd54278c7a509a11fc471047d303e0848c0e8e471c8c03b457388d215caaf3c6b70b39579603280ed0199578e04082bd0de957860e18748abbf037403b559d88f65672867c10b1a3937ae0a090cf24792fbe28e851f17dd343e7798d0f02ba39ca6bbc15d02c605946f54d739ae60a2c1418d769ae735cc1438e80a3bf13c48ef4e538d32140a727c9411386045c53d4d6d8942552a6b4cd691c9d35ae6b58e53088235b26b5c443087a35aa3afc43d0ebd577633a913c827f06b426d813eab5b19cc17d95acabb701641f847d581a21f5262dc67306b2316aad2c0530cea19dc1d795a4a90b19cca4252c3887a4b0a9e0c67327815766339835918d1546637784909df70d648ef4cdb8ce60d6462a400fa1aa002c00783f894633cbc7a982651a8507261b381c906c124d66e2951919b5249e49a8926936f39ec77d8ee8926b24d40f181db136d24d651881d91379249e49d893503be249a946ce3b19e6099c71948e7a51a239a905c4a728f916269058588a553181c95455d7817a02c4042808906120aaaaeac4890b15574e24c850f0971364624d8117097135be6c88d6ea3f70f8c8fd92a4aba30f8ca8551d78a8a14b48eb55cf813607ea8aac08501124552aa5c4252a9614ea946c08b010a0f7c03a4ecd85160a1c70d4d998c1a409a6cbc6690cda17a26b2c08501124a3268dcd651bf9334e6cb8ecd0302381a668c1811b3133366688d1b199a0a0c6694d1b850e0a2c68d51578112021c8ab4d31817e02ec2bc4d1986e634ea668ccd11a320a4469855cd8c2a55b2ae5c6090b8d57263039120a90f521c96c55c7852e0b2c1b381c901994b3e230845d0782108c96753ed87ba11821f7c60b07de4fb2ae2c2ad2b8703a405355c18cea4cc2ad8c6752b6156fe1e392d8ab7b44c41d155bb96260f1c58155b98cc647da06dc0dd01b63272adbc0f30279093e1038265049d56bead78b0aab6b0dac4ea55b394422cbc1148a80ab630a7c11b55af845229eaad6c359195d56ae35a8594ab5307d42cb55a7840e093615a824cab4b113c1f8556981921acc81e4bf197e2147c4c349a78a3214744d349a98a3214744d44f1d9e3a191aaa1c697069550e6aa18425204a1954a1c5543884a550aa4fc40b293d1a2e3459568ab474c3c9c48648a4a716a430992529e6b184c79a92c8ab43025c157559f85b61eea8b8c67722e156761dd8438ab3719dc1a18347039a34cc937814aab3347b48df559184f60d9aabdc60b055d559630585c8a4c703ac0fd4f498a960fa42654bdb97b600ca78ec48324c536ce0e58db28be33c742f88d249e3b3c7413382651e513c7678e82691e91558e29683f0aac306cc0db8ec899ff017467f4f4b857e0aec1598f4a99ff017c0318cfeaabb1564665555b8cfe155483050ed89321a14874855d0a1a43b299fc54902ed38462a68e108ebf0ea4216875f079d011e023933e8dab146436a55538cf61c92aa8d2a10a8a1484aa7c057099539262508e48aa7f18542fe553d8d021a82a9cc6090b9d418e2a684d09b0f186c3419062983b06140bd8d86935f30744d7851117fd2ad63338ab4a63f00f41d48441263e54ce0688076aa633cbc7c182631ea5302e2ac90130f36302c35e4e038a96134a6b3d5311acd35be6b78e0302fa383aa98cdff02fa3822a95c229167d493e9278642aa3b2b541148a74aa33099c6d554fb85b218d298ed31d02ca056475344dda9f6059426e54fb9a42056c67b433784be096c19b90a6a9eb00b409054ed820604828b9c54522e5536e73284df1ca153361d5846d07f5532601b911a92af023c4ab54a3839e053a7cecf4d064a3e72a4ec04b047608d4a2ec60b0b8d0b3e07581c10401079e07081e6843308641678258a89f150c0259409816e40ca9ffd51926b307040d0519f820e467a826c049209927b6024812692e703ac100447988f20ed4207492f8aba25cc0f181df125d25ce4b981db13d94c5e23b846b0b09) (q (ReplayFast.packedGroup 6 0x17660c18b33097314544b542078306081c24fc4d50add08ae6648c4c840f25ac103822b090f49840c18c4c84572c745768183166642145a483590a3e08ac99c8fc5195e0dc4a2684ed2636121a115c69d15da4ce41b8944d0d320c541b0927f06b2111a103cb1d040e2cec8428b49168e060c599822b1682186c36b848d8a3e25aa115c695081616bc97e822b0bd1121e34a8b4915da250c99c8611289a17a427983150ce10a3e0f1851b0b0d08ae16b960e840f2c745a3822b1682289c1038b0f03062ccc8a18aff09120a3c0c18b3312d6147c8a88b4884e30954111420783062ccc5a3871d09122bfc243848d113e228c2ec908516921b3c36b9099189a187c31e87f10fee1fe43c391ed0e661ec41e083c50796161c66481af13be1bd40ed81870dba12e488d849f04de09c410386c68bb3060c2ec8b328e3b060c599828f0bb3146c4b5428f83062ccc77f94128457060c599944b0c3631ac2d08d871e3a201c404880b090e1edc3dc86d3242e16f42eb8641008a0e9c10387670e3a0a3c115418383062d24a469073168e4e542a9818316921a3c5a0944b10121ee430d862f0d22229458e869315b219e42998a27048e176476584db200131ae30d93fd289522964529395039e31ac0a7818321e22d22635c549272a1644b08911301fe0682452d3d1272a073c0a7919f234522861a2844da8be0d8a1d9d2510d41060e9ca855326720dc4879818315da5134af38315272a154c45088a50a920d8c1b08175165258042268b1d09360eca0c1d0f30fe21e743c381830a9207d42ce850b215a15249ca8553165217ce24d90890a7a0bce08893be830741cc5a393950aa6250c30d8b4126720dc430890f313be0db454385f30b1e1644635839d05e62ca48528183161d17ce8398b4721e6277c1b68a87272a154c4a1861b16824ce41b8861107420bcc81c8b0f1652060e3f8879d0936113429e866f0cc619a4336831503061cd48e985f308162c7281cc545274931ae34e93950b1e164481c8355062a4ee49198b3b18d642964508b29214a13342658cfd24ea015ca9647b38d2a102c3d9544988161a5425384fea14b19bc2539601163931ae33d89df12d62c3c092851d022e426463590a528921fc432a8aff0f6e442aad4c117214952462a495a885bf40bc16f907ca72b4e548d78b0ea893277c1b686b90c1a2a1a9cac96b20e612cc9ca85950a92277c0928b29022e52443c687f927a2512472f8563163a589c842840b16921404806945f23462b62b13cb47168218bc30d8e62a89314742889448ac4b421458e54b78b421a2aa48d089252a1474a24cb1d282742145a4539592d652dc57f94490a8e4e544ef836d150e1834890949116914e562a385990a1607d45769395169219cc6cc9412a72b40443f8878706d22a1c66483c1272952de4b585330a4e2d2458e94b70b2652444ef81f5123e4ad41e395c1167552de4b592d713be524608b91d2a893149c58e50ad8a5a2c3a7b5c5171ed541ce83990ad1691511e1e38451288e16f2839d073296e5892856d07329221adc3018605276242b42ca8b3b15fe2c3c3f8850b0a4e0f1c3c39448a923589c323850b0a4e184458e94911651589eb1290730b2a2ca42a489df0a8a2c3c5a4867b283a25aab12d0730a661ac432785950b3615241cd93d0a15b181c62686b720e642b42ca5395a1fe2ca2839d3950c8e58945a485530c2241ccb13850b0dad41ce24186112c4a2d242a28549161e41cc58e850f1692154c36b5073a72a2284452856d0c9e41cc9e85627a72a22844528e7f0b395896299914f272a191c2419114abcf0dac4ef53958d6e5894b1395e7272a2d22af3cb1d0c0a2bfc3018b3b2bce14b45879629878e247ab13d6250d6e44ca1d9c3b3161d589630392b50c0e2a1c0fa836d13bd3136543836d0136277a130c26120120d82625cc4b189a18846274c4b8c2a186c625434986920522b11c3df266d3c762d0944b1a0a486a73fcf1d0c9d35d62a584ca9ae739fc6b98d74876719dc34c84a70a42529caa884cb043e0ecaa3ec5af28f958860778200ac3f141407f9068ac3b097c16a8360ac370d141a382d5001d098616a8260ac330bac7c140f5884a03d42fd56178fba1ee434556159e5217aab09c2370476181c888561189da467ab07c4830c6954e629681268007119c00146458c8a1ae20f3c16103cd495627694a2a0e319b418c8317258a4cda171ccfd0b7241c41714eb187be54e26a4ce5325a2051492a4a9586da0dac54a4d479a9210fc6a34e959af63ac273fc08d1ae639fc1488e94a95302dca54560d93ba2c3408b8968ac17039c0555609887201d2b03c6152b1d48de0759236aa8710c420d54f18a72258a37bc6f71b9a0d82a14c10102ed49d608081bf02ed48fe0739219809e029a848c5592431411e2ac92750a7905c62ac8c0b2121034e02080d302fa48fc0b8484f8d0a52ec3e19047101a054c4275411891218fa9d9c3bd086d4c067b18f4104ca358a79cd3011dca3cfc2c08f38a6034c049d982651dd216047b053b39a2e16046b05301a6023d6a083d1a324460dec083927f069543f635082eb21f949863039410a2170f1c2de4f998b5e442a790c5b529e1371620592fc9b6f4194aa14cfd805e00740904bf5822e27625f8cb11022e27825f2cb07022e275a560cac71582) (ReplayFast.packedGroup 6 0x174412b80e508ce03cc384876d05e257a41fe84db1e223ff40758ce881e70c7c0059433082e44d47098f1101e6055c26d813c81cb002c20991351e09037e1ea8087258a043468e400ba866105c209804b2bba01940d680df00160c7c072927f0ba207a42ee813f0fc21c24382876d0e36113c7f181e702f206146eb829b21b9113e2e8808908ce0bc4af483fd075e136c68e959d1ff904fe7308e5108ce04fc26d95ea81cb44c4873804b227a1714072903285e3119ca1a40e581ca0aaa0f4c6972866105c209804b26de509c2f4913b0d6e183433585b5099a0fc2005c0e1035a017c1088219216e096485c9381016e0ac416b85d11f1a002c7f18f751f9e40042338081072218f4af882f10ed20a041439435089e3792005c0e1035a017c2c1800b1ede3f347f48081072211ac38c81e881bf06b4a1984170826084472d8ff71fbe054c07984db1bc6086485b82591ee63e4c15882d70102037c86a84751ff5378ea198e5b063e44c489b8de323160a0483292a2a867513ca198105063208440259033016e51049385433809650cc819543587fa0eac26d8fee9f1b50d47c654338096084403280b128655106919823aa1ef03fc87b814aa86b3e4c0058f96a8674b1411d5427a84e44f6025913ca84f4dbc20992d2a8270cd4a27430781de0e6418353bf8b3a07142ca53a58b52184caa54c0d981a1672141c6a10fe2430c1d982830bf9494e33e9252a72b014411d537b9a7218f46ad526980ee3b2c01c8d7092e3143c4b84f87a12a3e1c8bc511d88ca0384934911ca6c3158c58b5015887a17ea786d00d202a50622bfc57f26c23c329b5c05f00c23a4a9b0c57d2aad15fe2bf9556a60f3f2c42d8f52a5fb2fc44b652db88d6509a766cecd1ae14a8e7b98de3050e3e4a93ac1cd03820e7c86651338c1644cc67592c488bb11749b084568e7b11f439e5251895604827a4cf490cd6462291fc6830ab21b0291bc4890c85489e28c9088a417148c09251df8b521a2a8edc15b19b9474e04282a6a26744cc2e351c78cda19ac8a6c145021d44ce8db82330b9d364e6758d92a23701ac20f50d3817a13c4869474b80fe14e4237874aa1a71a6486991de97cb2f944b14ba788e22e9a88cc4a72409444e4b789e3022e2c4a878c61b282139ee709949b1cf5437e336961a988719b418c8d92980b310c28d8c04a0ef54a483b41078632041a005c0e1001504fe0ad813ea15b1a14a5d50a58cee482a0f6c5bb03d9004e2dd8012986f14b461b43fb887a0fea851c065246d425623383a6a0e70a5ca9b4f218d2a3c8282ec29b2129401e2a5936a9fff0344a644f1d85f61872765c0372a65370629191da803f00ac00f4d918c0e45326c3c199247d34ce0c692749a27129caa84b4988f637025a3c3191a652d061da944088b701b422d47898d0a1e22417c50b105d08fe030823e9677055c689401f802e007a599c54722652ca618b94de963b08dc11d821325452bfe073918e8dd70a7c3754aed8a8e167211ec05500660484920823d07b6384256cc1cb020206540bb4a878cce4dea4b5c6030c561024a1a448d8c120f7c22b448785aa097a103c3c70a3256620c1c51f20ba428a0bfc183166654441038b4903062ccc246817f03062ccc2c3820720ba2d220bfc17f15da060c6c38b32845750cc3524207ac4a08ac5a08683090e05fc5768183166615741038a87168e18bc30d93771ffe203429887b1161e0a3c4b54a8783062ccc2ae822b16821a0c0bf93d1189a121c913860727c62bfc8b88b290f0e1e74587905928ee401c88083c1087a2cec0b6930d266e19b48e3422b82fe2bb49e88183189a121c599822b168e181c8b88b29161e126c2ac9085163a25ac0f19199208e483c56c816d062a471a115c22b150d361e0f1896a944f157498648a58c0e45c22eccd99013512e696d86670d51121e2ec962482ff060c59988a5163a12e4243817f1691121e243933515b1121e4528b1d090e2d1c0c18b330aba289c57f84890b0a1eac809937716821ebc3ca896b20d61264543d151161d289e4b588a5163a1a1459484a1150e0d3456c8a270f12153c2a5879313be2c3c3c38d90950f4aec4528b1d03062ccc342855d040e121c5a38b410c5e538a513c8a5163a19cc0c18b330aba41ac3ca87af0d72428c81389de82ff229458e867f03062ccc2898b29144e2bfc34f87f10ff21e743d8900722024c1c2118183189a05fc3068b6713bd289e0c18b33090e2d1c2448a268b5b16842d686c4944f060c59988a5163a144caad8b28914b060c59988a5144e12345a44a27914a142ca5548a5a10a2d2445289df144e42643f887870f3a1fe43d88b290a9e060c59985590b0e074c2f99118944f2bfca0981831666121c5a3848921321fe43d895110b092296452905d282522960c18b3312d6076ca8885869147096c93e85b30b91227e17f91f28f731564986471d8c0e0becb09914c845708ac4b546c78d1e399c97e92f905ae150a115d62503062ccc2ae849903062ccc28d822b1676519457f84890b0a1eb43d787870f2a416483583c115b24b4c99a860b256908ae0c18b330a3608ac576828f0f5a1e1c94a845120b20da408b8aff07822a1c66489de845712640c18b330a364cd456c906b0f2640a48f68aff0782060c599851b0f2a1ebc851822b13bd187e21090df083d)))) (q (q (ReplayFast.packedGroup 6 0x206c1d38131064a24121d3c021002a1644093889a8263142c806852d0a4e019c0988325826a3aaa098c7f90e161fc43c3857b00d6019c47784730d8204c41d38ea3064a16b2098c1311d5206c40b346c180b6019c0328111022e34040fa8846874f15ec02d806700ca008400a83a71c8a233c40845ad80b621642d683991ef911ce035806900ce01947468f4d1a4e3d440988155074f11cc1d346ad91b6232c41d86ad248a154ca34884110691ab6a9e87ef20261a04035806900ce20ac3568827101e3a9c7a78fad064a137c36048278a8a1672356c82b00b601a403281f511f2203c33b854511be20c435692fb15211ab641d868100b6030c059806705b60c141cc86b9249e183415186ad106e209c6bc84430e4923e602d806900ce01947a18ea707321ab246fc021002a04848eb48db907a232e02d801500ce01944c180211196343a46cc5332135235e02d80b3002a461432b88d6901f203c415850f1051235e9a680a8919f07d409148cb83ea0482464c11703b6091c70448bb80ca01ac20e8f45004a00549c191f32ac522d631093f291072e2c71c47a599f2098c67b469b82c605746f8456984ca3a2a25dcccd1b4a05746b9449d9dca345c1328ee880b7016c032806b06b21a6c20f43f9a1a21b64af743a7a11215a43d28769074e0fe424e84ba90a7182c8b8484180d6019c8f29348904704d473b48178c2605fa367c60b145d16ae9ab839280b7016c40d42458a6a3bca02dc5ab0042005402d84b3024e205c457806700ca005401084b3024e260c293824510d6220c80883152c022222122c06700ca005401084b3024e260c293850b00d640343f88787110641641e0841c80b716ac457806700ca21ec02d8d0f0a4614b4099405b81860304059806900ce080429686cf063e0e2402d82451d4d016e06180c10d9e0c7c1c4805b00ce019468c837302ba3a82367c86b018202cc0fc806700ca08042968983031a05e40348341150e51e41b89205294e52b41e083e30d9e145c47c88fc8d9f01ac0338fad1d4e3b646f584df0d9d2056035806900ce2a1c8f0480f8a3a145c47744c7898e2a32356c6ad00d601a47ce832509b63d3a356c0670b5a3a8426d8f9e8b5b01ac03480670b591a6e2958533026516b67ce8eae8b571ac4356813280b716ac02d80c3016601a4032885306122e5a2d5c5ad11b21a6c2d58015004608ec9de8d0928fe2324afc88ca8d37016c03480651462214a2d6c05b0b5a01ac03493068b5b019c02d80690d360dc41a085ad116911162d084448d37184434d46a38a8a165234dd0170b5516b602d80692582214a2d5c8df00b61ac434d86aa825f16ac2d6405b80b604bc68d95df119504be78b813280b704bc02d86a306b11bc61348d2a8d4718ec06280c307d614cc46c86370c364002097c05b0a161a8c465812f10811a8e0358067248a47942a986a30a52237a351d34928d22362097c12f0a924732097c4d5018a03042bc405b80b635ec1ac405b9122016c2ac88ce80b7236c09788df112219ec68d88cb1e8a142c35187f90f621fc43c385231192208c718880f018a030402d86cf0dae534c83082c5262e06bc0f086f10aea23244118021268622ec0889241097e454c1e388d6825f2244842812f102935ee03285332235346e26a813299a752e45414c498cda19a433785ef295e365a61ec3df2b952f6e0869578958f41f433285ca940b153426949ffa02a18fa4c0c6650cce14c482d473d822e574a38dc6752a2a508238cc5b121660f6c2e647098b6608442e445df9502146453d41818bbe346a0bec709030205f470647099ae205ec6d04703940a158c4ff46ef8d66191a2f1c08727cd177e669818502f636122eed4f926c22c8a2c1cdd1030a3bda249cf130b063fe2227c44f092516d603e80831b1914167fd8ff31e2a400c2c0911c89d73bd46e7817d1db5125634c850523ca19bc1d5448f8e061d1c1e7447585c20bac563446588ca10fc247844f8dde0252215c52d0a8a134a1d7d00b09a10eae9578bda86772f744c041e7987a312462392d5186506a6031847521b5037e6bd8e9503ce35f2005c04b206602dc938800b0422037c2ee949c81bf06a4a27804b206602dc06f927083cf110c75c41a9809640cc05b9271001608442ef949c827f183410140079ce639ac7528d791d5210ac0d5800681cb143c28c8a5281bf08449b7823a807f29cc50982e71469002e005803f1d86504c7e0403f8096084411d80e505ae150c10882c30bba17442f1913103ce104ca19800b027e119c02595dd00ca0f7c0d48089258a2e2406f833b1bf63af474f8e6d0756038c3b386e7007e360c14d8046807f00fc0c09242835306a402581e9816240ca0d4c3d501ca0b5c2a182110586177489881e70826002c09f804b2bba019496290cf258a0b0c2ee85d108ce018c75e8e9f1d2e2e2406f80830756038c1598e6d0ed21bd40d495f52ac103960258211289e07a407241e78422012c0f3844f04b2032c11d82f1875e0bc2227c3af0422012c0f4825b019608ec178c3df0865079e39e83df227904fe75b94131f6104f623280ae81e711ac31e84948017513ca1984170826012c108831f0016396c7fb8fdf02ae136cadb823b0e120f541ef876d09d63fb439e936f276e096a005c2110096002c072d40904b5002e005841700ca) (ReplayFast.packedGroup 6 0x38c60e895049c5b0b24154462d8d2e18b412b85ea9c53029486c8f669c4b44fc3234e23a7560aaa708c66d1c21387e3368e1e9a7f34fc721815f1de538463328e109c435824a1e80749c3f3e3c2e44e11868e38441a24e1b85920cda708c7091d752f7e05c80c903fd265605680470841261e4ca8bdf0a2e261a4cac51d0a1e2652704c425164926962918ef2930b269428c8984984b0f4c41842398062007411c4c11982230926fec523080e21e26f8c0b5017215d26dbc31506f6026c6db4de3a0de488a6ebc0b52a45372e18a837b1b6f468c911945f1b6d371e04d900e9b4b101433b87e310bd3686005841c9b2f47a44034d938f0e51da6c6ca470a26292a6bdc3851af536161c383629af70e1c0664d798d66193a2aac3150aa935d61549395055535cead690cc9adf05140904d51aa9e13326a7d5ed0b29352633d94e69a8f351c4af85171609351e287851d12c1231e46380cc9a570c541bd9463234512560a28494889b11341a54d278d2e0b2c16696148aab15541b14d1d862a0d8c8cf834a9a3709549824015823a005268cc36b15d1345e07f8d6e9a1b2d1c7de438387060332684c55d0a261b5a43dc6b7099512b6256887a99d31474ad44cd78c2246d2621c545188533561e08ccd8a424462621c5210b29303e051854f03450ca609a8328864f185419344738a9e11ca5dbd45f06950bfe17f864a9717229404d40718a2601c25c1c4a710f52dae05b902c950f07040a741f9817203240fc44dd89ba2a1c770815d1cdd2a1e26e8d0c91fb23f4482c905087e10f46e349059f4a110c6e44025804a354421e844319ad23f66e58fb508823e9a47cc1cd0a1123be15482ad11bf03a418448dba08650ba46bd19f27fd233e8bd93fe9197183419348c783ee1672055c0e901550ebe04d92ee802b00541d745e3802a178a24ac01509290eae00a83aa8e37005438d48bf802a44ca45dc01521a522e600a8d92915f0054621489b802a39fa11ec0150479225e00a9070912300546744889802a4da243dc01529a121d600a8d4890d70054ae3485f802a347242cc015236d212e00a9420908f0054ab44841802a384241ec0152aa920ee00a93ca906f005495b4835802a3c7a389c0150e2520c600a8b8289e30054278482f802a5482416c0152a5920ae00a92c4905300548964827802a4992410c0152255206e00a9192902b00548d84811802a40ea407c0152079033600a80cc8067005401947e3802a402a3e0d0c30f811ef632b80128aab467c1a240718aaa01c2360c1e32ba91ab681881ec8ca7536c6fd45bd86624c222d6c60d224116361e382070ca2194c3de85bc8a8340a48df41338a3a04ca239c0a308be0694211854087af183405182ac864f1b4cacf864083cb10949664133a052515a098c7e328210316302820281830f5c6ba40b39b0e06640908125020a42a2037c3992bc101a612a8b6a80cf03fc0a5405b981e052a012cd4719a900560128d7b0029009600a90850265005600a884a80472f9c31f4021887a110c6ef4015826201bc00a835500b601a4033831506f60d2a00ac13100de008c35a86b7112203040598021002a206c0999321024e226c0fd88050a9e0c9c45780c5004a10cc00a80212642049c44d81d310f621ac43a81e511110c9e06280c10aea20520f2c519201a1fc43fc87870f6243fc955858a82470c3c3f340c38a26556a035cf3b1aba09947ae4023804604c40379321026501961338e92804704c409980650186008c010801502460d5444b8e468047008400a812300b601ac03480670d3220548f0866f112e0d2c1ca802308e5030e0988d4e80cb04c403281e5018a03042ba81d31122030c45c88c7117e19ec2ac94d283cb22bc098889100ca074c0f2851f20561fe43d891ef11110796343883d1052534c2ac882c8187016c035806900ce04cc40a869923c20e5c9a940a9848e0c9a032c1311122008400a8065024e0d5444d883d1052208441780a880470054011880f046902a680687f10f3a06840b692871059019600a8021024e04c4037831f0152030c40781a700d201942f8805b00d2019c15186b90cc6441436040c380b6030c059830507420dec02d40a980b6069c0bc838b0166019c0328015004653f411d858d10be02a430286b918ca31e462881e518dd1636930805a8263016c09892610262005401185ad0d6e163411a80c52b0244522c6c0210b5a151c2a28f450a4e16342a4916d01824cfc00a802507e2008c11c802102460314219806b00ce225c42f8ded1c42387c7128e231bfa35c47148443176d16b6098806900ca005401185ad06aa08d4518447380d2019423986ad19ca098c67346ad84ca09a471645ad80d601940128021002a008c11a85ad02423d1420e852d112e53f442f956318ca4d322d6c05b00d2019c010801503ea40e409388d70cc61974360834b072a22ea098c1310d5a16b403480650046005411a80c301660c142f846ad80b6030401086ac8b5b04c402d85ad00d2019c032880f10221ae4331865d06960e542f8481180b604c4408829924452046407806900ca17c2407c0150046461c99946c180d2019c331865d068d1ab699f91a28b5b016c03480670b5a04c6098886a8b5b0dec1a0447380d2019470b8ce304ce386a1d3ce2d19ce099470d4131a9d2019c35685270a5a)) (q (ReplayFast.packedGroup 6 0x6a49ec81a900e20914a52896716161a0434f87ef0f221a741ab8905163220144868b2e900b181c340869f0ff21ec40f1828f0b16154c6c58f69164a2bec36a8443087a32a477888051b9124164b38789164909164528f8e835301c434e835703520914482869d0d0243bc1b593d50a82274429393c1269943be1ab81fd1b1f44ec77b49058d021a7c3f887b725b20f0466681fd22762692122cf8f00e209140d4869d06ae2434340869f0fe2430c8db90ef120a363a877c95f0a8225726c7cb090a822be2482c6810d3e1fc43db90c3236e4b643fc87b103c643bc2c585531b1624148f78af6920b0f0421e8905232e3bc404b82731b1e080269fca1b0a822862122c1a90d021a7c3f887b725b20f0439f41a980e206a4921868106d609144ea81351255091634e8357048a0dac9ea8d3f0a824d344e8424583fa44ec12252438cee39cc2a292ff25dd39ce34e835703fa39cc8d8c36b125539ce89d95b51b1304d48e68e7283531a040d48c2300261a7c3fb86070cae56b43ddcd890f7534fe8e68c7298471a0434f87f11846430c34e8535059e257c2a08013236e2572611d1b116090b3e34e83571ed634fc0a89315059e45ba0d4c8a5002501c634e8357035201c46118125139e256c57091e9822e391a611c6810d3e1fc43db81e10c0e45cc0fe89cf12b62b9c5c7c1db134901c6340869f0fe206a4571878700e21cf64e7895b0e7a2b82038c6810d3e1fc43db81e10c0e45cc0d48ae3227a2b9c0388ae483531a0434f87f10f6e07840d48ae90d021a7c3f887b703c2430c2d1929b25b208941e083d7064a243629393c10cad0c9696c83c10d021cfc5738adf040e2b820f0cae92536075e50b822914ed06a634081a915d2181c34f87f121861e1c8db917315c62b7cafe8ae08353256c34e835721ce1a741ab854d0c1e308c2e88325171e2e34340869f0fde1e4480987f121861edc8d292d9236e2b8c56f81350aba42b487483c309ca0b1448681e103ae06a2611caeb0d021a7c3fb87bf0b52285c611868aa3cb0dac4e64df98c2a1e5c9fd95171bf218fa8f0c111281940ee81d9418a3b31a0434f87f10f6e1534a8583c125b244ca8e6c14d02a24c24af951bfa952206a8dbd5270b46521c8dac22507820f5a8d8d0c32a4e168ca439029044a0f0457a83d70025464e0a78151262a4d6269fcf6b029e4c540e08d3e9f6f14b495284a9086e3edc4ae918b884a258a311c52d254a12a421b8fb715ea109458a42498b52188c124516d87ae2b2a17fc60505fd349e1648d268b1b14642c646ad8a9e1ab2079c0e301e531ae3418c6a8007036400140698b6e01a2183c2cb060d211e05c884687b316c41ec45b580fe16d2803c4a9200d452e310931c935f0ae496d486b810a21aa4c3c54b27d9228e16488a2800b0ad4002424f84ca093a467c987135d09d615e8274918754a44614847817e211a41ed52910791b0609a845f163d183e98a88ce88bf2bd43608b1687af0f5c307845ea27b44ec4e7895b03b62b9a89dc36b279e2762899cad5167a3c345744a95a4b605fa4f7ca9513dd44b630485c8a257181c8b940578762015c1f8511da1e60c9c3fb50698d2a102c253852320d1446e0aa8ec6a233142c2ce833aa1cf14d47e250db88161a54253961f23b1435689a95bc932707d42a4899323092f6e35b867102062f6a2fcc69d0bf1434e2968320a19f14b48168f6a88e70f0423950b7a9b21802838d08923de452c9435061a2f60d9282dc61521593c3630a8f0ca07b3714ac582d2972b05fc9358aea92eb25d47b58b94924324848d2891ca0774d140bf430b853e0c2a816c14d262a12ac4d6502b8a4651224ccc27b044525c64b88be30a3a26622efc5df06da274c28c89d8a02b1464a8d50118e260e7a806cb1f0a2e25b2805c1db0b153fce5c284b693d70dac4f54fed8a8a3e4a7f1c40b19d616bcac68dc49f9f148c8ec4fcd87c655fa608d0411b15301e6038c109d9f01540cf4d6790420a540e44c498cc63122668c5030822142260ecd67183a33447674c139d620f7cb11938321b216c4b04499b933615646094fb58c064f7a7d6c7d10642154c285869d06aa4b848e44fa7a09e10727cfc62102fd2d8e5bb851916c538a64da836d14112fbe0288e28930b2fbc4c24f9d8a9a3e4e34a840b0a46129cb0f88ac8bf317e41b481f29f1f004ca614f8da16e17b27bec695081647942f74dc58d2a37127b9c36d1369388e71182a89edf039c155471b8c1a45d21edc5af0d2a129c2908d1322320f6c38d4c438ada310a5c1c67717053d4633d86be9e9f0dcc9004f4d95120db44f04f4583ea026a1ecc3d92b953d0e07492189c5b49fc7164f1f80a201540d34f17806621649574f158c161b425f9c3152a1d26a6542836d013627724c5c9a917e6147c4c54f13960205fc2128b2a9e0b42c42ce4ef5a40229b435f4ee1821a533a76dc37b06b121ee2e585cf0cd621ea45cc60b11713b6606380b506093af62a886b89d730d0c1a08699233e0d8a75bc40f10f138b6716825a9b1b468c1ac40e581ca36326d0cda10b953abe12b86349d53149cac44ea782020d8a751c675269938c62918e310a053a8605c861e9d2f09fc16393da9a2f467c68b4e9582ea22fa746ce2510f139fe88a86471cef120443c4e6f84b60b0ca704e6b90561072722c6032229) (q (ReplayFast.packedGroup 6 0x1fbc80982cf002a351c9dd94190aa6184431087b312d113664af851912c9005634086a10fde404c2a68583103e13644b380151e9e25b226cc6a10fe2430c3ce850b0b461c9481183c1044a2814666920507ae4c544b084a912c610dc4ae8e49084a136475245838d021a843f887b70a16524c25384cb07c60f0496c8966859f160c33a8071053e1a0435087ef059e0c442a4851d20264bfc7a78b108b0701c414f82cf0d3a0d4c188851d0d021a843f790130fe2430c58585a30e4a408c58383c1044a0dcc9dd920107ae154c5888af31b16195c2128ca88623147c28e8b08859f01c428b850b0a9a0b3c188854d2ba2221c1f191d7254a047c33588410462580a188d5d129250b3e038854d059e145c34086a10fde404c3f890c30f6e1a741a981790a1630dc0b78ccd1a263fb41e083d3003e4b64417950f167105be34086a10fe21e748168b1915ea220444285a302de1c94811865906220c3c1e0804507864a9436484a9162a1c3c21b8425203248f475242cf8a3e1a0435087f10f6e142ca4984a709960f0496c8b2e853f256c038851d15c2285c038851f0a2e1a741a986810cee153414f86a10fee1efc2ad86572ba20fdc167956b1721156eae88b8c853f1a04573822d95d22b8c66a872482df1a843f885a30e4a1f9c1e0860e80e305fc038895902de01c40f0d549159105be0b781e100e247920f0c1e102de01c414f41e18d3a07841ab8dc9106a08b20f0c16f00e2078414fca1515b60bac3cb41e180e2078456a86a50fe2430c3db85a3203e4b645668225078240a48b641e180e205bc30386a50ff21ec48b98ad303c647bc568416f959201c60b792ef0ab601c40b781e10c161a0434f87f70da61efc34e8357053e0bacab5836b0c8218444ee92d325f23f14b0c84111f19156e0b792ef00e205bc0f086810d3e1fdc3df855b0d021a7c3fb87bf0fe21e1c50b956b15d63f8c39e8ae28ab7285cab583f715d5117e2d790a4859f151429695d1205a25d2038c07127ee05be1678f0d02dd0c961b4894082df05bc4ad42cf82de01c44b6416f82de3c34038953502de078403886810d3e1fbc3c8901320760b3c7f18b1e859f1e24595416f80e21a741ab816f06062bbc50b8a7705ca3e0a0b7c1e102de092633a8f1482df0c942c1807103c20ebc0b786810d3e1fe43d887f70da61efc12482eb2ad64c2c3208611059e52241698b3109122bf2167c69d0a6a0b3c22f94651635092651081e32baa522450c416f82f21a0434f87f90f621fdc3df87f10f3a2c4459a88a9114e078c147858b08d2188c59586d521ea156c1e0811319922c04245957702de3f8c3888b43049202ba311c69d0a6a0b3c58f4583864a078403883af0d021a7c3fb87bf15de285cab585831fc62baa2c1c69d0a6a0b3c571432580e21a741ab8583064a188c36082eb108a0c0c2968f80908b1a0434f81e10c461b043fb87bf2ad61fbc80983f717291b062c181e100e21a0434f87ef202654d41fb903a8c47160c0388f0d1451160e03881e115de1a0434f87f70f7e285cab58aeb07ee573453b432583c2214c1d741e183c24f640f0871503c201c41928f0d27ed0c962c186810d3e1fc40f083250f0e1a741ab89cf0e7a04945708ae3022e149c721458383c21c5419281e10d021a7c3f887b725b2160c1e08ccd0d3a0d5c1b590cf13a9160e340869f0fe21edc96c83c1199a1a741ab884483c301c489986810d3e1fc43db929b03c201c42c182290c463c3434f87f121862a243608b108c471a0434f87f10f6e4b641e083250d3a0d5c48286231f6d2416340869f0fe2430c8db80128c471a0434f869d06ae0c943f887b725b20f0466690cf0c45160e192869d06ae24cc482892d0b06004a496c6811a7d2416340869f0fe21edc96c83c1199a433c50e41e195d2256c19286810d3e1fc43db92d907824a6c11285a30a92430c34e835703c20f5c56f902915c2542c422d0cf15c5183e24b92a4864b0c943078715a362256a307c69d06ae0c940fe860f1b1e04940fe8ae7139e076c57081171c15183e192860f0d3a0d5c0fe913b134a39ca307c1fd0d3a0d5c4e78ae703b63bcc2918d8915c50c9603883250c1e1a0434f87f1218624cc1d7896d12ce25948db930b09122572307c3250d3a01c41ab83af0c1e3c34340869f0fe2430c5888b3d0d8315048db8b008c1f1a0434f87f90f6215348ec860f0e2a1b0475545838d021a7c3f890c3236e288a192c95b0b061a0434f87f10f6e0784861884515d246dc192484598462ba22c1c69d06ae160a38ac3dd1991160e2a68fc50a46183c755813515c50a7e1b589b480e3241403886030d3a0d5c7e28f8f23f6193c2938fc1220e04947238845053e43348c6830120fe053caf28c1323a203a42c187151f76374421f892c853f3f04301864f0af619d4140822d053e22fc9a6925d1ba200bc06b8465086e3eea7c7c90500e24bbc34e835703fa3bdc4938fc5045a43bc89d8f8ea1df4ef47f185349f1f1a741ab938125822baa482c0710c0619d436889049b9319d432b490d823e047442c4905920a0eba00ac54d1f9a22fc1f18ceb04660052482c071120a20d63fe8834920b1a741ab8071045b0a04ac092bf04ba16ec7e2957f1e5e3d4c20b8d43045a3f0241ac8bf02ea0c74402d17f23e509161238aea8353332441a8f6880e3) (ReplayFast.packedGroup 6 0x33b44ee92f90c1657344e14ced878205fc35087f12186247c1b683e71bea4be435b860b14fa149c6e282d305ae33b431a4df595fa2a143058b5104e618548128b2680471a0435087ef20261fdc369838b109221344da836d24023974a62861506ea0ddc0114dc990f605fc50d94c71562182c97c8b0c9b1f0db453a4d8994fe0db44eb487b87c64c0c43d4d6b894a2d0a6afcb3515622cc243dc87b07c63f346b48e292b0a357a6b4d4bf14e9357e0bf8f4d156226a2548c355152121ee1f1852d10f5355658890891655353630586750d722bfc0f781f7072e580c8c092dc9a7f34d428e94c69a6b25041b6892a9a532764692c36d150134861b6817f1e6a2a12689c36d14f133b62418594889f035c22748ef8d2a212a129d27f04a623ba671c6f71042193266ac6a50fe21e1c25f8b55202d331e93f921c9953497c1ca8360947f543c51f41838ab2060a23ac51529dd00fe23a803e843b087442c80bd04b5311e014802b0b711b0e361922c986744dc89882aa9847582c2ce4c17809a40d42ce49a3934610944bf4bd18a6a21e25d5c29921d527064e08a45011e284a4fbcf191a52098c69a447588ea2eac23a89f695372f446198425188d29268219176946f4e241d0430b80a20c2a167c607059d27e65238a4d146e392452449f785ca2a6a4a6c94d13ee12844fc47c1a5921f04ab54ab1aa7a52d4ab541c1a612053c0e091ac929b126c24c89fc8d871b0c4a685171561304e7728e8702b23492072c0e514d229542868a50981b0b941d94c0583f60e825d9c425176504c609895d49313262430f4c039bea33b22e0c3c70b812ffe7888d5f1d8e37940ac87d4969f02e45a74a079d9a38624f9c3b126b525de2cf91ba927724ec1b1428d851a4dfa0f2c1e508ad07660ec897703c6281a4bbc97703b227ca5fec605130d2fee063827f03912e7e8bd91f9039a0d8a56ccdb315b247e23e4c6110f912e56285801297230d840e48388804b2694012815501bd27266049002929325c44a441df83be24c249fc9c9127e33ca5c6c6390c952dde1db90452a112dd60e1897296d3032ca4b4b59980618845ff45bf8b42175490885be96af4bc48f54b5597fa2fea1dfc66f077d2d4e05b80b90c6d2d46ae282a88ab704ac2ad81f283b3076c0ec8b9e935715e42cd41df9356077c4bb4b4f881e106a47cc6690cde074447c4b4d8ade2d6c7e149b3980a26ca1e8c3d108392ce66a18ef702b23aaa4f7cc4b16b6400a4f5c28b158110362068c4893d3398488d8d5e8bef3fbc2fb8f748303060466349e7a656099477349e58a7235524e4ce7b02be05646fd44ada3fa12b401949a59ad635a4726498d84ce37ba4bacce304c633924a8c4cb0d6e173249ecf031a9a056475a4937926e24f219bc2d5066d253e76281551cbd24fea4d8d06830306041328c1c9277467c1a0493985960c1249bc93b126e24fca898938928f3f047d584431ba124b67888d5f02b23b1a494c2f7072a09fc1b046f18de24cbc69082671e4d1bc67a386f11e35241679d8f9504d23572441c90504ce220a482ce2f02aa3a3a2fbc5f7200107ee05b80c703f5221e14a9586910b400c7bb85f71fe122068008f970c7a3fda422c4df1f651eceac987b2877f19b41df4835948a109453047b3982e158c4c6473d8aba31aa39bcebb068d1c56b0b94108e1f52d435046d58a8a134c90291af181a4efc85746c18f6e430c96c94830a5d1a2e91a888910bd196e24494112baa4ebc3219317057206c485e4623a11243fc239c11108e517e604480850559160e2d18725236a4a6a252c5a90c421a2a167d1551042568406642bf894a46942979197057e1cda14fd015160a144c58441e588f2106a0b7c1872ba901c618d827b06ce0724a14401582fe01c400a895880e30054038851d02de07945a7836b13c907960b780710a3e145c00a81e50b060a7c1a982ce8b072d445aa83538a8a57420f2c16f00e2147c28b801503ca0a7c1678ccd078219ec39289ea859f0dac4f4429f8a2e0dac4f341e596a22d545ab8ccd22863fb41e08b4d16b207945a9416f80e214740b78015159905be03880150a2e15340b795d1159d05be038854d002a145c28f816f053e33341e0955315a90a7e28b8ace82df2dd45b48f932a16196c5bb4015802a0d4c0b7829f0b0505be1a980150d02160c35087ef202605bc16783692832184431082d312a10b3e00a83530b061a0435087f10f6e0b3c1b4894f0b46442c0f6894682df05bc00a85f900e1160e1a9895a8ab70b9c4b8435380e21474167c16f002a557a0b7c16f002a0c944ad429f86d60da4494416f802a01c428b851f02de0a7c16785452ba201c400a8517053e0da453e42cfabfe0f8c39f836b06d2272214fc16f00e2147c28b8015059e156c2a689ee82df1a0414f86a10fde404c3f887b70b0605bc66683c125b23fb4a0c8621167105be038850b0b06145c14f95b502f21a741a98c3702dd160e00a83ae853f01c428f8517002a2b9c34086a10fe21edc5718ccd07824b64a61422d878e079200ac22d002a1c52116c01500e214749ea829f00e2145c00a822d0b06183e30591fa8b071a0435087f10f6e56d466683c125b24f62116c29f00e2145c11682cf8a8a5744571422d853e01c428b868104590a7e038851f27c2005634080710a161a741a9829f0d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc548d18ca9005a05da30cc0ad07c65614011877307c6561418a91a3198e1864291919f0696199c33285cd0d6e0e8469984d08c33517c1a586670cca25422bcd223234649fc42642c78c363f2a056c2c7015a190c69f42c78046186416385788ee70c54911927f1d7115e605680230af2190e30586751d7915e635287f12186488c7a6942b04e655144d442c7815a008c301915315224afc163866d1b2224a432142c78c06454c95f8e6f1e5102b6011837b015905ae2a99338815b02b42858023058e0f8c2a28fcd2ba24a94333866b0cde580c0b5951f1db24a04463857905924f0c1cd959a82d705ac163c023058e18662d795651b950b1e01180ad0c321a7418a922304e649fc22686990aae25c492988ce815b008c33a80ad07c6151429695d123ae4a94ac286670cd619bc25582c70242006c75d859d072e3432163c0ad07c64a9433596030a5a1514ae88fcd00460b1ca8f8ed92502231c2bc82c927860e6c55a42c7815a05ae1f192a50cce56144d68022815b008c1bd8023015a182c97c8315244649fc22686652ac902b6163816b01590b1e011860322a6378c32340ad815a02ac011877322ae488c8d1925f058e00b4a8f8ed9267e231a3b9c60322a6191c8378772815b008c49b91f3015a05ae29380231b9619ec7a694c7285634d435292230fe21fdc13992530f0e430c369960d252a50345018d21177502b6011893700460dec8f9812502d656140568f971e7a39846f282911c9d05ae011831f073a0e8435283152446331c0e9960b0ff209cc38581251e9a50ac69a92532c1a35c471c8e271c5e05ac06a824e947f0b4cac48f9922fa40ca4d6d1a3020e0e840f78176927715141bd91a3074207bc80789ad1aa2522a49bc60b055e0dec1ce8d4d074122f68d181730af122de18a837b21ca22dc332926e916f0c541bd922320ca24ea426d45f06811dce0928f751e7a3794730828b1c9d14862a285990b3a14842514271862e09c2340ce2b1c7609a4679464386f60e840fd904917190ece70885c886df0dec1d0402380460dbc429868086df0dbc42686810c16190c3b988b725f243cc33d8b630fee51a430d86d3076618fc16d857d05522de41399252916f0dbc321884d002a1a043b9860b07161a943f887f70fde430c369901302fe5314a8b93fb0c2a0b6c15b81bd236618fc154837901c611a4139874f239602bc45b842511791dce5b28b7d16be2decab78b728d03008c04d86438ee6008c00a81f506de357c56d444987ce0f5441b436f804635ac30591711486008c1b78d691ad6005431d86810d421fbc809860b0892580cac2866d0b6616c48fb864305b60abc04e883706e23bd4532909314b9190e35087f70da6190ca62844b94ca122452044498d421fbc80987f70da61fc486187770c160f0449b808d010a027422583d525f220bc2248a3f14811126244844914ca109452b444b8c7e112c30a8a40926f0f0431d860b055a0abc044827b05b60ecc41583e707aa4be40ba883716aa24dc1cc851d23c2067a521c36f1ad235ac00a9261149e29bc5218a5f2ade299a6b5cd690136008a6b4c77306de00540bf81dd1451357e4aa817e921b1534b01890d26952136426887ba4c20052426c6751f6a008a3b9c61700450dbe0bf884d06de1dcc43d8b0115620fdc57e487b8d022134011836f0ee61a843fb86d3049205fc43d83f72aea357a43dc6810d421fdc3df83f71ad521de1f195848ee7008c1b7809b0046434c00a436f80461a04426887b04921a843f887f70fde1e7436990130c160a040118015071605fc0bc836f0ee64be46af851927e11dce0bf8d6910e621dc58087970c2a545c9fd82ed05ba1dcc31f4d698c1605fc97c8d5f27e255d4789943b165521ee011809b109a008c00a887b0a160c8243dc01502fe1a0443d81f51b1e1a843f8879d0f0e15241798d689b1f255458842f3aaee0bcc8444d6992aa2caa43dca792b9a2c02426c01524c2008c30b958102fe43cc3fb89a90f7e129230bc6030cea1b42011c02310f6185c95f801514362134a634a91913e463cabf46178c2e008c50a92bf002a35a4426cd91138e0becac0825d0d3a2a4230bc681002a008cac092bf04ba185c426869f0fde404c3f89153113e55fc336918f1b2205fc8618cedaa1e26a2426d5810a32276457c8a211662227cabf8247231e36446d5808f1501185e3408023002a186434f87f10fee1e1c3df86168e83271c548461782fe5604301957f0c2e191c1e085270c22416458d91df143918662858617ab02180c44f8e7e8047008c56d8023145205fc34086170c164be47898b43048e452a30bcf4d0047008c4e68acb02fe363c56884251bea4df456b41dd8d3a075630a816f86aa39e2011c6810d421fdc369817f004605bc4e8957513b105be0bf801507161a043508dc90046075455887f70da60db40b783c12b0a2cc4aba8afc82df05fc558891f03ba05bc53c8afd1fc62bd20eec17f1a52357c7f18b1682df1fe43d887f10f0e14640b7940a83ab05fc3fc87b10fee1b4c424884d136a288450c836d0a32504491b95d50c2e18640ee81d50e81008e6e4817f0d02005467680231562390cac289dc9c8705fc35087f121861e741b6958515fa2a14b01859f0cda2c9cabb8e19884a05b485b4df58c164be2676c0151b9205fc34080231562) (ReplayFast.packedGroup 6 0x22ba069c1ab01a51506ad886ea878703a443542bf9c360d2a113cbcd1836144c9d74207a2e2060e1bd8bab2445043e6d98576815b02b40c1810e83bb0d541d14183a1e61fbc80987f70da61fc486187b70cf60a040c1817f2536077415f8a1910e62be45808227218a581ca62855f040d0afe3db817f25b24a6c02285a321860f0c2a08b35114e05fc861879d1e262cac15f92ca83bb43cc0ee87f6840f1584176873a83bb181c0c5c2fb0f75060e87987f12186060c0c5817f040e07722a0c61513fd081e0bf922304e6581c789919683bb43cc3f887b725b20f0466681dd163e4a9433786188317060c87987f121861edc103922304e605fcb03818a840f060c87987f10f6e05fc0ee818b960256fc588418385f6181c87987f70f7605fa087c0ad021e060c0118afb21e61fc43ce818b165e05fc8d18b2502da46720c5c67721e61fc4861854502fe488c97f8273167a38248e5418380462bec87987f10f0e2c2c0c18b2f130a2c94a0b8d49087a43fa0c1c18b004607d40c18d5f1679062e01190f30fe2430c38b89db161619ec911827302fe062c59e953f0caa33a44b3418ba34605b41bd8d91235a02340e992e70315043e0118afb021e43cc3fb86d3015a008c597820715aa43cc3f790130d3a0bec129837121262c92103cb3d2aea05fa0c1c549253207d430391ad0b324e8c4089256821f02b4011810f030607d434e8d2c821f008c34e810f03072cf40ee817e821f288c17d8f1d1b2208643a040ad840e02b487987f10f6e043c0c1855b0b86150450c45c38c2e43cc3fc87b10b8628845c58a1f14521564499851f275d1866b008b2a8c2f43cc3f887b70a8238a22adc20721a6156a2e1d0f30fe21edc2a0455b804602b40878207030643cc3f887b70cf60db44da93651afe408c1e08655199a4a944ea866f28e6275a0c1ca790ab62a040c189410a3e2a045c58a7f0c862a222add0d31b9614b449d837b0ee60e6c81c4207821e008c10390f30fe21edc30c8541a53a05fa103c67b14f229ec2a0851d1281043e05680231506334c08790f30fe21e748d18afb161605b4592957702fd043e8698a2321e61fdc3698afb165e170c2ad40ad840e043c05686171c5228645108b8b1f3a28a450e84890186287a321c4891a91185e011810f0d8619ec32186168d8729e4056810f040e43cc54087f90f621a740c18b8b1f3a1b0ca7c93af1511060e5408d351386060c53f455b97162cf2103c10f0046081c5118a191442163450d42078046043c33d855b0c86081a2e1c2e5246d081e01190f30fe21edc33d8a7914f6081c1e395b30b85156e04d88151505043e08780230ab6186687987f10f6e288c50d8a192b7e05fa087c0ad021e434c30c867b0046190c6694619a1a614b469a869d06aa008c7f6902d0c323cb428b8a7c8c331864a8e410f80463eb487987f10f6e19ec40a8a83021e344ca638d3f0a81205687987f10f6e334c6bf836d298e0f1c4e8410fa6ca27142e140ad815a043c3bcc09b1c51043e056867b21e61fdc3df80230c2e043c321d3a102fd043e542810f14e9185e04d8cd2821f12940bf40ad821e02b42add0d31c5102b6011810f0ab6434c669850b21e61fc405683c10da9156e087855b0d3a0d5432182290c2d190e2968f2c8c2f008c08790d30ab6185c34e835521e61fc433d80ad1a6a50ac1e09527199a547498a852d0c333dac53e4617a1e61fc405683c10855156e01190d319a5094e1aa839c821f094c011809b0bbe19ec34f87f10f6e043c66994c7078e344c9b2921713e9094e34e835504a605ae8e4837102d5094e34e835500460494129455784be0b541ce42d9991632541328c56858f0b641d042539c8e3cbc095ce4f06da4d92087c69f0fe2334c056c7b72632170c9b2836d1509008e0878df5021e21dc08792f91f325614056869d2b02008c18183591f0604ac2858a3f0ab504ae34e83590d6e1a5c2d78fc508224c1412a864325dd043e42680ad0256155c08783e30ffa2432087c617015a043c095869d0c5e262c4d38359058d043e2ab860b0b9e04ac2ab884d015a1a7430b802322ae0c541e08253005a05d422483712aca19ac66a8111238e043c29a83311f89185e2ab812b015a008c33a869d22a6455445f86650c2e22dc19d46178256155c8aa88bf22a602b401186750d3a199430c8359028a439a2abc12b015a0eba0f9c1452c3504ae42680ad00461a7409583e30a5a475c95283590cce19ac337959b2c0641942a4892306cd04ae42682490c2e23fc285884d015a008c34e801f02561a642a48359102a4392095c55712e207cc3bc812a902b0e142ce85950ad6205247fc84d0a9202b40118675266223fa129c60b062a0f9c415885904a62662232c0d708c923fe18a86a50fde404c3f890c3256a543c95646178c2e2132467d0f3117b1fc43f793d128ce51b2426c023015a213245bc1450c330d6430c484d909a43ca25fc4bf21fe2f92426c7f10fde430c80993d117e651b2321d2b307aa19d42788bdb105502b6011837b0c86182c056802322ae488c13d84490b9d190e011837b0c8505ae0b587d08c87190c0568023116e213404d951f117a1f4245bc8ff0159213633a8fb48c8702b4875809a8c3319ac86f40ad80460dec05683e30046186498188b68c3302b41f19303015a3f3430c80231db2)) (q (ReplayFast.packedGroup 6 0x537429a440d805610342564b958cea3c5a5c7d0f30fe2430c3ce8559084a4ce496591c106e219540b694c106c9280e28d8a02971b4b4c5bec4110d8d2dee11280ac96f30c546638d1c957f44b401144d789ae137c7634a5f957e0b8452f4b65a9ba0cea4bbc233046200ca49dc34f0d260d6215fc6650cda0afc98d484f886210723bfc43d25860ea43bf4263856a098c9a347bd834e068c08089ec83af075c57444c59be21402215c52b0ad109564528255299619dc2dd8237015a0ebc95a87bd0a16281433d948e84ab047408f88910cee0954262884e84ab532c44885bb0d3a24ec215854d099612a4253866f023e19dc1ac897704aa47dc418493b8cee224408f811d0986213e8ab893a89c3389420e448f8a4e52421fac4990d06157428690ad12e21f0c4038809101a1e1c3ca87b1242a13842c380430fc20fd424744fd8a1a157424c884e89f319d454844f589ea13f482144f389f213cc82149f781024af22b4c14d029e006405a903289b715a45b28b7904c627dc26d8cf896f3347c26d8cf696cb3c6413482671cf92d8e9788b53280e18da22cc16308b205746f74309818e0c2259dd06d1aee2d8c59d816119e92d8e6bb91db19c12a0e79d8f9504c63d72525c5110a2a292a2b4ca8309b63a042b48cfa861302d41844b5f9e623e241348d4496a3032c8934afb817a02c48fa91550611289e79f8d6104ca3d820d2c1a7144e0692576d621018e2a6a4f4d28d13d2055c0b18d06956b08649c482a694a7492c1b14a2d945a04d45294a9b81de0c22267d391099d2a565fd8177299d2a46304901a950727dc7924a819c1a34440aa8e7480c701740318d3c94ff0c6483a4a798c7a1eca4bbc66712ed29d697e861b2c1929be0458a6781124dcc49247d7a33e1f5c94841e79536079a2e6c5cd07de4a92138c27b04e11f8e1f383d50fc620aa52ec5312135206e40d82ae949f49fc75d8360917719d433585b103e51dc62ac877083e71a6427881f300651f8e0a289991176096a2e6c60b0b6608c42e643ef8cd60fbc3f14a439ede388a51fc559211e4222501ca0323dd289e0df96209407423484449998d322662491c319124508f633a8fcd094e37042918f57208608f24ffc5c70b9201641d549fda4ee44022bcc37b0af21a5c69549f58936411a4efccc91ed20f04211924888eb48548468474938b0bac1708a88938735c476682911c6926b6ab8894093330c649cb42e985d210da4c2c5231082260608f83e520c525de335866f1a1925c66cb90ac850f312c6f48f79050e3e6a4a8c21f16a124ee18a868a926f50fc0bf4923895e4532486c089010a0aaa09fc27b2acd028605083e1027d1b0630a86c091ff031c0648638919f02248e94841984a210245bd0a924a25812448c42f0029027e2a7809f27f121de1ee80748bef22042fb9557188110be0c383bf085e1a741aa8caf1b31136690f80a30a9e068c080860d151a1182217c42f0136061a188c31109b120562c095b2885f061c1df88150146183421787d0902b061c0fa83bf172a2bb239dd60117791c2e018941a8cb7089438545df8ff21ec43fb86d30fe21ddc8d3865a88bb0c741b1442b8cee153497f8326877f1d2c0564327846e02b20c3c18700290bfe20283be8507151c1ee91af0a5a4a94215859d2b3a42ec03a4187830e0f2438d83c921e61fdc0c3817f0fe2082430683270ff21ec43ce878710d643cc0bf81870792151c30686b90fee0c9c104869d10290826306818a830f061c87987ef20261fdc36987f121861edc33d82832856168c94d8f4d0c2a4314a6292012a7e18fc07181bd041211a442e873a8507061c87987f10f6e19ec0bf85a325364e84514867b0c2a0a0a0c3d0f30ff21ec43f8878707920bfc22e94cb1b123494a6385df030e489a22ed0f30fe21edc45b42ff879218142a3929f10ee184417f864b08ba0bdc6c586b9112241043318031125122466c5889108f6404245bc5bb115f4d9494d89de90ef0f242a3860521e61fc4360942a830f34940c391ee90d727845958b11166a1464426d227250e05ec8f7481586aa049497e8c688ee315744fe46d58a5a1b523a5c2250cf62a52385d02102fd144e33792a4879319ec0968225152904b6096802327ae02b40118ae9025b02b477e8815015a0c54289836b27a204b44ea867f2c521c2c1e494228e1758a49ea867725de151497f93f727a2168c30a88a713ad04b6056851306d6205443b94230e9619ec29184a706d64f4418a87250d42233c1e087f922723f3c385884d236244ec0968e9a8a272054056831510d62b8c33f962927a222bc57383c98a26521c34f83c90fde404c3f890c30a261574b0090e91dfe1dc41b8922b232d22beb1493d50cee4bbc2a292ff27ee4f442d1861515ca229e2b18d6c90d702b443b8ae70b1a4f5434e895b139e21ac0fe8359171d21de05693d10cf61c941e083c7199a4f52435c95b0a3e2b9a380cccd12ee49ba04ac0950e020502426c9d90a3e24aa40ac0ad00291eee36992368ee74ebc5e6474b93a616344e8474194fa0db44ea4717811e369a375c017019909c62db8270818312a406046c393021aa2321c4a71c61186605c8dfc836f06dc3a5457381c215ca30bc09b1e99170e18e8ea680df0b2c03740b3809e02ca2bfc685144d15862a9857e8abf05e45f2455b862e) (q (ReplayFast.packedGroup 6 0x16bc07a8211207a00fc5c4840b1cd506ae07a93810fbe49fc91040f5807e03d4abf91532b02180c1f381ab05ae0b0c51883b3028a0872161c1ab01ea454c2d99581007e0bc42f882c30c990bc60d590851d62008c07a9581168a454c335803f0cea386c17880bd017e249431c862126010bc607a91532afe0f9c42c908501ea56048a9866b0cea386c33682d70cca051488b834a85af00fc0d580f522a616ccac0825d1a7a28c20d5ceb10046421451540f59d62008c842867503560bc45388a73148a0b5c5a285a90c260e7c2e585cf0cd619b433286b72ba22944530849b01ea05b493c439fa10a3ac401182f105ae2d140d583e314a229141e08a7114e616a45098a61073e20d424d93a513824b242a987cf0ef61f3453487d106d228d2178c40305af56147588675210a008c17886951f3216bc6e282d305ae0f5420c81ab20ca00fc9cc8ea90cde371c1b3441990be1cd2201ceb100464214625803f080618bc0f44403835600fc181951f0a0e4c048329223271107a67cd8d6304d23d020d5d0851d62008c01f8ceb2606559430583c10b3e16bc5a28e2d03d202340d5839f94e229cc52288350c2647142fd41e98c1633acab285af1c5a008c2cf957b055a0b6c13981ab14e629c45a28613271a17f20d5cc4b0c5e4c0201fd08503563ac401181e9007e0bc60448085008e182c1564047810a02249408c1910cd00fe01f804707ce40d420b84130356421433a800d01da0d541ac84951a5a1adc60b83a121821312023c03f210a0d640d585cf0d6e57447589303008e421401185cb0b6619b41cf90331002100c00c82f08807069c6d1439f8b6616c401180b7017203b4075827f0866011c3de8125222626944e18aa285e33d1454a423f874624e41cf403f83d206ac7588023210a08fc01f85cb2b0a4c0c2d982c326c63aec1ce8d4c807f08fc89b81e903563ac4011908507ce105c00680ed01d655ec83282f10d6e0e8c2ce803f1efe3c8c7b289eb1b750bc62e492f90e1222ec12e423fa26e07a40d58eb1004642146e2823f206600342e793030d6e574402482850f7a0bc4a988a2a85e33d141814285a226391a11fcb45016e02e407686332a624c1c5228413086223f20f4c1ab2afe0f9c14290328357012c0f481ab009608fc44f9032850f15842499556847f06ac11f828581da47ca11fc1ab1a8a012c42c88b9047e457c8f9423fa80206ae6a2804b206602c442c81ab0b8e1adcae888b9016e46a4620800b1b8a02e43199135226244dc8428675047e10642ce8403086200cc27987bd050e34fc2fb423f847e35140259033016221640d585c70d6e574445c80b72352002c6e280b90c6644d48989137082a4904142428798963fec1438ac0850b13546b482850b8e1adc0d38a751ca2174c71942859fae3fa46f48f9b1ef20a147c3423f9a8a012c81980b110b206ac2e386b72ba222e405b91a91882002c6e280b90c6644d489890850cea2d1411f8527135108fe20c859d080610c44d3803309e617da0d5cd45009640cc0588859117202e405a91352262002c6e2908508260f8c415841704262a346ab8b5305e235ac436960d1caa05dcb068e691c6e38ec7098e331c0a06ac11f4d6ba0662d4c983922306a9355e842804b206602c46a2835907c62a344158213040a02e489a9131226e002c6e28b5305e23bdc7238dd126e63db48928f829a8b002c6e2804b210a19d46a28413082e355c24a8d6b1ada40cc1ab8b53260d35b60258413082e125400a8b449ad719d40258d450826105c24a9085226244d40ee4495804e00b424a4d699eb63fec2e98fde90b7216c7e54d579a8a1714afb4a6b8c3618545354d45801635144cc802f1b8a012c8429137206602e4b048433226244d400583a31a9f44dc00a8b61968a3d4c47e8a45048e2d826a6cc4b007e3e126a2c02f004e002c02590851a7a1a640a284f11db60d2a69ed08506a917de2cd85f69a5b173c2e483e7001a02c442c4d2b88ce110c0494d258db23ffa690cfff01a2459268fc075228a4372082c1250242041426549b381fe131a06bc98b1365024e06b951901251ba6374917898db31b435c4d1381464b3a688c6730bb1341e2f585ef09023f42039c15f00e533ee97e91132c1a494c87d4cf984f20aaa67bc1db140533d60c892fe93fb14544fe48459f9221147564ce9a5ce224488946eba8ca3852227cdd11f82350c7e38947006e11a422746a39eb23e441338d5689b7136c37840cd8b2a1adc32786eb0b2a51ac351854919d2033420c8cf7024a04b49b882fb084240cc00e87e9222633d2375c5950b36033467b86b70c9e0b342109371060207bc375903299ef120420c40cd819a02e473b40cd8b2a1adc327946b0b2a166c2a48aff0d460494674812d2b560b349b88879075a1fa48898cf70e920334414937924c2491c4334cf783de33d61ac8e4699d3166cad58d4f26e233a402c9131083e0eb416684810bc601bc41644659f8249747dd84651ba133a66a79131084111ce24d933d0fe21e1c3ce95d308e641623ffc55d0ffe42b2670c5290a6626249944cd58a2214344b24a0795d625a40f18b30888b19f422294429387270c5034cc9803653d2620c8592b95309653a91132a064bf25fdc4830b312f9621f8dd097b708dc6458a8b951628aa5e6cf1f04692a2ea958a8a9757) (ReplayFast.packedGroup 6 0x350c77b8dd109de057c0928e468363008c44391311f82350c7b68ef71ba23f1c07087eb00ba020423481b10f021df43b786dd13ee0af47ff8f531f462ce419e8542850b18ec1408125050a008c185913108ca53ac2274285824a0a1227fc1d10c0613dc29984ff0a0f49841ac44ff83a213d430184f70a664b5c8f990391d4602ac31d812506aa0d641ca84ff1ae201f46d18023110e44c47098cf31cca396c71b8e4b00ba0af42b944ffa226008c4439222889b0c5422641d18a0e13fc301850f0a76180c06481cb03a247cc88a9581052a0d9229dd4010a0e128c27f86032bea20440e588ff2b02100c1b2450f8946203a283c56b09fe39142b68603101e193c0768ea889ff34c43018647007e3aa427941b7863e350c6e88f6d036e3d4a27bc0cd0c8d13d6301864709c2479a279c0bd017e18e2277c97f12ae24c2274c37f074113862c9858f0199131613e942c80a30d4402844b58cea51f2201c21308051256a8e8a14892726b44b344738d72198c1b0440384fe497c9e6405180a23d4a1edc54f0c1a344a1d9c40b0d2a41a42918738873f14542ae959486fb1534ae84353822e2b32179ce8704d23a7a115c17f06fa0bcc1a9898b0d4a1fc43c387f90f621e741158617291221aa1bec35305e62cd45888b2b2ade2c02179cb2b05e608aca9a8015062a43ccb008b1f0fde404c3f890c30cea22aca8793f7168652242d791fd0dfe25dc01142f385e615244f0867b06a62c44595941d12d90bce115867515223c4c33d8b0106a62c44595849b06fa07d435087f10f0e1e7429d82f30aa6142ca48437d8cea4cc47a6434984f20df41b2422b86922bbc59e822b163e0d4c588850f267a1fc43c3845116022cac1b48a8908e6100a1a4c39f04562c7c1a98b110a1e4cf43f8878706922cd497e9214873f0d4c588822b163e143c59e933d0fe21e1c2288b010cfe0e7a1a4c22b163e0d4c588850f167a4cf43f8878708a22c042a3896d1d6627840fa87d10aa60d24595422b84562cd459e835316221a741ed808b12da147409986a516021fc43c3879d07650f6e595867b06a62c444b6813321ea2c0497e81f516650ece4b68b2b1aaa08745f8422b86a62c4428c857b167a16343528b010fe21fe43c3879d21861ec41d9822b078205fc2d1861707ae21aa115c353162214641158b3c87670d4c58885190cb62cf21a9c3b306a62cd4580817f171e2caa1a9c3db201a0d4c59e8ccd078219ec223c72502fd0d4e1a9900d07b70f6c595440386d627821edc3db167a426444887f10f6e0c543809601163d0f6e84c87f10f3a430c1d98b01115605fc789943116860f6ca4c8b1e87670ecc2a5867720623d321d9d0f30fe2430c3db867b02fe0ecc59e929b0b06551a1d9cc372912185a1cfd0c30f6e05fc2c181ec86931e1c3ce92950be62fc21a3c04f0202064c090434182fe4e844994317a7fa24ca183d1510d1e0fac842895f20fa25944b083c70a1625c2178c09b1a6903de00a817f01ee56044b3869d06b2168c87987f121861fbc80982d70c220bc41b893390aa6362c7dd937306ba53c476e42f1862a184403486971f4615541a286bb1e423f1c46184fb09da04a216bcf510bfa0b0e1b88273244103de0bf8225058603dc4b342c38d3a0d646578933002a1a5c40f85af28fe016487987f70fde1ccc80982c30c223d441b884470aaa0c5410884ac858716bc11286970bd6090413582db0c990aee8f991310c064cdca8683b909c1092e1758932847b14c4aed422982964d5210ec49b0c45085e33e870f0bad06ae1db84fe830b29ac5364141813a0aaa07bc5a327b9022e045823706b23cba045d53503ae022c1759540811751d4a9a8087a98a05fa037ca1d045229f2031c5470a9204b2028c85b1689004602880631ea60c7c01f8d4300de00446e881b71ed9014601f806301ea021c4cc86990cea014442c88b9216608d4278904302820d1a008c06f007e350c0318dc501ea021c7a9831f0b76084c88687e31ba23eac01b8ecb110e4c7c36c86db1f063eec8688747056a092c00883cf0876213a037c06301ea00fc5cb88870116051c031803f172e350c6e280f5010e3d4c03089990d3219d47b68081057603dc31d8603112e22fc1a4823d00de49042a08ef71c8e3f046e8925d02be06142b98d211f8e251c27a87e281ef022c01f869901ea19d407b8217042a410c0a0c4e909ee107a07bc08700c626646e280f501ee08cc45d88b881ef018c6e280870fc63eac0458f53007e350c1338b9701ea421411a83032a3e014402a85071b82391c7e58c2516aa461425a8fc509de216c4d4408b80c63d4c01f8d4304ce2e5c6e280f5010e266434c908528c20d1c1a088b9112e0c5c2ad8235060e1adc02a8bcd2ba23094723408780c63d4c18f803f09aa021c044807b010a022c6e88d431eda3eec76e80d1057605040d58eab1f9606cc07b8ba6836f419c7654141807e018c6e281411ea602247b682bb1a8602146e880d1010e3b740458fbb00c2421426a81ab10b629bc9b984ef09f620e47e28fc70a3e06da0d5c0bf017a018c6e286388283022c7dd80851ba2239c21f8fc080c703d401f84d5042206ac2e8840b207a0c7c031821d010e0224042808b1ba2350c7b68fbb1f623b7406894cd08da1dac3b4870702823aac19e8fa3036a578a10ec6750356)))) (q (q (ReplayFast.packedGroup 6 0x8459b801500422cdc87987f1218605fc2d486210bfa0b0c80b40218ba22b9c0108b3502764d049f48ad3062a05fca8790c30fb60e340c4413b90161b4c0108b350ba22b9c0bf8aab031100862e88ae7064a008445294228043010c8428b17064a19cc5738b09093233541be856f0bba3f1c7fe91991b321a9c5698af91f8e2c8c5848b1719aa0c94303831516f2331c1b8813b2a4a1e140b686470c9e3fe494783672ab20a5c010437d95ce010c89d81fd161204945fa8e1286834e2c90884a4864b026c694431787aa4b4a188cb7b27b90c3e2538984860f109459142f185ea33e216bce9f1a72055471d428d87be519415d420f848e3d4c9c4855683cb186ca814189a87e190209bc3590e6d0346068923924d104c60c791be822b18543ff40fb902e2d2a061ce9125bd021e8c48022808703ec4b68043026225bc07b8967022a083c04380c2822b0454098c1312572010a098c04302621b0c4b34131926603ec4b6813112d22ab46354131a2a2010a043c0f712ce010c07d896d06fa04c2021c04312ce03dc4b7895f026e25741e380fb12da24cc04383eb12d21a0c30d931904964ff43da89590d7e1ea446c818912b5021e021896701ee0c1c4b74043926603ec4b681e512b60bac021808712dd010e8428209008507960f2830712be07944b1849b01f625b409b895d210a0fac5568969274a05fa0f2c93303ca142c33a813701f625b440f896f0cf6008c6a3812f181a250c4a08e790aa608cc118835510ea0c5433583aa83cb079407d896d1266421402183eb0a6652344b486930c3625648008247261e3d7a0f2c96f0cf604dc4ae80fb12da206434f81e5128234d4192836d025e256c2ef86d70bea25920f2c96f0cf603ec4b6869f0fee1b4c3f88787026e25744af860b126605fca0287972aea08342a982eb12ca25a44ad87d125a60f0425f4137822a04dc021854712c21a141f592c7265214cc4b48553051a259c3048eb107be44d40f2428d81f625b4a25861b062d04de8428115887603ec4b6896f01ee04544b340fb826e0b5c14680f712de181440f80fb00864b1c44d932885af04dc4ae82f1061e0b5c02182090a6649841908493046e25044ca871712550c3e0558307a10a010a178c13712de03dc146c967015603ec021413785e203ec146896f01ee259c05593bd1322524c09b428d92ba1b0c14642f1897225bc07b896701560fa4a3f896921e61fbc80980fb1322443c0bf40fba10a03ec4b780f712ce0054091c359002103ee842896f24c203dc4b386030cea4f7c69a404392be25944b0899119aa1264021830712ce03ec25b878727c6181c17883ae81f718ec24c8685103a20641e283cb078e2574302938f27c618443c390ad0ffe1f0c90a8809101a03ec3ca87b111ee161c23380e109221e0438286c90fc2169c091430792c2180c9f1878720b20f0496982bb2afd04de4b48f9f0dad010e4b6830712be258466a899112ca010c499817f0c2a1d5c82d89411196202a021c43b09321a1440e881912ce519461e89690b3e186c9bb817f12e20fd43e1880727de04dc3c387e70752485418780430d890c1e4af896119aa25944ae8489025e1ffa178d26105e10b5e4b380f7210a25ba104d48d12761ac207bc69d01ee1a740bf85a305ae25b418390f327ba1fdc112820901590b5e34e817f01ee168c18393dd044a447430680ac81ef25bc188896902fe168c44890f30fe21fbc861901305ae185407b896c862305fc2d1896f1122510c3f887ef2186404c31082d6860f25bc33d834112810a364b3828d12d216840bf8621060e25bc87988910fe21fbc861901305ad0c1e146896902fe18844b385a1210a25844538962851b0a34183896c851b24cc4b3828d12b60bac0bf8615298a19044b787db0fb20fac3db901312ca4b64adf905b0782257c4b0873f23610c1e4b3831124c2124c183431192b603dc4b7868f229e1aa41f590850a16257c4b28961064a40a430393e2851b10ec4b3828d22a20fac842895f12ca25844c8848919aa423ca3b43078876259c146933512b224cc0bf929b0f6a1e9c252896912ce05fc8a7850b060e0c440098d348623184430a925712d90a361df896e849752dc908931883130dcc0bf8bf312b104c64ae8d350c162594495817f0c2a092ca0881890fba04c43f9831128864cb44b4424b92ca1854a0887db0eee462c8d0420f8186008c33a8545199a171435c40c3903e258433f80c302f20f8c10785cd126625040978c0c841f258433f895d10322594a49869f0bbe1fdc12587ba818725844ae80230406259424480c312c5080e1f1854523ae14b402a8104825f18540bf411983ea357a08ac95d0c1251941ef896904060454146817e822b2574a3289690cfa080c34f87f121861e1c2dd869d103a20642a5854f12c6257c495849b211243fc08c8115025e1f9c31d817f19f64b24214820f0d89080e277850b07be519430494930a8e080c89b81e489df51944b4850b22860c442a393a928d111de10c90b9055111be3898d7b0029119631084a51a0a5062227d10506a90cf619e846f08ee3f7219ecfdb08e23f9a15ec32d02990a166b3864883a3268c4d841b1a3361722055c1d10c0647cc27b80ab2262105cabf40ab8c7613d475181d123e6180c32382cd09fe4b5c2bd903909ee14cc14280ab0362) (ReplayFast.packedGroup 6 0x426c21485ce88bb27546b8808f14fa10a4719426fa10a2c6c817908502b62754052909b159e091c0c0804308b22cec0368639085230746c88b1f08ba09bc16d93ad054d117684d8acf0e5e1e9cab5817e88b316f40a8845d0299060683e866503024214ab284ba8303056c84281810e810f8605585508303010c817909b2702056c3618125210a06041cd8a87226a27a20c0d07d0cca182c2e383d504661b0c675902f2136056c092908501422cec2de88c281ab091c7b140a18c1619942b48c33226202241d088b906ba4d3a04ac095094a41f204ad08502b6426c0c087e5046e4e14306814d012a010c59d804b279230ca04ad02f210a426c0c09385029a08dc306828102b61f94b02870b044a029406a843b073644d41559383042608ec1f080a1169e41240fd85b7206e178c6b8856d08b202544cd8cf08303421484d818100da183c31c463f824a012445b4639959e2c6c53e93871631183e84d9085205e060405280d502b6183402182af07364144963960513aa2b3c58d8b051192094a0c0d09b205e421405280d502b6183c30682af073618e40a893150302275231cc0a50c1e426c84280d50e3618e2307d0850977056c3a040d5a01209749c0825f271210a400d802d016e010c0a69033097629f2052d08502b6426c89b80d5014a402412e938104be4e2400d80b70c1d035683e8665187a2654ab28ea12755029689b815b014a1f949c290d9210a426c0a689e90085029689b908502b6035405286392c0a013c45b463982b640bc092862380860e9e59d839b074d029689b909b0ce605340a78019005e02d406480a5081e183468a841a81ab44dc0ad80d500a6570c2f840d5a26e108204acd71050210ec2d68b1d006a11646728ce719ba091c06a809488b31f5422c888302ba263210dd009043658722dbd60d06a64bf42db92e686a725641a989cc8c1f02948a380a68bf7421458d416382ba058c6f645f790fe14021d3c3a70de1056ea55815b229e2c6a2f9c487146d177ea8f861e8b9b1c2caed8420868344dc81f82ae82b752ac0ad429f855e012c58e415b8ba2426c56785cd163e056cad1829f0c0629f458c834102fd056e817909b159e091c02185df072e16f47af8e9302b63ba22efd07d0cd2426c567824700860d8c0a885cf9ebe3a4c0ab815d02b638cc69790b1136d173683e866921362b3c12385d10c3602a41b8836106c640240b98f632bea52442ee8f608b974e1492044e189c2192a2dbc2472425169e08b80428b1b44dc025871c8a2f14542bf44f5a926351c2c6860f0a1613d410180430a2e0c84a7f458d8b1a259c28b8b188b1b05fca498d472aa60f0436a45618ac21c0c1b69495156d15863b8836d155d116622c93271a6d116634d8882874f0e9c22c856102ae1e921d3c3a712ea09a41338e168adb37fc66f82671c01158622c93268ab70b941758a988aaf1e1c8f69059140115565cd86a88a77076c1cf45218a2a42aa287c6b7237113fe94d817e83f336fc07180d519b104c6098818f03f113de2868970820b041426944f59e92008a277c2eb298912fe50d8117136912b6687804289234b1c7589135092112963328c3c857728a415d93bd057651fc1e0855d0c06135428593e30f0e1e7482c813b13f10aee301850b0a624f8c3c382bb0782416450d42bb8c06135415d85ce826306fc098449187d63382223c11719ed10a69c08ab4881b0f8c2e642bd82120af21fac5b71a350fa61158b4a879701b44f343c585f624a21dfcccd0c850df629190da80830104695427d83ea0dec911820721d6497c13e852106090ca6194865923310c962d786750c1633ac0d888ef095a0c542064307852a193a142cb690dee47dc14242c38b524a5a14fd38120123c72129c3250042048c9308b34827b0dc4129412382fe048c18f80210716223c449933514422cdc91182730c2a531480b894321e60bb416e81bd0fe21fdc1bc90c30da61d3c8e5813d0c7d048e5108ad305862cdc0918b2f15622cc4192860b265a048c59782c3166e2b4c5588b310b5e0c9430585c7078254f43f887871fc62c2458b829f20b10b0e1928123165e182c51082c30d1e4b4c5be907c85872cc41618af9060e2b4a161c32502462cbc510860b15a618ec67582c325a62cc412e8613048e18bc7b142c382460f7c597412395a600842178b370ce6048c161837d15f245445988a21060f0c1c3e0437d864a183485f42c3962e0b0c57c8b1716122c8c0218cd506fa1e4c3c4437d96120c943c3821d1d662762161cb090b463354a234123804210bc8428b3680432b9c0108b3502fe288417594c5166e42140bf812315f22c8c2128021166a2c5c2ee92291c910a360aa8ec2843b1e1c3ce821c82472b9c0108b35064a05fca11948907b62cba010c17f064a00845988ae702462cbc1618b17051a453c8a8850b1612508c1be8b230bba2be4724908308a10df69c7862b28e23da2146c32500422cc41618b170d0a05fc0918b2f0b462b9c1468b36858705fc0918b2f0b460c940108b3115ce421459b867b051b43cc9ee84470fe208941e087b721860a3457c83d728450a3621d910b025a0954584412380422cc41928ceb051a2c5c81e908502450a360108b31064a181c9968b0928fe0f044b59581112a247c59b914f171a225c6b391f2827742141468eb08043)) (q (ReplayFast.packedGroup 6 0x3f408e854d1aa20f4c026854d20fa57ec34786650cd20294062808f012a1354817909b0c3e107c06580b9208a028411185f105322e2c18240a5809a15340829391014a132a082c04d020a02a20a8cd4b1eaa099c7c541058e1601ac02c914f047608441098205009a153433982370502089484d809509aa464c0bc80c5011e41f433c95fb114a0a941508105126a2624317843702a222147bb8d611e961bb20a8c4d50f66266c26b8c070c3616fa082c09509aa031489a903f1bae0a7a026c04d02a244dc02591310d862c743f28105098213320b1c2150426159482b4151809a108404a84d5213641f4347938102a21b0c9c2814d0086055e047902f16760e6c4f441518fca1324052c5c522410136021804d099e055c04a84d521364c54062809509aa426c12985dd0a2a3b1409a89cd03b63c3c0a88258809b40bc0b1839507ca01342e18120809b013484d902f02c60b940478095072a188c26a80a485cb453c9c4416382c60314817909b0ce641f4260868f066e301412f40a18ce6453c050416382c601360ab804d206a0a7e14381f7818a094a0abc09509aa03142b740dfa7723544a4584cc818b031484d809509aa055c2b491370a8a152403581f70aa6128c0069033003a21fc021812505ca269414f80de85cb27445799079159507de0fb81ef0b3507de06286b705ca025426a902f02ae44dc1f5859b072e0e6c0fb9035055e21e400c801d081e4cfc065907685cb055c04a84d5226a40fc05a80b91355055e1f5809509aa26242cd815707d6025426a902f213619cc0fb82e5014221e2172d02f0736058e2f8808e82af40bc06285450a92049435b83eb00d6023c04a84d521364e040ab839b03ee108443c85cd0c9e4a341ea913f06a6583453a80d482af025426a859b07d62622062c59d07d6023c04a84d5205e426c339839b02ae57041728163018a028485985f082c740bc0ab82e520fa57ec1cd909b012a135421483eb02c50b9660b9135158d058e817808f012a426c21085c50436136a0abc15703ee21e20abd02f07360fac047809509aa426c33980a1018a007438590350be1031608f85948143097c06586f280d7023c04a84d5205e426c02180a100d6151c1e584290882058c1d39137182e380c062849107d64ca496385530736347c317847902ae4d94a8e90792b5d055e17292e302ae29d474443a7888240bc021909b012a135403585470852023c05083cb074e0fac10d4441814201ac22082830249110654f806a857b0714931406b812a13542b786730bb201aa12cc095205e010c1298515011e13541cd85dd120901ae04a902f0086094c28a80a1011e135484d806b262a049466487d31e9218fc15e839b03f6096437842bd8a2a13749b2951d03b6208a035c0950086094c28a84d5213601ac2b481510bba060672f8ec502a63c3a0a8c095205e010c1298515011e135484d839b03f644d481a85dd0dbe2a0a035c0950086094c28a80a1011e135484d806b2c0a0602035c14d029e00b47ab80c70bba096403540a18086025426a909b0882094c28a85ad0a9e152c0928459014206040a88a87278a17747878d5d0dfa3b7a0c0c125012a010c129851509aa426c2ee894f0579028622c902f0b5a153c2a58125012a010c22082530a2a183426a909b226e02849f2914f055e0e6c9e28353030229d42ee880288b3110424f809488831834a374429950e528c2cb43cb892208da172ce271e4e393c17292fc857b13542b78d5d19de340c4c8829f826a0d4a137c3951079028604a84d5213644dc89a9131053e028483e424b84324e24154418189aa12842af894c82bb144428a8b08823f11fc3f440a7824a44dc85887bc811f025402180a702ba1454047854b0b5a0a0c510408f814e0254021815d0a2a094c2a284d5213640b48a88a15026a286408f89b5143e158c0c08c231412023c6c084a30daa00344c44181814e0254021815d22a22894250851504a615142b18a190ce605fc9d292ff1451029e08f89b5014e02540218a4b023e12fc092909b0086135450a8253026a076c6fb8a871c1d029e021811f097e049404a84d52136060450d8a15136a04d483c8df70aa605340a78a871a2e165c00c80b50a8e029a0c0c043012a144450d411f808602540ae811f0642292a0b1d09b012a13542a4919303ea461489b8b3a823f153408f84cd0982281208fd02f023e058c1cb818d2a522104018882c82c70254021815d0a2a094c2a6859c82bb453c02180952136285409a8ec7012a135484d814d029e00bc05a80c91d6d056e09a8ec681534e4497940a582a20af41b14095812a52ac50e4095a29e056c817909b210a060404a82250fca4e049c2814d0bf60294567824700862c6459d839707361cc422d932511050296112806d159e091c3988b18812b421458d902f2136056c0b18cc904ba421405280950302010c22c8acf15ea2c6412384291b222c7c137815d0152333c0bf86130f82110412540a9a10a40bc052909b0302056c22c804302c6332412e8acf048e10a46c88b1f216241441d0837101510576036826902ba1bc41cd83ca82bb05740b28e7107363a2a137c26f0e6110a658c806f0c7209be9918f1a82c7426c817815b210a029404a818100861164137839716362b3c57a8b19048e1174214806f0c72058c0aa8e828853) (q (ReplayFast.packedGroup 6 0x9e08280ff07ca0f8c0148027027d0416452804d00e203ec06f842f01fb312c31783551f95037e07d926101fe0f8c07d804d07ca0f4c2919143094e037c08f88ad01fa1adc0f38967025a2cbc28f8105121a20bc9c28106820b04147e2411f8c5e03ec02680ff228601c433b84c9023e0d547e58c4b22ba02b208fc0df009a03fc1f1914303ce03fc0b180df01f60f941e98523228601c42538677023e06ac41880bb250a24320d5d0430159064e88882ae823f058c334811d01f6013407f83e507a601c48fb811f06aa34cc1d1416381fe01341f180df2286058c0f340df81fe03ec1f28523254215142ca8c430ad6064c09080df004e0d244634193a1a603ee07d912b009a01c41ab8015189618bc7e541638fca04b207dc0ff07c603ec954860700e20f941e98523094e058c07e830f023a20bc13d811f17220d1c1784163809a4e74038801481f7013407f83e30782450c038825301f6005459f40fb87d200545a28b03091203ec7f0415b830e4f62026c52300e20134a9741579fde379421f8ff6820b0a5413740ff82b63f3c0ab80550a461cfc8a18071094e33f497a80ff020a10c42fb4105aa5e0d5c666873f03fa148c8a1810506fa4e04a9783572286353a0adc5232956055c038835521aa1082082cd0f06ae07f400a81d1020a3bc20abc071032654bc038837d2a161adc8a18fcf0e7e058c7a182ad2012064c2918cfd02b610c443f84332a86055c280415b9e8604b40ad419382c63f3c29182f9100210820b1d50b0d6e1cfc8a18fcf00e2148c15789c72432361c05a90c929560d54256415b86a22d820abc0b90f8d047e019882f2b21041e8fb80c582c600ca038c0710cee0c5405480c50d32129c46d40c59f9e1cfc02a926f05c6148c2538d6f227102ce03880a9062a1a6425386770e16292204ad273047501c605483150d32129c33b809500e2311c338407180e21cfc1e984a71302031408e86990cee00cc85384a700e2260439f83d3018a047401980950382148c8a18157062a1a6433b810725a2101c2098431043e0d644cb8a311b9a02cc1e181b681670a9c15480b327620a1c9b98a64820f07040ab83150d322e1c8a180710e7e129c4c083d3018a047401981c101520c5434c867709f6087c1b384c503260ab4153860726da09da04ac0710e7e0f4c2538981018a047408380950065041e0e08afb119d01c60628523094e01c42658d51023d01c6062852301520c5434c84a70cee1514264926f00e2041c2dc801d077206ac6f89444820f148c25391390816413420d40c58a46450c05483150d32129c33b88ad020e3f3c93780fd0d6e0f9406285f91706056a0e0c523228602a418a8699094e19dc0e0926f039622b408380fd0d6e056a0e5c6770d320c5425381c1015249bc62382e3061e087c91141c18a46129c89c8145062a19dc91a8b290382072c187945f2345072e29184a72272051c0a2902b002e02fc09088330ae907064568fcf0d6e0f942fc803283031a640a2892306ba0d2a054c31524de129c25a81570d3219dc6e083e30a464a9439f818122c654141df8e530176071415f83a1015106061f1873f00220c5493785b3094e12d430581570d3238b476d844c823f047c090415b8b72292400d895082af149434c907c827f048445686b7047617e2083c3d31f9d03160ab8699028a14ac2938411027e041c1ac81fd09aa03120abc145020e12bc89c81570ce604a20abc145095e047c34c810719a2009c00c84af005e051489c802d03e6055c294835882af0514257892303961a64a82413f8826105c39c41078d3212bc0a28cd1020e105c293811f1246072c2ba9049127e010a083c699095e051489c81068253051418c802d0d3204dc77d411fa41604941f18677028a1a64257913914fd04160ec81de818b3f046a18eab1dee000c7d840a98b5e16cc11983591175028609f809a812b102c1fa408f98d21ae2029d14f00a501ae108939480a740bc04a80c5009a010c0ae909b09aa014c2b4806b073641442b781810aba094a035c053014240cc035801d023e04a2035d09b00a60284819801b04ba007404a808f018a010c026815d207e01ac26a8a83020a44fc054410580a6028423140a991021eca050c095018a010c026815d00d613546eb8b5311021ecc7fe406b81520254062804d0086057484d84d500a615a40ad805300d6163411b406b812a0314026804302ba014c89b808f21363644a8e8f3c80a7426c817809509aa01ac062804d00a6028404785cd0be20e6c4c480b19e72094a029c09509aa40bc84d80530143028420f4053812a13540358053020a177c0fb804d011e17c405884d50be242cc210841f1312187c23c913f038202e4286927b0d4622046a990d712690416305907d2242426c33295652702055c082804283832d542ae900282af025426a909b029e032430f4105812a0314026815d02ae04940cd892c8163013404a84d521364e047ab814d2482055a029c053015341f433293370c06025426a83d5113e3a32052c14d03823d5a029c42100a60eb420f4053a05e01ac02684210b9a41f4334909b011e0fc400d805304ba364465485f0809b0294054804c814b0294026854d213641f426086690cca1a3cafd80fd1aa2041489b800d20a242c41e980b12a0e4a442f9883106ba088a082c04d0982) (ReplayFast.packedGroup 6 0x19d442f88b9021a1a746c641b7a0b655d457a41b3a45e34720d5c3590009068611983ed004504e630491fe80f701ec6fc410b80f615ca081c07b135d039603d8be681bb01ec7ea40af80f61bea023c07b015d00f603d876e802301ec37a400b80f61be2002c5af0cea001406e83f50016454c95d95851f3255941ea8047105613c4770885e801716bc06e930500163ec401e801108390376002803d28ca10c47dd8fc10bca10242d780dd0822105499b8fab087a4aec522810b172d0376002803d28ca10c47dd8fc10d2e16bc33a85e5168e1abc06e88b9010a2f9447640dd820617442098d43007a17947a9831f000a3f0406e824f1e5e17141f18fc50d5e102c20485af027202ac3168bdd01ca46a45cb8f6d0a8209446e890d11a4904e67e286af02162e5c52a8a510a2225ba085cd270c69040e3578005007a51942188fbb1f82179420584050b5e19d434b95851f56108421e804b11da13c4686403d800a16bc34b85eb26de01a412b8fc1080a16bc2f594650862040c20884130079040e7dd94650b5e51747d59065087a4dcc95d8bd6807b16bc2f586750d5e10841f38a67083220ac0858103130625ba002c00505a60682002c0050b5e2afc9828fb11b4200460058d430b8a00447dd847d0dd5004600885d1299a1dac383831507c616bc33a8697246627cc18f80f1021604340818eab1dba391c0d981550271001600881a10c22519420484050bca3d4c7e084f50b760c7c7e28411082a3eac6a18433007a03747dd877f075210f435283cf0fee1d843b186d30e561b8c0028640834316bc55f94650b761a5c7e585eb26de002c20484051a863f0423584f51f8a1044a2e8fab20ca10cc01e93730ebe3eea0cbc697260a3abc2f44195a702092a0b1cbc1176a48245e5416194be2e720a1ced328ed04861398a42823f41ec5058a9282372c245d6848917d9041e063837f02e613a40d081a310263c041b240ff89120452062c3c723e255da041d2eb252502065ad9311168901fe1cb81fc80fb080c092407b80fa01ec062817e80fb05fc03d939b01fe01ec03e838b002a046c44e807f0106020448e90f30fe21e7418a8913232a3a7447a845f1205020603d807d0716005408d889d0106020408f859f0ca21a843f8879d0242041c30885fe824301fc0418909232a3a7447894a711f5047e04180810c01041e03d807d07160054ac0936f020e221c326411b810602049da4107810602048278f7080fb01ec03e86a10cf601ea03ec8710fe2430c08d811f12421fc43ce807b00fe020c083812100fa10bc0cb890880fb020c03e922323460dec82e8887046e4e1438583a1182206fc62e8cf502ed04863f8879d2186048403f80811212246ca6588e5203219549494121820e08943db84fe820f430c3ce807b00fe020c08391a5121e02b48ca94cb11e5041e03d807f010624248ca88f12996041c096411f9152498403d8603023e04840a184030045050e33a86030d72047c090808300fa377c301845523560bdc9e64121810602047b8411f9b2a304208dc7f102fe430c9c940ffa73e01ea062d39b234901ee08f8871018a22c408f812100f621c41b4886080f7344403d811b01fe01f404094f3028605846da843501fe01f404092f11b62366c2c0825282c30d740d5819e828703fc03d94f3086201f408d8673276610dc21a83bb019211f497892ed1682067c0b0835f05d21a3c44e90090bba050a0b0c07d010236e46da86bb1b5901ee07f807d023635c404180811b5e16d41ae8dd300f64bc46cf81631bba15bc0b0838f1049058e041807d1bb216041c788d280f703fc03e80830b6a02046d7835d1ba605cc03d857502c63774ae48821032236f46cf839111a215644694161810601f40a981611afa13b46ed416380fa020c0408daf1fa215d46f086bb1bb9046e08d80ff0b6a06540b1411b81fe06ac21a80c908f64ecc21b83bb16824bb408d81a30a9a520208dc1952b92070408d81b683574bc421a4197a32a23c207fc19701fe181c051807f010602048ea8ed5052e193a07fc1970396028c129808301fe06aa0e5c07f0106246446e8913238215643d087a30f8a20349dd88c5062a4bdc1b383710536248491f8df5113903fe03f808300fa468407f877522c2243a08dc1cb023623720e5c08300fa468407f87750f36240208dc07f1226231408d8902838319cc041808111a6245c48c91cb0f8a202c93588c10d260c5417441b7810623ac0d5c8e925aa23820cbc19702c719cc14986b8828736a46f385d31ba904fe299805282430a4c517411f9162222c08f80530a6221f208fc29300a6142c03f808301024654a0a87a107821f140bf91a511324ed4969889c820f0a4c8b84105897e010a07fc08300fa02048ee91a081fb078c8f740fb86da0a042dd80fb21e61fc43db88ae81f70a0404d40df87020e0a062c36b108501367e58eab1ba23e0c77b8fab128e3f0402f81ad05721fb2014cc031501009e038802720563fb483483b3028618642ba4027804e22b407f83e5020a04840808071009a03ec06f842f168a1a0c1e983c10cee4bfc4168c4b06e200a42178b450f6a4c62014d0130d7d009e013810501fe0f941e980fd0052031207ec6b700e2013407d80df085e041407f914301fa0abc57f81dc81fb0bec07e4029805a03fc1f183e50475))))) (q (q (q (ReplayFast.packedGroup 6 0x322c64c8c61051613cc43288630c423312016c0790d6600b40858147220e57920a3c84702ee4d72085c07901da00b4ad686b320a6441c00d801906023a5c9118148805b32bcad6810b219a00b432e86630ce6113a085c673028e0d5493a408f99d2023a03cc02d00f2042a0bbc4810ddd042e33995ad0d6a19d411b948519b60d64545849303ae042c0778c7b02cb05640b281e318e632b4ad984ed0b31042e32e866324760d0c00a40798ce619d4ad6823705ee00b431d865d0cc601e40bb896f1516314463f8c8300ba49b41ca8c79069632140b282c1190e13b4644810b197505dead68675046e322cad6802d00f219dc0bb879f18ae0c7c0168c952b5a19d4249851d071609940d58943216a06f416089cb0fea1ca20d5c6110ddd05dead68675046e00b416c8675144501e63398675046e0d5462a8c831ea62a2c132842f144500b603c927d059219dc12f825b003600b409395ad059219d46578c8b066a49b449f849280f301e49b1408381064a1a0abc11708e904ee2129248826f348c77181591d0904a62ac849b20a904861238e32821b531430a8955204a0b6c09040f58ff606ca05fc6150f9620244a540bd86d6285a05dd169200a2f8a058c5a1288d0196946815500ca0b5a052c28d1ab5020616682c680a3162491f401fa10a007c99a8051014a02c2028c0050c06387c00f91f300a20202058c0050c06387c00f91f301034afc8a98665078a1aaa028d1f3003e1b0c00291311eae4904028916b072a34040214051800a180c2018e1f06c1007e8f980050c06007c451870925a656041f38234803f180c00f92d30b5e020200fd1f3000a4644a0040178ee21c0a007c05305bd00166759261015619d4002800f00a233ac33a80ab24c200140078017064a36cc67184832801005e33a80ab24c233ac002800f0c16375c00b8db3101d005e00280ab0cea49846758051001f022400b802b017a455c00780bb017e15da002cceb24c2182c33a8005003e455c18a89ff0b6216bc0588977210a04a2058c0f50009007e00280f5000a007c9538325016209e4086802f117d0436953823324c2182c4178285107902c6002801f0c160c1c95392611722014618e88be803f08cc67592610cea0bd414a8b910cde19a4336945d001e0eb4284863120c1003e5c8866d0cd2212c41e80bb07110016305800f036251742e48ceb07aa007c0029529105a20f445f882f021a49fc9198218800b3aec85c90c70009007e00f800f01565374b1186750aa24bfa00fc00f28ba014400f80818d1e453c20885ee803f182ca2e83d50362498400f882f117e05d41b3827919d611244b580ab010202d41c3846f06a22d945d58b4c810349840d5838880a3003ca2e83d50c1606c42e4926100a2007c45f882f02ea0c1c1b34051801e51741ea94dd2c46182c0d88ceb24c202ac02880b116d23084207918f05e20e2405d882f03ee0202058c00f29ba588c0fb9157001e014445f83150c16172433a80b10ce2043440240b18c16003c2e494dd01564984b11817703b215448ab831528ba0f040d88d8b0cea0a0419f80b1026e0bf46b395c30c8a07cc24284110826055c5ff41379ece388a058c3330cf20c541ae829505361934308875d039207cc2ee84ea80a351741ea860b0362172441e829523e5003e305866d00a20d84183866500a202c433a85af0cd619b41b08279001e04dc9308fcd1d6207dc9ce4137a4c2113400a40b18cda01441b191f71d29014633691f700a2006445f4051a4c201440558137171616bc06480b9040219b48fb85b10c1621640ba8367060e193c45190531d1a14d405881dc826f49840288b690156032405c82010cea4bfc06585af0cca19b43358ceb0c16003c09d8359026e3ef4a2f801906ce40cc1838a31124e3bda09dc0ab0d8604ec2a840518cda16bc33286752a120142040c6f723ee02d41c3846f04c20202028c5af0cda1bdc8fb866524c2182c32482fd114635ec2378aa900a10776055863b03ba094a0ffcb491b1507ce5b58bdf0bc607fc6c28a5283b302ac19d41c9929a12dc3c2878d20261fe487986bc82ef05dc8ab8e9527a905de9ea8177062a0d9c97b81c90b5e1a5c683832f0009072618a88052b0105de18a836704f64bdc1c2838706e205dc3f890f3100e455c0e481f30d2607620f9cb4516b2499a0e4cb5524ce2c320bbc3150c1607cc00c8233040607241b382ad013a05da101c2030b3e07cc119802327aa454c9f886cf1625080e13990c3040507ce8ab81f310b2167c18a90c327aa05d41b38273040507663678b090c16293c83e83072afe0b3c20b80b925e242144078f3903b1080e579817f25262c1a0fbc3e12b9107ce0f9831522ae19d40fb90f3004608c41d587ef2026430c101950f1619080e5f0960117d507de0fb8693162507de0f990c30f3a0c5433a8671092e2bcc586817f0b522c1c70c901883e71e748ab81a116262bcc1928b0507d62c1c0bf92b11611002e07184690015037630d85a1063e43cc10b946903ca52cc80b87f704c61efc36987272436540423380e301b9079e1228ac883bf2b3c1238b1a83bb0aec50e41d981562c2431d82bb148d016e2f5939900b5074633f84e4838307041f741cb97d618545f641c1846209c20d9c697000a0684881831506f606ca0d0d1570c1616bc18b81a1000a) (ReplayFast.packedGroup 6 0x498459540d1a1e61fbc80987f70da619ec90094c52ae639741bb837501c902be1bd809b239243ac7a283152446468c654907302ea09f482f40a78a1a15fa047cb6d003e2dca03cc315114101ce1098f57152901ae001901c80bf047c0b0403b8c063ac4a3283df07b22fbc710403982fe275c6c4836b15ca00ec592805f165a4984595803903a9017e9308b2b0c164cd402f8ad1143e05fc3178b27032a185406a403b93ae0dac572803b165a014c29885330a56010c583825302ae2c5201dc5bb0076061a02fc60b171a014a01dc9d71b1243cc3f890c30d3a0dac5928ae5244605fc139958f2c0e184492b83e88073362487987ef20261fc486183152a1e06845934017825a089487987f10f6e4f6494d93d080230c7c0ad400d87b607b2001c6b5002e19dc053800d00061acc32480110ce633146508cbb195e31b431e835925fa035c41989488023003400186b30c92004465f80170cea197c35984170072527401d82368073005c20b800d198a005c0018ca1197618f48658c8b196632ec0018ca10d6a1acc23082af18c2110c1488aa0802332fc01c806b002215ec2c8800d0006331463a8ca1197632d463e805f035a0ae407980e308ce1e0c057401180d6003400b80390006105c33986770a6a135403980eb038a08046628c75194232ec65a8cb3195e017c15c80e308ce42541cb8769002232c2039c00d0006331463a8ca1197632d46598c7d057211ac02f80e3212a06b40a3406b882a005a01cc03900d6005c20a8cb480d7003400186b30c96197435a86611982327c2818595197a29e465c4039997e0fcc9ae86730cee14d400b80030d661ad433a86770b3203ac6579135216200e41a08c6d0256322a006c0170cea1acc006804b046e461c01dc21318650036006801700061acc89b82af02ed00e600b8673226e46141ac400d995e005c01c80eb00061ad433a86730d660d0489b800d06b2118419340398c2200e42a98942807300e49e3825280731ad42cc4017802e000c6bc4017802e000c03585d100e601e401d8c53192e323c06d90e121a21b6400186750cee3f6403b8c81006a00e49c2812718cd00ee03c807300d6005c01d8c570006036c3598675046e35d4102801b05024e142e886b50cee023c1c580d100ee00e40938c6c81a31b6437090d10d9a093417782b31919023e33986b3000619d411b8d75040a006c9c285d1011e1b64868824d06b23d4a047c67700ee00e409395d880f3005c03c80ee80e7000c6508073002e01e662b8267192901ce039910d0426461c02c8055006a19d411b8281002e000c03c81f918ae023c6488c5f056a01dc06886e10d9a4d42047ccb30e461b6c373917918c101e60018c9d18a6316464d86e90e4501ce0018ca10077315c00b8c9500d6005c16c8c8b007617441fc95a680d7005c62b8c951976000c6508267145218f43178cc4802f000c33a86730d660904035927f18ae328465d801700e6322c1548269151628445078a0d0c7a1112039c0030cea1acc1088072802f19d41408237002d01ae62b806b011e03bc3398675011608dc2e894590c2232ec65a81771916119c0568269007610ec1ff8d09209501ae07786750bca315c65d8cc500ba18f45148269195e322c06c806b218e01e46598c611962040c63a408f98ae023c65a4103888606e4081408f81de174400186b31976107406c82af1916569401d808f196e1d9489140ef80063282008c1b90021036602c95dc811f09a41214079800619d43598211066a0864039cd75046d00b618f838b069d005e64c82891915000eadc8673000644246574003995e005c016867300061974331835906aa0e5463e8073069644a40778b7880e719cc1ac839519620d5418f80030d6a19d435983350296019c64a8019270a31b416090531916315c06c8072802f19dc00186b50d6601e40478c7d020e04946368165038e073c63b8cc302f6166400b410780f21ad4083408f8192031c32e866307360e6421681eb068a023a077c02d00061ad43398677081251645fd8bd0805b19cc00186b50cea19dc05a80b901da03bc074911902160be4016815912de2a2c63c8c51028a057c0338c6482b31ad433a86b3015a118464584930d6a1acc62b8c7d197e057c0ac8c6d136631d2085c0ef01da02d400180430ce60d6463d8cdb02be042c03395d8828f1db4057402d8cea4a2c41d82368007000c0a3802c828b19d433b815f02b2318c2e58c6e8217042c6394003828a000c657839b066a31f40b2cc7500861ad4359815902a6315c8288c6c811f1ad433a86730cee1acc092808e828f197cabe4145995e19cc1aa4003828e000c0a295ad0d6600b432f82cb11be1c84abe414780060514ad68b51005a1ad432f86b308e608647e8949e828b01e433983510cea08dc64181d7092a2e4c1b98ca28007000c03ccd730611000e32e86630ce6000c16582c9132d000e00195ad231a41fc8fa95e50cea08dc35a867306b2336ca428c7b03ae05942494003953600b433a86730116237c9b682810ba21354339867708160d6466d8c5b18f632ac65384671f0e000c1fe8ca518e61d9c0a286e7151a460caec402d80f200b40a341778cea19cc5ed41478ce618bc6258cc4821731540ac8c7a80f300b416d817f0ce643cc3fb86d303120fa2016c6752b5a00b404480852516)) (q (ReplayFast.packedGroup 6 0x488c8d1827302da00b43d980f317b2312ca1c40f38f6600b418a90f30fde1fcc80980f3286e10945e940f3805a1ecc87c9437187d017e6228c010d8602a460f8c4f21e60c5402f40efa2ae0c540e0923281d7151c06b40df9f523e9429c8ed68197156c562400380060ba202bc00300ad032600186ac8183000c32b40998006179a042c0031b31020600193de80cf000c99d405b80064bfa027c0030e9101360018734808b000c1db403180060ec200cc4b9003100be00185d88033000c00c85d9186e006600c91750c121834017889119a500be8ba860d1b4500ae1aa8fc6803b125c29e40198e36000c2a5915b0006152c8a4801907ba3e9c0408283003a36dc045401d87ba152c22b8877003a0064141914308421074021840f01720324033802b0986573c49f402ba6be409ca72401d8032532c00e840107a1007600e86090e31007600c83dd0a9600747d38456803b08e4803804d21760304021850b09520e9400e802f005600c400c8081009e0a0c1ee91430876114c042841d077202642b780451e5e3f1c77b88151f8101162598339066624f46098045079a1d6c3ac808b182615bc01683a100b656cc92f85591a923fc444283fa8133000c22990bb08762ddc04594ed013215bc06f823f07421bcc196830526d6304c15895b30a0a3ce40c2408580060074017802b05fe1a2a026c01907ba3e9c03a40198102013c14183dd0a9644dc5fe813900ea021421c8031003a08e481980b704fe450c1ee913700ea10e400e90331bae401c87b90b120a651ec8278bfd032e3064026801913dd021606580b92066006c13f92230115020652e8283075d013e25c804e80b715bc11b8b5b151604da027c04f07ba152c02d841d209e12348e7808a80b7152c89b8bfd0272022a027c05b009e012489b903317fa45f2027c00300b60f748a18421083a130c8278481239e21dc042804f2176176c040863311122ca46d2405b80060f742a5914309a2401c333866b0cde55648e78877226e107489f84090bca53ec02d935480cf019c0a584ab09a1006688180eb015a00641ee91370a9640d45fe914301de03cc1b74019800644dc07580ad2286152c1ee801b0032007402484d309a21054333866b0cde21dcaac84390bd2032c064825b25d103ce829839520a248c476c801904521342077d1370c1a261a075d13522620dba06dc2132445035e00186b8811f33b4a15405fac0200b201ccbbb12f604d45ae402d80be421402f803901ae1b0c01693351752014c2998b1500be014c28580db003e023c12984fd02361ffa047c05f003e023c61586151851023e02f80530a16007c2ae808f0f2a1ebc59593af15ed023e2ae805f003e16ec07580ef0c36023c5f68b8520d503be5b7908717d103ae308868500be007c73383f311ee072a06dc05f003e26744c789a112f2122408a899e81af017c06b8533205e035c02f853300a622341a740d780062c9402f803901ae00b4029850b0a622c5412985dd00862c1cac18ad1026a126427186ad0f26364c57b402d805a2b9206bc02d15ca4cd402f402d80be42140168b2500be1b0c58380d715a20dcc00f8b2b07162c54021813521da082409140d7805a017c06b801f1649035e0168b2500be1b0c0bf8b2b00be1a4c5838615291a421402180db04a500b6016805f15a22234840800301ae2cac303825300be00e499d8b8b15ee2c1c8428b1510de51da06bca1f025e49343ed87d90f6e404c0758123215a2c5401c817f01360f6c96c802701ae2bda075c02d15a2287c02f812f249a1f6480987db218605fc5f983eb164d036e27e8b1481af0f1c58340d5a1d2481ca3b402d943e00b4232817e805b2c9c02f802d2575017e59680d5002a035492c805f01ae001406d40e38c0e2d9a06dc315165a43cc3f790130fe2430c0bf950f01b62c9a06ec38f2805036e592817f165a43cc3f890c30f6e19ec02f803904aa160c58395bf15ed035e001817f165a43cc3f790130fe2430c3db805f00720c549ef809b269a180c54e950f157256fc55d8255154d017e0bf8b2b0006017c06b8b2d0072522401182330462035430595d7002a43cc3f790130fee1b4c3f890c3063e19eca629517240255cc1b880db09de0c54a87883701ea296a06dc2b7037a2334005c3790ea2002a06bc0d5165a035c5cc8c31185e13bc52c40d7965a19ec87987f70da61fc486180d702fe2cac7d78af681af2cb433d805f21e61fc486187b701c600e202fc0d7165a036c02f94c481b7035455e405f81aa017a06bcef901ab2cb406a842f01ae0374595800300724cec06a80d70b420c4459640d781b6035c59680d521e61fc486187b70cf600e45938b2b04aa2c1c07b813315ee038e2c1817e81b72cb464980d481af2cb406a842f21e61fc4861922304e6581c0bf40d5964a035401c80d701362cb408c803881af2c9406b80ab1655035e06a809b0071035601c94890c16036406a8a3b01ae295a06ac60b0072035406cc0030da1035659690f30fde404c06a80392912008c11982310c1619ec06d88e3178a083490080d91785036e59690f30fde404c06a80392912008c11982310c1619ec06b8907185208349008c2701b30dc418b883681af2cb487987f70da60354244957501ae44bc27a8efe81af035459690f30fee1b4caba84892a0230d4488832481ab) (q (ReplayFast.packedGroup 6 0x495c1c789f08043017c0104067845e09b202fd0f30fde404c34e802d2aba18541f4400b802e000c033807d071619ec87987f10fee1fbc3ce86d3202601ec18f80790116468c0b6802d015a017c48a8c3b2a2e5314ab992010ace0b74005405f98164a1c30a805e815b43cc3f8879d000630e463892871836009c5fb408b80ce01f4057807b80fa1a7403d835502d501ee04d800321e61fe43d887f100ce01ec6228c39005a15640458bf70032009c113408b80061464064877280f700b487987ef202619ec03e800300ce1a7403d8c3b298a480416d813c80f7000c87987ef20261fc403e80672aba509430a83710142022c0568bcf00f608ecab7866f13022fe2045c003019200645fc407d802e019c03e822b09de05fa03ec67b00ce005487987ef20261fdc369831f0006005c5d088d517465314ab992012a2e0b740de800a80cf01f42a4805b00ce000c19394c280fb026c010807d002a0bec01680150d3a04f4a12407d8136008403390f3062a00b403dc7f300061564b0090f90c5201ec0138bb9084a306a03dcbf7084a2eba010c003165d005e045801700420a0403e800521e628a43fb87ef0da6404c05e80bf202e50440609573298a15f41c6807b10aa006442b40c1949a006452040bf8042022c0028a2900fa182c05f40bd8116008487987ef20260014514807d0c16250ca8b80bd030902fe0c28615017b4cb4526407d811601f400b851921321fdc3698021143200140bf9575145101f600b807d012b00b428c90990ff21ec43f8879d0f0e213203ec08b0042522400b851921321fe43d887ef20261fc43ce8787107e00b42ac941720e24a1c6a4955d23de427c2388711036a0b1407080468043005c2bd8778802f022c00b80ab1441005e00b80bd004226d200bca29002e488c8d1837b04e601f404a838b21e61fbc80987f70da60db4424817f1436010c28e807a812b28a4045802121e61fdc36987f121861e1c4de89bf137654fc27c9573239619544dc843d020a12f203ec08b00420254056888704a6151406b83a10b8a01f40f7900f09a1025627c82528117000c51140218006288c51080170156008403cc0ef015d008651080ab14525504140802121e61fbc809817f0cf648041c694c4804343cc3f790130fee1b4c4288a330cf6545c90094c52ae606f415b80e4802f00540018a2304a602ac5148017023238a200bc003144602ac5148a1510920e2c14080d102fd000e87987f10f6e13fc010866f044a199c03c8003005a005c34e810b02fe10941ac8fba8043224487987f10f6e030403c874b025a008404a92f28043030403c874b025a02fc0458315023a131c87987f3002e05fc9528107004102fe06080790e9604b487987f10f6e418c04ac3c125b205fa045d0f30fe21edc03c80fb0159005e06080790b76005c05f854d01b60254060802d0cde022c00b842f21e61fc43db807100f202b4112929b0e75036e00b842f00f2036c0564095812a02b205fc0790791005e00b801521e60c543f980bf02fd005e03c8017023604b487982250fe21edc94d8b7f0182022c03c811b030e04b411290f30fe21edc94d8bd5225601c48d1802d177a447c5e3411b802e030403c808b004e046c5c08bbf085e081c8d18bc9223e00b208dc0c1114a022a00bc0c10116005c895822a802f01e4060808b004e13d487987f90f62005c5df8bc901ba046a00bc38b002a43cc3f790130fe2430c03c80c10b76022c01381232672047c5f9801704aa266a091c0790182022c1c58027002a0c5487987ef20261fc4861879d0f6e0dc497b836102da09cc091929b17e6563c11286bb025a095458d908b0059048e5de8bc7220200b208fcbbd16e22f1a08dcbbf16e22f22060c891018243cc3f9831502fe08ac05fc67b017d0456943802c821701e405640fb844a13fa060c74b011601e409680c100f243cc3f9831504a605fc07d8107864600b207dcaf3296200b2064c519043901e687987f7011618340bf8079031605fc045860d223a08aa03cc0c9112243cc3f887b709fe0894861817f0116168c96c83c107ae1a7401090f3005a0c5445e94250d2e0dc41ac8078819343cc3f8817f01161a742a380c900b60fa2064c5470c1a1b02045c17f011643cc3f887b72536089408380ad0c0a032407d806301ad0326045842f21e61fc43db929b044a02b43f7901321860c54a8780c91b962a12083c08b085e43cc3f790130fe2430c18f838b020e042c08a85a30cf618548629607240214bc0de82750e8a14dc0164115811610bc057942a8217041c87987f10f6e551c94d8ac4820f041c097822a820f43cc3f790130fee1b4c66585530456535c04580fb0fa23dca045d2ef0116557c87987f10f6e4ad40f695bf2979022e01690f325de16ec34e87f10f6e041c1e09319255a09540454107875e3334a7f85132c01040e0e18827103503de155835d033d03d62f0846d067903be124854901de44dc4c991851e0a0124a9c40ef81ea04fc87180ef06a903d6190854903ea035c151918513260a8409f806b0a4e14b43eb8043098e24f46098225015a56ec59f40f3822e3acc28894a081df15240c180d6819b163c2c980cd24ad02a6295805281471564016409f814618340c982af013e4e140d4405f967a017c58880a910a64fda054d157081a1b0c00c80ef0152) (ReplayFast.packedGroup 6 0x2e4c33688f9105e0eb40f84067a4c2017c027805506e200140bf80010b46019c1b380370a1e016a033c30d062a019a01bc073044a05fc0028001005a00dc0b680170056126c2e04037a4c2017c02a803706ce01c404e8ece80e3001418d823a80cf00b403880670c4e4152039c0850125015603d8005000205fc139837100aa01f4341809680ab0154303808905fa01cc04a8d7a80e700dc02a829706ba024c0cf8005034615341ad926106e2013c139817f000247540458057005a0d4456c807301bd022e01681110cf2025c34b869506a22b6403894d50115025e45a807c80f70d7401b8c0f01250156930805f02fe0014000827b011209cc027803706e2181c02a82af012e02ac6bd864d0c2218acac7807d0f8a01ec016880b247d02ae930860708ee0d44a98801080ab0a6c11d805501ed02563158646809f181c06c8092806f070c01b82f524c2013a01bc507006e024e930805e806f181c01b82d105e218740a08005015500de6b280950386498430380b304024bc407381030c0e0aac1ad9261184200145c580ad005637c40bf81790c76362c016803700e21a6447e805900620fc201bcfb91f7e35046e78427084a00dc04940b3812a070c9308972815b07fc7b440ab831e459a04ac60709c2016a047cb8b0716017a000c001167d022e0008162810f00044b7407d80022d1203dc001166d01e60008da280e70004add407180022d6a033c0010441018e000947480bf00049ce405d800222ca01dc001164100ae0008b0280470004578402180022b7200bc0011625005600089e280230004515400b800207b45d48b3e801304bc1f440038432097424395668003000c00080090016017c00840098002002400a854d0006570404d4015805a0044004800b0006005405992610032017200ac0110012002c00083152446468c1bd8579245e517c1a5866500e6021a008c0090016000c00b801900220054930807a802b000c04d80110002002400c802307c6000c00b80630c064cdc70f80148023000400480190046000c34e83f700fa00442b0856f00550046001800100120fdc04d400980060024584800100ce00ec305801109ea1a943f8878700f2516c25b401180ce00040108fe300750026000800300160084033803b002243cc3f7901300e20004001800b0042019c01d90f30fe21e743c380110c1649847f1946525a613d41e0802d0f663fcc004401180223f8c27a4011a4c219ec35087f90f621fc43c38fe328ca00445848c0117622a949d74011802200b201dc003189a43cc3f790130fee1b4c001803b0002019c2d7802128ca2afc03e8617036e094a03ed03d0422371203dc69d21e61fdc369825307d205fcaba820d15f901e624d802c80e3028ca8b406780061a740008067000a43cc3f7901302fe0fa4a8b80a304a5019e0018017013600ec031c9a9285608347a6403b8006026c00086030076154406b40618136531a010c00300160004010805f834236da010c00b24460c548fb837b2346017c0108003000249fc0308abf0cca2eda030c69d04e633ec09290f30fde404c3f890c30426023c119806103022e52030c69d024a18bc27a8535126e398a02fc0030042002c000809b062a488c8d191f729120684016827b02ea008c1198b9500bb0c5487987ef20261fdc36987f12186580458d8bf3183e2ef48788c14807f498404d40218016000c129926107160084016803f0136274a01fc51921e61fbc80987f10f3a1e1c18f9089284a55743a992868043094c930836d012a29ea00acf570b662a52005c00b0006000400283ae8017000c0008017001608ac010801503424f44106946c8043214c0169489002a43cc12993f1062a52c2005c3af00070084005800325dd00861c5800b000643cc3f790130fee1b4c33d80010156005c34e8f4d02fe531490095172ae6573416d82ed05ba0dc40de846910ba011c1ce874f12160d52005c00b02fd00463058fe325a613d4944400b800202ac001800b09f2182c0169173002219ec00b869d07d2083430a8e7906aa010c0d0941d13b9004687987f121861a7458783e9021a2bca005c0150002000c8798315034222f2001c0010492000400880230156005c00580212ada18440018015007e0b4c0d9403fab9a55b41b48ba480071f4419085530a5a4ce41b890eb0616264c00140218022002c00080ab0046089487987ef2026005c010803f00ba0b6c87583710bea427a02ec0ab007e43cc3f787910fee1ccca81826b03ca18441208ac31b8a1f4427a81b3156617b42a98953151e04d41f981d0807f19ec00a8a99019643f40f28241158637140d940218016000487987ef202619ec00b84ef298a083490082db06e243ac00a8a97036600fc75440118002182406c400b800202ac1154009976602ea001d24123090006000800b0006334a000c17f0d3a00841f490f30fde404c3fb86d30cf60a0400580170d3a545ca6295730c2a480427782ed05ba11a40de800106f20c7c0b78010800343cc3fb873300061d343a7871f008e018402e80010012019a010c0210016000c02d806300be4f6402d80cd274d017e02d8015019a495c66b91ac8043000c597802100be49840018d1880bf008443d800b004243cc3fc87b10cf6000c05193391286184402f89fb00e213d4500925701ba27c202fc00329a6)))) (q (q (ReplayFast.packedGroup 6 0x3457083731599005600a89d2809b480c0004047800200342988554807f45440004039801a0d3a00ac00d27a5004e34186851635001e31b8433260e23f401c8006801b00040268013001a4aec0188afd0d262b2c1078a18801b0004009804d008604fc129800d15e6005427e855d093221cc029850b069a2b2c09a852120d643b423587930f321e541ba83770f0e1e7438687af02d2011c3889071005900c635580008027000409f80130062007c01f805c806300040bf8015027e094c029850b01fe00040bf80150086014c285933515b61a340164013800205fc00a813f04a60034029850b002603fc588926100c1004e0bf8001002a014c28584510f0e1eb43c28791027e094c99a83c7028612642d180430d0a157406a84f700261614835858709c60b140d7862501f2082c189848b10d2011a00ac001027e094c006804d00be014c2858b0515ea005400f8b19078e05fc09d802c802b000402f804d15ea04fc1298b1f266a2b3c0bf8015163616a4309871514390056000805f002a0f040068b05009a2bd41e38b19027e4b4c3058a7d06da026c4ea401580be2c7c000805f00a6010c09f8253009a2bd4244804f143a4aec3479335001a019c20b8411189200c400a914100ae08f40a68c03014a015200ac00100a6010c09f825300be013457a8489009e4cd40068b050a1600544ea80630d8d019e000805f027e094c0268af509123f4a031c60b0135013e000805f1636287409f8253009a2bd42449335159e077c107821b1eb50136000804d027e00ba026c00100be00340268043024a013c02e801f266a30f4758859f270205fc0318b0513aa2c6c50e8acf022e0482031c001008604fc129805f001a018c4e98b0d14362b340ed8135048e3ba45438e9280c70004021813f04a6018c4f089dd0c2613f2031c001008604fc12980530a16076c75980f30f162b5c56d87bf0d12184c03685d480bb0004021813f04a6017c0068b191616055c4ed404f8002010c09f8253009a017c0069465266a2c6458589db009e2b52026c001009a003409f93e527064e3c1298043024a1844a63805f00ba13f44ea405d8b7608dc02f81db022e055c0378e1d0736381a026c00100be003409f82530086013458f8b1102ae2782026c043001a0494031804d00ba47a4033406d822e076c759878f212e1c3426f816680cf000495d813f04a6017c4ea873d13b901764da8001027e094c021805f02ae2872026c001008604fc129805f069a013450e89b5142a013e0ed80f2809b00041a68053027e094c0068125008616ec21d805f0a1601744ea89cd093204d4026855324aa41ac6fd87930f2a044c2ab87af0b0e074c49f9137009e360c21185710186034c736404d8002010c02f89d5069a273409a813f04a6019c0268ec90b023b0a026c00100be2754029834d0d4e04fc129814d029e4b942159385018e01342ae8a2680cf0004029834d0d4e017c033814d029e4b942158a87270a031c026849c80cf0004021805f13aa0d344e68135027e094c2ae8ec880bb00041a68053001a049409f850b03b6045c02e8e1300da44dc2b48415057a0db47f28d711ca2396c3298f8680c70004021800d00be2c144e9813f04a614ec0bf405f8152000202ec0010af60034092834d19e6017402181db1c2602a41cd81fb150e150c032405d80aa076c02140559c260e6c340400d801a0002008cb1f15de004456d403ba576000201bcd3b1e5609a47bd402b831a07f2011c0010a563df2007c00f000100868a78000800b031c84e40018002001403c401389321a143a2400b973e04240a44009838a15d2000c00500c6001400080130136180c0fa80af0012008494840098002004c3018005013605fc005816d005a00ac1f480090b4a14fc01d8553091d004e0028080800300dc00280010026142c1908022801700140054037800a026a013c6850f7251548e14023800a018a010c1f50a920d541d180d701d20a8c11f40179ac2279468540118a2a15741b98328801b14c40294005801a00141f4400d801a00ac016863b00220004010801702fe0024116400d805a18340bf800d01d6094a010c02b0c760044000817f0012168c013803b114e00b200ad00b211a4a0a008c015000a0fa4008817f07d200ac02e832500760066a7b802c802301f400a802b0c16186c0bf80110042094c8b9802d0032005a010c07d0b52186c38a957500421f6c3ec831528cd00662d486830586109424d87cb2a9a5144a07401589f200141f48253005a05fc006d51300560034a448036801b006400b80012a2600ac0068023002900de00a817f0032005c011c447010d0066a89801900550016930805f24c2008c303803701b2094c0478017005a00141b2836102da0c544a28020800b00dc01692610046181c06c808f002e094c0bf80050002168c139805500421a1c1b981290d960c34a294055806e015401692610046181c06c808f002e094c0bf80050002168c97b80e302da020c0154055806e181c06c80a102fe001400085a3084630446c583bd076a154c9b393ef06c60d9497b807d0cd21d0c010872d0d0e1f22027d137082e01d201bc037009e49845c5805e806f49843038055006e0aa4156808d05ea17e4039817f000a0004033802d23aa024c04e8071070e45640b680170056109406240719722) (ReplayFast.packedGroup 6 0xe4709812500161364244802d14062bca01fc011007201fc023807100ba094c0118073007b04bc27e403b8a1601fa01cc0470022017c588805d04a6078c01bca03005900d6053803380aa0072018c06300e500ae0f185ab2379009630d8611003a01f402f8001008e018c9c7807f00e201cc2858053016201ba00bc51b04a5004603e801c8007000c18f803880130024045809b00d900260018021011601b4042808d0186142c03c81d300720c54004819b005642c4005805b01ae4bdc1b380bb0c6a0cbc139829d0bd617c42cf8a29089618542fe87cf14421ec405185868013000c045806d00720c5401d8087010a0234061803103a6004435b854d005a064400492f706ce0cbc19888271af6040c21a90a30c9e45f438595db00c6005c5148043001600942258a3d073e28e200bc04102a227244be8065002d00460018021011601b401c83150076021c0428179011a030c018807903a6016c06b8089018218d40b681bf0bc605d40168069013a033c0048435007e00d40228033007a004401b85f100b20a741b08331008205444e4897d00ca3582020c55904a500de001803900460c54044802d02da02ac2088d1d06e200da01ec4e7096100d60018039062a0c7c140850b0ba2065c2f68889065e0cd401a8361053a00f4514804100ee1b6c37380911bd2094c2ac8c0880834dec0b88252807b33fc07a81e916be00f402086bb1ac100f61628e99007a1b9435d80911b850106134868105e63cdc79f81bb1e6500ee0cc80bf033a022201bc0432a4a009451c403180060084045808d0b5e000401c80310822065a018c08b0b5e5174053402fa912027a013c16d13ea00b2003c00700dd00260468008803b00e4001401b80362714504401b85c20262003c48900bd000e026808100464734001400586c600b40b689fc800700ec002805100ae000c03340058192006c1298005142a0204285804303c6161c3d59013277500160408075000e00740028b0c803b020403a8acc800f0204011801d16362b3c002c005000d007606480050036094c040802300860a3c3d68787252a044468080272625006e064801b04a5000e00192c08037020401180050aba01cc58d8a1d159e001e1238373006e3d4a002c005019244dc0208007003644c405d80ed016602b4017819f1052143c00e401b8092006c12e804b0192001c0208081006201ec20a856f2a62010c0648061015e3bdc0508df31c8228b2030d3071636024c7e34049808202047e080c92066008c20a80b7016a02e412f85770c6e4c1c58d8b43108a18f47c14007808202047e09137082e001406480492162008c03a8415206627b49f59481016e02e46eb80f10202097494890a1000d0106020804920a63d9c8194041800a0324020809d00c200c40df866906c50106021863b01023f0489b841702f2105405280a11dda3bbc0208d9c814b38fc6b880411c7902860a98eaa800b020403a8004806f121c9c49381006d001601d80c9024a391c04080a500da008cb06835304a6091c7a9848704be031c77580a100090296092806d020a029470540c981060202063c35306e6031c2d3807081330b9c5144005800a0b547d040938aba298a030c09300c100461958098801b003400840c7801a273a062c00d2abd007e00681e68003007c00040c3801a30b2060c00d034902fe0068130817b003450340bb801a2bb2059c00d16a102be0068b62815b003418440ab801a235a054c00d03c1029e00683ae814b003449340a1801a24ba04ec00d12e5025e294800081270034610408f80020034554408d801a4bc2045c3eb00010226006953a810f00343fe40838a660002040d02f000101fe83e800080fb1a4c000407b8d22000203cc68f000101d6298800080e700345714071801a2b82037c00d15bd01b600681fc80cf0034575405f801a2bba02bc00d142d014e0068ae880a30034564402f801a0c0a014c00d14ed007604281a701ae0274912400b808e015c021801d00ce003402b800b00a60074014804315c2078c00a857b1e124bc418a836302e600b42ac85751fe900a600a857b0a160c54017836315e605b4016817f0ab2507a00ec00d00ae014c021851b0016018c0148ae30aba00742c240298086146c8de801d8f5a1e7400e4027801a2d5a011c52b0001007618a836302da0452005c00d1f82007419881cd00150076016800d00ae009c014805f06e23f0400e80430a2e2c1457081e3065e0144011401d801a00040b683710af62da4566802d0d0e15649ba90932a4a4c344038b050a161e74348801d0a05017e000800d0086146c1b880a700da078c571852b00be3afa036c51b02da162c3d6879d022900a60368371004e015c2bd8fc1008601fc28b8053001a010c014857b063e44f489b8ed11cea05f46f5406d804e015c2bd804300de00b42bd855926ea01b2037c00d25e245bc014406d801a3964760815302aa3c2c5ba8d58804f010c02b802706e2145c036811100c62c1451f802c80db000428d90851609008e0118b0c804f015c02180270a36019e28a8b0500c742140004027801a0004021811100ae15ec029802d147e2b840f1831525ee009c0158b050a563c22015c00d005501860068fea80bf054c72b405780ae094a02ed48d0001015e000888d00a50156446800080a700341a78fc0809f)) (q (ReplayFast.packedGroup 4 0x478a000c0050002022c053400180ae000402980050052019c2d0938b0f6a404c3d3806300e6004c01290ad0bae094c02a801e800b0014000c00100050016029800f008e01c404180230006010c12980730c0e4f8c27e87870c2251dc9c7806e8007010c0318047000600cc003800b04a60dc40068015000a01c200ac0030066094c0058007001a005401e805e802b000c01982530016001c0068371000b078c18a8004801b011c1b88073160a078c01392f6800f094c01a800d000e00541b98072802b00f4129400780a22b3c0f1839f02fd000e00180068017011c00b815d1609001e0238007001600641298b110a3600ac0318b1e800f011c005801904a6001c00a81170a3600ac03189d4800f011c0058019000e00e4129801b00e200c4015d0ed02a6483200dc01b03c60e4c3aa87b101fa00b2003c0190072018c02382530056001c26c80bb005d00ae28b807300560bac50e4007808e12240038af515e6078c9074039803a01f401d4019803201540544019812e006402a8ace803305fc035805515b600645654035808e013a005c01100ba011c129800b126e00d450d8057144a146c0f18683006f42440164035808e002c1298035161a02f401b4035807205fc0058937003a0c549fa82eb007d002e01f808b04a6078c0048047006a) (q (ReplayFast.packedGroup 2 0x1540218253018a0da45428a7d1f3e13f2002c0330086094c3038063000e00040f1801100fe142c009800516363e7c01b40078042142c0bf80630116000412980790086078c0538607012a023c0048005062a043c6c58047160a00041b5802d13aa53e44ef95971e0d001600081e30a1615742c387ab2026) (ReplayFast.packedGroup 0 0x1801d008e001403180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34393 : (runProg 6 (evenMask 217) (s34393,get4 s34393 0) p34393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h63 h64 h76 h84 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R (R Z7851 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R Z809 u76 76),Z5023,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1792 100),(R Z5783 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7057,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4277 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5201 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6358,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4607 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R (R Z5370 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2237,(R Z6759 u104 104),Z2237,Z2237⟩,⟨Z3422,Z7465,Z3422,Z3422⟩⟩,⟨⟨Z657,(R Z4859 u76 76),Z657,Z657⟩,⟨Z1584,Z5605,Z1584,Z1584⟩,⟨Z2463,Z6914,Z2463,Z2463⟩,⟨Z3691,(R Z7693 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3990 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5812 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u63 Z2836 63),Z7088,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z292,(R (R (R Z4298 u26 26) u90 90) u117 117),Z292,Z292⟩,⟨Z1115,Z5265,Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R (R Z6526 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7248 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4711 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1352,(R (R Z5388 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2269,Z6802,Z2269,Z2269⟩,⟨Z3495,(R (R Z7510 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4880 u76 76) u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5639 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6941 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,(R Z7738 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4058 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5144 u84 84) u117 117),Z917,Z917⟩,⟨Z1931,(R Z5847 u117 117),Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7132 u28 28) u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4343,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z6698,Z2164,Z2164⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7284 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4768 u26 26) u76 76) u90 90),Z519,Z519⟩,⟨Z1388,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6845 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,(R (R Z7566 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),(R Z4919 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z6988,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4191 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z5170 u84 84) u109 109),Z969,Z969⟩,⟨(R Z1976 u104 104),(R (R Z6094 u52 52) u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4523 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,(R (R Z5342 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2210,Z6733,Z2210,Z2210⟩,⟨Z3357,Z7407,Z3357,Z3357⟩⟩,⟨⟨Z559,(R (R (R Z4790 u26 26) u76 76) u90 90),Z559,Z559⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5462,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u63 Z2411 63),(R (R Z6881 u52 52) u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3639,(R (R Z7630 u52 52) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z776,(R (R Z4949 u26 26) u90 90),Z776,Z776⟩,⟨(R u100 Z1751 100),(R Z5757 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2656,Z7026,Z2656,Z2656⟩,⟨Z3830,Z7827,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1797 100),(R Z5791 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2815 126),Z7069,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1081 30),(R (R Z5205 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2044,Z6390,Z2044,Z2044⟩,⟨(R u57 Z3032 57),Z7214,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4627 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u84 84),(R (R Z5375 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2241,Z6764,Z2241,Z2241⟩,⟨Z3430,(R Z7479 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4864 u76 76) u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1604 u127 127),Z5615,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6921,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3710,(R (R Z7703 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4010 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z877,(R (R (R Z5085 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨Z1888,(R (R Z5819 u109 109) u117 117),Z1888,Z1888⟩,⟨Z2848,Z7092,Z2848,Z2848⟩⟩,⟨⟨Z296,(R (R Z4303 u26 26) u90 90),Z296,Z296⟩,⟨(R Z1124 u94 94),(R Z5273 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6546 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7254 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4734 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,Z6811,Z2274,Z2274⟩,⟨Z3503,(R (R Z7520 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z705,(R Z4886 u76 76),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5647 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6968,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z7745 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5149 u84 84) u109 109),Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),Z5860,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7141,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4430,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z6715,Z2180,Z2180⟩,⟨Z3321,(R (R Z7290 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z540 u76 76),(R Z4774 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1392,Z1392⟩,⟨(R u126 Z2390 126),(R Z6858 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3575,(R (R Z7586 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),Z4930,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1731,Z5735,Z1731,Z1731⟩,⟨(R Z2608 u116 116),(R Z6995 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3803,(R Z7767 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4253 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z5176 u84 84),Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z6130 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R (R Z7172 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4539 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,(R (R Z5346 u26 26) u90 90),Z1198,Z1198⟩,⟨Z2219,(R Z6738 u28 28),Z2219,Z2219⟩,⟨Z3375,(R (R Z7421 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5474,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2423,Z6893,Z2423,Z2423⟩,⟨Z3645,(R (R Z7641 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z783,Z4959,Z783,Z783⟩,⟨Z1755,(R Z5763 u109 109),Z1755,Z1755⟩,⟨(R Z2660 u116 116),(R (R Z7036 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3837,(R (R Z7832 u52 52) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3939,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5070 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1846 100),Z5796,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2825,Z7079,Z2825,Z2825⟩⟩,⟨⟨Z268,(R (R Z4286 u26 26) u90 90),Z268,Z268⟩,⟨Z1088,Z5237,Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R Z6430 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3047 121),Z7224,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,(R (R Z4636 u109 109) u117 117),Z440,Z440⟩,⟨(R u57 Z1251 57),(R (R Z5379 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2246,(R Z6788 u104 104),Z2246,Z2246⟩,⟨Z3446,(R (R Z7484 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z682,(R Z4869 u76 76),Z682,Z682⟩,⟨Z1614,Z5620,Z1614,Z1614⟩,⟨Z2487,Z6928,Z2487,Z2487⟩,⟨Z3716,(R Z7723 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4026 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5120 u84 84),Z897,Z897⟩,⟨(R Z1919 u109 109),(R Z5825 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7104,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4307 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,Z5278,Z1129,Z1129⟩,⟨(R Z2131 u109 109),(R (R Z6594 u52 52) u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7266,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z499,(R Z4749 u76 76),Z499,Z499⟩,⟨Z1373,(R (R Z5398 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u100 Z2282 100),Z6818,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3509,(R (R Z7537 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4899 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5713 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6977 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4137 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z5155 u84 84),Z943,Z943⟩,⟨Z1959,Z5974,Z1959,Z1959⟩,⟨(R u57 Z2939 57),(R (R Z7156 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4439 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6719,Z2187,Z2187⟩,⟨Z3333,(R Z7302 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z545,(R Z4779 u76 76),Z545,Z545⟩,⟨(R (R Z1442 u84 84) u90 90),Z5434,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2396 u109 109),(R Z6869 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3611,(R Z7594 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4941 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1739 100),Z5741,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2613,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2613,Z2613⟩,⟨Z3809,(R Z7809 u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4263 u26 26) u90 90),Z158,Z158⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5188 u84 84) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z6182,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7189,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,Z4567,Z387,Z387⟩,⟨Z1206,(R (R Z5350 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2225,Z6745,Z2225,Z2225⟩,⟨Z3382,(R Z7447 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z4828 u76 76),Z621,Z621⟩,⟨Z1553,(R (R Z5484 u109 109) u117 117),Z1553,Z1553⟩,⟨(R Z2449 u109 109),(R (R Z6899 u52 52) u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3665,(R (R Z7676 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z798,Z4985,Z798,Z798⟩,⟨Z1763,Z5769,Z1763,Z1763⟩,⟨(R Z2664 u116 116),Z7042,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3859,(R (R Z7840 u52 52) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5800,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2829,Z7083,Z2829,Z2829⟩⟩,⟨⟨Z288,(R (R Z4291 u26 26) u90 90),Z288,Z288⟩,⟨Z1106,(R Z5243 u117 117),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R (R Z6486 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),Z7239,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z458,Z4663,Z458,Z458⟩,⟨(R u121 Z1277 121),(R (R Z5384 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6794,Z2254,Z2254⟩,⟨Z3469,Z7494,Z3469,Z3469⟩⟩,⟨⟨Z689,(R Z4873 u76 76),Z689,Z689⟩,⟨Z1640,(R Z5626 u109 109),Z1640,Z1640⟩,⟨(R (R Z2504 u104 104) u128 128),Z6933,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3724,(R (R Z7730 u52 52) u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4036 u76 76) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z5139 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5839 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7124,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4330,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5286 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6674 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7278 u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z514,(R (R (R Z4760 u76 76) u84 84) u109 109),Z514,Z514⟩,⟨Z1377,(R (R Z5403 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2310,(R (R Z6837 u52 52) u116 116),Z2310,Z2310⟩,⟨Z3522,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z4910 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5719,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),Z6981,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3778,(R Z7756 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4154 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R Z5166 u84 84) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1972 u104 104),Z6058,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7164 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4450,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z6726 u104 104),Z2196,Z2196⟩,⟨Z3351,(R Z7358 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z551,(R (R (R Z4784 u26 26) u76 76) u90 90),Z551,Z551⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5438,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2404 63),(R Z6875 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3620,(R Z7623 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z770,(R (R Z4945 u26 26) u90 90),Z770,Z770⟩,⟨Z1744,Z5750,Z1744,Z1744⟩,⟨(R Z2638 u52 52),(R Z7022 u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3826,(R Z7818 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4272 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1051 93),(R (R Z5197 u26 26) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2016 71),Z6294,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7199,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),Z4598,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1222,(R (R Z5366 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2232,Z6751,Z2232,Z2232⟩,⟨Z3388,Z7458,Z3388,Z3388⟩⟩,⟨⟨Z652,(R (R Z4851 u76 76) u109 109),Z652,Z652⟩,⟨(R Z1574 u29 29),(R Z5490 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6907 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3675,(R (R Z7687 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z805 u76 76),(R Z5013 u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1787 u36 36),Z5776,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2738,Z7050,Z2738,Z2738⟩,⟨Z3863,(R (R (R Z7846 u52 52) u104 104) u116 116),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R (R Z7852 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R Z810 u76 76),Z5024,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1793 100),(R Z5784 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2809 126),Z7064,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4278 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5202 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z6362 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7211,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4611,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1230 u84 84),(R (R Z5371 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2238,Z6760,Z2238,Z2238⟩,⟨Z3424,(R (R Z7466 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u30 Z658 30),(R Z4861 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1585,Z5608,Z1585,Z1585⟩,⟨Z2472,(R (R Z6915 u52 52) u116 116),Z2472,Z2472⟩,⟨Z3696,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3998 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R (R (R Z5082 u26 26) u84 84) u90 90),Z859,Z859⟩,⟨Z1871,Z5814,Z1871,Z1871⟩,⟨Z2838,Z7089,Z2838,Z2838⟩⟩,⟨⟨Z293,(R (R (R Z4299 u26 26) u90 90) u117 117),Z293,Z293⟩,⟨Z1118,Z5266,Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R Z6534 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7250 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4714 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1353,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1353,Z1353⟩,⟨(R u100 Z2270 100),Z6803,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3498,(R Z7512 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4881 u76 76) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5640,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6942,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4059 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,(R Z5145 u84 84),Z921,Z921⟩,⟨Z1937,Z5850,Z1937,Z1937⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7133 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5303 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R (R Z6702 u52 52) u116 116),Z2166,Z2166⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7285 u52 52) u104 104) u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z532,(R Z4769 u76 76),Z532,Z532⟩,⟨Z1389,(R (R Z5409 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2321 u61 61),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4921 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1718,(R Z5727 u109 109),Z1718,Z1718⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6989,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3787,(R Z7763 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4236,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5173 u84 84),Z971,Z971⟩,⟨Z1977,Z6102,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7169,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4524 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1194,(R (R Z5343 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2212,Z6734,Z2212,Z2212⟩,⟨Z3359,Z7408,Z3359,Z3359⟩⟩,⟨⟨Z561,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z561,Z561⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5468,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u63 Z2413 63),(R (R Z6883 u52 52) u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3641,(R (R Z7632 u52 52) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z777,(R (R Z4950 u26 26) u90 90),Z777,Z777⟩,⟨(R u100 Z1752 100),Z5758,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2657,(R (R (R Z7029 u52 52) u104 104) u116 116),Z2657,Z2657⟩,⟨Z3831,(R (R Z7828 u52 52) u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z819 1),(R (R Z5065 u84 84) u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1799 100),(R (R Z5792 u109 109) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2816 126),(R Z7072 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5206 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2045,(R (R Z6394 u52 52) u116 116),Z2045,Z2045⟩,⟨(R u57 Z3033 57),Z7216,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4630 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u84 84),(R (R Z5376 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2242,(R (R Z6777 u52 52) u116 116),Z2242,Z2242⟩,⟨Z3437,(R Z7480 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z674 u46 46),(R Z4865 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1606,(R Z5617 u109 109),Z1606,Z1606⟩,⟨(R (R Z2480 u46 46) u64 64),Z6923,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3712,Z7709,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4014 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u26 26),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1893,(R Z5820 u109 109),Z1893,Z1893⟩,⟨Z2857,(R (R Z7093 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z297,(R (R Z4304 u26 26) u90 90),Z297,Z297⟩,⟨(R Z1126 u94 94),Z5274,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1369,(R (R (R Z5394 u26 26) u90 90) u109 109),Z1369,Z1369⟩,⟨(R u100 Z2276 100),Z6814,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3505,(R Z7522 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z4887 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z5650,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R (R Z6969 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3758,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5864 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7143 u52 52) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4434,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z6716,Z2183,Z2183⟩,⟨Z3323,(R (R Z7292 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z541 u76 76),(R Z4775 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1393,(R (R Z5415 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u126 Z2391 126),Z6860,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3598,Z7587,Z3598,Z3598⟩⟩,⟨⟨(R u71 Z746 71),Z4931,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,Z5736,Z1732,Z1732⟩,⟨(R Z2610 u116 116),(R (R Z6996 u28 28) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3805,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4254 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5183 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z6154,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7178 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4543,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1200,(R (R Z5347 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2221,Z6739,Z2221,Z2221⟩,⟨Z3376,(R Z7444 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5479,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2432,Z6895,Z2432,Z2432⟩,⟨Z3647,(R Z7646 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z787,Z4960,Z787,Z787⟩,⟨Z1756,(R (R Z5764 u109 109) u117 117),Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z7038,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3840,(R Z7834 u104 104),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3967,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1848 100),Z5797,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2826,(R (R Z7080 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨Z269,(R (R Z4287 u26 26) u90 90),Z269,Z269⟩,⟨(R Z1099 u54 54),(R Z5239 u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2054,Z6438,Z2054,Z2054⟩,⟨(R u121 Z3048 121),(R (R Z7225 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z444,(R Z4639 u109 109),Z444,Z444⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5380 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2248,Z6789,Z2248,Z2248⟩,⟨Z3447,(R (R Z7486 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z683,(R Z4870 u76 76),Z683,Z683⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5621 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2493,Z6929,Z2493,Z2493⟩,⟨Z3718,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R (R Z5123 u84 84) u117 117),Z909,Z909⟩,⟨(R Z1920 u117 117),(R Z5826 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2874 u117 117),(R (R Z7105 u52 52) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4308 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5281 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R (R Z6622 u52 52) u116 116),Z2136,Z2136⟩,⟨(R u126 Z3204 126),(R Z7267 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z500,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z500,Z500⟩,⟨Z1374,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1374,Z1374⟩,⟨(R u100 Z2285 100),(R Z6829 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3512,(R (R Z7550 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R Z4901 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5714,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6978,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z7753 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R Z5158 u84 84),Z954,Z954⟩,⟨Z1960,Z5986,Z1960,Z1960⟩,⟨(R u57 Z2940 57),(R Z7158 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4443,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6720,Z2188,Z2188⟩,⟨Z3335,Z7303,Z3335,Z3335⟩⟩,⟨⟨Z547,(R (R Z4780 u76 76) u117 117),Z547,Z547⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5435 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,⟨Z3613,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z4942 u26 26) u90 90),Z758,Z758⟩,⟨(R u100 Z1740 100),Z5744,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2632,Z7003,Z2632,Z2632⟩,⟨Z3823,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4269 u26 26) u90 90),Z162,Z162⟩,⟨Z1023,(R Z5190 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z6194 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4575 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5363 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2226,(R (R Z6746 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3384,(R Z7449 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u93 Z628 93),(R Z4829 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u63 Z1560 63),(R Z5485 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6903,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3670,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z799,Z4989,Z799,Z799⟩,⟨Z1765,Z5771,Z1765,Z1765⟩,⟨Z2665,(R Z7043 u28 28),Z2665,Z2665⟩,⟨Z3860,(R (R Z7842 u52 52) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5803 u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 Z2830 63),Z7084,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z289,(R (R Z4294 u26 26) u90 90),Z289,Z289⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6502,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u127 127),Z7244,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4679 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5385 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2255,Z6795,Z2255,Z2255⟩,⟨Z3471,Z7497,Z3471,Z3471⟩⟩,⟨⟨Z691,(R Z4874 u76 76),Z691,Z691⟩,⟨Z1649,(R (R Z5628 u109 109) u117 117),Z1649,Z1649⟩,⟨(R (R Z2505 u104 104) u128 128),Z6934,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3733,(R (R Z7732 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5140 u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z5840,Z1924,Z1924⟩,⟨Z2878,(R (R Z7126 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),Z4334,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5287 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R (R (R Z6682 u52 52) u104 104) u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u63 Z3231 63),Z7280,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z515,(R (R Z4761 u76 76) u84 84),Z515,Z515⟩,⟨Z1381,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6839 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,Z7561,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z4911 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5720,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6982 u28 28),Z2560,Z2560⟩,⟨Z3780,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u84 84),Z88,Z88⟩,⟨(R Z966 u84 84),(R (R Z5167 u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1973 u104 104),(R Z6062 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7165 u52 52) u104 104) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4458,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5324 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2198,(R (R Z6729 u52 52) u116 116),Z2198,Z2198⟩,⟨Z3352,(R Z7359 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z553,(R (R (R Z4786 u26 26) u76 76) u90 90),Z553,Z553⟩,⟨(R u93 Z1484 93),(R Z5439 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2405,(R (R (R Z6876 u52 52) u104 104) u116 116),Z2405,Z2405⟩,⟨Z3632,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z771,(R (R Z4946 u26 26) u90 90),Z771,Z771⟩,⟨Z1746,(R Z5753 u109 109),Z1746,Z1746⟩,⟨Z2651,Z7023,Z2651,Z2651⟩,⟨Z3827,Z7820,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4274 u26 26) u90 90),Z194,Z194⟩,⟨(R u93 Z1054 93),(R (R Z5198 u26 26) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2018 71),(R Z6310 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7200 u52 52) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4599,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1223,(R (R Z5367 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨Z3390,(R (R Z7459 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z653,(R Z4854 u76 76),Z653,Z653⟩,⟨(R u93 Z1580 93),Z5491,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2454,Z6909,Z2454,Z2454⟩,⟨Z3677,(R Z7688 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z806 u76 76),Z5015,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1788 u36 36),(R Z5779 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7051 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,(R (R (R Z7848 u52 52) u104 104) u116 116),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5029 u109 109),Z811,Z811⟩,⟨(R u100 Z1794 100),Z5786,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2812 126),(R (R Z7066 u52 52) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4279 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1078 30),(R (R Z5203 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2024 u104 104),Z6366,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7212,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4614,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),(R (R Z5373 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2239,Z6761,Z2239,Z2239⟩,⟨Z3425,(R (R Z7472 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z663,(R Z4862 u76 76),Z663,Z663⟩,⟨(R u93 Z1590 93),(R Z5613 u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6918,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3707,(R Z7696 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3999 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R (R (R Z5083 u26 26) u84 84) u90 90),Z864,Z864⟩,⟨Z1879,(R Z5817 u109 109),Z1879,Z1879⟩,⟨(R u63 Z2839 63),(R Z7090 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z294,(R (R (R Z4300 u26 26) u90 90) u117 117),Z294,Z294⟩,⟨Z1121,Z5268,Z1121,Z1121⟩,⟨(R u57 Z2102 57),(R Z6538 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7251 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4716 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1358,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1358,Z1358⟩,⟨Z2271,(R (R Z6804 u52 52) u116 116),Z2271,Z2271⟩,⟨Z3500,Z7515,Z3500,Z3500⟩⟩,⟨⟨(R Z703 u94 94),(R Z4883 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,(R Z5643 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6955,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3753,(R Z7742 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4060 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,(R Z5146 u84 84),Z924,Z924⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5857 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2908,(R Z7134 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z329 71),Z4359,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5307 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R (R Z6710 u52 52) u116 116),Z2171,Z2171⟩,⟨Z3317,Z7287,Z3317,Z3317⟩⟩,⟨⟨Z535,(R Z4771 u76 76),Z535,Z535⟩,⟨Z1390,(R (R Z5410 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R (R Z6854 u52 52) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3559,Z7581,Z3559,Z3559⟩⟩,⟨⟨(R u71 Z740 71),Z4926,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,(R (R Z5728 u109 109) u117 117),Z1720,Z1720⟩,⟨Z2605,(R (R Z6990 u52 52) u116 116),Z2605,Z2605⟩,⟨Z3789,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R (R Z5174 u84 84) u117 117),Z973,Z973⟩,⟨(R u7 Z1981 7),Z6114,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R (R Z7170 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4531,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1195,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1195,Z1195⟩,⟨Z2214,Z6735,Z2214,Z2214⟩,⟨Z3372,(R (R Z7409 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z564,(R (R (R Z4792 u26 26) u76 76) u90 90),Z564,Z564⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5470,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2415 63),Z6887,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3642,(R Z7633 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z779,Z4956,Z779,Z779⟩,⟨(R u100 Z1753 100),Z5759,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,(R (R Z7032 u52 52) u116 116),Z2658,Z2658⟩,⟨Z3833,(R (R Z7830 u52 52) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5067 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R Z5793 u109 109),Z1805,Z1805⟩,⟨(R u126 Z2818 126),(R Z7077 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R (R (R Z4284 u26 26) u90 90) u109 109),Z247,Z247⟩,⟨(R u30 Z1084 30),Z5212,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2050,Z6402,Z2050,Z2050⟩,⟨(R u57 Z3034 57),(R Z7217 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4634 u109 109) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5377 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2243,Z6779,Z2243,Z2243⟩,⟨Z3439,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z679,(R Z4866 u76 76),Z679,Z679⟩,⟨(R u30 Z1608 30),Z5618,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2481,Z6926,Z2481,Z2481⟩,⟨Z3713,(R (R Z7716 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u76 76) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R Z5095 u84 84),Z887,Z887⟩,⟨Z1894,(R Z5821 u109 109),Z1894,Z1894⟩,⟨Z2858,Z7096,Z2858,Z2858⟩⟩,⟨⟨Z298,(R (R Z4305 u26 26) u90 90),Z298,Z298⟩,⟨(R Z1127 u94 94),Z5275,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),(R Z6554 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3120 u128 128),(R Z7256 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z493,(R Z4740 u76 76),Z493,Z493⟩,⟨Z1370,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1370,Z1370⟩,⟨(R u100 Z2279 100),Z6815,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3506,(R Z7527 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),(R Z4891 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R Z5709 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z6973,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3759,(R Z7750 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R (R Z5153 u84 84) u117 117),Z940,Z940⟩,⟨Z1955,Z5866,Z1955,Z1955⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7146,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4437 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,Z6717,Z2185,Z2185⟩,⟨Z3326,Z7293,Z3326,Z3326⟩⟩,⟨⟨(R Z543 u76 76),(R Z4777 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1427,Z5432,Z1427,Z1427⟩,⟨(R u126 Z2393 126),(R (R Z6861 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,(R Z7590 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4937 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u36 36),(R Z5739 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2611,(R Z6997 u28 28),Z2611,Z2611⟩,⟨Z3806,(R (R Z7780 u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4261 u26 26) u90 90),Z141,Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5184 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R (R Z6162 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R (R Z7186 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4548,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1201,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1201,Z1201⟩,⟨Z2222,(R Z6743 u104 104),Z2222,Z2222⟩,⟨Z3378,(R Z7445 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z599,(R (R (R Z4796 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5482 u109 109),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2434,(R Z6896 u104 104),Z2434,Z2434⟩,⟨Z3651,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z788,Z4982,Z788,Z788⟩,⟨Z1757,(R Z5765 u109 109),Z1757,Z1757⟩,⟨(R Z2662 u116 116),Z7039,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3854,(R (R (R Z7835 u52 52) u104 104) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1853 100),(R Z5798 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2827 63),Z7081,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z270,(R (R Z4288 u26 26) u90 90),Z270,Z270⟩,⟨Z1103,Z5240,Z1103,Z1103⟩,⟨(R Z2055 u36 36),(R (R Z6442 u52 52) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3058 121),Z7227,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z447,Z4649,Z447,Z447⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5382 u26 26) u90 90) u109 109),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2249,Z6790,Z2249,Z2249⟩,⟨Z3449,(R (R Z7488 u52 52) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z685,(R Z4871 u76 76),Z685,Z685⟩,⟨Z1637,Z5622,Z1637,Z1637⟩,⟨(R (R Z2501 u104 104) u128 128),Z6931,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3719,Z7727,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u76 76),Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5125 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7107,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4318,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5283,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R (R Z6646 u52 52) u116 116),Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R (R Z7270 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z503,(R (R Z4755 u76 76) u84 84),Z503,Z503⟩,⟨Z1375,(R (R Z5400 u26 26) u90 90),Z1375,Z1375⟩,⟨(R Z2291 u76 76),Z6832,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3519,Z7554,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6979,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,(R (R Z7754 u28 28) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4145 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5163 u84 84),Z958,Z958⟩,⟨Z1968,(R Z5990 u28 28),Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R (R Z7161 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4445,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z6723,Z2189,Z2189⟩,⟨Z3337,Z7337,Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4781 u76 76),Z548,Z548⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5436,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,(R (R Z6872 u52 52) u116 116),Z2402,Z2402⟩,⟨Z3618,Z7609,Z3618,Z3618⟩⟩,⟨⟨Z762,(R (R Z4943 u26 26) u90 90),Z762,Z762⟩,⟨(R u100 Z1741 100),(R Z5747 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2634 u52 52),Z7019,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3824,Z7812,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4270 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1044 u29 29),(R (R Z5193 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1996 7),(R (R Z6226 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7197 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4579,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R (R Z5364 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2228,Z6749,Z2228,Z2228⟩,⟨Z3385,(R Z7450 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z631 93),(R Z4835 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u63 Z1571 63),Z5488,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6905,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3671,(R (R Z7683 u52 52) u116 116),Z3671,Z3671⟩⟩,⟨⟨Z800,Z5007,Z800,Z800⟩,⟨Z1779,Z5772,Z1779,Z1779⟩,⟨Z2731,(R Z7048 u104 104),Z2731,Z2731⟩,⟨Z3861,(R Z7843 u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3987 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5809,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2833 63),(R Z7085 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z290,(R (R Z4295 u26 26) u90 90),Z290,Z290⟩,⟨Z1109,(R Z5260 u109 109),Z1109,Z1109⟩,⟨(R u57 Z2091 57),(R Z6514 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z7245,Z3071,Z3071⟩⟩,⟨⟨Z473,Z4683,Z473,Z473⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2258,(R Z6796 u28 28),Z2258,Z2258⟩,⟨Z3489,(R (R Z7499 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z693,(R (R Z4876 u76 76) u109 109),Z693,Z693⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5629 u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6936 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3735,(R Z7734 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z5141 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨Z2888,(R Z7129 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),(R Z4337 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6690,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7281 u52 52) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z4764 u76 76) u84 84) u117 117),Z517,Z517⟩,⟨Z1384,(R (R Z5405 u26 26) u90 90),Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6841 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3525,(R (R Z7562 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R Z4914 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5721 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6986,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R (R Z7759 u28 28) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4189 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u104 104),Z6078,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7166 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4459,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1189,(R (R Z5325 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2204,Z6731,Z2204,Z2204⟩,⟨Z3353,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z555,(R (R (R Z4788 u26 26) u76 76) u90 90),Z555,Z555⟩,⟨(R u93 Z1487 93),Z5459,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2407 63),Z6878,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3633,Z7627,Z3633,Z3633⟩⟩,⟨⟨Z773,(R (R Z4947 u26 26) u90 90),Z773,Z773⟩,⟨(R u100 Z1749 100),Z5754,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2652,Z7024,Z2652,Z2652⟩,⟨Z3828,Z7822,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1060 93),(R (R Z5199 u26 26) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2019 71),(R (R Z6342 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7202,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4602,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1224,(R (R Z5368 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2234,(R Z6754 u28 28),Z2234,Z2234⟩,⟨Z3413,(R Z7463 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z654,(R Z4856 u76 76),Z654,Z654⟩,⟨(R u93 Z1581 93),(R Z5503 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2459,Z6911,Z2459,Z2459⟩,⟨Z3689,(R Z7690 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z807 u76 76),(R Z5021 u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1790 u36 36),Z5780,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7054,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,(R (R Z7849 u52 52) u116 116),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1796 100),(R Z5790 u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2813 126),Z7068,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4280 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1079,Z1079⟩,⟨Z2038,Z6386,Z2038,Z2038⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7213 u52 52) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4624 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1232,Z1232⟩,⟨Z2240,(R (R Z6762 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3427,Z7476,Z3427,Z3427⟩⟩,⟨⟨(R u30 Z664 30),(R Z4863 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1591 93),Z5614,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6919,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3708,Z7702,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4006 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z868,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z868,Z868⟩,⟨Z1885,(R Z5818 u109 109),Z1885,Z1885⟩,⟨(R u63 Z2840 63),Z7091,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z295,(R (R Z4301 u26 26) u90 90),Z295,Z295⟩,⟨(R Z1123 u94 94),(R Z5269 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z6542 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3107,(R Z7253 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4733 u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2273 100),(R Z6808 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩,⟨⟨(R Z704 u94 94),(R Z4884 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1663 1),Z5644,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),(R (R Z6957 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3754,(R (R Z7743 u28 28) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5148 u84 84),Z926,Z926⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5858 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5310,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z6713,Z2177,Z2177⟩,⟨Z3319,(R (R Z7288 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z538,(R Z4773 u76 76),Z538,Z538⟩,⟨Z1391,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1391,Z1391⟩,⟨(R u126 Z2388 126),Z6857,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3560,Z7584,Z3560,Z3560⟩⟩,⟨⟨(R u71 Z742 71),Z4927,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5734 u117 117),Z1729,Z1729⟩,⟨(R Z2607 u116 116),(R Z6993 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3801,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z5175 u84 84),Z976,Z976⟩,⟨(R u7 Z1984 7),Z6126,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7171,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4536,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,(R (R Z5345 u26 26) u90 90),Z1197,Z1197⟩,⟨Z2217,Z6737,Z2217,Z2217⟩,⟨Z3373,Z7419,Z3373,Z3373⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5473 u109 109),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u63 Z2417 63),Z6888,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩,⟨⟨Z780,Z4957,Z780,Z780⟩,⟨(R u100 Z1754 100),(R Z5761 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,Z7035,Z2659,Z2659⟩,⟨Z3835,Z7831,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R Z5068 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1817,(R Z5794 u109 109),Z1817,Z1817⟩,⟨(R Z2821 u117 117),Z7078,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z267,(R (R Z4285 u26 26) u90 90),Z267,Z267⟩,⟨(R u30 Z1087 30),(R Z5218 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2052 u36 36),Z6406,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z7223,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R (R Z4635 u109 109) u117 117),Z436,Z436⟩,⟨(R u57 Z1250 57),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2245,(R Z6783 u28 28),Z2245,Z2245⟩,⟨Z3445,Z7483,Z3445,Z3445⟩⟩,⟨⟨Z680,(R (R Z4868 u76 76) u109 109),Z680,Z680⟩,⟨(R u30 Z1609 30),Z5619,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2484,(R Z6927 u104 104),Z2484,Z2484⟩,⟨Z3715,Z7719,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4022 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z889 u26 26),(R (R Z5119 u84 84) u109 109),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1898,(R (R Z5824 u109 109) u117 117),Z1898,Z1898⟩,⟨(R (R Z2872 u117 117) u127 127),Z7103,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4306 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z5277 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3121 u116 116),Z7258,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z497,(R Z4742 u76 76),Z497,Z497⟩,⟨Z1372,(R (R Z5397 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2280,(R (R Z6816 u52 52) u116 116),Z2280,Z2280⟩,⟨Z3508,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z713 7),(R Z4896 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5711,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,(R Z7751 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4130 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R Z5154 u84 84),Z941,Z941⟩,⟨Z1957,(R Z5869 u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7147 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z334,(R Z4438 u109 109),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5318 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6718,Z2186,Z2186⟩,⟨Z3327,Z7294,Z3327,Z3327⟩⟩,⟨⟨(R Z544 u76 76),(R Z4778 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5433,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6866,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,(R Z7593 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4939 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u36 36),Z5740,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2612 u116 116),(R Z6998 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3808,(R (R Z7792 u52 52) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4262 u26 26) u90 90),Z155,Z155⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5187 u84 84) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z6178,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7188,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4554,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1203,(R (R Z5349 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2224,Z6744,Z2224,Z2224⟩,⟨Z3380,(R Z7446 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R Z5483 u109 109),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6897,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3661,(R (R Z7671 u52 52) u116 116),Z3661,Z3661⟩⟩,⟨⟨Z794,Z4984,Z794,Z794⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z7040,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3858,(R (R Z7838 u52 52) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1859 100),Z5799,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2828,Z7082,Z2828,Z2828⟩⟩,⟨⟨Z287,(R (R Z4290 u26 26) u90 90),Z287,Z287⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨Z2083,Z6450,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R (R Z7236 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z453,(R Z4659 u117 117),Z453,Z453⟩,⟨(R u121 Z1276 121),(R (R Z5383 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R (R Z6791 u52 52) u116 116),Z2252,Z2252⟩,⟨Z3452,(R Z7491 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z687,(R (R Z4872 u76 76) u117 117),Z687,Z687⟩,⟨Z1638,Z5623,Z1638,Z1638⟩,⟨(R Z2503 u128 128),Z6932,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3722,(R (R Z7728 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4034 u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5138 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5833 u109 109) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2876 u127 127),(R (R Z7116 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4325,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5285 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6666 u52 52) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R (R Z7276 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z509,(R (R Z4757 u76 76) u84 84),Z509,Z509⟩,⟨Z1376,(R (R Z5401 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2306,Z6835,Z2306,Z2306⟩,⟨Z3521,(R (R Z7555 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4908 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5717 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R (R Z6980 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,(R Z7755 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4149 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R Z5165 u84 84) u109 109),Z961,Z961⟩,⟨(R Z1971 u104 104),(R (R Z6022 u52 52) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7163 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4446,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R Z5322 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z6725,Z2194,Z2194⟩,⟨Z3341,(R Z7354 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z550,(R Z4782 u76 76),Z550,Z550⟩,⟨(R (R Z1445 u76 76) u84 84),Z5437,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2403,(R Z6874 u104 104),Z2403,Z2403⟩,⟨Z3619,Z7619,Z3619,Z3619⟩⟩,⟨⟨Z765,(R (R (R Z4944 u26 26) u90 90) u109 109),Z765,Z765⟩,⟨Z1743,(R Z5748 u117 117),Z1743,Z1743⟩,⟨(R Z2635 u52 52),(R (R Z7020 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3825,(R (R Z7817 u52 52) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4271 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1046,(R (R Z5195 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R (R Z6286 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7198,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4590 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1217,Z1217⟩,⟨Z2230,Z6750,Z2230,Z2230⟩,⟨Z3386,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z647 u109 109),(R Z4836 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u63 Z1572 63),Z5489,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2452 u127 127),Z6906,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3672,(R (R Z7685 u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z804,Z5012,Z804,Z804⟩,⟨Z1782,(R Z5775 u117 117),Z1782,Z1782⟩,⟨Z2735,Z7049,Z2735,Z2735⟩,⟨Z3862,(R (R (R Z7844 u52 52) u104 104) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5811 u117 117),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u63 Z2834 63),Z7087,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z291,(R (R (R Z4297 u26 26) u90 90) u117 117),Z291,Z291⟩,⟨Z1114,(R Z5264 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6518,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7246 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4702,Z484,Z484⟩,⟨Z1341,(R (R Z5387 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2261,Z6799,Z2261,Z2261⟩,⟨Z3491,Z7508,Z3491,Z3491⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5636,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2507,Z6940,Z2507,Z2507⟩,⟨Z3737,(R Z7737 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4049 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5143 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1928,Z5844,Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7130 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4338 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5289 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6694 u52 52) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7283 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4765 u76 76) u84 84),Z518,Z518⟩,⟨Z1386,(R (R Z5406 u26 26) u90 90),Z1386,Z1386⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6844 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,(R (R Z7564 u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4917 u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z5722,Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6987 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R (R Z7760 u28 28) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4190 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5169 u84 84) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,(R Z6082 u104 104),Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z7167,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,(R (R Z5341 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2207,Z6732,Z2207,Z2207⟩,⟨Z3355,Z7392,Z3355,Z3355⟩⟩,⟨⟨Z557,(R (R (R Z4789 u26 26) u76 76) u90 90),Z557,Z557⟩,⟨(R u93 Z1490 93),Z5461,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 Z2409 63),(R (R Z6879 u52 52) u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3635,(R (R Z7628 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z774,(R (R (R Z4948 u26 26) u90 90) u117 117),Z774,Z774⟩,⟨(R u100 Z1750 100),Z5756,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2655,(R (R Z7025 u52 52) u116 116),Z2655,Z2655⟩,⟨Z3829,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4276 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z6350,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7203,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4606 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1228,Z1228⟩,⟨Z2236,Z6757,Z2236,Z2236⟩,⟨Z3417,Z7464,Z3417,Z3417⟩⟩,⟨⟨(R u30 Z655 30),(R Z4857 u76 76),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1582 93),(R Z5604 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2461,(R Z6912 u104 104),Z2461,Z2461⟩,⟨Z3690,(R (R Z7692 u28 28) u104 104),Z3690,Z3690⟩⟩,⟨⟨Z808,Z5022,Z808,Z808⟩,⟨Z1791,Z5781,Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),Z7055,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,Z7850,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34393 ok34393)
