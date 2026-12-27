import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426187) (lf 891789696731185164) (lf 57349)) (node (lf 12013887651) (lf 94564040261676) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 7896125303430559924288) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 1103500666028621846) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605864921497911300) (lf 1117002667811340360) (lf 891797393312579610) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 112163071557696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 8265105227498765598796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 1103489671851704356) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 8486322014807327686684) (lf 882809992917844030) (lf 1812127763)) (node (lf 34638576115755) (lf 131956697071716) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1035951068054077536) (lf 16711885013) (lf 16711885013)) (node (lf 3309887) (lf 134703731900490) (lf 3309887) (lf 3309887))) (node (node (lf 711654513434574986) (lf 100061598367784) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853827) (lf 1080963973644107830) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219110) (lf 1103475376589717516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441009) (lf 7305577260705321746440) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597573) (lf 15436144742) (lf 7969885229540465754124) (lf 1597573)) (node (lf 30239321546787) (lf 918828890439909420) (lf 30239321546787) (lf 30239321546787)) (node (lf 13758980293) (lf 8855401031261475225664) (lf 13758980293) (lf 13758980293)) (node (lf 8121147447) (lf 134702523695130) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1035945571099918422) (lf 1507360) (lf 1155085)) (node (lf 62126769446953) (lf 125357748158536) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641470535) (lf 8412724220483030745172) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 1130507971215212582) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 8855301932278463594524) (lf 7969885257028256448574) (lf 117108525670547)) (node (lf 96114251527134608856825886) (lf 954863182198292534) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832738461) (lf 1103458883646619656) (lf 14832738461) (lf 14832738461)) (node (lf 3293515) (lf 16845881406) (lf 3293515) (lf 3293515))) (node (node (lf 121506572181645) (lf 954875276826345512) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 1117002666804314170) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177957) (lf 1130485979774369812) (lf 16175177957) (lf 16175177957)) (node (lf 3359103) (lf 6272631650169745866760) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 900819990092513334) (lf 882786895388737556) (lf 4630585349)) (node (lf 26940786663433) (lf 1035922480751755308) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101173961) (lf 8855473088855513284672) (lf 15101173961) (lf 15101173961)) (node (lf 25233924214) (lf 137999849668640) (lf 25233924214) (lf 25233924214))) (node (node (lf 7527046280383705464964) (lf 136348771008632) (lf 122056797306916) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 117661971955796) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1026938369496268886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 138001058709546) (lf 3293467) (lf 3293467))) (node (node (lf 14429708439) (lf 85770363420700) (lf 7969903275824812474438) (lf 14429708439)) (node (lf 12953567416) (lf 8412580088802280210486) (lf 12953567416) (lf 12953567416)) (node (lf 14967029918) (lf 1103478674856214536) (lf 14967029918) (lf 14967029918)) (node (lf 3440987) (lf 16443293766) (lf 3440987) (lf 3440987))) (node (node (lf 6375858207) (lf 1117019159478976552) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 117656200593466) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076833871) (lf 1130507970007253012) (lf 61030076833871) (lf 61030076833871)) (node (lf 1026906486007955484) (lf 891813890416492552) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 13221798021) (lf 9060728890) (lf 7305766419586253045782) (lf 13221798021)) (node (lf 26941055131685) (lf 131953610063926) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 9150548940839411433544) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 138003205521440) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187857) (lf 105563585773596) (lf 7010555475006696325162) (lf 1187857)) (node (lf 100617327796375) (lf 14362329174) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601495457864) (lf 117656200757334) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195179) (lf 1103490772168654896) (lf 3195179) (lf 3195179))) (node (node (lf 118757323341960) (lf 475176) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235375299) (lf 9150548930943806783542) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 16442785800) (lf 15369789603) (lf 15369789603)) (node (lf 3359079) (lf 1130534363252768862) (lf 3359079) (lf 3359079))) (node (node (lf 10625756967207516225552) (lf 126455380754476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512069) (lf 136347495776314) (lf 13490512069) (lf 13490512069)) (node (lf 132507192107185) (lf 1103472078725873686) (lf 132507192107185) (lf 132507192107185)) (node (lf 131950724382760) (lf 7010429357724455305228) (lf 131950724382760) (lf 131950724382760))))) (node (node (node (node (lf 548869) (lf 14227767307) (lf 7231871351402665394188) (lf 548869)) (node (lf 55528088969251) (lf 1080958476085575724) (lf 55528088969251) (lf 55528088969251)) (node (lf 99740291233317385855918090) (lf 9150503900445091135552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 16442900502) (lf 2056371) (lf 2056371))) (node (node (lf 13490004101) (lf 1117004867103031372) (lf 104463939911706) (lf 13490004101)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1026932873683042380) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 1130514568150859812) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 900805692213379100) (lf 1071961177267748926) (lf 14161191059)) (node (lf 483357) (lf 131956831289446) (lf 483357) (lf 483357)) (node (lf 9150593986187843240136) (lf 1035953267077333092) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3195205) (lf 134705074077790) (lf 3195205) (lf 3195205))) (node (node (lf 1286173) (lf 126450682773544) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 918839882200645690) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 134702523580428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 7305586267904576503816) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 16107233392) (lf 122055186694156) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 954857687458938924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832738501) (lf 105560230543424) (lf 14832738501) (lf 14832738501)) (node (lf 7986798679) (lf 1103490770692259866) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 7114276871) (lf 999917870841004064) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 136352864600136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511405016791359471638) (lf 8855464092651374805076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 1130512369261789222) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 9150485866255372320796) (lf 8191327250706466537534) (lf 117108525670533)) (node (lf 105565935550622) (lf 1026920777309962294) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701911) (lf 1103464381204840456) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375445) (lf 1130514570298343492) (lf 3375445) (lf 3375445))) (node (node (lf 990878240020267148) (lf 1026937269984591912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 112157300195386) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 137998641659924) (lf 15906676909) (lf 15906676909)) (node (lf 3473791) (lf 7231871349203642138632) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483200005) (lf 1035927978913873974) (lf 104463537258516) (lf 2483200005)) (node (lf 1333091880732491784) (lf 1080958477025542188) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15101173905) (lf 1080969472141819968) (lf 15101173905) (lf 15101173905)) (node (lf 136905708437720) (lf 138000520839200) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 253969) (lf 774704901707366428) (lf 12349390886) (lf 253969)) (node (lf 30239992635415) (lf 126458065109076) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1117010363385856086) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 1130514568553513002) (lf 3277089) (lf 3277089))) (node (node (lf 7896026205551422750854) (lf 1080949679992946716) (lf 118760544075846) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 864791192469504054) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 1103486371437723656) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3318163) (lf 1130522267282505802) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1117024657037197352) (lf 12819095703) (lf 12819095703)) (node (lf 1035937878814244998) (lf 136347495645242) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110620845065368920025317422) (lf 1130514567077117972) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 94567060045864) (lf 7453367386077380771848) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 188423) (lf 900825483422728203) (lf 7305793441184017317910) (lf 188423)) (node (lf 26941055082509) (lf 13690830906) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1008916276150272072) (lf 6107586579) (lf 6107586579)) (node (lf 3187075) (lf 2056224) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 117658213859356) (lf 108863060230186) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 868442) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1035951066443415642) (lf 14564384981) (lf 14564384981)) (node (lf 3326251) (lf 1103500667773452336) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 14227767336) (lf 1269787) (lf 1269787)) (node (lf 46734143692867) (lf 1035927976699183158) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3539303) (lf 5682227753418909384712) (lf 3539303) (lf 3539303))) (node (node (lf 2885984291) (lf 11543756844) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 136347898544186) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 1130496975025029142) (lf 974947) (lf 974947)) (node (lf 94564040146951) (lf 6051225687487578062860) (lf 94564040146951) (lf 94564040146951))))) (node (node (node (node (lf 286739) (lf 14362435670) (lf 93467883945996) (lf 286739)) (node (lf 125905692565637) (lf 8265006130714777223212) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 8265096213702441074752) (lf 112163810721930) (lf 112163810721930)) (node (lf 9224480056518695862450) (lf 134700509429786) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106507) (lf 1008922873824018516) (lf 118757591285786) (lf 106507)) (node (lf 7449468971) (lf 131954281152576) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 963886874530332756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 16845668388) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 1035913683047759900) (lf 13289062470) (lf 7748434236364146507923)) (node (lf 1564735) (lf 16643981418) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 1080990361923174502) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260743) (lf 138004682702958) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 1035933474257109032) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 1008911876090232890) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108012517094375590) (lf 1103490769752735756) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424633) (lf 6051225685288554807304) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 16643981323) (lf 7010456383720266088468) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1008900880974168108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480269) (lf 8412724209487914467392) (lf 15906480269) (lf 15906480269)) (node (lf 16712130775) (lf 1130522264061280282) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293082253) (lf 1035951068658057312) (lf 7231916400593078714404) (lf 95118293082253)) (node (lf 132503030833297) (lf 13690945612) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415303) (lf 8855473099850629562452) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227927) (lf 1130522264866586662) (lf 3227927) (lf 3227927))) (node (node (lf 10256777031044682629126) (lf 963856088204754972) (lf 7969885260326791331908) (lf 10256777031044682629126)) (node (lf 12819284126) (lf 1116992771199549494) (lf 12819284126) (lf 12819284126)) (node (lf 69825364451415) (lf 134699301470216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490133) (lf 16443277380) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 123151745499176) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 116554273030202) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826572574827) (lf 1130494775867523092) (lf 69826572574827) (lf 69826572574827)) (node (lf 116557292929035) (lf 6494019600652427411464) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 10000343173) (lf 105557411708935) (lf 7969885233938512265236) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 112162400469046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174882961) (lf 918844283602698312) (lf 16174882961) (lf 16174882961)) (node (lf 136905573990584) (lf 138001460477984) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647215) (lf 8412490002516081475612) (lf 7969885243834116915238) (lf 647215)) (node (lf 101717107957927) (lf 14228111444) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1008923971389489238) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 16443064362) (lf 3227943) (lf 3227943))) (node (node (lf 12416376969) (lf 963864884028997672) (lf 118760812511306) (lf 12416376969)) (node (lf 13356277955) (lf 900819988146356278) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 1103490769484300296) (lf 15101305049) (lf 15101305049)) (node (lf 3440993) (lf 1130534361910591562) (lf 3440993) (lf 3440993))) (node (node (lf 53328528793629) (lf 105564659515436) (lf 53328528793629) (lf 53328528793629)) (node (lf 1646665) (lf 123152416636986) (lf 1646665) (lf 1646665)) (node (lf 16108085478) (lf 16442884116) (lf 16108085478) (lf 16108085478)) (node (lf 109960223064104) (lf 111059801817096) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1237127) (lf 105560230330375) (lf 8191327228716233981974) (lf 1237127)) (node (lf 130303739125901) (lf 15033172026) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 1035937873914544200) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 1103475378200330276) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 126454307012636) (lf 855785096081817648) (lf 11879456909)) (node (lf 12953526455) (lf 125359358771296) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 126450951569498) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260721) (lf 16845766704) (lf 3260721) (lf 3260721))) (node (node (lf 50031738724379) (lf 15301640232) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 100064014581814) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1103466580496564236) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 7231754255613330292744) (lf 3457387) (lf 3457387))) (node (node (lf 3422904355) (lf 7896026213243641315372) (lf 3422904355) (lf 3422904355)) (node (lf 14564270217) (lf 900825484630753344) (lf 14564270217) (lf 14564270217)) (node (lf 1666396739890462770) (lf 138001058545686) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94567329153068) (lf 7231817308207136849932) (lf 94567329153068) (lf 94567329153068))))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 12349177868) (lf 1106053)) (node (lf 125355399856260) (lf 8265042159511796252716) (lf 125355399856260) (lf 125355399856260)) (node (lf 182524098199620) (lf 954868682575216704) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023543) (lf 1130494776270176282) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 1117009264881107028) (lf 882798990016725024) (lf 1155211)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9150548947436481200212) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 1130500274633703462) (lf 3162383) (lf 3162383))) (node (node (lf 10182981046450943836164) (lf 7379562406379015110684) (lf 14899675230) (lf 10182981046450943836164)) (node (lf 34638576148527) (lf 16644030584) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1117019159881777254) (lf 15101305037) (lf 15101305037)) (node (lf 3162443) (lf 1103500668712976446) (lf 3162443) (lf 3162443))) (node (node (lf 2214830093) (lf 918844280247222312) (lf 2214830093) (lf 2214830093)) (node (lf 125907840311429) (lf 1080969471201902650) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 1130525561656688652) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 891787497707929608) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 1032203) (lf 738671705165398036) (lf 1089541)) (node (lf 1035927981061849222) (lf 8486511174787770613804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1026926275271098432) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 1130534358689366042) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552835717) (lf 126453166194790) (lf 104464611000356) (lf 112711552835717)) (node (lf 131954281685136) (lf 13691076684) (lf 131954281685136) (lf 131954281685136)) (node (lf 122609976533143) (lf 116556689129556) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 16845684774) (lf 3162395) (lf 3162395))) (node (node (lf 10671546515) (lf 1035913683048022044) (lf 8191327254005001420868) (lf 10671546515)) (node (lf 4362477601) (lf 7822284278442500816950) (lf 4362477601) (lf 4362477601)) (node (lf 15034212566) (lf 1103473177297993736) (lf 15034212566) (lf 15034212566)) (node (lf 3227993) (lf 1103500669249847366) (lf 3227993) (lf 3227993))) (node (node (lf 4228112411) (lf 131948912263208) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821732469624815622) (lf 116556688949306) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897103) (lf 1130500273425743892) (lf 62129856897103) (lf 62129856897103)) (node (lf 864776894657298439) (lf 7453277314084833198088) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 11074117765) (lf 7114014727) (lf 10066591766) (lf 11074117765)) (node (lf 11544125578) (lf 123157516910646) (lf 11544125578) (lf 11544125578)) (node (lf 131955087179920) (lf 9150539933640156676168) (lf 131955087179920) (lf 131955087179920)) (node (lf 2007261) (lf 138001997414432) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 118758396592166) (lf 1302673)) (node (lf 135802505339063) (lf 126458199326806) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 1026938369899003990) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408169) (lf 1103486374122078256) (lf 3408169) (lf 3408169))) (node (node (lf 14563844233) (lf 94565113888808) (lf 130856380121176) (lf 14563844233)) (node (lf 13624729795) (lf 918834387998048310) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1103500665089097736) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 1103512765085892696) (lf 3424613) (lf 3424613))) (node (node (lf 10625612834976808796176) (lf 117659287601196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 126450951569466) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 1103466581167652886) (lf 1974385) (lf 1974385)) (node (lf 125353386082344) (lf 130851011411976) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 40134925950981) (lf 954873081225707592) (lf 747682203089240090) (lf 40134925950981)) (node (lf 130303739076749) (lf 16107044922) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1117002667207360584) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 134702523777060) (lf 3318163) (lf 3318163))) (node (node (lf 1450129) (lf 10470015004) (lf 7969885249331675054128) (lf 1450129)) (node (lf 136352328261814) (lf 136354475212896) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 8456585306) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522871) (lf 134703329247300) (lf 3522871) (lf 3522871))) (node (node (lf 85232590831888008332066826) (lf 16643981352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 1026920779055136822) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1103472078054785036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309935) (lf 76974940848136) (lf 3309935) (lf 3309935))) (node (node (lf 15235063971) (lf 8855256905078282829868) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 8855337980866691924032) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 1130511268676403222) (lf 2007251) (lf 2007251)) (node (lf 475147) (lf 747674506507845644) (lf 475147) (lf 475147)))))) (node (node (node (node (node (lf 90117) (lf 13422878792) (lf 972854491231813644) (lf 90117)) (node (lf 15235113123) (lf 1008900880973905964) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 8412634137495366893632) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 1130522263792844822) (lf 2023603) (lf 2023603))) (node (node (lf 9740205152082650513412) (lf 109960223506504) (lf 972862187813208090) (lf 9740205152082650513412)) (node (lf 1062946280693858444) (lf 116561118134336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522401300) (lf 9150548943038434689100) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3383707) (lf 1130511269615927332) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 819740901202378780) (lf 891817192172601406) (lf 10134659219)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 1080987063388291168) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 138002266783818) (lf 3350935) (lf 3350935))) (node (node (lf 86871888846986) (lf 100064014286888) (lf 86871888846986) (lf 86871888846986)) (node (lf 125907571876035) (lf 100064014712886) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238163494748198) (lf 1130496974353940492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457393) (lf 7969660047360073564168) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138823) (lf 15435874315) (lf 108861046964236) (lf 1138823)) (node (lf 30239724216359) (lf 7896161321232462676012) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738507) (lf 963875881829974080) (lf 14832738507) (lf 14832738507)) (node (lf 8523800679) (lf 138001058578458) (lf 8523800679) (lf 8523800679))) (node (node (lf 24740152582149) (lf 117656804900950) (lf 12751192096) (lf 24740152582149)) (node (lf 62125695639569) (lf 126457259802696) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 1103489671985922086) (lf 3326223) (lf 3326223))) (node (node (lf 10537312389) (lf 864776898818342940) (lf 8191246185913173721150) (lf 10537312389)) (node (lf 96114251527134608588390430) (lf 963870381587251254) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 1130534361105285182) (lf 3375437) (lf 3375437))) (node (node (lf 86321998758028) (lf 1026932871938015272) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670170696942895236) (lf 109959619084346) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177933) (lf 1103466581033435156) (lf 16175177933) (lf 16175177933)) (node (lf 3383707) (lf 7305649318299359805448) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 954863185621057590) (lf 891794094777696276) (lf 1409392645)) (node (lf 26940786647049) (lf 1080958476085968940) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174915785) (lf 1035933475868033088) (lf 16174915785) (lf 16174915785)) (node (lf 206716307161176) (lf 134701583253536) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046286980976582794) (lf 10469310492) (lf 130852890460196) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 14227816532) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 1035945568885227606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178785) (lf 1130507971483648042) (lf 3178785) (lf 3178785))) (node (node (lf 14429905047) (lf 1008892086894460956) (lf 8191264204709729747014) (lf 14429905047)) (node (lf 12953567408) (lf 8486367065097252634678) (lf 12953567408) (lf 12953567408)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3473755) (lf 16845946950) (lf 3473755) (lf 3473755))) (node (node (lf 10671579287) (lf 131948912394280) (lf 10671579287) (lf 10671579287)) (node (lf 127008023060679) (lf 123151745499194) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324303) (lf 1103489670777962516) (lf 69826438324303) (lf 69826438324303)) (node (lf 1035913685262712860) (lf 999900281473581064) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 7231862348606289805445) (lf 9329164346) (lf 7969849206241004863510) (lf 7231862348606289805445)) (node (lf 3288703019) (lf 12214845494) (lf 3288703019) (lf 3288703019)) (node (lf 6107603027) (lf 109958277054536) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 134705073340448) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1140957193) (lf 109961632350236) (lf 96768432144426) (lf 1140957193)) (node (lf 105015642742935) (lf 15033172058) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 1080981566769725526) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 1130512369932877872) (lf 3244331) (lf 3244331))) (node (node (lf 118759605059732) (lf 12885426216) (lf 118759605059732) (lf 118759605059732)) (node (lf 8338874188302428700867) (lf 963870384271835190) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 16845438984) (lf 15504007363) (lf 15504007363)) (node (lf 3408231) (lf 16443621486) (lf 3408231) (lf 3408231))) (node (node (lf 10625756967207516209168) (lf 11543593004) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 119310502125765) (lf 8456585274) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194289) (lf 1130493676490096662) (lf 16175194289) (lf 16175194289)) (node (lf 136348502523944) (lf 7305577262904345001996) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 286727) (lf 14228217940) (lf 7305658327697637818380) (lf 286727)) (node (lf 55528357437477) (lf 1116987273641410604) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 918839885556187200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 16845553686) (lf 1859795) (lf 1859795))) (node (node (lf 13490069641) (lf 963886877550231636) (lf 7305793443383040573466) (lf 13490069641)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1117004865827848268) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 1103500666968145956) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 918820090991296540) (lf 999906881764573252) (lf 10403111059)) (node (lf 532525) (lf 136354877866086) (lf 532525) (lf 532525)) (node (lf 52232909905995) (lf 1080989262411546724) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162439) (lf 138003608961118) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 7114014760) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 954868679756480570) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846534) (lf 138001058463756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 8191029983444245594120) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 16107044875) (lf 6051225691885624573972) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 963864884297777196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906480325) (lf 1080969471202115648) (lf 15906480325) (lf 15906480325)) (node (lf 7986798647) (lf 1130512368456482842) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 9329000538) (lf 14496235552) (lf 81000834017446539126980612)) (node (lf 91882494649641645491159056) (lf 13422805064) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748167) (lf 9150611997831264501844) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277077) (lf 1103492970520854566) (lf 3277077) (lf 3277077))) (node (node (lf 954848892909928580) (lf 7896161312436369653788) (lf 118760007204926) (lf 954848892909928580)) (node (lf 12886466742) (lf 1035927976698921014) (lf 12886466742) (lf 12886466742)) (node (lf 53332690001951) (lf 1130485978969063432) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391829) (lf 1103500669115629636) (lf 3391829) (lf 3391829))) (node (node (lf 120956816359564) (lf 1080980466318344232) (lf 120956816359564) (lf 120956816359564)) (node (lf 47833655337027) (lf 1117004865827602490) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906480301) (lf 1103472078591655956) (lf 15906480301) (lf 15906480301)) (node (lf 3506559) (lf 7305658325498614562824) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630683653) (lf 100064887128118) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 1400875) (lf 12214288438) (lf 1400875) (lf 1400875)) (node (lf 16174915729) (lf 1116998269160849472) (lf 16174915729) (lf 16174915729)) (node (lf 136905708437688) (lf 16443179040) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 385041) (lf 7527046286976412385308) (lf 104464745218086) (lf 385041)) (node (lf 34638307581975) (lf 14227947604) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 117656200626262) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227941) (lf 1103500667370799146) (lf 3227941) (lf 3227941))) (node (node (lf 10134659209) (lf 85770363551772) (lf 122059079008326) (lf 10134659209)) (node (lf 5033730115) (lf 7527172402059630149686) (lf 5033730115) (lf 5033730115)) (node (lf 193520556769312) (lf 1130507969201946632) (lf 193520556769312) (lf 193520556769312)) (node (lf 3342687) (lf 1130525565817438282) (lf 3342687) (lf 3342687))) (node (node (lf 14966579351) (lf 131949851967528) (lf 14966579351) (lf 14966579351)) (node (lf 8486466154191170060422) (lf 8456454202) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110621361578709332567638062) (lf 1103500665894404116) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 94560953106443) (lf 107761266884616) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 319495) (lf 918839882200645639) (lf 107762206408726) (lf 319495)) (node (lf 97318390292645) (lf 14227767354) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 134706147213344) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 10469720092) (lf 7969903260431649685546) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 16107044954) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 123152416637018) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178801) (lf 1130522265537675312) (lf 3178801) (lf 3178801))) (node (node (lf 50029859676187) (lf 14362001448) (lf 50029859676187) (lf 50029859676187)) (node (lf 55530236715075) (lf 100062672404534) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542276) (lf 1130484879725854732) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359083) (lf 630578716770140168) (lf 3359083) (lf 3359083))) (node (node (lf 2886000675) (lf 819749694074175532) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 7527172407557188288576) (lf 14564270277) (lf 14564270277)) (node (lf 974931) (lf 1103478675795738646) (lf 974931) (lf 974931)) (node (lf 1035922481624170540) (lf 6125012663782550487052) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 548883) (lf 1106010) (lf 7231916387398939181068) (lf 548883)) (node (lf 94569074278532) (lf 8486367059599694495788) (lf 94569074278532) (lf 94569074278532)) (node (lf 13624688778) (lf 8412670166292385923136) (lf 13624688778) (lf 13624688778)) (node (lf 2040053) (lf 137999044313114) (lf 2040053) (lf 2040053))) (node (node (lf 221195) (lf 1008922874092453972) (lf 882795691481792544) (lf 221195)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 8265105231896812109908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 1130534359360454692) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 85769020981276) (lf 972888582535184458) (lf 1220629)) (node (lf 35738356244535) (lf 1032298) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 1117019159479009382) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293511) (lf 1130511271360757822) (lf 3293511) (lf 3293511))) (node (node (lf 1946378261) (lf 105560230330408) (lf 1946378261) (lf 1946378261)) (node (lf 125907571875973) (lf 1026926274868150330) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720617126) (lf 1130512367516958732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3449251) (lf 6272586614173472079880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 16644137080) (lf 7231817312605183361044) (lf 1597587)) (node (lf 127005875298467) (lf 1035922479141044268) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 8855446067257749012544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130743) (lf 1130525562596212762) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 1117015861950873696) (lf 96768029491236) (lf 112710479126669)) (node (lf 132504104607889) (lf 123158993305676) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441649815) (lf 1035944470984310868) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 1103503965637296166) (lf 3277079) (lf 3277079))) (node (node (lf 10256777044239291965458) (lf 8265105201110486532124) (lf 108864805060676) (lf 10256777044239291965458)) (node (lf 1581121) (lf 100064014319670) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 137997836353544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359063) (lf 16845930564) (lf 3359063) (lf 3359063))) (node (node (lf 4228128799) (lf 125351037190184) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 1008922871206674490) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929871) (lf 1103475377126588436) (lf 62129856929871) (lf 62129856929871)) (node (lf 10469212167) (lf 7453250292487068925960) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 11074084997) (lf 105557411708939) (lf 108861583835156) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 116560447045686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079569) (lf 7896161336625625464904) (lf 16175079569) (lf 16175079569)) (node (lf 2056429) (lf 134703328296992) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 8486276978811053899804) (lf 108862791794726) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 14362034262) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 8855446079352376918102) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 16845717546) (lf 3260711) (lf 3260711))) (node (node (lf 14563860617) (lf 94564040146984) (lf 122059347443786) (lf 14563860617)) (node (lf 13624713411) (lf 9150485880549023481910) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095064) (lf 1130512367248523272) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490145) (lf 1130525566756962392) (lf 3490145) (lf 3490145))) (node (node (lf 53328528777233) (lf 109962706092076) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166964805) (lf 1117015860944044090) (lf 48933166964805) (lf 48933166964805)) (node (lf 1966319) (lf 16845537300) (lf 1966319) (lf 1966319)) (node (lf 116557292929064) (lf 8191327221019652587528) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1368199) (lf 1116998270033264704) (lf 118757322850326) (lf 1368199)) (node (lf 97318390243469) (lf 15301640250) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1080973869248757832) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 1130496975964553252) (lf 3260675) (lf 3260675))) (node (node (lf 1187981) (lf 10469851164) (lf 12349472816) (lf 1187981)) (node (lf 136902151184567) (lf 126458870415456) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384969) (lf 1080990361923141722) (lf 14564384969) (lf 14564384969)) (node (lf 3309873) (lf 1130534360165761072) (lf 3309873) (lf 3309873))) (node (node (lf 50031738740763) (lf 15435874344) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 8412724203990356328502) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260036) (lf 1130488178260787212) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162479) (lf 7305541231908302716936) (lf 3162479) (lf 3162479))) (node (node (lf 11208532131) (lf 8264961094718503436332) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 8265042170506912530496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 1103486372377247766) (lf 2023669) (lf 2023669)) (node (lf 12214919222) (lf 7305604284502109274124) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 104463000387596) (lf 1138821)) (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524098199564) (lf 8265105220901695832128) (lf 182524098199564) (lf 182524098199564)) (node (lf 8523817079) (lf 1130496975293464602) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 117656804606038) (lf 11408850976) (lf 1269899)) (node (lf 35737416605737) (lf 117661166649416) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 1035944469373599828) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 134702523793446) (lf 3211535) (lf 3211535))) (node (node (lf 1243039678052057092) (lf 7822284264148849655836) (lf 15973417070) (lf 1243039678052057092)) (node (lf 69823216705591) (lf 864791188308705334) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 1117024657037197418) (lf 15101304989) (lf 15101304989)) (node (lf 3195211) (lf 1130522266477199422) (lf 3195211) (lf 3195211))) (node (node (lf 1946329101) (lf 954873077803057192) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182341) (lf 1116998268757737530) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 16442818572) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 909801896485847048) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 100059450884103) (lf 747678904554356756) (lf 872488965)) (node (lf 126456052375686) (lf 1008900882987483180) (lf 126456052375686) (lf 126456052375686)) (node (lf 6375989319) (lf 8855464081656258527296) (lf 6375989319) (lf 6375989319)) (node (lf 1117028512710705334) (lf 134701180551200) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 112711552966797) (lf 1080990363735162982) (lf 107763145932836) (lf 112711552966797)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 9150666041026793046100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 1130534359494672422) (lf 3195163) (lf 3195163))) (node (node (lf 12282159251) (lf 85769021243420) (lf 118760409858116) (lf 12282159251)) (node (lf 106115691389105) (lf 7896071254737473241142) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269340830) (lf 1130494775062216712) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342681) (lf 1130522267014070342) (lf 3342681) (lf 3342681))) (node (node (lf 6375596059) (lf 136347495645224) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 1008923970718318650) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574799) (lf 134702523645972) (lf 69826572574799) (lf 69826572574799)) (node (lf 954848891969896476) (lf 96766150443016) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 13221601413) (lf 9060565050) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 94569476931722) (lf 125356540198966) (lf 94569476931722) (lf 94569476931722)) (node (lf 131956429389968) (lf 954873080621727816) (lf 131956429389968) (lf 131956429389968)) (node (lf 1941725) (lf 134703730999328) (lf 1941725) (lf 1941725))) (node (node (lf 1302667) (lf 774704906270769180) (lf 122056931524646) (lf 1302667)) (node (lf 101717107859607) (lf 14362165334) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 8855464093750886432854) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457321) (lf 1130507971886301232) (lf 3457321) (lf 3457321))) (node (node (lf 14564139157) (lf 1116987273641295912) (lf 130856782774366) (lf 14564139157)) (node (lf 14161600707) (lf 9150539923744552026166) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1130522262853320712) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 1130534362850115672) (lf 3457381) (lf 3457381))) (node (node (lf 10625756950164884652048) (lf 11543461932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1477229061188665412) (lf 1080990361923141690) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 24696987758) (lf 1130488178931875862) (lf 24696987758) (lf 24696987758)) (node (lf 126452897726504) (lf 6051198665889813790732) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 40134926016521) (lf 1008916276754251848) (lf 101165404782618) (lf 40134926016521)) (node (lf 792728653582860428) (lf 16643981370) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522516036) (lf 7896161338824648720460) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 138001058660388) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 819740897981153308) (lf 108863462883376) (lf 1204243)) (node (lf 4228341803) (lf 15033417824) (lf 4228341803) (lf 4228341803)) (node (lf 15101272277) (lf 131949851967578) (lf 15101272277) (lf 15101272277)) (node (lf 3162431) (lf 138001864130628) (lf 3162431) (lf 3162431))) (node (node (lf 85232590957989897477251082) (lf 1032232) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505150469) (lf 1035927976967716918) (lf 55530505150469) (lf 55530505150469)) (node (lf 1099008066820014244) (lf 1130493675819008012) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342703) (lf 5682263782215928414216) (lf 3342703) (lf 3342703))) (node (node (lf 11476983971) (lf 819749698637578284) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 9150485886046581620800) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 1103490770423824406) (lf 2007219) (lf 2007219)) (node (lf 1138746) (lf 101164465258508) (lf 1138746) (lf 1138746)))))) (node (node (node (node (node (lf 155653) (lf 13422362635) (lf 9395503116) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035922479140782124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 918839884214009920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 1103503964563554326) (lf 2056419) (lf 2056419))) (node (node (lf 9740205152083120300038) (lf 954875280248963148) (lf 972878684917268506) (lf 9740205152083120300038)) (node (lf 3288719403) (lf 117660629778496) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 9150593979034708475980) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 1103490771363348516) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 819740902544556060) (lf 999903583229689918) (lf 10403094675)) (node (lf 532539) (lf 15301853284) (lf 532539) (lf 532539)) (node (lf 16711950553) (lf 1117015861346893920) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 134704671424600) (lf 3547567) (lf 3547567))) (node (node (lf 85772310036618) (lf 105557411708968) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289283) (lf 1116992771602710582) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1103478675124649996) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 81372987424776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 1106026) (lf 8191327223218675843084) (lf 1204359)) (node (lf 56628540153895) (lf 8265096202707324796972) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980237) (lf 1008911876090445888) (lf 13758980237) (lf 13758980237)) (node (lf 8523800663) (lf 1130507970409906202) (lf 8523800663) (lf 8523800663))) (node (node (lf 42334217805837) (lf 126452897726554) (lf 13153894432) (lf 42334217805837)) (node (lf 91880723694654925561987088) (lf 13422641224) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 9150593983432754987092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 1130511269750145062) (lf 3178773) (lf 3178773))) (node (node (lf 14295474325) (lf 7822320292945868685340) (lf 108864402407486) (lf 14295474325)) (node (lf 96114251522628260181950494) (lf 100061598400566) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 1103463281693196296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 1103490773510832196) (lf 3391821) (lf 3391821))) (node (node (lf 120956816408724) (lf 1080976068271767592) (lf 120956816408724) (lf 120956816408724)) (node (lf 8412670172895966150788) (lf 112156226453562) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177901) (lf 1130488178797658132) (lf 16175177901) (lf 16175177901)) (node (lf 3408255) (lf 7453223270889304653832) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 963870384875814966) (lf 972858889278324756) (lf 2483134469)) (node (lf 1333091880732508196) (lf 1116987273641803820) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13758963857) (lf 1080969471202246720) (lf 13758963857) (lf 13758963857)) (node (lf 25233924184) (lf 138000118136864) (lf 25233924184) (lf 25233924184))) (node (node (lf 7527046286980775231620) (lf 1116978477548240924) (lf 93469628776486) (lf 7527046286980775231620)) (node (lf 100067571941522) (lf 123159530176596) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798001593970114710) (lf 117654858448982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211553) (lf 1130511270018580522) (lf 3211553) (lf 3211553))) (node (node (lf 118209782145171) (lf 1035913683316555804) (lf 111063962566726) (lf 118209782145171)) (node (lf 12953518256) (lf 864791191127326774) (lf 12953518256) (lf 12953518256)) (node (lf 53332690018337) (lf 134702523547656) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490139) (lf 1130534361642156102) (lf 3490139) (lf 3490139))) (node (node (lf 12819095707) (lf 136347495776296) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 126450683035706) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324271) (lf 1103490770289606676) (lf 69826438324271) (lf 69826438324271)) (node (lf 1116978478555529244) (lf 12349145096) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1105927) (lf 900825483422728199) (lf 8191210135125922136086) (lf 1105927)) (node (lf 26941055131661) (lf 12885426234) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 1008916274808094792) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884563509310) (lf 138003608223776) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731789) (lf 112160655638556) (lf 12349423658) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 15301640282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 1117010363788755030) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260715) (lf 1103492971191943216) (lf 3260715) (lf 3260715))) (node (node (lf 118759605059720) (lf 13422362664) (lf 118759605059720) (lf 118759605059720)) (node (lf 1613893) (lf 1008906378532306998) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1103512759717183496) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 16846274670) (lf 3424615) (lf 3424615))) (node (node (lf 1335331) (lf 131952938975276) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1117024657037197370) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177905) (lf 1103473178237517846) (lf 16175177905) (lf 16175177905)) (node (lf 136348770959400) (lf 7969660049559096819724) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 548871) (lf 14362402902) (lf 91268860657676) (lf 548871)) (node (lf 10773348923200854310916) (lf 94566456180780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112163810721930) (lf 7896161332227578953792) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859763) (lf 1103512760656707606) (lf 1859763) (lf 1859763))) (node (node (lf 900799099506311300) (lf 963886874261880843) (lf 7969903251635556663322) (lf 900799099506311300)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 9150666036628746534988) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 1130525563267301412) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 954848888547131420) (lf 13154844740) (lf 14161207443)) (node (lf 532509) (lf 15436071014) (lf 532509) (lf 532509)) (node (lf 52232909840411) (lf 125352782151780) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 2007224) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 131948912001064) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 963875879145439290) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 1130507969470382092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 82472499068936) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 16107266160) (lf 6125012668180596998164) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8265105209906579554348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931085) (lf 1116998268757950528) (lf 13758931085) (lf 13758931085)) (node (lf 7986667575) (lf 1130514567479771162) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098442) (lf 9060728922) (lf 91270471270436) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 116561923440716) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881991) (lf 1026937271729553492) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162391) (lf 1130514568285077542) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 8412670146501176623132) (lf 122058542137406) (lf 1237015)) (node (lf 12886466718) (lf 100062672142390) (lf 12886466718) (lf 12886466718)) (node (lf 69825498701903) (lf 1103466580228128776) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424597) (lf 1130522266879852612) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 117653784674344) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 112158642372666) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 1130493676355878932) (lf 1957999) (lf 1957999)) (node (lf 85770966892555) (lf 7453232278088559411208) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 4630814725) (lf 1080963975456096310) (lf 7969876226739257507860) (lf 4630814725)) (node (lf 58827026571307) (lf 105565330604086) (lf 58827026571307) (lf 58827026571307)) (node (lf 16175079625) (lf 918844282260521032) (lf 16175079625) (lf 16175079625)) (node (lf 1121531563521802424) (lf 16845832224) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385055) (lf 7822194192156302082076) (lf 8191237165519779430438) (lf 385055)) (node (lf 11437512784544503578662) (lf 131955623329876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 8412724221582542372950) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 1130522265135022122) (lf 3162407) (lf 3162407))) (node (node (lf 12416376981) (lf 11543085096) (lf 8781650087062056714310) (lf 12416376981)) (node (lf 5033746499) (lf 900819987072614454) (lf 5033746499) (lf 5033746499)) (node (lf 15101321437) (lf 1103489669972656136) (lf 15101321437) (lf 15101321437)) (node (lf 3375457) (lf 16443326538) (lf 3375457) (lf 3375457))) (node (node (lf 14966841503) (lf 100067101294636) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575462789254) (lf 1026943867054456890) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 110621361578709332299202606) (lf 1103503964429336596) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1105960) (lf 8191246156226359771144) (lf 1105960) (lf 1105960)))) (node (node (node (lf 581639) (lf 918839882200645643) (lf 7969885235038023893014) (lf 581639)) (node (lf 97318390292621) (lf 14362001466) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1035937872572366920) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 138004682096672) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 123155772080156) (lf 118758665027626) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 16643981402) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 1035953265466703962) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211569) (lf 1130525564072607792) (lf 3211569) (lf 3211569))) (node (node (lf 32437539397651) (lf 737320) (lf 32437539397651) (lf 32437539397651)) (node (lf 55530505150531) (lf 1080963973643976758) (lf 55530505150531) (lf 55530505150531)) (node (lf 195719848542244) (lf 1103464381473275916) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391851) (lf 6124949611188743929864) (lf 3391851) (lf 3391851))) (node (node (lf 3422871587) (lf 7527091331768779194412) (lf 3422871587) (lf 3422871587)) (node (lf 13490495625) (lf 7822320312737077985344) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 1130500273559961622) (lf 811091) (lf 811091)) (node (lf 94567328989228) (lf 828747003226963980) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 548899) (lf 737291) (lf 96766418878476) (lf 548899)) (node (lf 125355869642914) (lf 864785693569187884) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 1130493676758532122) (lf 2007269) (lf 2007269))) (node (node (lf 352267) (lf 1026937272333533268) (lf 11006148640) (lf 352267)) (node (lf 7449468967) (lf 12885934144) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 8412679184486756958292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 1103475378334548006) (lf 3244301) (lf 3244301))) (node (node (lf 46731190509587) (lf 1080949679992553500) (lf 13557497930) (lf 46731190509587)) (node (lf 69823350956091) (lf 136355548954736) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558295504352788506) (lf 126452293779558) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 1130512370872401982) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 1080969471201902632) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 1035933474257109050) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1130514566540247052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 747672307484590088) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 1032199) (lf 7305604288900155785236) (lf 1597603)) (node (lf 100066766635142) (lf 94565114265644) (lf 100066766635142) (lf 100066766635142)) (node (lf 5302214727) (lf 9150593972437638709312) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 16442933274) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049477) (lf 1117015860944044043) (lf 882806693040783396) (lf 95118293049477)) (node (lf 105564995944592) (lf 125358016593996) (lf 105564995944592) (lf 105564995944592)) (node (lf 122609976631495) (lf 1080980466318524500) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 1130525563401519142) (lf 3293463) (lf 3293463))) (node (node (lf 10256777044239291965446) (lf 963856090620674076) (lf 7969903274725300846660) (lf 10256777044239291965446)) (node (lf 4362592289) (lf 7379562420672666271798) (lf 4362592289) (lf 4362592289)) (node (lf 105785658223678075989245982) (lf 1103472077786349576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424599) (lf 1130534361507938372) (lf 3424599) (lf 3424599))) (node (node (lf 6375612447) (lf 126450683035688) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1035944469373550650) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 1130496974890811412) (lf 62129856929839) (lf 62129856929839)) (node (lf 10470088732) (lf 93467615510536) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 13221568645) (lf 9328869434) (lf 118757188632596) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 117659958689846) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 131956429390024) (lf 8265096218100487585864) (lf 131956429390024) (lf 131956429390024)) (node (lf 2056413) (lf 138001863180320) (lf 2056413) (lf 2056413))) (node (node (lf 1187979) (lf 774704904928591900) (lf 111061815083046) (lf 1187979)) (node (lf 105015777091751) (lf 123159664394326) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 9150593984532266614870) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 1130534359763107882) (lf 3309863) (lf 3309863))) (node (node (lf 14564139159) (lf 1008900880973791272) (lf 130855440597066) (lf 14564139159)) (node (lf 14161584323) (lf 900819989488533558) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1103492968507588616) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 16443441240) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 112161729380396) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 123153758814266) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108085478) (lf 1103512760522489876) (lf 16108085478) (lf 16108085478)) (node (lf 117656804573224) (lf 118756383326216) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 1630343) (lf 105561572507659) (lf 122055857782806) (lf 1630343)) (node (lf 130304007577765) (lf 15435874362) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 109959619362888) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 1103478676735262756) (lf 3285391) (lf 3285391))) (node (node (lf 11879456905) (lf 131951865233436) (lf 7453367408067613327408) (lf 11879456905)) (node (lf 16711622839) (lf 15033253984) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 126452293746778) (lf 16711885015) (lf 16711885015)) (node (lf 3359031) (lf 134702926594110) (lf 3359031) (lf 3359031))) (node (node (lf 50031738707987) (lf 868392) (lf 50031738707987) (lf 50031738707987)) (node (lf 42336097181701) (lf 9150593966940080570422) (lf 42336097181701) (lf 42336097181701)) (node (lf 1099008066820260004) (lf 134699569905676) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244399) (lf 7453115184498247565320) (lf 3244399) (lf 3244399))) (node (node (lf 11476967587) (lf 8486322023603420708908) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8412616123096857378880) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1130507970141470742) (lf 2056437) (lf 2056437)) (node (lf 12214951990) (lf 7969687071156861091852) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 1204357) (lf 15301640199) (lf 7305793435686459179020) (lf 1204357)) (node (lf 125355869642884) (lf 8486421102795223040044) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495237412451287052) (lf 8412679173491640680512) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 1103478676064174106) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400971) (lf 1008923973335646294) (lf 882802288551657504) (lf 1400971)) (node (lf 62125695672361) (lf 13422510152) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 116555346821204) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 138001058676774) (lf 3244303) (lf 3244303))) (node (node (lf 10537312403) (lf 864776896402423836) (lf 7305793463174249873470) (lf 10537312403)) (node (lf 69823216672815) (lf 900819985864540214) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 136347898544234) (lf 14832804045) (lf 14832804045)) (node (lf 3244363) (lf 1130525565012131902) (lf 3244363) (lf 3244363))) (node (node (lf 86322065875085) (lf 1026930672914726952) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 105561572507706) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545428901930) (lf 16845471756) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 999873890375434248) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 100064886734902) (lf 101165002129428) (lf 1409359877)) (node (lf 26940786663461) (lf 1035922479409578028) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1026926276613275712) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 137999715434528) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 126452897923174) (lf 8191327236412815376420) (lf 6346382602072256233604)) (node (lf 3691405347) (lf 136353133035596) (lf 3691405347) (lf 3691405347)) (node (lf 8191327264458147414166) (lf 1080980467258097748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 1103478677137915946) (lf 3244315) (lf 3244315))) (node (node (lf 14429642899) (lf 1080949679992815644) (lf 122058944790596) (lf 14429642899)) (node (lf 106115624272048) (lf 864791190053584950) (lf 106115624272048) (lf 106115624272048)) (node (lf 15034212510) (lf 1103475376321282056) (lf 15034212510) (lf 15034212510)) (node (lf 3359067) (lf 1103503967784779846) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 8456454184) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 117654858416186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574767) (lf 138001058529300) (lf 69826572574767) (lf 69826572574767)) (node (lf 963856091224653852) (lf 855785093397463048) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 11074183301) (lf 9329000506) (lf 7305703369191469744150) (lf 11074183301)) (node (lf 11476942986) (lf 126456051843126) (lf 11476942986) (lf 11476942986)) (node (lf 131956429357200) (lf 8265105225299742343240) (lf 131956429357200) (lf 131956429357200)) (node (lf 137455329968348) (lf 138002265882656) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302663) (lf 100066027552796) (lf 8781650069469870669862) (lf 1302663)) (node (lf 135802102669479) (lf 131955757547606) (lf 135802102669479) (lf 135802102669479)) (node (lf 103972048137830297584173128) (lf 1026938371241181270) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3522857) (lf 1103489672657010736) (lf 3522857) (lf 3522857))) (node (node (lf 14564139145) (lf 94566456066088) (lf 14564139145) (lf 14564139145)) (node (lf 15235342531) (lf 954863185017077814) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1103503963624030216) (lf 15504023779) (lf 15504023779)) (node (lf 3506533) (lf 16443490398) (lf 3506533) (lf 3506533))) (node (node (lf 10625756967207516225564) (lf 123156845821996) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1477229061188665352) (lf 126452293746746) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 202317723713584) (lf 134700240994326) (lf 202317723713584) (lf 202317723713584)) (node (lf 126453166161960) (lf 6124985642184786214924) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 9740061023700435124228) (lf 1026930675263766600) (lf 855768595756744730) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 1032250) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522515988) (lf 8265096220299510841420) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3482023) (lf 1103486373316771876) (lf 3482023) (lf 3482023))) (node (node (lf 1543675923) (lf 7084369465202851627036) (lf 8191327243009885143088) (lf 1543675923)) (node (lf 4228341787) (lf 126459138850916) (lf 4228341787) (lf 4228341787)) (node (lf 136903762026697) (lf 136347898544218) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244351) (lf 134703463465030) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897410068490) (lf 100059450884136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 8855473083357955145782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1103473177566429196) (lf 1892455) (lf 1892455)) (node (lf 3375473) (lf 666607513789169672) (lf 3375473) (lf 3375473))) (node (node (lf 12013854883) (lf 864785690750566444) (lf 12013854883) (lf 12013854883)) (node (lf 58829040083011) (lf 900825487046672448) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056439) (lf 1130512368188047382) (lf 2056439) (lf 2056439)) (node (lf 12885426183) (lf 855760899175350284) (lf 12885426183) (lf 12885426183)))))) (node (node (node (node (node (lf 286725) (lf 13691347020) (lf 90169349013516) (lf 286725)) (node (lf 1351717) (lf 94565114003500) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 8855355995265201438784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 1130525562327777302) (lf 2056403) (lf 2056403))) (node (node (lf 9731907717) (lf 1026932874287022156) (lf 12349292570) (lf 9731907717)) (node (lf 3288719399) (lf 12885639232) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 9150611993433217990732) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 1130512369127571492) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 864776894657544220) (lf 12752191550) (lf 12013707411)) (node (lf 483373) (lf 15435907174) (lf 483373) (lf 483373)) (node (lf 16711885001) (lf 8855473108646722584676) (lf 16711885001) (lf 16711885001)) (node (lf 3178821) (lf 138003206307928) (lf 3178821) (lf 3178821))) (node (node (lf 86871821664394) (lf 6040272936) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 900825483422728250) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1130500272888872972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 6051207670890045292552) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 1138794) (lf 118756651761676) (lf 1335431)) (node (lf 30239724199971) (lf 8486457131592242069548) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 1026926274868363328) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 1130511268944838682) (lf 8523800631) (lf 8523800631))) (node (node (lf 80999653353768227677749252) (lf 126453166162010) (lf 13288128544) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 131954818023496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 1008922873220038740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 1103490771497566246) (lf 3195157) (lf 3195157))) (node (node (lf 14295408773) (lf 900805693421453340) (lf 111063425695806) (lf 14295408773)) (node (lf 106115691372703) (lf 1008906378532044854) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701915) (lf 1130484879457419272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457357) (lf 1130512371275055172) (lf 3457357) (lf 3457357))) (node (node (lf 120956816408716) (lf 1117004865827602472) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172896167501956) (lf 1035940071326974010) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676941) (lf 134700106776596) (lf 15906676941) (lf 15906676941)) (node (lf 3441023) (lf 90169080578056) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 1008906381149601846) (lf 12349243412) (lf 4630618117)) (node (lf 1333088032240467976) (lf 94566456573996) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16175079629) (lf 105561572851776) (lf 16175079629) (lf 16175079629)) (node (lf 136905775325369) (lf 134701985955872) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 139271) (lf 94568469331996) (lf 96768163708966) (lf 139271)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1080981565830021206) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 1130512369530224682) (lf 3244321) (lf 3244321))) (node (node (lf 118209782210711) (lf 1035913684658733084) (lf 8781560015069509140550) (lf 118209782210711)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 193520556818520) (lf 138001058430984) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277151) (lf 1103500669518282826) (lf 3277151) (lf 3277151))) (node (node (lf 14966579355) (lf 8456585256) (lf 14966579355) (lf 14966579355)) (node (lf 963880284776317062) (lf 7114276922) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 69826438291535) (lf 1130512368053829652) (lf 69826438291535) (lf 69826438291535)) (node (lf 94560953106439) (lf 104462731952136) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 73735) (lf 900825487650652224) (lf 104463671476246) (lf 73735)) (node (lf 24741897609229) (lf 13422362682) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9150593976835685220424) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 2007072) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 116558702215196) (lf 107763548586026) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 15435874394) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 1026943867054456922) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309867) (lf 1130514568956166192) (lf 3309867) (lf 3309867))) (node (node (lf 118759605043336) (lf 13690830888) (lf 118759605043336) (lf 118759605043336)) (node (lf 42336097181763) (lf 1026920777310224438) (lf 42336097181763) (lf 42336097181763)) (node (lf 1035953273856082082) (lf 1130534357481406472) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 5460866824533992112136) (lf 3457383) (lf 3457383))) (node (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 131949851967546) (lf 14564270279) (lf 14564270279)) (node (lf 132507124990128) (lf 1130494776001740822) (lf 132507124990128) (lf 132507124990128)) (node (lf 11543863340) (lf 81373255860236) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 286731) (lf 14362001419) (lf 7453250294686092181516) (lf 286731)) (node (lf 125905692565667) (lf 864785692495446060) (lf 125905692565667) (lf 125905692565667)) (node (lf 13691871370) (lf 954868680159297600) (lf 13691871370) (lf 13691871370)) (node (lf 1728691) (lf 1130534358420930582) (lf 1728691) (lf 1728691))) (node (node (lf 1138699) (lf 963886877818667092) (lf 8191327230915257237530) (lf 1138699)) (node (lf 4228243499) (lf 12885770304) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1117004866230616140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 16443015204) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 85767947239452) (lf 999907981276201030) (lf 14161240211)) (node (lf 368669) (lf 16107044970) (lf 368669) (lf 368669)) (node (lf 1558297154224275530) (lf 1080989263351119972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 2056376) (lf 3227975) (lf 3227975))) (node (node (lf 2214830107) (lf 8456192040) (lf 2214830107) (lf 2214830107)) (node (lf 125908377215173) (lf 105559156588602) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071983720075411622) (lf 1130511268005314572) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408249) (lf 693629111553441800) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 16644104312) (lf 828747003763834900) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 963864886713696300) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832738445) (lf 105561572720704) (lf 14832738445) (lf 14832738445)) (node (lf 16712130791) (lf 1103500666297057306) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136196747268) (lf 9329164378) (lf 93469494558756) (lf 81000834017453136196747268)) (node (lf 132504104607917) (lf 117661435084876) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881943) (lf 1035944469642133588) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211543) (lf 1103500667102363686) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856606773254) (lf 8486457122796149047324) (lf 130854635290686) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 1080963973643714614) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701855) (lf 1130488177992351752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473749) (lf 1130525565414785092) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 1117010363385823272) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 963886874261880890) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929895) (lf 1103473178103300116) (lf 62129856929895) (lf 62129856929895)) (node (lf 112159246352395) (lf 91268592222216) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 9463472261) (lf 100064618856502) (lf 107762072190996) (lf 9463472261)) (node (lf 58827831877675) (lf 109963377180726) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101141137) (lf 9150503904843137646664) (lf 15101141137) (lf 15101141137)) (node (lf 1121531563521802424) (lf 134702925594656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 774704903854850076) (lf 107763280150566) (lf 647199)) (node (lf 11437512784544503578646) (lf 136353669906516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 8486511197877514797142) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 1130525563669954602) (lf 3211559) (lf 3211559))) (node (node (lf 14563860629) (lf 954857684640038952) (lf 130855172161606) (lf 14563860629)) (node (lf 5570617411) (lf 8265042165009354391606) (lf 5570617411) (lf 5570617411)) (node (lf 15101321433) (lf 1130511267736879112) (lf 15101321433) (lf 15101321433)) (node (lf 3408225) (lf 16845979722) (lf 3408225) (lf 3408225))) (node (node (lf 999903581552459926) (lf 11543199788) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575395639430) (lf 1035951066443415610) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108085478) (lf 1130525562193559572) (lf 16108085478) (lf 16108085478)) (node (lf 1138728) (lf 108860778528776) (lf 1138728) (lf 1138728)))) (node (node (node (lf 1122439) (lf 1035933476472012864) (lf 108861718052886) (lf 1122439)) (node (lf 95119232770189) (lf 737338) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 8855473093253559795784) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 1130494776941264932) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 125354795368476) (lf 122057199960106) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1032282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 125352782102618) (lf 15101272279) (lf 15101272279)) (node (lf 3244337) (lf 16443113520) (lf 3244337) (lf 3244337))) (node (node (lf 50029725442067) (lf 15033172008) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042021443) (lf 1116992771199811638) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848296484) (lf 1130485979237498892) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441003) (lf 6493884492663606050824) (lf 3441003) (lf 3441003))) (node (node (lf 6644097059) (lf 7822239236948668891180) (lf 6644097059) (lf 6644097059)) (node (lf 119310502109321) (lf 7896107289032050409536) (lf 119310502109321) (lf 119310502109321)) (node (lf 811059) (lf 134702523662358) (lf 811059) (lf 811059)) (node (lf 1116987274916986924) (lf 7010456379322219577356) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138778) (lf 882806691430170636) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 7527172396562072010796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 9150539929242110165056) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 1103473178505953306) (lf 2007253) (lf 2007253))) (node (node (lf 614411) (lf 1035944471588290644) (lf 11140382752) (lf 614411)) (node (lf 7449600047) (lf 112163608428616) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 8855401042256591503444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 1130496976098770982) (lf 3260685) (lf 3260685))) (node (node (lf 1243008891726479364) (lf 85770363158556) (lf 14497022040) (lf 1243008891726479364)) (node (lf 69823350956087) (lf 16107159664) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 9150666050922397696102) (lf 15101305045) (lf 15101305045)) (node (lf 3457353) (lf 1130514569895690302) (lf 3457353) (lf 3457353))) (node (node (lf 2214830101) (lf 105561572507688) (lf 2214830101) (lf 2214830101)) (node (lf 117111747289221) (lf 105560230330426) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 1103500665357533196) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 882780298318970888) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 1106046) (lf 7969687075554907602964) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 94566456442924) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 1008911878103760960) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 16845586458) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 123154363039840) (lf 12349374500) (lf 112710479093893)) (node (lf 131953275011216) (lf 126457528238156) (lf 131953275011216) (lf 131953275011216)) (node (lf 135804653068487) (lf 1117009263874359380) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326231) (lf 16443031590) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546408279781031942) (lf 1008892084881145884) (lf 111063828348996) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 7527136373262611120182) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162911) (lf 1130493675550572552) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178841) (lf 1130514570432561222) (lf 3178841) (lf 3178841))) (node (node (lf 2080595991) (lf 7114276904) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1117009263874179130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 1103478675661520916) (lf 69826572574823) (lf 69826572574823)) (node (lf 10470121500) (lf 7305703361494888349704) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 10000375941) (lf 126453166161978) (lf 122055723565076) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 12214550582) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123158994157712) (lf 8412670170690432434248) (lf 123158994157712) (lf 123158994157712)) (node (lf 2007277) (lf 134703462531104) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 8855211860285916020764) (lf 8191327237512327004198) (lf 1187975)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1008923972731666518) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 138001058758704) (lf 3326247) (lf 3326247))) (node (node (lf 12416360585) (lf 1035922479140667432) (lf 122060286967896) (lf 12416360585)) (node (lf 15235326147) (lf 9150503894947532996662) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 16846094424) (lf 3391845) (lf 3391845))) (node (node (lf 53330676293649) (lf 116559775957036) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964745) (lf 125352782102586) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958118) (lf 1130534358286712852) (lf 1958118) (lf 1958118)) (node (lf 123154362794024) (lf 122054918258696) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1122313) (lf 918844284206678088) (lf 738675003700281370) (lf 1122313)) (node (lf 130304007577741) (lf 868410) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 1080973870188331080) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 1130500274499485732) (lf 3293443) (lf 3293443))) (node (node (lf 1187977) (lf 136349911810076) (lf 107763951239216) (lf 1187977)) (node (lf 16711688377) (lf 131956428636256) (lf 16711688377) (lf 16711688377)) (node (lf 123709622493385) (lf 131948912394330) (lf 123709622493385) (lf 123709622493385)) (node (lf 3424567) (lf 138001461477438) (lf 3424567) (lf 3424567))) (node (node (lf 85231410240267290920763402) (lf 16107044904) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 1008906380545622070) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 137998104789004) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 8190984947447971807240) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 819749697295401004) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 900825485704495168) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 1103489670912180246) (lf 2007267) (lf 2007267)) (node (lf 1105978) (lf 738667307118886924) (lf 1105978) (lf 1105978))))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 107761535320076) (lf 1335429)) (node (lf 1368103) (lf 8855355984270085161004) (lf 1368103) (lf 1368103)) (node (lf 182524098150412) (lf 963875880487796800) (lf 182524098150412) (lf 182524098150412)) (node (lf 8121147479) (lf 1130500273828397082) (lf 8121147479) (lf 8121147479))) (node (node (lf 1663115) (lf 1008923973604081750) (lf 11811553312) (lf 1663115)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1117009263874228308) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 1103486373450989606) (lf 3260687) (lf 3260687))) (node (node (lf 14295408787) (lf 864776897476165660) (lf 107764890763326) (lf 14295408787)) (node (lf 96111964126363120197550110) (lf 918834384642457654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 1117024657439916144) (lf 14832803997) (lf 14832803997)) (node (lf 3260747) (lf 16443228222) (lf 3260747) (lf 3260747))) (node (node (lf 121506572230797) (lf 1117002666804314152) (lf 121506572230797) (lf 121506572230797)) (node (lf 7822338331541218279556) (lf 1080973869248479290) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630361895557480490) (lf 1130534357749841932) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 9127067656) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 864791188308672523) (lf 855765297221861396) (lf 2483101701)) (node (lf 22542605918217) (lf 8855473077860397006892) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1035933474525855808) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 134701314785312) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7526974222789667537028) (lf 136348770959466) (lf 118758262374436) (lf 7526974222789667537028)) (node (lf 3691405331) (lf 13691240524) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571222) (lf 1117009264277127252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 1130500274902138922) (lf 3277083) (lf 3277083))) (node (node (lf 12282224791) (lf 1116978477548650524) (lf 130855037943876) (lf 12282224791)) (node (lf 106115624272048) (lf 8265006136212335362102) (lf 106115624272048) (lf 106115624272048)) (node (lf 123160269340830) (lf 1130496974085505032) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391835) (lf 1130525565549002822) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 1080987063388209192) (lf 6375596055) (lf 6375596055)) (node (lf 118210990497987) (lf 1080981565829988410) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324327) (lf 1103486372243030036) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235835932) (lf 882806691161735176) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 13221666949) (lf 136348770959418) (lf 12349259798) (lf 13221666949)) (node (lf 1417261) (lf 12214681654) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8412679177889687191624) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 134704670638112) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86871083401350) (lf 10469457948) (lf 130853024677926) (lf 86871083401350)) (node (lf 135802102669463) (lf 136353804124246) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565960) (lf 1035945570495938646) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162411) (lf 1130511270421233712) (lf 3162411) (lf 3162411))) (node (node (lf 101165137297544) (lf 12214255656) (lf 101165137297544) (lf 101165137297544)) (node (lf 14161633475) (lf 963870381855916086) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3539301) (lf 16846143582) (lf 3539301) (lf 3539301))) (node (node (lf 87046201075363972919820304) (lf 125355869110316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1477229061188648968) (lf 131948912394298) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 24696987696) (lf 137998775877654) (lf 24696987696) (lf 24696987696)) (node (lf 9329000488) (lf 828743704692031500) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 9740205138888510980100) (lf 1035937874518523976) (lf 882790193923620890) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 109964048269376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544182333624451366932) (lf 9150539935839179931724) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3514795) (lf 1130507971080994852) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 819740900128636956) (lf 118759067680816) (lf 1812111379)) (node (lf 3959775259) (lf 15301689444) (lf 3959775259) (lf 3959775259)) (node (lf 14564368585) (lf 1026943868799320160) (lf 14564368585) (lf 14564368585)) (node (lf 3277119) (lf 138001998348358) (lf 3277119) (lf 3277119))) (node (node (lf 87421711769747) (lf 864791188308672552) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 1035927978309894198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1130494775330652172) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408241) (lf 7231790284410349322248) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 900814488306401324) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 7822338327135587500096) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 1130514567211335702) (lf 2023651) (lf 2023651)) (node (lf 12886007872) (lf 882782497342226444) (lf 12886007872) (lf 12886007872)))))))
set_option maxRecDepth 524288 in
private def p37646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c04a8e1aa4cb07cc931c0590425003604c8073001a0cc416a91ed01bd1fa62df89e087831e6c356400d801a194c04c925904fa01cc7b286550c0a17f406c81ad039a07240e287e9012a0a449379263046a08dc16a9265009e023405e81a5023a00dc1e0858aa4df39dc6f18e151c7a3a34076843f244a02640c4818b017a015c6d652639eca026492c800d0fd20a4404a81c5039207340d680d90ca609f49318e491c3e37b4776843f24de350c02780c1084a3b9c2cb850d136d48960349224a4df01a401f80e9240301f406992010d09498e7b2809924b200343f481e9038a07240e681ad0ca609f40398261246a498a936c4a3026d49ae6f88f0b00d210fc0695263813237c4034926924263c0a92dc073246b0b5411a47e980e608d416a8ec0801b194c04c925904fa3d9432a801f006200d490687e924ce03640d681cd018202f420981a5082a062400681c924b50036018920d03ca194c92c827d012a0a449318069001a49ac70f8eed1dce040421f850d0b2e102491a8178a4d7090c13092691e06055c6ab52698522025421c8597146a094c370866d0d36034c0768e130a1a3992006ce771c2a38f47468e89020203b40065267865a0cc416a8344a4cb3b5c1218d46a4c7194c92c827d24c20cc416a82e31be14986018920d006a07340e484131bda378c6ed8dff1c0e09842cb850d1469496e92d8de88fd3194c04c925904fa3d943f482d5046649744ba925f1d8147b606c91ec9d073a0c69b83d51d0d497e127898f0b7e262292ec95912ba16fc4ab47e98062483401a801f0ca6026492c827d065647d41988333018202f40d681cd039210540c4841324ba37b46f48ddf1c0e378c6ed8dff05160254076843f0a1a09843f49206a4bb194c13e806924b6497414880951dce3a2472e8f4b04c203b421f9206a4bb165c4ac83071315496e7228ebf1c363b3c76480ed0516024c080800d887e1434006525983f6097292bc1e9012a10b42128f351ea201341a58016a4ab0ccc0ec52538676494616a832aa49f0cec926d22901bd492e36986758cea1acc0975249850e01ac06992070d3a0ccc338832b0da20b1c114524786660b1c1955219a4321b32922c1b7025d490e3cd86cca4831e7435d523f820214340bc523d8ca648ee13f8283246f027491b5239850648de0fa825c8e3f1e6c38546bf8f3a1a6a006c1790d761afc33686750d361c7c069800d080948d635f87770e3d48ce36181daa44704040349222a46303b4917c1d9245b034c90086c2a457026c0c151ffa3fe063404c8d9ea45318242fe807100e60bac8fb522781b20ad2912c10101a6488e34c869b0d3a19a433686710d861aec35881db02f21494098522180b2026432a80ef042602f40188157034a48360e291e087630904076920d00d6076436186c70cd219c434c86cd0d12034c115808500fa15f41d880411e8a461479a521f8d661ddc369521d825e01f490dc6ad24331e6c34252178f3a1a9a90ac09d04b1484e212840ea4231e943b6c79f0ed9483e36a80d30cf21a8210ac215003e0872906c1ad035e06c471c8e0f2413026c904520b83d608a2904c10b030d481e152920581a6480e37592018f361a628ffc189031606346eb8d9f23fb015c05e51fb887610dc8fccf45233e3d428fbc0dd0661254e8f88e9292a3181c2fe895d12a614c4293895112aa13bc25f51f581b20cc28f9c07323e307cc11a47838f52177433ec67d0f0547be07a91ed868a0cb28f5c61b0d06198a8c1c075230547a601091e7806a084a8f2c0552301478e077808ca3c3026c0c351df839a15028b4c61b22d1477631c82f102860b0417451db89b646ba37cc6170716147424746818d021be20fec1fd03fe1842059c5210165476630984fd0c91475e23e87310c8619fe33f87968d071a0c3d051d582860baa8e9c61d0c7d474630d86648d071a0c3c68642a39f18a41d984a4a39b186c32151cba32a00da8e4c6270cc9471e3d186f4a38b151c395879f0e9d470e09281a4a383119c28851bf8c2e11ac274851f024a12428dec46308f946ee31884f523711cb63c9872c8e7b1e8c39e51b98c261922399c7a30e6546de1a191b58566037a059c0b3034d46ce30285f722e946c633085db0f421e8c3be51af8c7e46b62a391ab8f221e4c3a851a98c2a15cc32d848ea34f132c8d2c46108f5468e00e8033073d46861ac840ca33f027c1ac8412a33b0a9c8cdc6cd0f361baa37dc79b0df5466603a83c90c6a0f1a8cbc7770d6546560fb81f90c21464e03a83c8a32301d41e3518f813e104a8c6c0750c9218bc31883ce8c9f18bc327518b8b561972328c6130ca1130e03780f50119103604f840c897b130c30084bca313153432e51879aae14346af517d813e0d4c8be518580ea0f848c1c3510791460603780f707da02328bfc06f07d20f228bec421081945ee1f483c6a2f30fa422e51778c0e17e48bac5210cb945ce320856d22e31e3c3abc79f0ead45be28c865ca2db183c30081c3038a0ba28b5c3ff0a29113e22780dea2d31904331878d19a71e8c3d04ca38c16180411a8590992f325c65184cd19a5325e26884d7192d459e26d864492431884321491592420c141868914924324841848b98a2cb11b42378036a2c714948b0c4670a1d457e8af84d109a62fca8afcbef09b6306a8aec2250489) (ReplayFast.packedGroup 6 0x2e0c189831b188d2e0e5c18315168949ae18b8b2ca4bb18942948664a4434b2c78b52099e2e10e479151fd813609628f7c1c5066146760e192089ea7026c7a95187813600ec01e8d8d1b823d4e082819d030936b621680c08f431e8c3d091d08d4f1a9c3ce86869ad7386c2cb8e2c941703648f7495ba30e34ba2e3c5c71e1d255614282871d2d25460348ecf1d8e49ac0df926c929f10ec21b92d08f8f041490645c78532171c96b86550cea19b40e281c9039a175c2e987c7034a04940ad85531416253c4ad895112aa135c7a94a0b82ae282c1218d6294173ae433680dd05aa08d40f98e908f8f231c06c80db0f8e25646ce8e37031a39a24acc0d901b647f23e3c6550bea17f43038671017a4aa4061805b02c2125422184470a1213142c38e411c32062c6d846718ce21f1c6b5818b1ae51f1e0ca818d1b4919c66d48e13032235da2e3c3110caa171c2d6867102ae19d433681c5034a25643e3495d81da35da4acc5ad062225641848a0a92b345a446cc30914191f1e46d916911b119d617b82f5065519c62e3866d24fa19d40e681c9242a19c44a88ece8ce30a1c03585d70ba615f42ec919d252519b619882f10659171e2e3866d0f8e06b48f08033013648244f18f65242a19c42cb84130f9739740d88dfe8f8f054436f466d8cda256433ac2411ac519b62e381ad1eca0a1c10f806b242a18142fe86710b2e19d436f91e10062007410992e50cd91b7e9638ddb035e377a33acf65242a171c3388597035a087c30285fd24121b7c0dd81af1cca34cc2a084b9048219d236fc21f0c0a17f46978e2d0482467c33ac59524b919c60d68e45035e06c470d92091bd119b692e895d0afa16542d8919f255d171e3e382411eca087c90a87cb0b8e34fc338866c8b8f1f1c11e87cb0dbe27a47b292e1050e01ac90a8157244239cc6f18dad012a07ac07e86750b8d488690a92e3012a02449108d82a5c71f2c36f8f6525c20a1c035921525c637a4935812f0d661ddc34f80d3087210f44e352e380a619540ab87cb0dbe27a47b292e1050e01ac0f59221042606ac0168031030a171c3bb86b31c164b26097810101fa36922e3c06b0d3e1b4c06985c704611f2e0768e688f8f27a47b28287043e01ac30285fd24ba25643e585950b62170c8cf9205259203b492f46df93d23d94143821f0c0a17f4163832b06661b7c92e89590f961f1c2ca92c901da467c92fc5971cb91b7e163832b0666485411e822124be3b4c143806b012a1b7c2d885bb25b7094c962c0d30d7e1b8236fc095050e01ac37982a90b861bac129879b0dbd497e073927d01da35dc9108e3ca4934b8c9628d82a3c710f421c806f25964a7c6ca83e9009e478a338c439087a4b6a336c06b1eca0a2c04a80d30d3a19c4368869b0cda1b840f586050bfa094c2cb8d5725b6467c2bf8595148208c42d882c70de60ccc19549c79d92467c763466980d60a2c069869d0ce21b4434c86690dd607ac949920b249215f4163925f0656271c19985b705554bbe20792cb082a4bb601d80a8a5d707ac2bf8230a5d301ac905822f0afe3b1a973c78b0da14b9611e82411a6d4b8e13482651ce54b860e482d706614b7e36392dd8f161a2296dcd57233e354a961c06b04824b0a96cc5971d594b5e0068eb8a5ab06240ec52d3887210f4968cead233e3aa2967c06901a649ec09b52cd8afe3d0a965c09f233e103c2128d92a4fb03b40758d32987f30fc93e85b7188d4b2690a80ed1c894b1e0d881b71c254b161308d7a97032e0c5c085b716f54b0e01e807ca5833ab42bf8f36a57f1e743495205a40a0a9a95ece191c5a15fc8cf8e2aa577364c9438d98a57303cc95bc05901794ad695292a88d9f1b3c959c79d0dc14ac62d88cf4a55f3ab46ab929301d64672956c1af031a034c05492ab8d321e6c34852a98132013c05e52a797ba16c45ec52a58caa4a8e0a581a4a5431954027805103514a7e21c843d1e6d19ee38a80d30cf61a8a94ec67125371a7406952998f161c3a389c6d50e921c4a94bc06b00da3aa294ac1e504b94a4e0f5822aa5233b8c947c57f069a0ef2909c09924254a3630485fd05d60d14195528b9dc64a261a684a307794a1e25c8540a50b10e421e92839dce467c77149958b2e0d34286840a919f467c79f400d801a48f490a8f65119e265476052778d6204ba935c0fb0202483470d49959eca00344678095132a0d14195832d058e0b8c0d681cd038a49aa934ce2b233e38b2930c9c3049e263291ac07d000a04ba379c6f301a51f1e4ac895d0f8e170c90349959eca003476b88cfa47a4854039865505aa0cc411a80db035a07340e2803503ca07cc0d38413132a48d47248e1f1b0e39dc75f8eed1dce06342868267119d48d6034926f246a4984934826104ca35ea930c28b1cba36547168f4b01da063421f9224a46b19540d38d831ce6386c7228ec91d9e09a40c6850d119d26560e480db242a49846f4400d80e600340f992351eca49dc0d681cd039207141a2832b058e2652940d27b01a549e693c80d2a4ff1e2c358527d989231142df8c40932b026492c926f24d63b5a4c9c993132e16c44ca526b851637c47268e2300d20404076812f24d649ee358878b0d3949e633a869ea4ef47b404c927580e6037a379c6a1055219e633c86f2a4e718142fe858b046d49c62cb8dfea4df)) (q (ReplayFast.packedGroup 6 0x175a94ad295038e3d7a9bfc5971e954a5694a83fd87fa3ae29bec5e31d314a5694a9373887e10ec8fd9235a46a175a94ac1c51e424d1c94a8ed2a6c70a5c76a5295a52a1c3c3c5869d02d24c640d6806700ee025414780d301d249f4724936326d7165c9b95369866e0aaa741c0db00ce01dc744919f08263a1c1a3835309463a0c1da5365a68e4c2c7395295a52a4d8e16380dd01b608d401a84131e9d4a569a3816926324a542cb8ed2a61703748f85295858e4a5439f4953858e03744a9529581ba019c11d857d25123d9491ac5871e8526061218e9090a70f541db483f8afa08da2e6c1ad01b2197c2e683230bb20ccc15c473fa33a382a1fec1692632071c0e2919d035a036c03386090bfa087c17788531302377c6fa8e0701d20a4c9b1883f26ca1cfc0698d6f0d321a6c34e803b0f361e743c586910cd61b4491a823f1bc64d0c6f481eb07fa08c40c2857d0312175c0538e0f049e197c599523581b6482c11492951bd120fe8ce81c5130237d41498ddf01d2214c30485fd043e0bbc0b4931900ce0d0c6f68241066e20fc985498180ee260491a924b81d249f472452359302214c8ce81c50c1217f410f82ef02d24c640e381ad00ce48d4120823f1db63bb47248e7726ba1ddc35986c926ea4de49b0523590a606b49b58293243b019c91a87490daa08a400880072439260642981c7035a036c033936926d60a4c9258981246a1d2436a920b04524a54767523580ce1a3435a9234a4974da49b5829310a606b403380e901c635dc7a987011b52391407e924b241526069b4936b0526214c0d6806713021ddc34f86d3045208bc007857d01a6175c9bdc43f23f526069b4936b10a646740e286090bfa087c177898126ea260c32f9373a5fe39b24c0d36910a646740e286090bfa087c1778980a6d7214c8ce81c50c1217f410f82ef038e06b406d8067230e394478e80e900fa1a14344868b0f361e2c3bb86ad0d8e4dd4097813516e203ec2949372a6d307147909369047e4dac429919d038a18242fe821f05de05a498c81c7035a019c9b8935d0eee4de40e38e6926ea3d7a9bccb71062a2c929bbce5d233e39629bac6c90d6606b406d8067025e04d407d852526e706140c481daa6d308fc9b5936926e33a449a18ed2a6df1ddc37f536d9c8a4d0c71e536b81d239a29b4c85302d24c640e381ad00ce4d743bb86b30d9239a49b0c1ad01b6019c09781d901f64d82429c1c510a60b2c790485382d24c640e2919d00ce377c6fa80e905264da41a1925504820cdc9858853063621d2985d19d1bbe07146fa8337038e381c9b181ad01a6481c34c825f0f3647f43758de90556093c2ec930b17394da68ce873f1ade00ec0e38e0726c607146fa82931bbe03a40d6806726ca034c34d879d0cd61a643cd86c30d0a1a440b4931901b2036c03e822107fa06140c481d9014e4d9e199825f05690ff68ce8ddf01b600cc07d81050826005c6d08dff07fa0654054473fa33a071c7039363038a37d41498ddf01d206b4033936501a61a643cd86c30d0a3d4c6d0803d00fa08fc6f1873f0dcd4d9604a80911bd21c046b75363886e10ec6ff919f1bf94d860c48184a4ab3b6c1658dec8e7f06248ce81ad1bc6377c92a873ea6bf06b406c8653050238f492a82b4a6bb0a340f580950d3e1b4c06982310afa17042eb91fb1ec14d6e08081b7012a0c0c1658177266a4d6693f86bca46f49ac5cb46bf802e034c35f866a9cef39dc91b8ebea6af0b5c97c5353a6a638e29a1c1f526854d562098e88a6a70c0c76a535188263b9a360c1b901261b029a7c1f504fd1c5638187148e03026413682588d830c7c0bb87010e921b02955d2ab01a54d3602c826f03ea084a9a5c69b01a54b26964812f013603ec0c253499d7e0c0c76d5347813a49629a2c189031a1b9c6c55343813a09ac12d5341a5be076299fc2d506854cf60f9925aa6770c0c0bb533980ce038c053807f266f4b7434a5335820204ba999c30304a14cc623385250a214cbe2928cfea65b0714196532b88c611ea994c09504a14c9e1828a76a64b4bdc12286db0f294c1698280d28307026c32a82b501b203c40c19323a3c204140d553218136195400e805d00b24c1a98cce370cea01dc98c82f1263b4c7453b531f860e29da98ec305151d4c6e1828c46a633467430485fd02be1f1c174531780ce03a40d881d9025e4c5693f86c6a5eb19542fe860725e94c4e70a931181e209cc15a530f825e0044129530d923e0c1448952b78c36149c8ed46e7813203c413992b68cef1b9c00b87490ced4c2e8ce81c70ba6381c32f8e0e8db71e1436d5309803a013c983c1ab030948b691681dea60b1ddc34f4cd18caa154c2fe8607097e379c7208eb51d6212742a28cd08ceb297c53b867506362c4a981c15706814c060a68340a5ff178c2e952fd8786131297dc2f7068119fe33f87308ceb19d453b473f8caa036439f82b4a5f30cec19546758cea297a97bc61b0c814bd62a2849d0a4612fc2a98cd08e7f09cc0d546f58f3e1cfa33acb130dea2c442fa85fd1e4219d432546f58c4e0aec4ba86050bfa45a432085ad0f1a1e8c37a82cd043e08942c68b068f231e4c3c852f39c4a46746fa472b8f3e1caa978c4ef0aa54b8e2098f16a5a3097476152c797c62f1c5e885271ebd49ae1998b8324d62f8a936cb971707) (q (ReplayFast.packedGroup 6 0xc0c6c186e71ce5492e1268e3696db36c40d6831901d20a4c90e823f0b8204b430485fd05de3a44126860516da4c6470f8e152686386c11682af0ba638e46b58597233e4af42ca8b7f0b622df25b6c1ad01d20a4c90e823f00ce024c0809335262e1acc35887770f1608b434f86fd06860abc069831f0ba60c0c0b8869316d616cc5b64db1863204b412681cf1d2203a40d680671c323a84080933524964c5c3588d7f0312062c3c58db10dfa25649b58e97051e1cfe181831e863304b412681cf1d221cfc70c8ea1031e0c629b5c25f00ce1c041378e991cde0a24121803f054a01f49b0d2dd0ddd0c669258d7f049a386474880e9035a036c03381d91b5a1b2418c83030eee3a5c378825d04b21c040fa825f1d3239bc12182a4a497093470c80931d2203a40d680db00ce06340ec8dad0d920c0c3bb8e970d2e096412f803b014d36b60808093262605da39fc24d01d206b406e80670caa0b2c71292d1012604049258189034a069c39f81d900ae0d0c36386c90e021e2c3bb8ec30cde1a24358869f051a04c406984991b5a01fc00b83d1075e0d1c1e38f149b5b036406d803f008239fc78982731b59492e16593609d230ccc74882c70656492c165873f26c34b44976824d1c4a0404049812d039e03a40d680db00ce4dac03f86850f36199c356801702620d1c24c84130a723c5c2a19360a6d7036406d8039007601046c6935f1e254d861268e25012603a40d6806700fe1a14344879b0f16199c363801703b60d2c9b08f12a5a3036c0f281eb25a14bb6096824d039e0f449768f1307aa0f6478a8f1b26bb12b42a78538a5db09347128101012604b40e780e9035a0364033935d02621ab43cd86910d864d840ed854308ae105421692ed1b194d8606c80db031606346e08d8d00ae4d7e21680bea6bb037424c85390a9e3c6c24f935f1e291cfe12682c706560b2c7128101025a073c07481ad01ba019c0c4935d03b61b1c3c586890d621cfc09883d1093214e42a78f1b093e0f6478a8f1326bf0d441e3535d8caa09340d382c706560b2c7128101025a073c0d680d900ce150c29c849902621ab43cd86850e7e0f449af8f1b095a3c541ea935ca6bf0f442a180d907b24d7622b842d1e251cfe32a824d034e0624163832b0596389409681cf0a4603a4033807f010a00fc120873f24a94c4e35e86bb0f161e7435886c502624a560ed84992503150c29c524b86663a44163832b01d209340d680670caa3864750809302020c4c18b8e9d249606240d28177024a056c35e86bb17723ac43c5879d0d621b1409884c903b5492e1268e1901b2036c48b818b031a07546d88d7f17aa015c0ad80bf1d6210b42208ea507b22e8a748c333045a3ae21fec03b1d2108b61268e37035a17041fe80e900ce024c99a86ad0d661e6c3bb86850d3e1b4c1168d87230e00ec11f807c8b8303a41208287243908b603381ad266a1acc3bb86d30d5a1e6c34280e90b82492c90e807d052a001c01f8693045a49de2be85d6a49708fc9b84e91831a029a349ced526863a4a2e0c067035a4cd435987770dca1b4c34f809301d203640f5828d01a608c42be82b50bae097c129825126ba170418181cd1e450ff607481ad00ce0ff404993350d5a1acc3cd87770d0a1a7c3698693048208fc8c393111d21461e0d68e7703d60a340698231250a15f42eb8ef28e7f1c049888e8d1ce607349ad8e7e8d2703a40d68067243a01f4143828d052a001c01f8e77045a1c042be85d71da90ff6074824d035a0ff490e8287051a387c3808e1a87fb0934120823f2626387a126c3fd268e4e14349937304991a4e04a8091012e360c192d2131d9109369a392950e7e07140d68067049a3b0c72280e90d26034c34e83250f16001493b4693a68e0a5c1448ed525fe3afa192c73f268e391407481c51d864e1494a81ad01b2036c03386990d3a1e6c3c586910d861ac4097936101f60ccc19b81851d7e062415a936b04be029a126c325252a1cfc0e281ad00ce09340029187025e0a3c940424d864a4e1494a873f038a06b406e80db00ce09340c28031006603ec209812f0d661ddc34f871101a60a3c14882371e2e3c8c2be858725123c52192c07701d249f4071935f1c91093603b824d24960714126937503124e1494a873f02d24c640d6806701a61a6434e869f26d61e6c3c587770d261b0c35886ff04ca093c09a8e491db6076c2948324a6eb0a3c1428eda849b06249c281c5035a019c126935f26d6034c147829125fe3c8a9b5d2950e7e06b403386990d3a1a7c3cd878b0eee1b0c358812f026a03f49b5937526c2076c294830517954dae6bb8f531b514d7e0b4931901d235dc909936b1cb909360c4934702d24c640d680670142038c349825f049a099c06986990f361b0c9af81f32642084a349c0e3270a4a5439f81c5035a037403380a726721a5434983d10f161e74358869b026a034c24c84a3051e0a4478a8f230b0e0f329c2d347252a1cfc0e381c5035a036406d80671e3a399476780e9012a0a3c9c280d30d321a743cd878b0d221b0c3589361025e0ccc19b80fb000a03f477681851b9e0ad40c48f5304be029c6cc5385a68e071c767809501b64e0c7a5919f08263cfc0198353087a06147978f61031201041ea92130ba636642f1933904ca3bb29c1c43508723cfc7b093818b0e) (ReplayFast.packedGroup 6 0x724911824d054e3ad478e8e3307fa3b3c1818853087210f443ac8cf1e95214e1fe8ecf03d609347198093035a036c03380d30d361a743ce878b0dc21c3c12b85971e96467c2098f3f068e0d4c2bf88531e5d0ff61268e33012606b406e80db00ce097401a81e503ea104c7468f4b047e00fc21c920f01a615f42bf86991e7e1e6c1e442a7a6a2000c0e481ad00ce10fc1fe83431af621d404980d30d3a1e2c38792ef054e39047508ead1d32197c61f4e19866e30ba153ce19054e090411f8e769c3307241a180db03ca079c968825d1cee197c7228ec9187f0cdc2868c2e854f10fc0d680670126034c34f87770e8e1a743c586d10d321e6c37581c90686483c114857f058e0a9c32f8e19187e397428683b0854f15f421f81ad01ba036c78b8f151d863b6c286825d04b200d412f83cf054e12642db85349c33197c61f83371c2a0ec261fc093087e30bc61f8e158a1a3b9a43ac00303920d0c21f824d035a036c70c8e251c26387c70d865f04820cdc12e887503ca30fa6bdc00303920ff41a1843f049a06b404a924b1c3238947098e1f03d6090419b8c3e87fb10fc9a8824d035a036c03383fd263238646bd926f1c3635ac0698597233e104c34e92bd1c560d1c1a9878b1c4e1c3c4294d7b849a06b406e80db00ce09743809343006a07946b98e15012200ec11f80d3241e1a642be857f0f3638ac1e4c68507910ff621f9351035a019c04980d30d321e6c342924b07fa39046c5936c87fb10fc9a881ad00ce024c069869d0f161c3c92592ef0d3e1ddc3a386990f361a1434880030392093406d937927124e2c32f8d7b0a1a3b2412c870104be0ff46ca538b8126036c76182590e02097c1fe8d8c9af74d440d680dd0c0a17f429a8533093215146bd8ec71d9a0f9c2c683cc9af7093432a87012686069c4a0818d1b1635ea9c4c6551d423ab474b865f0a1a1c040d38d7f031a25029bcc43f26a206b4033809301a61a743c5870f24964bbc00181c90c0a17f41d4859526f23a8475693878cbe14349c2c2fd17954de621f81ad00ce024c069869d0f161b4434c879b0d22036c2bf937104ba0964380934303ca097c115823f07fa35ea9b8cec31d92197c2868cf4a5df036c03383f5082600d41a3835304ba3b1474b9371138d492e21f9351035a019c04980d30d3e1ddc37f869d0f161b4438786990f361a4400181c901b6492c8cf840f082610541a3835324264de49c393851b260634977538781263a946bf8041031a02a29c2c09300ce15fc94983b700f20f549568d8ea6f3019c7208e591caa4dc62bf8852a49706b49a2937124963c5a9b8c65f06060cd41905345a68a39429b5c597178d4d4600181c92446093407480eb01c6384c7288e651cda39246bb8701242639149a2ce5d0606165c2868bc6a41f483c11540038006382a925c50d0b2e0bfc5e352238006072c705519b887210f49bb518784be0962748c5971d8530fe14a806701d6034c34c869d0f361e2c37586d1055608ac2ec85af0afa30fa718c2870bae174c2be85d90456466c1554db984ba39126d2c1cd1ca1000e0018e6887930f241e880808f131e7c3c485f096db260c4bec31512f91bc612f82508b731e2c358933487634de418cc313062e2f2a116cb3d185e0c6c5c7400386323a4475c81cd01d209340d680db00ce08b45b692231b4a1b1c364878b0eee19bc34486b10da21a7c378800300fa090411182211c3e3bb4049810101a6005c21b834726a1000e07481ad00ce000c002803b02620ec412082231dda034c251843725963b9a1d8c49901d20374033808507a20ec473b8eed051a4a4c251857d079a3b8a1d8c03b000e000c01c80e9035a019c1438e310556034c11581890bb216e42e983b09b4b2db407481ad00ce07640c48da50d5a1acc3cd87770d0a1bac34f86d31b6201f401c8003000e00ec0208db91c6306b406c80db050e0a9415580d30456097c2ec85b9017a174c6cf4db981b2036c6c3935f1dbd36c61208ef09b4b06b407481d903c208b4163832b16da0d140e6824d1b4a090470f8eed031615146dc815b1dd536960d680e903b206240f09223045a0b1c1958b6d068a073412680d901b6019c6d28101031a461c09886ef1b621e2c6cc8e8d0d12016405f807d008210b47974da59c6615146d88e31026203f40ad8da4a4472db4074824d035a036c033823f1b161a14344879b0f161ab436386ef03c207648c38e1f050e0a9412f826104b2386a8c3c189039a06b4080818b031a04c46d88eed1b32373c14382a504be25626d8c5250a5226f25b6c22d058e0734074824d035a037403392f91c463c2c049810116da39ec01f81e71b161a143cd86670d5a005c09883470932128c24e8eff1e0e0f9c1e34b6d849a388c04980e9035a036c0339343268a3b040ec9223051a1b240698777086e10ec34b92ef1e0508b612681ad0b822db470f8e23067608b25b6c1ad0b8203a4033809302024cd498b86ad0d6606240c6879b0eee08b4342869f0da6362c8c3833b16d9362e033823f007e01f25b6cd8b0dce39ea18cce9101d209340d68067063236c42e08b6d1c4a3b6c0809335262e1ab40c4818d0f364bb46c6868500fe1b9c01f8e7e96db06b418c8db11d2203a406d80670526487411f8b6d04b2492c0809335262e1ac40c4818d0f1608b437e8343063e)))) (q (q (ReplayFast.packedGroup 6 0x49bc0d680671d863c8c7288291031606340698dc11b1a1a6c37389590f3a39fc12f866b0dc216ea741c24d00064d1c937825104aa07a47498e8d0b2e3a0a985d29f24d2000c12680dd01b635ac209883f06a6389a939c415081d39ce722818b1b691bc60f486f09b1f019c098470781b2036c20780bf1b2a14346cc4209849a000c9a3926f253e06b40339269257a034c34e878b0d621a643cd86c31b1e35ac9398ed51d923914985820925de4e1c7674209869a1a6c3ce871b0cd61a643cd87070d0a4a7c153824d00064d1c93780d901b6019c0c4818b0dce36d47398057007e4d4405f8ec5082a0f54202837f010205bc1048016a4e749a46c78d6b049a000c9a3926f253e06b403392bd01a61a6c3ce86e1060649cc128825f26a949ce9348003075203740f29272a6ab49a46c78d6b06060934001934724de4a7c0d68067257a034c34f87770dfe0ea415380d901ba18142fe858b04760ad41638333063d4c6619982b49ad7000c9a3824d263235ac71c53538b2e102a9a8c0d901b64d7a977c24d00064d1c70d81ad00ce4bba985c003268e39141268e1b035a019c32a8d83034e06349718ecf25df072c6f493351b5a0c4c0ec52e38cbe14344a052bd851e4d8a6c7d29f24d20934001934724de06b406e80db00ce103c2098421242610546c78ed51d8a0a5c41f80d29b1f4a7c1268003268e49bc0d680dd00ce0a3c069883f1c4e363c01d92ad1ca920fe34e878b0e1e0d1c01a806707aa20fc1db529fa4d210f47b25269a5fe0a9a932c49924c3040409852519b4a3992925d2531e1548869298df09cef06344844c478b2e095c12a8011061e05da622c28f0606004c00a817d0806095a153cef1054e39a24c9d19f1e9516ee00193471d86093493780db00ce00fc0f4801704a60d1c2cb92e2854f000c15385d3001a16ec19b8f208b770a9c00185d3001a0d0c6228993268e480c1268653188e16ec71c8ed5244609f40f98003268e09349a98e39035a037403382351e220b1c16d831f1c1e16e437e45bb849a000c9a3926f035a037406d80670b76481c1218e77046a4d94936803503e6165c9aa4e77849a000c9a3926f035a019c2dd80d30d3e1ddc37f86990f361b0c1638323063e16c471b8c2902e20762623c24d00064d1c93781ad00ce389479185bb01a639dc90345bb8b6616ec62349938ba60a7c14e922113263c8a910c29d053e261414e829f0ba60934001934713264d4a622c003054e174c0068343268e0934910924b189230ac5cc8c45049e3b5470d8ec30cbe05d40b8831b1d9e072c98b8de8a4974d1c19b829b24c23b0a910c003268e0a9c2e9800d24060d0c12681ad00ce1954329924b066e488471280a1031a069c13f88d6a49749bc3798c49173231142e193531e45488619b8f23249610e421e9220a4970cdc1268e2500064d1c93781ad00ce48140698e7784861a7473f8e770f164c2c6fa86b1058e4cd2153c653054e179a716d29f1e8a10d47a849819e3a072c6fa48cf8d32034a153c2a71e5e099412f8003119e26049328d9c919f0a9c79782650006175c2c385d9049a4d1c93781ad00ce3d0c4678d9d086a484c7a74d7ba4263c5a153c003268e3b4c3298003268e492c13f92130bae161c6bd85d9049a49bc0d68067050a0a9c0e68f2124a20cdc7158e2d086a1bca153c0030bae161c126934724de06b403382a71e7e3d2c21a9204a4a30a143298003268e492c13f92130bb2093493781ad00ce0d0c790833706061bcc5c78b9708023d3a925c003268e09342e383431e4238dc7699223866e0c0c4fe4d7b80064dcc2ec8d7a9cef488c73f4d7b8a460934001934724de06b403382a71af6073c90180d31cee1a643cd86eb26d2488e77b82db2615480e9ba82891d8539de06992050d321e6c37593691d86098473f4d7b8a46000c153824d268e49bc0d680671af649441998f2f050a39dc0694f2f800636e69a38ed29af7000c0e49347068a0cac1638d7b050a3b026bdc24d00064d1c93781ad00ce034c34e878b0d62382c99a8e22919f4d1c769828501a61a643cd86eb26d20aac790833324a23c3a153c003049a2604787930b05b60b540e740039d720a9c91180db00ce000c4678e6501d235ec97f8eed066e38c40f281eb04ba3b3a467c8cf054e175c2be824d035a036c0338d7b1b72384c0748f2f2406097401a81e50826483c04b8e2ca40749bc70d81eb241d3cbe21b843b24d136e66bd88cf054e175c2be85d3035a019c0498f2f1b7247ec907843708764dda8fdc0eb0bc639226dcc0db03ca07ac6dc4f2f812635ec00188cf054e175c2be85d3035a036c03386050bfa03a42c883a9233e3cbc0f2800703d609744e3843724013cbe2ec920f045610dc366879b0bc61bac9b48ee69cef480c1554d7b854e090497f8ef08007000c0e48f20987f10dc21d8f17233e3c52467c2a70ba6000c0e488cf05260a1c2f18eda919f0a9c2e9800303923a84144937c854f000c0e482a710a7214c14a82971d41214e75d82931e450a9e9a880030392488c12681ad01b6019c1538ebb1c7239b47918f6123f6024c06986990f361a144298ed504ba07d46c58e9290a7093471c8093035a019c8fd80d30d361e7437086bb01b2036c18181eb04a2097c8ff817702f600142868f51081e105495683fda426367a153d3510006) (ReplayFast.packedGroup 6 0x37d46ff8c4526a5102678a83030de10f1e0019347078e49a40b692711eca0a4415392531d810f1e9348003054e05b471c816f049a4d1c93781ad00ce034c204925303923d941268003268e49bc0d6806701a61a6c3ce871b02de4a54977919f078e004c08093531bfd0f1e9779295233e0934001934724de06b403380d30d3a1e2c358869b0f3a1c6c34c879b0d0a05bc6f88d8f09320f1c9a98f02878f0374033834700120f1c1e8807ea5df05b477f529580064d1c76044098d3e1ddc3a3869b0f3a1c6c37086bb24de06b406c81cf081205ec0bc80130a660c0c78a8f23233e4d4c78b45338d3e1ddc3a3869b0f3a1c6c7618ec7138e39147678ed5080a197c20a85330a86151476683e708ad10260d680d901b606240ea91ff252a3c54728919f0316063478b8dc11b1a165c02b8409082a02fa94ac3030de22f2c5e3919f248f197c9bf51ff9cda3c8c8ff830304be05f4008825083ab3b0c7228e731d9e3b5432f853303aa4c0461746a38d46034a6dece070a1a37fa344cf610a1a47e20b7c16d000606b46de81cd039605bc9389247252a25648cf938124120c0c94f8dad0d114a7e70784391bfd36b60338dac92b3072c0e6816d049a000c9a3926f035a019c72c8dfd12b204049895295a68e3b1c9c08e82a4e349c414782911e2a4e047915271a68e3b0c76393812579491e0b78dbd039607340b6824d00064d1c93781ad00ce034c34d879d0d761b844ac919f2702371c92381770022040412b92711c1d491e6de816f1b8e1a743c586b10d321e6c36181cd0a4606b40ba83032529371e34e878b0d621a643cd86c3039a000c9a38ec325de39124accdfd1d8e3c54080933a82df36f40e58dc724d205bc344d19b1cd905be001934702da3a0c068816f02e20624153824d24de06b406c80dd00ce062c0c6924708724b2c6ff8dc91b2a3cdc37389591d12097c01f81e904a21b8c3c5866f0d121ac400b807f1b1e0d1c1e88499078d491e0c680d102de05c48fc91ff1b3e10041fb825f04e62ea412a8e9324ae1b8c746c78b0cdd3a0e4e384391da9371e6de81cd00064d1c9348dc71b9f4af49b24dc79b7a49a40b8818902da0a9c1268003268e49bc0d680d901b6019c069869b0f3a1aec370871b1e5e1bc48cf818f1cda369472e8c450b2e101c12a8415014a097c0618d768de3062472c818b031a371c6c986e712b21bc47434dbd82da0a9c1268003268e49bc0d680670b7638e46de81cf1d1a3d9414880d30d321a743cd878b0d861ac46e78e831c0e491c7324e839b9e000c9a3816d0b7609346de8e8d1eca0a441538e3924de06b42868e83233e39749128dfe9d0705b41268003268e49bc0d68e59244a37f26e7c24d00064d1c93782a702da38e40d680670b7636f47468f650522034c34d879d0dc206240b88e831b9e3cfa741c17103120934001934724de0a9c0b68e39035a019c2dd8dbd1d1a3d9414880d30d3a1e2c387869b0f3a1b84286929f233e39746ff818b031a37246ca86e712b2097c741529f8a1a396479b9221831a4b2a746c2a7000609340e7925302da4e0477f4dbd80060a9c0b68e39268e16ec126926f035a019c0e4899506060a3c0698dbd0d361e7435d86e124d205dc008825104ae097c7468f3f1ec2467c9bf4e8d849a000c9a3926f035a019c069869f0eee1bfc0b682a701b214348fc865f26320c8271cd2ff26f63cfc9c189929b7b0624001934702da16ec0e48995051e0c0c126926f035a019c069869b0d3e1e743bb86e10dfe49a46de8f3f1ec2373e732919f031606347a58dcf1b32165c4ac825f04a936f64ca828f060614348fc865f064236f472c919f268936f632a818b03aa2f542a98155029e36f24cacf151e3a467c2868f168b77271c2868ece82db0934001934724de06b40339269253e05b471c8e1b26160a4406942098b2e3c5a0b6c16d04122f1c5e59269075218142fe8f650b7e162c5e2420982da265410481ad00ce16ec74681cd1b4a36b46fa4e8d932a4a7c934824d00064d1c93781ad00ce3d9474680d305224d8c0808de89d1b4d542ddc995253e49a40b785bb039a4d8c746416d82da2654104929f24d20934001934724de06b4033935f2442034c9b683a90bfa181c26293511ec948864ca8209054e0934001934724de06b434d879d0d7605e408092211be94d7e0b6899504124a7c934824d00064d1c93781ad00ce05d49af80d326c64db60e693659d860a44791536380064d1c0d680db00ce3d941488de91d9e128c2868d8f1d921acc2098777068e0d4c38883b507aa3b129afc209035a1a6434e879b0f161b0c35893550a46073494acda513024a546c753558d3a1e2c35886990f361b0c4ca82a7000609340d68067039e494c7269355248f07649239334a6ab265494f800301ba036c703850d1bfe104c41f83531bf12656104929f24d20934001934724de06b4033812d039226047618f230522034c34d879d0e364d544ca8f16a6ab0934001934724de4a7c0d68067041249a47918ec30522034c06e80db082620fc1a98f1282db05c40b685bb039a49a42dd8f6503920ea400193470bfa181c2628e8d26a30a446f48ecf094633142e28cca9d1b16ec0e482a70006494c94f824d268e49bc0d6806701a61a743c586b11be2363c2518f0a8b770624104929f24d20a9c1268003268e)) (q (ReplayFast.packedGroup 6 0x34c14480ca9a07000c0dc92ff1c2a340c126928712b23a5c75f8de90482387e165921c849b11141268ec6888b0ea421a84449c2b0a241498e989a07000c97f81b90126019c069869d0f161c3c36886691b8e49dc6814dc78a8212640dc8093250e256474b83c91bd1340e0338ea91d8e3b8c04e825d0482079411546698006150424c80670cd20d3493b83bc92a7153c7664669875211161268ec88793040416592ce878f3d841e48291087a024c03381eb078e15fc222920e87f70fec04981b90cd10fee07183fa8cd33d84148919f1e7e10f404f806701a61a643cd869112a63bb490986691b311bc62df8bde888b090477644119d6a3d8430285fd1e7e16541fec57f17b10f2675a924b00190f1e00191ff06590c867af8dc700060f24378841106420ff407183c712a200321fec6f11b8e0f2420883211eca0a4404f937b0376024c03380d30d321e6c3488e15001a3b6c33483c6864306ec04983030642000c04f807301c2037a190c28f00e6092c8cf809f26f6000c033865301a61a7c3bb86ff12a60ff432f8321242645f470f827f081e037c5f38a0d088a0a7c76f8ba307aa3b8a1fed37b051e019c06986990f361a44779809f07fa19a6132927324c510461e480030822254479744118de2371c2088f65052217f41e4919f0c0a16549bd81bb0126019c069869d0f1638543348d031eca3a942bf82ff17b93a9696b8ea09a070a4404f80030a4e45f470f840f082600a41a380df1d4a11242df85b71a0519a67b28f151d5219a47714e1592a60f224a8c09f12a110466e385fd0792467c30285950de206ec04980030606104432f8bdd17c616bc70f8be68823104407183fc88233aec0f5828f233e027c9bd806701a61a6434d879b0f3a1a14370825112a63bcc41f826506a6367c213841092a7027c001895181f2385420946f18792467c6e3937b0376024c00185fd0c0e1bc47b28951268e16ec7618331065a47ec16382e3066637a42628e450202128c98b92cf02e22ef42e28bc092a325444a983c89e6b16c42db92a702e225124a8c6f10792467c6e3937b0376024c0338ed51d2e3b0c14a91fb253a1ac40018331058e25446f492e11d813cbe9098f2e907f019c75d8f451de63cd4120804107aa0202378c3c9013e371c9bd81bb0126019c8fd86f100e64d1c2dd92bd01a645f4762883f082547ee04f800301c2038c192825d004e037a378cdc70622214c1e4809f26f606ec049806701a61a643cd869123f61bc492b5263807602aa92bc65f1b8e17f41e4919f0c0a16542dd8e970afe0bf45ee51fb813e024c76a825904ba097c01a81f508223a4c20a8425007e02ac6cf4f238a1a3ab40f5865f060606ec049869b0d3e1e743bb86e10dfe498a1e4cdc70a1a3d449bd81bb0126000c03383c91d920a444308f1706620b1c79180d30d361a7434f879d0f161ddc37086b10da21bfc8fd92569e4703a472e48619d920c0c32f886310c2037c07c8f22a4d33d4430285fd24d10f266e3850d1ea24dec0dd8093079203ac0718ee70e023652334c2410cd149a62ca92c117b9495e14880031d5a49a478b8331065a0b1c92b52699d5a07ac14881bb01260c0c32f926384a20c2c19043c980ce027492c825d1d5a009c01a81e503ea0a5474480d3047e00fc34c920f0f3615f41e492c0a4af019c90582411e060cec7735221a5ba1b8a6b5c09f082600a46b585d29b8f371c7af51ff86763c2a8fdc2e3266a36f2797c0eb01c6361a752c0670e1e1b441db83d51d4a3b7c0f582410455256604e825d004e2562791cee71d920c4432980f31cba0d0c71ccd9504fe38ae13292229ad7027c6b5840e92b3194c04e825904ba037c0fa89589b8f000c2e98dc71c3f027c20784130896385601480de9b8f14347a74dad84c2171a6bdc6050bfa0cc42eb82e30b2135ae22580de92b303cc1414953813a1bc612e80350825093630285fd013a49640b6c5910bad000e126816d01d6038c0018e1f1ae6484c97f8d6a8cef174c9c085e31dc5082630385fd0752131478e8df51e4636342519213041233121fdd2131b310f1e78e8d8d0a1a35ea192cecf1b061434192416f8bc6361c77692131c29032e2f18ebe800705b407580e90006392406592531c99032e0b680e901c635dc9098e5d00064d1c722816f1cda165c72880cb06060d2c5e38e5507f610b45d440cb82da03a40718d772426397400193471c8a05bc736859701d63924065824d24de39449a283031cca072c6ef8101078e38f40f9827324c50f1e033803f03d219dc12b416f82da03a48fd85d282db000c126816d02de38ac8cf93811ad50a9e181817c82df05bc0b6824d00064d1c93781ad00ce0f1c0e681cb24e249a41538959233e1bc44a986bb0f3a1a6c069929f24120c0c5e58bc71b5a170c736495382f205ec08083031be91bc6001816d039a49c4126934724de06b40338e831b8e034a153d269078e072c0e6816f02da0934001934724de06b40338f2f054e10248cf929f241204041818bcb178e05f42e186bd1cda47e43c5818d07f219bc3588d9f266a2e9492b8952881339649108e2c854f06247979269000605b41e381cd24e2072c0b782a7049a4d1c93781ad01b2019c06986990d361e6c3ce86850d761b8438d91ff0812467c378810102fa0c0c7288f1725da4d4c004807e8de3) (q (ReplayFast.packedGroup 6 0x1c046bf4d7b87520ed41dd8347069a463c9608f5087ef36343808ec286433d7c2518e0a82d7000c1fb816b01c203a407580e31ca239246bb832d0132493a0b5c0031dbe0c8493383211dbe4d1c0b583f71e2a3b6c8cf9381240648246bd43219dbe0c84001853d00ee49cc929833105c6153c0b25273853205ac76f8677000625441fb920924e53b7e0b58321000614f42a08edf24f6153c953928725c24a32977c6c303c14b86001866ca54f17f430384c125c23bfa93dcedf0642000c2a086090bfa0cb4198833b23a93b7e93d85ad02d60fdc78a8edf233e482293dcf6525fe49ec94ac003065a19b41a2527b86420fdc00185410a7a4bfc0b585430932024c7508f151db639448cf928712b225540d78f171bea3b0c6bd8401020207ac6c786ad0d661e6c3bb86c30dca076c0b88256a4e749c46bd4edf90a635ee0b583210006150424c83f70126019c78a92871bea04040db870b81a649ec098416b8642000c2a084990a7a0fdc049806702d61c2c6bd8f65001a10f476d8edf1ca20a2c1eb81af01a61a6434e879b0f161a14387807f00120ed26bdc3a90642000c29e854107ee17f4303854f098235ec790470b82d60ea4190809300ce18142fe870b1eca165421e8eb113fe1c3c3c5869d01a606bc0b98e491c8215fc12089889dbf153c78d470b875205b20b5c3a90642000c29e854107ee024c03385fd0c0e05ac4a892ff1eca38b44a98291249a034c76f870b1e2d49360b481af0dbe3944796c2e306613b7e1a680730932000c033869d0f161c3c1de857d046e00b407c927492a74d1c29e85410bfa181c761870b8a9e0cc417184c082d70ea419080930006019c0b68f65087a3b7c758870f0f161a7406981af02d6254472e416b875205b47b2843d0126000c76f806706423ac4387878b0d3a034c0b58173035e1c2c3cd869102d219541fa89531192028401d80a907fe069c4894eb1887a0ea40018541093214f40338eb1068e0d348c792c1253a0eea76fc291052a214c1968e970676027407c924c9d6310f40018541093214f403383b5077a0f5c2bf8eb09cef17645f185b717b74a9c5ed49ff85160a5474c43f780060fdc07480eb01c639246bb809913fe3964623c0751d492eb61658b9f8b2e2cb24ffc3f701d2038c6bb809901d63924464830301c2000c93a921312a70ea430285fd02da165472e8e6d1c82165c1fe48c99c8a1c046bb416d8c0a17f40b644138d761b8462343f792a60c0c1fb89ff013e104c8cf80030052092c0b486550ca63a9477192cb0142099413f8e59034e063446449ff86420fdc4a9885b813e104c1a98029000614f4207830304960c443298ea52426153c223844104fe0d0c42d885d173e27fc14f8b8690bb0f5c1ea8f2c90b719540b481a71dbe361c72483d51ced0fde4a9830303720c84049800300ce2eb42a0853d0932150c90e83f71e6e01d49438dff020204c435686b10f361e2c36186bd02ee39740f0818d066e365477380991d490fde1908953175a000c29e830307ee10045d4885b10ba48d622480dea43b10d47a74bad92a60a3c0dc83210126000c03380d30d361a743ce878b0d761b843589273175a311c79b9287243a37fa5d6d27312a60a3c04981b900ce034c34e878b0d620c840018541093236c491a924b175a0f2479b92871bfd36c600185410932019c93092ec975b0c84001853d0a8212644a9828f012606e403380d30d3a1e2c36886b10d361e7437083030622492c0f5825707fe0f24976929525de173c2238343175a2e2418b8db124154bbe033857d1b62483a976cf45250e383a1e4c1b901260f2294ac311000618242fe92ff1e8a01d49438ea505de383c165883ca4e7254c14780930372019c069869d0f161c3c34d879d0dc21aec1818321000649cc62385410a7a126494e929507694a761eb854f1e914a5637086bb0126004c00a817724ef0c3c1284c4786060a3c0dc8093188d49ce7a78953051e024c0dc806701a61a743c5870f0d361e7437086bb06423114681526587ae3d6a681c00300ce150429e8499076a0ef41eb857d0bae153c7ad495383720c840498d03013e104c01a895304ba47ee00183f5138e10f46b58ed492a7027c209803504ba000c04f8413068e0fd403389c712a61c3c3c5869d01a635ac95e4d0383720c8400180cb1a0647ec21e8e2d08723a0c03a9287013a496494f92d3059639742e08ea51dcd47ee681829703720c84049800300ce034c34e878b0e1e1ac48fd93471d92495c7639287243a37a292bd347069a254e00180670a8214f424c83b507ae254a8fdcd0306421a4c8fd91fea497000c0338ea9250e379c90ed2650a8147fe00189589d63153c75851fb813a000c797c25d004e3a9607c80de8d270a5c04981b900ce034c34e878b0e1e000c7648e970d263b1c9438ea51bd11a4e0018067069a15fc34983bc9a070c840658311000618242fe8ed51ea2027492c8ebb1a0638b4200928705de383c9358101059639b45968171262d340e76a809d24b23aec18888530372024c001806701a61a743c5870f1a063d149438e0f1d4b150408082cb09324b3a681c003069a340c1eb8f5b0a9e14f2681c00300ce0ed4349c4990a8119a634c879b0d0a3b5404e92591d76362c34940cb8372024c0338d03268e4e042e98ec7049a19a4387878b0d3a) (ReplayFast.packedGroup 6 0x254c0b5809300ce33dc42980d30d321a6c34e879b0f3a1e2c34286bb0dc21c6c368817b063220fc78a8ea11eca467c1208f1725264d4c2be834b11574614789483f82d6214c67d809306062f1c0be801104a20994965883f25b23aea41fccfb012605ac181817d000a019c120807c86330a9c00183191af51a4e30285fd0b190c660bd8cfb0126019c67b885301a61a743c586b1054e05ac32983191d76492c4ff8eb4863333ec67b8853063205ec67b8953054e05ac76a89c707ea1a4c77f865f068638647224319813a0c644a9417b99f6024c0338cf710a6034c34e878b0da21a6c3ce86e10d761a643cd868512a60ea4455817b06063a847b282410afe4a4a0bdc5fd0c0a1654153816b01262f1c5e5885502fa05ec5e2801101fe06242df82511bae20fc12f826500be367c07980bc915717f467b8605075216544298cfb12a605ac049806711563a847618f65048202742bf8cf1241e33d40f285b104b6097c90248ab9d7205ac67b85fd0c0a0ea42ca8cfb0126019c42980d30d3a1e2c36886990f361bac4a982411a06027445585d9240a0aac12f83b104b60b1c0f28228915717f430283a90b2a05ac7b2857f11561efa681c3a91daa4ba42bf8bc5063633d218cc25d0632096267bccfb054e33dc15380031a0635ee4ac8ec29a0733ec4a982a70126019c14480d30d321e6c37591ff1d2e09042e985d926d2391267dc1b9035e394267bd37512a605ac049806701a61a6c3ce86bb0dc233dc750830310aa05f40bd80110312094412f826504c235fc95c8e6e99ef1a743c586d10d321e6c37580670482482c94982c70afa173c2ec82ab07623c8218cc1e504be0c624ffc65f0bce33e430285fd19f616bc2c68cf492a70a9c778495184824b5a18cc09300ce034c34e878b0da205ac1209207063208a2457c7890ec522ae9588cf0914f197c2bf8cf48f7f33ec67b85bf19e519a64ff8f64854f05ac0018299114e01cc15386690cee3d9407c80df115e170c45546698752254497f8e2c854f229c00182a703724932153c8a7268e01cc14c816b02d2000c32a82a70cd20cb41988333058e0b8c33b8f6512a603e44a880df013222ac0d385970f7e39740c68d9492a7000c7228de901f2040406f9317013206346c14669854e229c9a38073053205ac049800300ce19dc93880d30d3a1e2c35885c51e4e3d141fd45c59eca03e44a88d7a87f73b5493b8ec2878f0c0c32f8bca854f229c9a3816b0126000c1d482a706220cc416382e325fe3d942e2810107f60f1c2a0895309320a4496743fb875217f43038523098a0fea2e2c2a7114e000c19882e3268e05ac04980671bd225441488dff01a63ac4953869a87f7024c08084a3198a332c2e292ce854f229c9a3816b0126000c03392ff1b9e034c34d869d0f3a1e2c38d870f249e19a415383fb0a7a2544748929d069a3ac468146698126019c453934725fe373c069807302d6000c7a28668a49f3b0c7b289511d623c5a334c16b249e19a2793d34700e605ac0018eff0a823c9c7a2c30310aa3a92793c49900ce3b1c25c92611bd13bfe79f8ecf1ec2467c181936b1e950a9e34e878b0e1e1a6c3ce871b0d76229c9a3816b0126000c03383fb0a8212644a883b51d22004c15343fb82d6024c7b08ecf07f63d2c758c34d26a50f1e1e38ece99d733ac2948cc49d231a743c5870f268e495c7644e87998a0eec2df8cca932706e40dd8f1c914f264c001832d067648a40b588a701f2254497f80df1d5a3d9404e88ab0b2e3a5a453c99302d64bfc7b28003065a0cec91488a71dfe467c07c8f0301be027445585971d81229e4c98003065a0cec914816b0c0a17f41d4816d1eca16542bf88a71d4936c6001832d067639326c9c28d2415264e4c980f902d6000c97f8f65188a3c5403a919f1af73c5c06f809d1d2222aa622cf651d4218142fe83a90afe165445288a701bd264e0b580030c1217f40dc8c45132614f497f85431af610248cf928705de4a7c1d88d9325a60b2c5b885c316d5364e6d886ad1cda1e6c9774409800614f40b581690caa38b404f840f242645f42a78441034e3c9c2048f3b07b2249a6bdc003075225447164993a5fe4dec7b0843d0872264c7a24c458372024c0338c4525fe214c069869d0f161c3c3588d7b1d62492c62281b90126019c001816b25fe214c069869d0f161c3c3588d7b1d621a643cd86c30d0a14f42a18541093218242fe83c91b264a1c1778ddf076207826c9ce5903b6362c0c4818d1d0e1b9c6c94d7b8006150424c853d00ce36c42a792651af5491e1578258988b05ac00192ff188a3ad475d865f01f222b445780de988b06e4049806725fe214c069816b24e60ea48cf8c4526020c0c5e3924717954c0603a800326024c2e76780f925194c0603a816b000649de32f88af1d4947e60c692e2988b06e4049806701a61a6c3ce871b0dc21aec0b5866923f203e418181eb188a101442a817b04a21054052818904be030c6cf527390a605ac00186050bfa16547a292770afe22946788bc519ea0c0c32f85b11d9e49cc67952778d361e7437086bb037205ac0498669060607ac93b817aa5c31c34953c79d0e354a3604e80dea4f7027c2074f458c0a17f479f8f450b2a197c67a8bcb19f222b42d7830319f63b1c939c09d04b2499e15880dea49f197c9c24edf9d2e))))) (q (q (q (ReplayFast.packedGroup 6 0xc329801325fe38dc18c840f00ea028c6a58f171eca03d42cb83e9011a0144029804f254219c41408e7f1b1a099c46a40e18006352c1d48075132a0fa40468051009e4a84338893a814718242fe82ef01c20c0c0518ead1bfe3d4403581eb02020b2c5998b2d0cbe16fc7a582310a821b5424c87490d6a04da051c3030c1217f417780e10b7603d40518403178e10242cb841385963aea201c3030b7603d405181770a8212642018ebb1bce104c03481010f3a1abc098440381ea01d403582cb1c1e4a7c209879d0d36034c6ef83e901ca02340278d6e82ef14346de82cb1d69028e181883b107a2c9459684010a1a10242cb840302023aec7b081eb0a8212641e481370d661ac43bb878b0ce61b9435e801704a205dc01c80a304be062405e8d9e881f0c6497f8e370bfa004c0018607081e352c78b8f650b2e0fe42868f1d1dee0574208c4c10a81103e2fe92ff0c0a165418c8e370c12004c1778303081e3ab46ff8f5125820b2c595440f86324bfc71b8013082217f4303840e8d7723ec18b890687fb0b2c6fe8e0f08120ff22ddc0031a7634ac5d68d6686334bfc71b86090bfa004c17780e1000634fc7618ec91d2e37a476a806f01ea0b2c21c81d507520c642a0849907920fa472280e51b0614ce027808c86333b3c2dd865f16e1075630285fd1d8e165418c82fd1655004e00992ff1c6e1aec94383a90a66038441f8f171ca226547b2859707d24a940ea893b031a363241fd287075238dc937883f10aa3ab472e887500d64dec1e38f2307d2034c0ea80e51b29215618192870872165c42c8bc70a1a104c732879d0d36034c0728d9907d2075241fc303250e0ea4736868907d24a940ea890f0e8f06346cf46bb8bfa18142ca853301ea195435d8f171d423c547b28c450afe165c5ec81712546251235dc5fd0c0a165403883030d763ab479b8f5124d215fc32f8bdb10ae3d2c8da8541172a0c5c0a18b2a8d770c0c2fe86050b2a3d942cb8bd9259a3ae2208c3030d76165c5f1865f08211aee7b0850d0d751bae2cb86d39cee2f7a366c1511e051aee1e38f648a67000c30285fd1a76352c6ab8d670606165c5e3895b250e16541fe8d52854f054478540139d924bfc76a84391d2e01ac0018d3f01ea386c070926f0caa18142fe8e450026034c0728d830132013c0ea83e90b1a4b349b88ecf0a7a110495180be83ab013c07a80710119004e76a84391d2e01ac34e878b0e1e004c94385411d8e12641a683190779004e34f87770e8e1a6c3ce86bb1daa10e40018d3f01ea3a5c7618ecf0a1a07540bc82a7002614ca070c0e1051e0a3475040e181c23b0a355c50d1e1519de3bb86aa8cd34cb48f7833b05d510262048e0e8b8b3b9c75f85971de5004616581368007000c32a8011013648ac0c38025020a037c07981aa881f1504207853c8023004471b4445a6ea480c75f440f89de13020b5c5fd0c0a0ea42ca8ecf063205aa204c5971bd10c6676a857f1d2d05ae76a8e971bd2197c1658b7e81c30a4c74b40cf8e3e1a12065c1bd0382381c8ce8e32802300440758ef1019600440748db08197004407580e91c9205ac06780cb00060c6403985c48197000c0b580110632032c070830310aa49d218cc3191e410fe67508f650c0a17f42ca8f150afe33c218cc0cb02d600440748303178e0c648cf925f019e3d9218cc16b01960c0c06786050bfa16545e280cf02d62f1c5e585bf002203a473640cb8196004407180e911910a9e30285fd075215fc2ca88a519ea197c98540cfa5fe032e00880eb1de1004600882a72529004600882a702d6032c067817b06320c0c5e38bcb0b860d0c73683b1866e2e3a18cc011019e4dec9048f651e3a467c21e8408819f032c0088003019e01cc9c08d6b06323c5421a8f168633174c0018d6b02d60c0c7a78bc710aa0fe406f844b1749033e18c80cb0022033c068800300ce0ec42078c3f1d423c7478a82410a8212e424c8df50202363c35686b30f361ddc34286d300fa4a4c020857d1155103e1d8831901960a9c0b580030c1217f4181840f068608b45c782ef066e4a1c72c440f881e05ac065830306323ad41208986881f004418c894f0482032c181816b130d0ec618c80cb002205ac0b480030caa10d421d83b11e3a3c5c29e8e51013e484c8be840f0a9e11040d38d8d10ba063449343b1802210ec21a82a702d60c0c1d8885b24390ec612586531e96484c13f8d9904ca280218cc011054e000c18c86771ad610d47734319854e3b6c065801102d6000c30485fd06323b8c94184371dda4a1c1a182ef045b0ec4116431980220a9c21a843b1dce216c77640cb80220a9c0b580030c1217f4065937b02f63d9421e84391d06027492c887508120d0c8cd919f250e0bbc78b817d866e08b20bdd2851de5032e00882a700062564761817b138e0fd421b80cb1d9d05ee8fd844480230a9c0b58953002205f47b2800d0cd205ec4a8806700ee18142fe8987137a26dc2df824f0b2e16c44da92af233e16520bec01100060cc40be82d51e1d05f675c895302f60a14001801106620b1c196833300ce090490586cd0f361bac15585d90ba505ee00182a712b23b4a008ccfb0126019c4a982a702f64d1c90180d30d361e7437086bb1b723c84039816b0126000c181885502fa0044128826501be03cc6ce417b99f6) (ReplayFast.packedGroup 6 0x3a646f6925500d6040411885910daa45ec3a484990d6a04ca0a3c343006a009c70a81b9012618142fe81cf028e09342c8814122f509360018d5f086e09320a3c035004e000c30285fd1a863bb42868591045a051c8bd424d800634ec699927d25ca01ac19b920682ef3d3c12685d701b2037400986090c0a17f41a1817703960bbc1288ed30606095c02783f98b220ec61f4808c84af000c69d8d431a6634ac19b82cb1635094600983430c1217f412685d702ee072c177822d0afa38540dc80930caa194c13f81a71da60c0c1d882511c8238ac6bf425180d607ac128883d046109460f5806b0daa1b443a4878b0d421b8c12b8251080209944ae80d2876318242fe82ef1d32392492a86891b0d05de0098343076205dc75a850d081d0936009824d1d920c0c0018d5700de3b9c1a18e5d066e2144077804f10aa14f404686050bfa0fa422683f890ab2e3c5ce86551e9614c42938b8d25e22e42428cec91dce194c71c424d802638540dc80930686093474b8e991c820c0c19b80ed10a22e5c5c784010a1a034c75a86cd8d3214f43cd854325dd093600983431c2a01ac0bb853d0a82150c24c86cd01e60934181885b10ba013c42a8e6900de0cdc5cb83ff17121104046485d8a9e000c6998d5b24fa0cdc5cb8b8f07fe10045c483c9085a11046958d4f170e4a1c1e98d5290b7004c778485784be4ad2126c53d0a9e150c2a083431c2a3afc7228ecd066e03b442a824d172e0ffc2008b891b8e10b42208ec71d8a0f4c5c348558c1217f4116814305dd09360dc80930c1217f40b881df0d921ddc34f80d3080209345c1928705dd1b3624c806b0372024c32a865304fe069c41f830303d6215436688571aee09940738a0704a21004962485790ae0c0c3668655034e0cdc0769223172e241c13284010ce20f240a58d6e90af000c6998e2b1a45215618184991c92361c072818d1226245c487890708020c5c1e488fb028637b241fc1b901263afc6c18e45031a039c19b832583be247c48e86c908024c12153c69f01a505de0358013068638540dc809307620ff419283031076103c2868e65066e03b45cb840101a61a7c3bb86ff0e7e0a9c0bb440f868618242fe840e907718242fe8eed0dc31434207c3f7081e08b2192c0a1068618242fe8ebf1c8a0c940bec17d07ee103e0a882ee87fb1954329827f034e0ff4181840f0d9a14347328e2b1b311b365c78a01066e09946bb440f9c92361c776818d0a1a243a1fecebf1b063914767818d066e143448e43b1800634fc6a18d3312b60c0c1d843f98b22173a1fbc6090bfa0b9c19f822c8027004c71b412d800634bc20b91811c4d004e00980db000618142fe812d07ee352c97f83fd07f23b0a1fec3f725fe48247b2885300263a849688f170006352c09681ad01b203742cb83fd039e36941f4853300d6000c6a580931b1a0394069869b0f3a1b84046825300a6099c73f43fd81b2072c07043f7825a004c06d80030c1218142fe92ff07ee355c75683fd05de37fc165840f1d920fe612e803507f1103e7a886050bfa0c0c5998b2d0b7e163459543fd87ee000c3668d5687ef4bfc429812d0026036c32a86090c0a17f41fb82ef07fa4d0c380825d034e00d41fc8093000634ec6958d671a6634dc691806b059610e4022818d01ca240c95683ff11fd0ff600986090bfa0fdc17792ff025a036406e840f07d214cc1fe47478b2e48da386c06b26b50ff630485fd05de103c32a81a707fa0c0c386859724d6244c5cb93030ce11c3675d8e6d1b3e383c1658689831a23ea1fece971b0637a472282cb031a0bf447d43f98b1a45fa1fbd2ff025a0ea400980db039607541f492a507ee007c027825d06310fde06c80dd01190c6618c830307ee3bfc1e3890f0e8e39b21fbc50d0d1239946cc8597031a244a18cced51b0639148fc8ece83ab000c32a8d6712b6357c69983c71a7e1c040d38173a3f2348a0b6cb2d164a0ffc58f412d8126004c0d6929702da38b442981731e2e3a847b28f1525a20d342bf812d1bea04040ea85971d860fdc9a18e7f008a005c335879d0d361c34069928901ca49420eac5fd1d4205b47b28f150afe000c6a586050b2a19541fc8bd902e2251477b8157034904b6750816d1eca3c542bf85fd0c0a165432a812d1302394428683f90b2e3b0c1fb8701031a069c49c41738bfa004c0b686050b2a036c30481731d5a3d44960883b02da3d4496085fd0c0a165432a81cb1e96197c9348cf5060605c476489470e02069a0b9c01302da17f43028595252e024c06d86550c120c641778f6503aa092c9a1870104b209740d3825f03ca0ff441e8ea91bce390476f8e6f069a04040c6804501ca005c0b980a6907b0b2c70543fd9d724b345958b6902e224020eac5fd0c0a16540ea83fd1d710c662fe801302da18240e5831902a20b9c1a086ab045920ee1778dff05962cac5bd8b7f06060c542d88ec91686491c5be43fd85960ff41818de883ab07542ddc303173d103e0018d3f060616ea201c0f501bd004e009809d1e5d0c662fe86050b2a000c69d8d671aa6256c4538d5e82e73a3434a40a3a55602aa009c6050bfa004c0518e37037206dc4c98f171d423b0c7b28df5250e165c2ca8f1507f215fc0b98bd881470c6471281bd0196028c6ed4319837206dc4c98df501474a1c0b64013a4de)) (q (ReplayFast.packedGroup 6 0x2e745cb885502f63d442d885e7173105ee0278073270205ec2e9416f818e004403980e102de03dc0be830303aa0ec400880c7068603840b7817d06060754104809901c20c0c0ea80f7268e01cc32a85f50c0a17f43298607230202341f88573042e093413e80c1255211040d2853902961302126c1f3043108c609d8110842f0c0c32a83250aa64b1c2e28597066e39b2104d34707fa4d1c329827f060601cc2fa86050bfa46040bd858b0ae60824375865304fe3bcc7369249244508260f9821682fb03dc1a19347088a01cc75f8ed51c8a0cdc0be83e90a66391432a81a70462360a0bed3471d7e391419b82091d9e03b421c80f7037249bc03985fd0c0e3b1c03680d30d321e6c361824d009e05f429c853d0396130412ac3f10119093621c926f03723afc72280ed00da034c34e878b0e1e0d3419b82091d9e19540d38d83107e06342a1891f124614e42df849907790826286824c82df004406380e1268e01cc9c085d302de3b4c181817b03ab19543298051009e4a8402a86710866243c48983ff121505ee07b85fd0c0e02341f8844d079105be2e985d901ee4e040dc8343268e1114937807307fa028404c80df039e04fc116850d02de399479f9383066e03b403688570de5031e97f80c7002201cc30285fd0c0e038407a817b03aa162c11b801f005a023475283f1089a09620eac0f5268e194c15c82b706820fdc1fc828082f703d432a865307d2023400d8021009e0154752917b086614dc22b414787861302070c0031ac5031e008934724de01cc00185fd0c0e264c0638d4b1e2e3b0c7288f1d01ea10dc28692ff1eca373c2cb88a901c23c54758871d0e361e2c3ce870f0d36034c0728d8d0412013c046815307a23c6c25d849b1d0d031e00893470006031c6ab8f4b25fe3d44430817b1e05031e4c98011268e49bc97f92bd03aa03d418c82b504be103c1e383fb018e0ea47b08ecf0b2e0c0c0a38255058e0b6c37185b91c0d0ea69a383a9078f3c2c2868ec1078e3c42207c43708723d821fdd347257a264c93783a91ec23b3c2cb830310b24b1412a43a980e6143411682db039e3d149a3807307f50c669a380730caa18142fe834107f2069c18c83a90b160bc411d43f981ea01cc30285fd009e023417883e90b1608ea1fbc07305e247c2008ce3700223c82128c06f04a10f2629e82598a72072c260425180a602320bdc151039d05b60b6831516b1051e1818746826704cc18d86f117b504ce5be85bf1701004e2d78cf4802304cc0098e150372024c30485fd0686004406d81471d5a3b9c7a88e5d00d60cdc076817b1e96072c1778dff24da0b2c58d8b490606170c2d88ec9230e1bca0a3c01101b6004c1a181330c1217f40a381cb05de0f2412c817704de0fdc7208e491bbe38f4165823d16da09421fbc25f0c1217f4177822d1c2a06e404983f7066e03b4936840107f2103c6f380690de616c417e8b9c881f49b403586f3240e16c411e8b490596378a1fccebb1d2601ac11e920687ef18242fe82ef1d32495419a8250879318242fe82ef068638541e483f71c8239147368ddf059616ea1fbc22d0372024c19b80ed24da1004204806901a61a7c3bb86ff07ee165c74b82cb04a10fde0dc8ebb1daa0b2c39f43c98b8a4d2491b414780260d0c00181471076350a192cb8f172e143412bc5971ec100460098343026638540dc8093000600446ab8ead1dce3d4472e806b066e03b40bd8f4b04ae028429e817d0d921ddc34f91e301a5095e7738e5d01da024c32a8d95034e0634491891f0a7a170c2a1922c82f739747a881b901264dec32f80d3185e2e7434c81710f3605ce36181d88023004c1a18133000605ec0a38173002234cc037804f01de393429e85410762000c69984ef0bfa181c0a884c084a30bf458d40119c2a06e4049833701da004475d92d30a7a05f436487770d3e034c0349297250e379a008c0ed066e06e4049806b002210e436680d2802301ac07683370372024c29e8541093205f436386c90f161ddc358869f01a610d49768101002105f62a181e082e7148c70a81b9012619540d3853d0a82150c24c81731c8239b48cd8d7700d6039c06983c90d3a377c3c592870e1e4a3c72c41738372024c19b80ed02e635fc0c687b9064905ce0dc809300d60c940c68d9f08720f240698d6f0d3a4aec3c5834d0afe1c3c1de414780260d0c099817304a2095c0be81471d69095e1a186090bfa1b84732417d81de013c1a1817d0686051c19b806f076218142fe85951e7e15fc17e8b9482fb18242fe8f610a1a05f2128c0031ace34cc4ad8d5f066e093632f8c2e82e70d0c32a81a702e6093432a81a702e639b4732850d25c60fdc0ab8670849b0cdc0a38d990463063417e890682e7000c6b38d3302e6357a0bdc3431c2a000c6a18e991c9205ec779806f028e3bb4118804f01de14f42a084ef076217f430384c10006350c0a88ed6846301ac0dc80931b0e0394069869d0f161c3c2a08499079237b4943929082ef0274329923904b1051e30485fd0dc104ce0bb809d04ba07d40f2801302663ab47738e891cba01ac11e833701da38c2099c01302ee027412c825d03ea0794013801f04be18142fe895901b2175c0a381cb02660fe40018d3b1a6649f4972806b066e38c2099c57d03ca00d40138e150372000c30285fd1a86) (q (ReplayFast.packedGroup 6 0x24da069c00302dd032e008833b065a07349ab8ddb1b7a034c0658c29060a2f1a069c01126ae0cec19681cd1bb636f46ef86550e02069c6b7818d123a0c1448740cba5fe1022008c1831e0600440658183041218242fe919d05d219d419f81871dee04cc06993470889034e00880cb030608240c3816b00de18242fe919d05d219d419f809b0caa194c116840102664d1c12c91e1030a03640e38235011a07cc13e80c10356056412b80d31c99096603780310469061e008816b00de060c8ce818701b2023412a8f5304b1095632a8653230210ca0c3c01102d601bc0c1919d013619549158187020a06ac0b180ef04a9075604880e704d201140534183819600440b4800303064d1c222832125e6352c78b8e511db601a40d88157012e03b46e080fd02ba3c6c19181c71e3a0f1c0ea43238022000c1918d4a8643032c1a18011233a000c32a85fd0c0e0c846ab8ee71cba37fc0ab80ed066e05747a48325038e3d2c2a984bf093a151460d43259e9246746ff8dc901fa01a472e87cb245606240ec86c70f161ac40988499093a15047a543218196060c9a3844500e60d0c008832102d6055c0ae825700d206f419280d9038e02341e883c701a636a47308e6501fa12741d440d38bfa467430384bf0caa154c0de934706420ec4076833701a50f1e21b938281a701a404b809b01a606140c4922e87633bac776849d0a8a306c5dd831519ad034e034809700e600c407d8235046e0b1c2be812f0d661ddc34f871101a603b41f4928b1dd90ea609886b30eee1c448c083e91caa39641a583b4864b00440658343268e111419080110647195491581ab01de026c93a4257812e032c9a38445068600448ce8ddf1bda0cdc1918257086a4a7c9c08dfc86474d1c03688711bfa4e042044321812e46740018d4324fa34ac6998069037a0cdc1908d2701fa0c8c0e38d5f086e034c34c869d0f361e2c36186b103c204bc09882c70a4a08b2191c003233a34ac0348097245606240ec86c70d921e2c3bb86b10d3e04c40698499086e15046af4321800634fc6a186531ea6348c13f826505f627f20c1c1831e41075624e870a830700448ce86090bfa0bbc0658343000619542fa86070306355c7568ee71cba37fc0b5815705960cdc6e4815d09223d2459c847923023ca20c1c0110196467430485fd05de0d0c0c1815d0bea075212bd19d1bbe37b40d980ed066e034c34c879b0d8607840ec8e030a8a0624703821d838e48aa0c1c22d0cea100404b8e15233a05ec04d80031a76350c93e8d2b1a660b2c0de833701a61a6434e879b0f161b0c358817d1a4e041496a818482fb03f409740cb819600440be8f171dee000c6a58073268e3b0c728816925e646740ae8f1b25fe08747b28f1d0b2e4bd20bec0cb268e01cc008919d0c1217f4329825706820ba40c1867523e208d4140817d003e3d4c078808d04b30fc40b14257819601cc008919d0c0a17f430382570cea08d411d8031006a47840e3817d02ba12fc8bd92ff0b1505f6065934702f9095e7a780cb04b203d4008816b00e60bc415c815702ba02349a3919d0bfa181c97f9181043a0fa422684bf0642095c7af832325ea39a2191cf5b1e76197c2518ce084af095c1918e450b2e39b2191c3230b2e3d92191c5f50caa181c2488ed51b6a3b34762865f0a8a11e465343218bea195430384911c1e10246d08e031c0e37e432f84791971095e12b8ece863300cc1d24259858e032c9a38073002246740018d571a6634ac69f8097036601a414792ff1ace10e42cb80f9043a357c32f82f103060ae412f85d90b961dd43bd878b0e061ac4374930e843b026c0e38ea4842f00cc00e83ed074508260018d4682fb000c6ab816f9a7e165c97f8d66819700440658f170006352c04d865502de1c0412e8031030a06ac0ab8ef682df467430485fd05de19d4761816d8b2e4bfc7b24133841208b2065c011233a18242fe82ef02de05ac07a806f0cea026c32a808d01961c0412e8031030a06ac9818157045a0ae42218216819700448ce86090bfa0bbc97f885301960d040b780f500de05ac0468675233a0ae4221813282d701440b5413382da3c0a065c16f01ea17d430486050bfa055c0ae821d040a05ac32482f9066604cc15780ca82d7026c32a9308819701bc0b48675233a026c30285fd0c0e02348c083e9089a0d8c2608539006e032c07d816b04b23ab46ff82cb02f909660b584090b2e104c0be416b82d63b1a099c16f06661814304821d040a03d4037919d02f619d404d86070632013c046918107d20d8c01b80fb04b23ab46ff82cb026509660bd840904b204ce0de86050bfa163409786b10f161bf41918f650b6204ca18cc65305020ada10ec16f02ae17d4302865300a646042b9821c82db08b420483ff04b205b210ec09b0caa086410e803104e64c1a12cc2cb1d2e165c75d42179e0608261ff8df102da0b2c74e416d82da2cda0eac64905f105f62fe8607098a05ec09786b10f161bf418f824f13e20c847a1417b80d201ac6f3416f8cea467404d80031a76355c6998d2b00d60a4c04b81b305964bfc6b384390b2e34fc8fe93430e02097412f8d371a4600c40728045014647841ff81c716e2197c6af4011802238da063c0350749004679080c7068600449a380030ca605bc6ab8ee71cba3b2442883370606) (ReplayFast.packedGroup 6 0x22be22980de915715642cf451588c61452007d29b001e08aa454c09708721ab2453c01d042502ce29080b301be229604c81a690eb22bc2c0487183b21d54053486180b602fa42ec05d0431216e067808090b3010c03480e510aa05f442bc3c10d2121560ca80a690a7185410c48518a3606aa41fc5e30ba120f60e1810b030120ee2d584328f9706f4165812e8acf159c30847bf8a3a1ee630b865c8f47147c32e479f86ba0d6c30840d38596034c90f82288f3b000c32e479b86ae0e7a3c9c3e707991e2e12f82148f0f079c6c5921904511e1603f933701511dee1e092328ef319340ec47778a8614ea3bac5e50cb91dce148929a8ee31694140476b839a3a923b3c1cd01bd1d96272846b0df11d861a483b48eb7072403880de8eb3076c0548755a57e1b123a9c03b031a060a3a5c0a70e93045c3a3c6a90d291c1696e86a924fe1c1403f47458a3a124239fc03b00f91cee01a82188e730d441cf4735806a0e82398c6130cb91c9e23c81188e4b04c49ac81788cef19dc00b471d86a2032a38dc2c7259d09e613c865c8e33147432e4717a4321712389c42f0cb91c3e08081af0d2a1a5c93f864d025e0764163833306511bfe05386ff0d291c26079842d01811c1e1a883a28e0b046426581308e074884040435786ae0d543084701a436170a37fd2dd00f91bde34e854685db118c1b8847a85cb0b9430182ec8de708bc378c713076d1b96372936f063d173621f85cc8dd706ec91240a38122028a374c09526651b8603692ea8dbf024499c46dd8c2646320bec1b102f91b560d88d8e8b8306c42e046d38122498a368c00312b51b3602e82128103019c040407d80ce01f2041c067010501fe033807e810b019c042422980d608a2055c091015502be04880ae84a702541294179812605e21dcc06d07710ede03683b6814f02440534407812e101a1dac06d07690ef603683bc877701b41dd422b80d608aa117c06b045d04de0348136826301a4098413580d204d2097c069025d101604b84048153024405440ad812202b2205c097081504b6309812c8d971e4c3b246c98f261cd235ec7930ded1ae63c987588d6b1e7c39246498f161922359c78b0e711ac63c586ca8d531e2c35446ad8f36233a2e5c79b0b951aae3cd87728d431e6c38c469f8e0a1b7234ec7550ea51a6e3aa87448d331d5439846938f0a1dc2344c7850ecd19d63c287268ce71e1438b46718f0a1d6a2f8c7a30be119be3d1876a8cd71e8c3b046698e061d2a333c7030e75193e3a487788c9b1ddc36445f58f3a17d2325c79d0e1117c63c385f0802f19cc00b46498cde005a2fac66b002d172e3338016830703a403381828b8b01ac6c945c3820216ee03492448b73147c8e1457b8c26193a2bcc07522f515de07b9178818b026406240c1813203022bac6150ae908d60398234847301cc11c423780e608da11dc0730475096e04e825a8923185c248414980e2052205fc099017d02f604c80bc8187026406145738c2a15ca299c6150af513c630a8576892f18542bc44958c2e125a249c6170925123e30b848e888b185c24a408d80de0232209c6130c95103e309864c8303026c0c04185813606121e5c07507950f3603a83cc80270fd4009425d813a0972204c62f237110061ac919087fb014c26143fb8006359a1fcc0031abd0fde0018d5a879f000c6ab43c98006354a1e3c0031a9d0ec60018d428753000c69f4325800634ea191c0031a6d0c860018d3284b3000c69542578006349a12ac0031a4508b60018d2e830f000c6a54183a68201f20bdc25f042505be07592c28267169c32e412d89e218c432440d3837201ac1659334819701d41e74013802218242fe8013233a19a2009c0110caa032c19580d30e0248540d382af0ba63d94349801302de38da009c01101960cac0699215055e174c3498f65025a004a069c0cb0266034c096801125f20cc40e48b6b0412013c0e691f723ea02344db92ff0d2633c411283f119a104b671b8011019604b2069c1331c6e00440658331039a072497c86550bfa181c0d380d3030633e449d867102f6056425f855319d5060e0088331039a1aaa069c00312b6034a099c0cb00224be4099417b9cca06346cc416b8a5228aa096c331039a4be435540cb80220c4432a85f50c1217f406582eb03920cb4096816b0e0248540d382af029619c40a981430c9a1504479817b0d56388a0bdc941127a24fc0b6c5b122d105ae09685fd0c12032c175816d02d605ea0b7c16f0da605c44a58f35129105ee32a81a7029619c4479416f99f21efc2db8cf082db00442fe860905d648a400881c901ea026406f40138f7e16c4009416b819604ce0b68ec0825b0824065c2c70196004419d832d01b2037406d865501c20ae4096804f011a055c0d28443017d04b6008833b0caa069c0ab86712619034e0018d331c6e19540d38d23031a24ea065c0cb00220cec19681cd01b64d5c36f817b012e0c4432a80d326861c0490a825d034e097c00f813304aa055c96486710d5a1ac43cd878b0d221af40968e13247e4942096c25f012e05bc6b9812d02d505be04b810102f21c1c1ff816b81ca02b2099c0031a5e34cc4ad8d371a460404022818d01ca029c0bc86910f361ae2069c01106760cb406981cd02da195470d8e451d9e14340ae81570aa63b340d28e730a8a)))) (q (q (ReplayFast.packedGroup 6 0x3f6a6bdc31b22d135de1058d738ab215b26b7c0db013e0cc40084d6b87fe143a6b3c4e71ac718c48dc4d5f87fe167a6adc02d0425355e42982809a9f169413f4d3f84fe035415c4d3b8502206e00d802d0431205e40d8816859f1884167481b9a7640fc0c88ffc902f34fc83e42cf859e190c3ccc6810f31202e1fe83448047008c3fd83090f6d201e293851085ff00ec059c07f266e1b4a011cd4f0056036c6a58149237e1fec011809b0166354c40588071036205c26b8827013e027404d83ff21d60bfc8464d538132026c28d81a69a9f00ac06d8d4b0292026404d81a3029a20cc318840e9a97026404d814f0345351e06a82b69a8718c427a840e9a7f40c40ca8fee9a77062c0c68fe09a6f064480149a983f608da4d0c05b0181266e4d489a106e6266a699c20104061842697c1f3046d102e21a834d077a4b842054d2b81f2116a693c06b03ce172a1ddc57f0775348e04b84370d59340e07380ed1ed533ee0e2818099f3188c33147a18f421e3267bc55922e533462b78887a2e2190243ec07119a121de43e887706ee221a43ec37906e221f2675c8fb0b3533862ee8cd78cfa1e52333c6670d1d334603a84bc8e4f012c3934c4584824032353c3d908f201fc3538118987f17d4343470b80d21c2a5edc061006d2f2e2b186370c21070e14281e904c2094a085c1c3021605225d2c4ad07992e7e0e28328924f249c2a34b9d8d361eac3a186930b6216642f4866096d7148405d81aa94ab154c2818458867f18cc52a833f060a0c241838bcb173a2e7c5ed88ed16d627725cfc309060a18cc318862f0c3218045468a8511c22934544851b06360aec28285530922148c54191c908c22a3c3d2855b0f112e763198a55067e0c141848307179618c431786190be617f45cf8a8d150a238452689d10a520c6c92e87ab0d3a2e7432e85a517492e7628f8b9d15052e7e183830905ee30fc5cf88c6987f0bdc1828309060e2f2c5b588f111d2237418d925d0f5219f41a28299055e30fc47a4bcb952a27a45b588f8867f18cc52a8bcb17b629f419f8a7097b70bdc2828163068207241984b9f86820cc406c81c5039206940d1815f0a42013c060433f97960bdc3178a750c6218645368529173e2f6c46f830f139e334419f82af188a29e43be85b716d9334646f830f139e0c4492e87a90cfa0d14622c299055e29e461fc5b70bb92f6e2948341062249743d5869d17b52e7e52a863114da14a45e582f70c5e29d431986190be617f432e8b9f139e0c3c46f8341185347bc0d24bcb8c5e29d431986310c3217cc2fe8a7d14ca0c2c18689cf11be29b45258317179629c4294925d0f561a745cf865d17b7147c5ce8a6a9797299418688df0616273c53e862f14ea18642f985fd0a362dec32e8523173f16945cf8a78973b13242a34b6d99a6198252acbcb14aa2e7453e8b6d022618cc31886190be617f45368a4b14f2299418b85b706160c3433189cf11be1e94092872b14d62e242308a710902146c32e85ab0b5229a41bc8a72979729545ce8a7d022618cc31885f30bfa29b45258a65062e0c2c18689cf11be1694092865d14d6146c5be8a70978b0bdc5c04b9d85ee2954089863114fa29b45d68a6b173a2e045384bad85ee2f1252acb6d175a0bdc52a8bc58a021942337c5170cdd29565b68bad05ee0c2408986330c62295447c88e911ba239c18d8b7d11da2e06282865094ab2db45d682f7060e044c31986310c320d041a2831105320cc40e68b7b178a0abc5ed8b8114a6298c5be8a54970318c4183831117022f164ee89d913ae2df44f44b8185320c4431986310c5e186415785d504762e045708bcb15b92e0630c8bdb178a2e025edcafb15ee2f2e2db87830cc52f165be8b89162e27c43974b8195a22b1456689690a522e025d6c30706120c1408986330c6218642f985fd13a229344708a95150a0c6c0928a8316fa2a24282851b0cba154c2d28523174b2a445cfc5b723612436486830d17152e765be831106812e662ab856c97131184264847c970308942db90dc96fb11845be4b6d8c6618c43178b8116d92e0e34e87aa97030c241828113151a2c3456c88f114ba0bdc092831b06822b242308331039a2dec5798b7d8992497423e872d8e5a1e9a5bdc50516e3146c2a94b6d8c5e29d25b5c2f706820d141568331038a07240d1816302be02d4283808c96d3145c32e4b598a2e123a5a4c63308252cde0828180966716c43314b1f8bfa197258dc60b0ae528ae17b840e93ff0d648c949fd8c0246e2337c553083b0d143b58340874f19bc20e439d873a00841d349f18cfa177a4e3c0f3018126f602d8427136f0d4c1cf49b58a4e15224cac72b0eae15ac2f6847a93271184395847a930f185432e49818286257631c84c492b718e41744959871e254e235849292a30e3c24a43558c1615d42b9806106aa0e7a4a7c46b0921252e1ca8496929318e40a182e88b3b16c42ce47238abe15ca337c66f0e45251e3958529128b1d3c2a3493f8c72050c27484be927b0e3c8d4493b8ac200da289c5270a2524e63c786428267185409949278e9e1d44395879108fa17ac321491f82521112489c5610abe00da487c4d708fa044c0d5490b824a1242483c2af0685240e0ad81a4920319d43a148ff812e025445548fb8f221dba46ad331119f1d04464c7910c85) (q (ReplayFast.packedGroup 6 0x14641cf44118fa604cc6d687c91c7a395420883d11c56035c22c88972311395603a806f1ca339447e74e4d8032271c722c5a50cb91f263e981331b5a39343e4884380ea01bc6ac8d5107a635323e4c06f1faa210c22384111caa462403780751f4601cc7d580d7004e16ac21882b704b63dcc7db8e45047a1f2272ac06f1ca30f4c7e5484388220064013884310a64622726c7d3026636b420883d1085638ac8c4441181ba01d403886070bfa1042724c06f110a0ec2722c26504d23e82720c2671f6138ae01480190c2e18541d14dad80de3f5a099c7d30fae01bc099854f02b63f0a44acdad07512216039806f0052463c441c013079d21de43b888506e62252099c7d30fae04cc1ea80750a9e220a099c7d30fae153c099488382b6443a099c3d10aa213ec099815b221504ce001802900320e8c099839e8fa71f4c40c47d78b2601bc12b83d101ae39041ea83d71106415482790570a9e38aa276c2410fad07be31884ed237107b60f781ed0be138b62f8878c8fa7150c3e98e2d1c8301bc7c24e2d8a86191c71687d300de3f140ad87d31c7b01bc7ea4e398aba15d2719c02500321474290812a9c63182c2ff84c090f321e47d74e1f8526387a716c4db105d22863e8865c8fa71f4c4504e2b88ae1f443a848a181ba01d429e914a8fa738ac3e983d507ae22840ad913a91430f5c1e887d31c56056c06b845708521f447aa88a09c570f4406b859307aa220c82784570fa210a4450459380ea414a2c7c5930bfe163a493c51d129d220e01480190c2e18541d18dc28fa7411c038806f02ca1f4c1e8864700ea142424587e3a21a0f5488847d3898e13a471583d507a2220c06b845d08ae1f4c03990c9221a3c3412084290eea43ca3e9c6470fc6249c3e94e2b80ea4442713c091007602a434a869125ba49fc356807d044604ba08cc19502312db65b69081032240025b6c19503163fca3ecc6350fb122f630d8660916319ec1de48a19106197244bc0290032168c2d083a08e7b0374012917503011446231847b0e521cf4288818b022d220e06e806f0a7a0fe243dc7471efa3d9c0c68f7a8e8f1d1c7b581911f1d1d1e0ca818b1ed104660548747023121be2d0857286ff0dfc325868690cf11848e74849855e0d12410c63305e6104a323c647104221248dc484f81ba14f2424c0dd0c6214fa410c64722ae208403890749043208424f884780ea452a422c07500e201bc7e98f8b093e3f32410c0710c8e01d425e880c8fa3035c22e85a308ad1d3e86d914b0afe456a323c4c700ea01cc283850109ea219c32382f50fa21d3c42288210b26211c2d688a3113a189c44b48478c5a01d403985930b5a20dc44b8818908b01d40398847108a213c42486250b261f6e2a385ad16da1d323a7c57d0e9e08943ed486789ea140428384c71692370443387db1091219e6e08b4901ba13d429f8507098e38ac43d832f220a21bc433862b07662282433c883062e219a437c86f062e22f243dc0dd09ea14fc7158507098e104c317887b0681228606e853f00e6228c44e88a10a8e1d3466986610afe436a43dc31110f622c41d988a31c4e2272458c8bd1c4e22c243dc8831c4e21ea715c075221d389e30c8e2390fe199244bc66110ff1bdc3d54879847a3eea421c019004e169c2d5821a8ea310a432e474f80e601bc421887f1162225c450884908c218b42a3874f0ea21cac364847b094a0f547d74843901a388c43d88791086151a711c07500e60ecc869484388c21d4436491cf100521062d485328fb7210442388451c46210a3ecc07500e638923e8c07500e61f5c3ea87d10fa611842a3874f0ea21cac36491a7239e0ddc3ed87d91c4b15742c84e2388c2473c2a387330e991c662d187189c3718e43cf4e1986920f4c1da4e15852a08aa709c51f091d1c8684f8241212d193e1a9840c8b9307f411a4407880e17243278720826f06dc08081369c1f0d843084725836e04040c587249c1703bc0464e07834e2144610c10523c12efe6108305177d1d0e34987429c0701c403781609bff1e3c3ab856a9bfb11ac31c86109bf3032c1f946f989fa1be26fac3771be315642b54ded86e615aa5cec527173a17b42f58de98b3248443304de78baa3d925cec527173a22e26f1c3771329377e0d381a500ae03026edc55d0ae526de2ba857300c226da45dc639097522e6293850e909b16bc2ad8598909716ac05d827e8fc30e0c1c980368633007418c47df853217723eec02d046a1f9c6a787f50fba21343f08dcf11751f763f38d4f0fea212c3ee87df0ba216bc88d484b8fce353c3fa809f013a212c87291150ba222e42cb911a90971f9c6a787f50ba200b411a8dcf1096446a6ebc6b90f01212e2d7884a9b9f089486447fb8a02103a3f3c7e70ff53726872901904ca43ca6e3c20b0add21d611288748ea706bc3a94dc18c5e104a3f3c3070fcd36f630585749b73334c3314db58d3211ea6d8c5a10cb936a61ff91629b3b13cc25f4d8fa07a40bc0c68fde8feb0bdc4198d8f0fce1fd46cc8d9d053218846d2c6411b4327c43ca4d9f8132006c04e802d04320a026cecd4f1059366604c809d04fe09ec2d4881a9b2b13dc2474d4f813202741578d4e9b27196c13f4d8f860e1fea0d4c0990136147c09281a89b1b044c0d44d878c4219026c1c51709c6253a6bfd039031a) (ReplayFast.packedGroup 6 0x3e1b483d50266398407e83d101ae019407481b1017a154422b845d082a10a421784230446003c202901321ea065421a8e26817b0da41ea8133000639841e8806502de003c05e87d1019a0884798865c819b0f4406b8457082a1174032800f01d20f5401e80fd03c21014809817b019a42c2202c1b101d203f42f1901f227e065421e8e2683c30f4471587d10f3902f60d880e9007a03f401480190a86153c27d80bd080a0e7c20a84470eb2078470f902883c303a406b927f0d8e078419982b9202910160d880fd080a49fc36381db032a407a05ec543036203a400180d700320884202927f232e1b1c34581db03c2362c0c48333017e02f422382b91dba09e485844059c3e44f2110ce2b0f9105be0d880e906d20f54099803d0006398407e83d100e608842a784fb080a05bc70f8eb30f9243320b7c54301d2035c039801924fe1b1c0ed818902de02fa202ce610a9e150c0d8813301fa0da40398405201243340ca877b1c3d1016730854f02660da41e88073005200641cf841501fa403486d8e7f10ae387a110c0e9007a131c07e80d700e6115c20a82210446108480690d5023339fc08c8435069a1a5434886a924fe1a8470f85110809088e03990ce8443035c22b807302df10b4867400f836203a407e816f04820a1c34292dd0782490c36a83b3075e003a0bdc195012203a401e80650032009c61f807d04421abc95f817b014d08860d880e9007a03f40be86d5044608841d583af0d7d30fe0ca81b101d200f4343868b257e19341d6c0a706160762066c09103ce03346c583ab187d03360f3823f0122038c6c586850782490c6938131075a033411547258a1a1c92730c1330226380a714c19503163fd2113c043012203f40d88e7f01ca1a54348927f0c921ab4113812e8f93225c06b842d08ae1f2432e4e1f837e128c0984b1b84d2029a3e5c377099644c23d6c1bd1c3d0da61b48075214d1c3e18a8e548e0b04cc089807100de057a1b4c369036201c403a906e86d32c6c09980e9007a0f4406e80d700ea009438284570fa210547148e871d12398428e8521085206045b687ad0f761c3c1b487cb0d2a39fc81147cb81d200f403a807100ca4b7403e906f24fe03f40be82210c911c3e06e807500e24074834908b1cfe03f43878695223a49fc3e54e8982260f4403a80710c2a19647158dfb1e4a36440d580fd032a04641bb87c09d0f035c1e887d108ae01d42178f411cc138a603a807321a51c1658d81331d121b1c7438e2925ba03a401e807500de0f241e8807300e23a3482d8ea701fa1c146d690d09d1b03a403a806f0792044c1e880711b163a340b08dad8aa236b2746c0750032009c4298e849d0f2c6c099803d0d8a4afc089807500e601c4037806510a23a1c3d68161098e13ec27785050f761ef43e284610c3e18fc3ca878d0ce61ccc1ed84a906e20da407e8e7f0bea07b48054e898a862c6c07481db1d0f01d40998e29032a408a714c18b0312037406b8025003202fc28c818100ea01bc1e483d11c5236b273fc1951cfd3a0e04a81eb0be939fe07280a89cef18e417747c98052006428b87c88eb306543ac4e738086039408c4e658c161112726c5e30b1d2c6e03780751f9d104628e839516361112099c133082239340378e649c9b10440378fc49b5b197406b84311c9a1162681c06f00ca36b43518d0301ca3dba6d6c2871b590ef621d806f0e2a0ef42be857f0baa3f62737c3d101ae11642d0887787a221da736c52301ba01d4038806f0052009430385fd04b2463c8f084c509461b4444d4e6582b63e1271eccd70bb536b61468fb08fc701c40378f8c8b270b2c2e044119c7a10446d685928823104403a87e2815709a40554e5d8f2a191271ec3d5082204cc03a87e302b6413a208c13307a2035c0148019082212261cf84fb08ad1046208813302b60f442444e33852a028a244c06f04ae1222114c1e7045136b60ad81328fab19fc322448988521222276c2090cb910461e8841100de0824244c8971c561972208c3d1026600a400c848908520e7a099c13307a200a401280190822146428d8517073e1f5409584ec908f187c32147d5804a0064095807500de1f547c083d920951f561eb83d31efd1046038806f08220582276c07500de3e0c82883d52099104609983d101ae38cc22b4133908e04cc2088e5d0a4621f4276807300e236b487f90d90faa41ca6d6c52310fa13b41e880d708ae01d4039807100ca43e483690d1108603ac0df8241050e108421691412042348c01d868500f913b603a83d709da22742a290a689db0f5c03a807300e21274267905d09da416a3eac4a304821f52423c1330a4621f47328e3d108e01d4038806f1b5939a61fb865c9ccb39740994e6180ea01bc1e4865c9cbb148c2a94e5999ae4bda6d6cf891f3212742a2889c908f01bc24d889d0a8a3e7a208c4110265210e89983d9229110461e88075082238ac42187d78fa63ce41ec8f248fa70f541eb913a8823221429183d10cba154c3e8413387a21f5c3e981330822211c1ea83d71cb236b42a691389cb31044423813307a20f541eb8e591c563caa72cc3d707aa000c1e8865d112e44ea423c13300ea452420883d90fa6211c2a6800307a201d48998f410cba225e06b842b112e11623c3c23f0f0d39563d092f69b5b00a400c848d0f93))) (q (ReplayFast.packedGroup 6 0x1e443d34ec58c1617fc25d4ec3871a376a760c3650ae53afe1b28dda9d770d4c2b94eb986ca125a75ac8f7061a2a4a759c78f0c811f0e30d876f8f861dba758c78f0c893ab63b6877f8efe176a754c2f7082532d631185b70cc1018e0448062995f32bc65a4ea181f20ae2657c5b7195d31be2d885bf18dd32c62d885bf19613a762d885bf1611314e26884db18a522e623188b89d3311cc3084ccf8a62333a74bc3111ca92576239814512b93a4e4ca878e9d23149c72a4e8d80c20862744c50723713a1e17c815e9d07008410c4e7f89ae120a737c2ad050539b65358305150539862a591ab0c8939261828a7c8f4316bc65946438f42190a716c5290a9131ce1bb91a68d531aa46394e29871a125a713c6990c3e1e5c31f4e158b6247aa705c8f9061a2a52703c211092d1e463c892f69bff16dc67c42e585e20b926fec78f239937de007880291f7058c1f7815e8b3b23ec2ce4dad95160c344774d9591e60c345474d8b94f20c2447a4c6189aa135c2648c60979f2f3c2df8bd49abb29c418488ec9aaf239c1848a6a9a872c242df8b169a83186c3108a629a6f29cc18488ee9a0731b44cc4c7189ae132456f4c6d861a0c1446f4c3f85f23c125cec4d509ae2aa258dca77061223ca4ccc8e10612299248dca7f060a299a486c8e30612299a203c439080d234628d8e068237012c08d436988760da2110c0ed044101960728064919b195c6ab41db81d2076a069c29301a512a630f84a881570114055484380d63a0a3e9c7d31085232e2d88b9c9143185c6fe43bb887a0eea42ac04310a91ba614786e88dc30a4437046df80761b7a44ec5171b2922460218e7e911707247964885862e472243bc1cd065d05f6034817c8da7038c369487181e247b23f1c185006648ac8c781c500211c6e013825d004a03748f0926f00e201bc12c822d020201d41e48029231e0f3c21a8e4900e60c941438e6d07f2150424c81b7002249f438d83308cf7071c33d47d9809e382a3e8c2f71a851f2609284448f8b0a641a147c38f2219023e0c4e5091d1ef627984bc8db31d5c36c411b88f2046a3ddc031003a08623d8c1f304711ebe2ef8cd70c891e7690d807e87730d241dc477b839a14f23acc05d02551d4648683050612246a3a3d1152236165c87244a9899a1184254473d861e279a382ce291a6e420a37fc517092118a6314861f0c4a346235cc6390c6e0f2a34dc7410d361ae43d5856d0bd2199236ac6a918e216bc63a46a98b6e16c463646a18c6e15742c5468386f20ddc4cc44898076122233dc10f23c119b646588d106f223322f2c61106ae15462b28036817b186c05e453b86a24642288c1fb04b5122607186fe88ef0b5c8f744319186231c10588ee880b0ad42d282b8875f146c72243ab8b6e198c3d386bd0d960b342f7858086d3024c036849b037619ec70c417b8c3a155c6ff864082df05bc44884d1111505be26b84cd113904ce716864081af15fc70a400f80e20da400780d70fc60f5c83940d782f6003c1b483d102660f540b780d7075601c4037825911410eae038842920d5035e1e880d708ad089e29081aa8443065458d417b801e0da41e8813307aa05bc2a8807100de096432e889720d505be0388e2b1bed04ce00787e28233147422240d18bf217cc26240bd8d061982032c0430eb1003e73081330e0a0da4007817b075e05bc1e88365017a105402184c701fa01cc03780651f2a3eb4072811880cb01bc0328f9f0086024407e81b101ca034473f416f880a03f41e880dd00e601bc1108f751ed63db404b843502de3dbc14384310932128c7bb82238a9e14ea0b7c3d1017a10a4715877502dd034634a92bf24fe088c09880d10756089a0bdc3af02f50ef62628508875f00a48c7417b86d2398400783af02f604cc07e807300de019401383bd1f363eb47e48fb903620d2402580ed050e088c95f85f51d06079c7d98fa504b6097c13788551ee910c60d880ed0e15108e1098496877b0da41a684350e0a1014730800f075e05ec09983d101ae01bc21183bd08ae1f4420a84330bca1964290851d00961cf43a387bb08ee0ddc3e08431091213d432384a30f7912260d8800f1cc2131c09980fd07a201cc03780650a121f1424c87d90c8a04c43e1878d0d5e187495f85f51cfe07b47b643bd880a0ebc03785510a9e13ec1de81b1037e3e721dec4890cba01bc0138511082a20ec223825b1f3e01cc0378faf069a10d40378065044e340c7bb84a307791796039806f00ca3ea47cb82271ee114460378e6f1f95122603786570c2a35342198876884710d407e83d100e601bc211854f1b5a35746988d391a8206fc25180ed050e1c2a211c3d101ae115c3e8842f084510c60378f9e884701bc6b0865c880b03743368010875f01bc0148097075e463c1e743af875e025c0378405085e10942188d550cb910161e880d700de115c3d784fb1b5a1ec41b88d4c875f02440378f7884471abc9a583af026105ee0078e6106d205ec09941e181ca21c20bdc88507a2035c03a807300de35840b785e50bc6163c7ec817b0aa2115c39e8521085e1d1c3e1857f1f5d05ee0378d6102de22143ba416f87a2035c22c845d02f615442d5816e82f7035c15b416f910a1972066c551130d003e007836907aa3984852800307a238ac44b8751017b035c01480190911) (q (ReplayFast.packedGroup 6 0x31e465f84d51a092dbe26c84d718d12c968e68b2523d52d5e5ab8c08967b2dbc8e6878f0e564cac59e8d7b171d2a4e549830514f52ce65c5831b16712cc618b831516612dbe59c8d7b17152d6e5db8bc917562f4c82e8ba096af30b42938c3496a72dbc5ab8b5b16a641745ba4b25a3ce1e3c18a872b16424cac59252038a361cc2084c107021218425b0c61b16c120ee290883aa3ff0bbc173813f029a47f68f081a2a26318cc89847ff8fee0c143ff4c09981230b460b905d17f533e618a8cf8a3f72a2453f8a8715022a0c293905ca3f3037c05888d0a3ef0c544b051f18c3a337a633c64125ee319a8f6ca4d063629923c8c7911179479e18b91eaa3c7146c32e51d3803200a40378075074a0fca8e7cadd09a62a9a8e2cbed09a630328dac6350b1946ae53f91a98ab237b2671c61b0c3e338a2cfc24b07ea167a197c0d9065d469e1a883caa33715642cc4cc788c6118466344eb878613ac1f9518d8c423dba627c379189d461e28284088eff1d5c3bf4b618c4a189c5b04a2b8a0a28aa627c377189d46061b98dc69933118c2338c98a2f7134464a46c1852e03fc3604563a36a0d122a8c5630aa145e62988a2ca2e31e447e145e58c6a17927a8c5591ea1190e30d86429cbb39742b648c9a4ba23243d34a2389a2135c51148d589a223528a5c3651f6539763388e5c9b7318fc8b88d728efb36e43be5141816e089a89ecdc712e944e623482bf0f113dfe7bf89e89f3314847cc513185ea104a0b5c52702d5447609285010921443e2df8a12a21715642cd51059d3a43e62d78b0c9baf375c2ef50f58ab618ac2d790eb844a160286ec14d034943461c58fb28e871d0c2cc50cda19a2a2a867c377152d433618589dea1631e7c065508d8a7a12fa845c57300c2084a46ac61f11a91dbe30e876f1099420e15087aea10316dc3ea507d88e20efc1b1507588e21842839c29d0f5d41b62d88fa8928f13544a391a6a0d30c2c4e9467589aa19d282ec37109aa416e8e2932aa0af141c7dd50558a5232d2829c7e10ae541462d88ecea09b01848f3839ea0970ffc426503f872613c281ec1f30b213bb62d886270cc1335e1b891a68cef3e9466b91d2857b15747764117857e0af433b8116a06307a432486e3265140be2ae84f09ddb0f0c77650298b4238e24a2c5a10a6519d623183710cea4cac1ff872b20062512810c46307fe135433ac3710ce9407602181b503c119d623d84190cea1cba45ccabd16322aa45768b1107fe0dc445c890192021062809c1431ced40362d885daa017007c01a839e919f0ffc467480788c6201a675c527141d329e6758640994b189c3314c938a42169c01080b707323f3262dcca709b6316a3eac29d1f510eae31383aa88ff1f5423f4c5d98ba3042633c61d161931864eb830b15052e765ce8aa915f213545674b9d98c22e7426d8a9898c32a7c26c8ac498bb136c5f64c558fb2057a629cc5518c2314c8054c5598aa31746334c55992632942698c5498bb133426c8c5c99ab46442c74c6798ce132c66a500b9932133c62c50098c36188430e8b7e9e930ffc7a44f6d8a4e3db2801cb131ffb149c5744ff589a22a6a79acf3513a93fce4ec830b15093fbe7f78aef0a4a2b827f7c5290a4e2b4a7f0c963061625327efc9e506162a427edc0f1056d3f4e0d580ef02c13f368c784329b6318546d84fc98b4e15ca7e1c5b11179232e1ff88ca9f770bdc3284f9b8a3e3e6a7dcce3d23993ede29484d110fe22f27d9c51f024a13fc24a4fb1824a06aa7b6c3ff1ed93eb6300848523713eae29888bc9f53338497b4fa58b6e176a7d1d1910b213b0e2d38ec29f43169c1ca85729f3b14c43304f9b8a02049424a4f998b461cc278acf1511e533062938cc09f2b0c5c92e4f4b9e962a4a7c7cb6f185a0c5c67e4f8b8c6e15943084f858a62149c66a4f83861e23e27c0c51f0f9133362988ccc8e7b1cf447b4f7f841625ea7bed1710c7d1f0e3e18f1a9ef716846ed4f778c6a18427bac4ff09213dce31b85e4884716842114f71a35a47327b7c8871be13db678d92111ebd3c9e79389e29ed736d46f84f6986ee37d46dacdb50eb93c862308cc89e273c4c7904f67951a0c2c4f04f6180c20e8a7afc5bf0c4619827adc37913293d4610591729e970c2c4f34f49950e0c2c4ed4f4593d20c2c54a46318c62184279fc5f30bee162a79dc9d7061e239a79bc01f04693cd61858a809d5318bc7544f2f8a521982796c30f11dd19ae335878c9e57135c579493b8a6615d41cc893a9e5314a42a34f2786162a3a791c635078612ea3f4c7e913d13c86463830b11c1383e02c80c486bf0d7c7074f1d899a135c6664423806a00842114f1b8ab616fc2cc4f1781f20ad2789c30d1e253c5618789e29e270c3c4e8442386c20d4c2114f1180b202fa781c0591dff03cc05f4dfd932a37f277bc8e5061a2a0275dcebb08193bce2d685e69de30de48d24eed8c6a162a775c30911c533062948cc0923f14741cb891e9193186c4644881801e2202773c0f701193b8e23180bb121f135c48786449dbf0c1453a4edb94e20c145444ed794de0c145434ed582861ef2769c5210e613b3e31383170cc53b361b0918e921f14843c7872b121d3b2618488ea8267156c30e81329d770d8475d4203840607d42ba48cf8c36135c46788b89d8f23c41868a8c8f23) (ReplayFast.packedGroup 6 0xc8a790c0d50569101e1a685970afe101a724c3050616273a675c31314c517967b985e519ab0be42849116993f095c50c88430c2a171c0088774979f46d466a48bba646069a45bc9811175197e2d0865e9087147c2908bcf0b42317432fcf7b209a38e205ecf4523f6210c7a588b70cbe02f263cc31122d12f3e28d8b3d8a421c2250cce9905691c362d0857484af05e42d0870d0a36069c0d582570f8e241a386c1790b421854386851f0cba2cf42d0851f04ad171e211918e875348542e382650751095e30a865d0c0a1c6c12b84968e1b05e42d086150e1a286432e8257167b0abc91e4b1d83ea096a12bc1a70356327436640bd817a095a50dc60d03ee422a50cca19055e0d0c424852105e226f41984a198a421c342d08a190246084c01a8561073e15ca50cc5210e1a05e40d188a723c226f606c8456914f00c4453497f80c215ca386c1790b421854386865d0c0a125c38dc71b034e06ac04d8c9d020a1f1c02f801111730d4c01b4257917229c205ec0bd0a4e095c18389da917347343c7872b060e289450d8a1905da28c244ac40d0abe0d4c24b484390862be41e391ea9087210c8e691eb0f1a334c59e91d090e30c1c4f44187997e061c682484391722b3a386c70d0b4238e42eb470d8a4216842f3870981f2115a376c0fd02610f261578282830f347463c8c8f204233f20bcc3c90fb2168430a81790a3e19743028187092e252c02d927b00221bb4191851f06760ec43758675193a470a376c84910e203020c3c3c90c2a16840bc851f0cba1f6437681870e120f2430a85a10a3e197430285fd0c0e0cec99e81250b4211146c183891f463172384c05910920d1410981f32426220a376c6150b4205e428f865d23860164303851f033a32742228213072a2c720c3c6150b42147c32e9213002105e61e485a1030e05e4290894500b6305a33ac2af04ba09f21e3cbcf060e277212bca6b14de299c33a8a6883bf443c50085270f2105e62d08e3906661f6404c81890c2a1974302871b04120c8c24b89bd00220cec1d8832124fa095c0d2822d029a06bc12c8101078e150c0ef86c5248205e436886eb01621d9a375d21511290f1e2fe860702b60fdc62991830981095e4de8011241a32748d180bb04b622520c3c7d90b4218540c3851b23c6095c3028572830f01643ec818704ae14841cf8035163a084a12bc6eb0e11061e9a683c90fb2168430a8f7b04ae06840ce865d04120ea42fe8607045a0624178815b21ba1ec41fb8259064a314c386908d097e07340c3425787921f6412b8521163a3262154c72b12fe2b445558371157d095e9a68059066616842ec86150cba0f1c10483a904ae012c64f821304be02ec157927b076200441e78285267a0d2c19281a524fa483415480fb10861bb264fc1a5193b00d4018920d1937463c0084c9980b2271a634ce4915291f268b287c8984b181c32e4b5396ae3e3c18b8b750a4e2d4a607c371083d2f4606c8540946b28d42df8a32968b146c8f1820907ee2d1417c4b9b846e2e82508c19d02cd22b608e811087932e6c02c83c9115a168410985610ae51c8e5f4831317091b3e6758a10879322b47bd87d90b42185412f80bb0e4631a48f18605092e103413782730bae0f3c00883a907620fec195800d050a464c2cb82c7064a0f240f586e10d9e094a5cdc8ad12892d1e64c8f21193d1c8e45685a10e452d162fe890302aa483469782ee967b400c29385bf15cd22b602d87d90132168430a88ad1c722cf428d87090162083c13c86eb0e360e2401b80df024230b2375c9bd00b602640c48615017602c4137827304f20e7c8d1871b079e00441d4920d07620d4404b875b0ece08b493e8285079209641fc8321086a1baa59ecc690e112cc631b8a150c212c965988b46963b02c422b4997860a2d5a34cc0bd0d3225fa4c7c3151639261617c8b25220d260e4c1898f0626265a4bfcad126562bba4bec98512fa25fa592cb2516620c1c5cd4b25981e2cf432f8b24967b2f445a24b25964a2cf25e1ce5508fe2ec45e185271589303e1858b8e978732742df8c9a976319143c7872b22d202f45d88ac52656309418a8bc29763149c23d8bb1062a303a74cc0d90659332631c8e98915b22b4384470f8e1e02f250ac2c119911c2602d87088e1f2854387910ea40b18e40a19167a3261302887ca050b7e281a50ad10f14294176008865c946f04ec0b04a2f947628dc2928a2e9cef4564895865f22ad33261618036930b0c5c18d8984915b1684456827318b931a605880bb08ad31762eb85e6860743b4895830321212d1e5cd831b168d316e441865c986b14a46644c2d82fe069260bc39f0abe15d25cbc30516b522de97b80bd1caa1e5c18a869d179e22dc2a448ad80b602ec4564b45817a39545a2831b172d2d165a285bf16852e5e5cb85bf17292f4697b8e550f1a0c5418b8cd3165a3d7c5954bcf979e2f4245bc3351ca922b62d086150aea18142af87a3073d228e45b88ad0a4a228a604c2f9222d2fee7e290f3048243225e9c63908e60b0c3084bc98a3e459401b812109212e2e4b1830512c12d5e5ab8c348d331a643cb8afb22ce2aaa5b7cb8b16de316a5dbc77b0a7a14e40e58e76975704fc0b04ba18c7247524c0c9810a112c8e18a831716452e3e5c78bfb182e135461a4b8f98ba136426b8bf29717)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x940c48181211e05c43fb42e585ca1ffa451d1090afe440a43fc51f12150b2e039807121ae0b2c838487d8a3e04947ba466185760b32252c46109490b9640c887d0cc22034268863d101a20dc29482e48cc321f431dc819105e20343238529106d186607481d925be01fa172c87f0c3201d403980710cca198418885ad0b1e0b9431d489b9032228c2948527113530d61c7886e90fb037461a853d10f9312e0028130986b13cc6fb47df8cfa1f7a60bc07300e22f3e30685ff05d52f0e3ab876d17322ec68858207049609f25cbc5a5055e179a5add1cd13261e3a459c38f1bb505be24c816f113213244594b57839a0cc25a9c587046d08860218220907702ec41d4b458a3e44724a5c5a7129502ae07380aa90ab039442a42018b5208024dbc63305ea26da2e6c2970b9928d60349278943706c43764a1980fa001c1154a0f855a037a27bc4f70aa5280e1508da49403146c58d47c58f8a177a4dbc505081d265e02f839e916f13ec37f488189f6154a421c52723911f260588e6e8e47026404f84328e1f1f4c7ea4699828a459a2e3c14505d513b650a8cc888df04ec17540ef81de03021fbc55f071215ca1aacc170a650b8618a8a668407073419641a98c6e16420bcc46f23c102f628f8fb0805337dc05e817904061c3c10780290352084428f87c884af103400842038052147c0bc8203004a03748f081a6840702f401481a90b4205e428f838904020e6c01b8121035508062b0820f0ae9061e101825c805302f40bc85a1040238e410788b704023dec01481790c2a148438d8774805308042ae85a1136e3dec05e8e3904220e7c1a88029005e0d548d1820f04ae05e430a818704ba09fc1fe84ed0b8e0fda0c3c2010aba16847bd80bd1c7208441cf8351005200bc1aa91a3041e0d9412b81790c2a195428d88b707fa0fdc72691f31ee61a8417085ad02ca131c4c085230d32061c4cb8b5a87ef0be431b8f7305a21642100c723088e05e405e87230b42280c05e81790b420fdc13f820111021c8c50c820f013a08441c380370f8704745b543f78e4614842d08615141e1c8c290817904ae02f450c8d2f07fa084430a83870f86142462983f70ee91f0e29087c304121dd2391c1790b4202f491d85a10c2a28045078a01040202f412b81790b42146c50d818716ae2e5c2b98723108628ce7c28c3515f1210e2af860d041e210c5cd4a1b928a280610080bd0b4218545008d2f07fa220410791a30422179444191e30d9d1c8e17c832b16a6441a154c7231895080605e81790552080441d8ecd10dd080615484470b420aa48f282010a4218542848c531cd1286629085a10c2a1c3c38d865c940720ec766857284030aa410080bd041e05e42d088b7055214842d086151406283e2b986050ee9280e0bc8257017a0aa410086150b4208441c38d2f07fa148427687c385f2069c3e18a03013601d450a4a038f86183c50742018a4202f412b81790b42185414082830e1e26a41588399011a077c10087c309d90aa60bc85a10c2a280c15491e310a2069c08e920d130b49ec00842a982f202f450189850552083c2d086150a12314c50c827f07fa39a250cd343116d0aa65018179055213bc2a9853711750aa60bc8257017a280c4c285a1143215cc30685ff1a5e1f0c8ea832b220e0aa445c91fa8f870be43e181a6943305e405e8a030b42261410786150ae226dc12e827f07fa34bc62d4a0f85f218e40a184c102b606aa501c51b017a05e42d08a01041e22dc36780bc940302f40bc89858b42077c4aec5610e1922e6182831714950aa65b782a91d6122de12e827e9087182c306920502b634bc0d187c3a65a404a387c5a10502125c2b0825c8dd718e483a4231823a08c2367c2b108ad18a631491f0884742fc7ea823f21b1077e12e8280817b095c7a581df017a131c42181790b42185421191e30e36181c5ac4423817a095c72484228cbf0c144e744239236136454143c7a38a133426c8bee875302340b041df817a210c0bc8fb1173902f62d081df1ef6185405e884302f21c6c8f141df817a111c0ef425587620ea412a41dfa4f618542d080bd1086095c8f181df0c1200444538b451d3209420efc5a10c2a478c30284971172197c8f140bd946602f412b81df1ef60d941ca8f4b078e0c2c8e6878d19a6273c18a91d113ba149c4ed43c7a39a1bac3c741df817a210c0bc85a103be0e5421984231f99077e12b8f4b04ae077c1858f271ece22dc3e141df83be1b3c38741df8e1e077c18a91eb146a149c1e348b994324172375c6eb116f3c9c7a48a808dd71ad420c8a80817b02f412b8f4a8cbf479437545e5813e22e205ec257017a3d122e3c011241a069a05ec2570b42185405e8f7b1c72157432f83870732229c50d8213004e00b40f985c7179e16b48f5831100220d942f2845f1761171e32f84211ef502f605e8c9f0b8e1684421817908660d9412b8a0112ba142445b853d038e069a4aed0ff204e09a413290bf163a43b245bc2570b42210c0bc85c7017a10cc1b28a01230a324c4c288b712ba18e422f860b0c1e15d410981f323fe0c449068d8d178526161958984940347343c7872b0e1e28045018a0e817b095c05e4a3384ae3d12500c6450f1a334c3c7872b0e1e280c5008a33146a33e2501d32b0a4e28920efc1df14051bae1d880110dd6) (ReplayFast.packedGroup 6 0x14fc23b8af915e229643108cd09d2f148c3098af9141e2bec74b834288ef131c08981610046184c0b382f900e231c40a08f871ae2283c23b83429f0f062426390708a7f11e4309853f11da135c47b453f8046184c17c81130cb2185430b81ab1f0e2dac05880b5021614fc01e8d4d1a6a1cec1d250fda17e11e43098617209a2e7229fc071098e17cc2fc84bb0a7e3a041398767068514fe19986150c2e0e941ce803507a2086423b853ea1d710b47984e7d84e6085229fcd351c7614fc73e50dd80fe4b7c0f150bf898e044c08d8161217e185c560814314a542fe26390bf0be6184c30b85f915822b3c25d86210a4619043c68cd315a2474418d8a6aa1af085474750bfa1ae185c85f8ac51cce15147ae50bf898e044c08d8161097242fa86bd0bf098e044c08d81610cb2154c2a184b90236399c6b08f41007a03a41eb807f0cce137a86ac0e900fd431e0a88f0ca17f185c560411b9cce3c340a88e0901fa286c357921723ca046c79850bd8c2a014c10c81f5042a195c3ec83fd04fd42b638f8736a153082c4eb508f8c2e2b12067c0cf0f39422e21280f308b108ae0f38287045541fe0da8064a0f7033c0415075884e0e92838c3f320bb03cc2168860a09b0f847984e578cb214dc2a944079cae39ac7218e3f080e396a822c6130c2e2e72821c6590c2a185c32b801b005e026406a83a31f9a115a820c6150c2e1c1a81dd03b0cb2154c29b844e9217242c67f503b8be617e40388075098140de1f487d89e7b127c24e8f3ca06b18ac8754ca78ab616bc65350338b5e176a816c2990ad91e8e30b87a2a04b042401b4995932a24e239ac01f0e693fee2d485749f4f14741ca848e89db13b401b4dd79bae15ba3ccc31b0c4219843cc92f69bfb0dc46fe4661844a198243ccff110f23e9a7f8cff1048208fc8594ff1a15a090c8634f8980ce01a40368f889fdb07cc42e4f7385ba090c7b94feb88d63f9631c814309813f8e29388bc9fbb187c29291ae9f6313ec24a489b8a3e226a077c04f01dd3ea664d8353002124fe235893e9f4b37d426c8f7c9ecf360c28b84e31ad7017c247477588ce35aa3aacf670eaa1dd27c9c5a70a653e462128057138d3e3e28f84448f8311ac3e04f8d8b6e188c8d84f878cb206927b3c1950ee92e560ca818b1fd52d0e6218b9506362d0a7a5c49f14350dfe020834b082e0dfc7a4c0e301013bb627c91b89c8343548a2857f22a935c67208e11032a35c2720c191031635d2610cc210322062c7ff4c219fe2065483f4897912e3f8a3fac7f51fb92f467f29037031a4112457d033031a410244bd043031a40d23fad02d031a40ea3bacffb03163fb23aac19120f51ace52d820b139912de072819511221d540f142dd807e3d9a0ccc03f00fd00168f2800503310b6611d823705ba07f20ccc5170c2e038432e4005800a1acc3ba81991f09075601783a08333145c24585530c2e194c7a48343039a0d1444b842b090e017c0cc85a1074200bc4574199885611640e68bd106620b6426040058c2e001400186b30a2e3e1424585530a7614dc3ba91e502ca0bc47a48331068500167c2848b0eea4794002816502630bc43fa40058a2e3e1424585530d6614ec29b83330a86066407281e30d8a4afc363927f0eea121c8f286171842047c05081a70a760d448cc807500be039401b813103620012098c35100ea017c01b853b2332096425b91951f0e3d240ea4005893204c40028101014e3d2c25b91951f26099c7c8488b820204c2359c3330a86066407281e30d8e1acc96e87751f0a122c8f2847507a20f8474c8f8d1faa3bb47e747b98a2e1ee23bacf85033203948f283330a86078c36392dd029a222c3ba41d5808a075472080a68eeb145c30b865d068a10ac3ba83d11d323f12445d17d0022222c0a6888306893e168f28e689ee74d841524f67848601f27a5c7e304593d2632e842b0eeb1dd4793c0f908b13bb624f84de9d9b0f8429d4ead869a10d41db4e99807601fa737c0d908b139a66c1851709f6059c2a9816109220bc40e5810d0291392600e8e488303071c0c04e4980660e8270cc0530432084c6ffc5a90ae536360e5853c99f307ec11a4cc981ea0ae21acc3590195327e07c83e901191e0e2db8dff05421e0a649c43f0a8d31e62d2827c98b70a642ef4bcd8286059210dc06104352ec61198212919313444644b7d827a13025bac5b71af52dce2d888bd1dda2dd25adc5b10efe35ca485cbcd06362dca44dd165091d2266193833c8dcb1a243d4469388e61302180d2f70f2a19f47d241f1860207c437293288adb15643388693176215b242bc5b118f20d0c14c8fa8908b3ab42cc4819899a2d6a409c57f222120361a5804d002d12de25b84b51a651fde21d8e188f6b03dc03787668f3b10d41a683b48f0b0f6420b87848d4f15140da81da8c8f00f435346439122215c0be463b87e203dc2a784568a7f06cc30c416f81d6020206ec81901ba18ec4068837098e05bc42342cb871e16a46ed429381d205f401e879c82df14a426391ac81bb380c41b811301ba14fc40c807300e2009400c80270f6a04ac0c4880d0a522114323816f21ae41c400790a901d2190c16582930b261e1c87e90bd0426097c13986df2049190e294864316fa22623dac80d1136037429f8647103220bc26887f7024a1ed23fbc81301ba)) (q (ReplayFast.packedGroup 6 0xa440518e5f0166110c1f3840d0b16396c6978417080d02ce0208105082a02ca051c5e31cd60a446ba8e53101a184c30b84c7014604142238b9c820b103472d84170b2e3132051c5e31cd6185430b825f088610348e981031cb606b421c84170145009e40685e30bee17cc15780270b1a097c747931103e6214c01c805d00fe1a1c95f8d9b10aa3742013c0271a5e3a3a013c0d3101a178c1578e8f262209ac4668111020a009c00c88528223464c79884771ec63adc7688f41058e0d2421e86e10afe1bc2082c5e301a63a3c13582af26222334033825f0886103408181ad1e623d8c6cd8f4d1d6e010420b84391c65034e30a80d3018e3a3474740c78c2a185c00f80c68207185415885a524ce4a3404c8d3a81a720342d2825f082a110c21691b104d60bfc6bc40178c2a1eec7478033003a185430b8319002e1aac79882af0c26034c17c82c70222041408180171b560abc30980d305f20b1c088815b020a040c00b8e2f101a380438081989b570f640cc8685078204be70485c31c69034e8218111020637bc0828e210c2a1eec73c80170062034c0e68f091c9603a46d58ef91e7a04bc34281e707823a6c2e182c7046936ae019801d0c2a185c18cc31908860e8a097c0170222040c30a87bb1cf204147108e4b01d237bc049803f00ce03ec79e86850782172c70f834b1dfa467c78040d39bde17cc2fd82e91dea08d474d823f03ce034a088c01700ee18543dd80fb0c260abc82181ad0272057c17c82c7022236ac6f08e3b007a04bc07486fba32e1a2c2e6c80d00fd044601890430bf617e409c8111038a17cc1578613002e01dc0af82f905de08dc2be82c7038e03ec2f1880d0b9a1a140cc86ab81d2399a2e6c1ad0df60f04355812f1c1a37cc2e68e04a087009401592669e7b20340cc4c3f8c2630fa79cc11b1303184c30b89810992134456749818c26260484740178562358415780169bf7127c24d8e04842f37ec79c8dc51e7a046a00bc01d011a1854012802b006217dc2f986170bc60fa410b858b01be08dc0d681391e6218543dd80fb1d1e17dc2f9858b009a11dc7b18e091e823adc1638069025e0d240f3857f232e208c00b4e2b8c260be46a24981899a2be2406c80d1e6217dc85e85f30bc6162c157847707a2185430b82b10b4a38ac1ce91e5085a111c88791b1013a4a3409f83d10be617ec30986170bf20bbc3b58981208546c630a8617050223347b0510f935234bc14050439ac23d041eb8f54929317ec30986170bf214244c090430ed6252285ec80d07a216947989041221e007c03081de901b0abc12f90bd00ce0f641ea8f551e8211dc1638f0d02aa056c7048dd11cce03f40be8859232e366c13682731da23a3c8d6809503d220347a65155896604fc8c8802f188d42f61e885f70be617ec15785a51ac211dc2f190bd0fb245542c582811e8226a41e98f5502ba054c17551ad884a468223bc61308ed233601a80211199459e32c85a5233e10ca8aac3d10562169412f90bd0fb202340288281003600848aa40af811a00848c884990072007402887d90cb217cc2fd815d09de0ba40d5845719f610546dd8d7122ce1a540578d88a2cf49fc3768deea2ab1f642fb85f31b3637442f18c47232646440a0858d1c1233e416388591ccd44760ae8f0ca21f016c8205109a16e432411f8fc4988b14148dc4c23a02a31147bc47218e423e7a593c315062e2c9a4c7c317131d2ee65ae8bb9062630625e0cbc116c60c4c6114909861a0c14484472d8e5a4caa83bc0f5207301540464d9f8a0a13d429c421b874600d410d4743803600b43a1489f87c215ca449c5a51b3d223e44784cd09ae227a447c88f09a2224a23ec461099a11f25e8c5a720711c163828bd0a07314741ca8722a0570e3c3e04771813202743b84743842640a2287c3ff0e86143a7fcc62f1d113fde2d591749aff35fc81541919fee41dc0c8903896db06447fc489796da225a87fc40503be0ad287ec48b074543ae20485d69277169c49d47d58b621f5286bc03500660b12398c5a50e61399628e83951cca252a7becf7d1be142fe05d85ab055e48f48ba5071824a2daa4c3c5a9130d381e2d4839b1c0d40ee14080f1017d3e1e30a8e7c9d2f0de46f846d3a66e1b4a56fcadf159d375e6a787e696a707cc5a94adf86f22af225bc02d013a006c04c88cd0fcd11de17c8f0c8237131c08986590c2a184c30b811b02ce058403890bf08f211dc2a1855303962b7c17c80230666113c7338f31073a105487584b71b352b7e30a85f70c26050c16d8ad715be136454d904d02f606a456c4477a17e131c089811b02c2184c23b814318e22b5223bd0bf08ee375c3098617173a081c23c84c70226046c0b0807102ce195c17c8023209a3a5c6388141141e09f414180f325193a5e03885f30bf22b540a08e970975375e30a86131bae135c4bccb0312f2082c4f34dd78c2a14fe4b78af10416277223bd0bf08f2044c263811b02ce058430a853f08ee435a29fc6150c26050c1788ad718e22b7c4b58a8515aa136454d844d15ba0a846eb4477a17e11e426381130236058403881670cb2184c17c802308ee154c0e58a0f0c2a185c29f8f311d1e1cee030873b074514fe1a183110cb2154c291861320762b8472a8ade88ef131c089811b02c2184c0b390bf08f2185430b8b9d21fa) (q (ReplayFast.packedGroup 6 0x216c3ce4b2580ce09041439200963f09042ef498180ae3bfa0a3c4f3028d25265918b3a920328cc68248cd922613c242cc3610819203686f90c3047e3f623e6c3790ad51ed61cb81188f0f157481f46d98db235ca3aac3c31c491c062d58282880f101c80a900704c2404237dccc30a5233a2378c6010c1e0ba2374c5d31ec91b9e1ff89010ee91b8e07c845c8dc311ac7d346d789d2253a35bc38f0926182c43746ab8b52125a2e6c36507ea20ea2e2c4cd1de1170e2f98b1e89630c1c53840b78a3e02dc1cb843285cf18342ff82e6895703c402c80c122ea1b9a213c4270c9d101e20390e304ce42ca203c26904ca42ba201c4d109ae30321b1c45906c6462a1ddccf923e60a021b4c1fd046d063607b818c86c7116428c845c863316142c4861085ff18dc119858c810709040b740098dae490c38a8685076e002404142dd89660f32158c0eb05b9088e0e68222839307240a4418d87d20632154c06f080509ae04a828f253508be90c822e84a70d5c5ed424d9e6e023210bc25f2429079605881aa8333124443f8b3682fb0c1c1858a64827f1d546c7412f96862f741898b7e82072de461e831317ad034e0698b4106362e4a069c317062a2ca2057cb43062e0c5459540a3896212ac3084091964a0aa2024cb3f06362e42013c639097d005e01380171a62005c30982af00920be47254049809201bc00b85f30bf602440ae81511b4e397c6ee8199023612741778e63039a040a048c0171c95012600b81571c95005e1578017058e11da00bc0170122009c2fb85f3055e178c02480a30b1608ec0a982db1a89028e25983e7027e45547154049802e02440138049014602bc64f8d60815f17cc2fd801f046a0ba40ae8d60814701cc08181ad07ce009c15882af04be028c00f823505aa02bc1f3802123220ac40af84ef00ae017c8b384568147327c71582d51a8901262f180170122009c2fb85f30bf60ac42d2858b1a5e443c4d482370476007c0f2804905d2034c226808d1ac101260ae815b1a5235447c48d351a7a3494024809501fa05f435785f506920d346a680a31aa9034e03982d512920fc46a240179e1a024401380170c2a184c15782f905b60b540978d2902c235247f68d35042e185c12f826d01a634f40ce81e904d634b210bc5a5268e0a02097c1571ba2055c30982af01220be416a82db04be0664700812f1e3201a407e817d04da09cc3ec86af1d963a2c959809503d20a3c12980490bea0d1c2f18443081a3d642cb8f46833317dc2f985a5023612642f1813f0b16443c3ec844d1e7104fe2bc8021193d04d630a824c8123009c12f80911a7204d47578e9b02ae05446d78de50236216424f8d7d206e3a9a09ac15d1d350246048813500e20abc0138e2b027e040a09ac091029605446dd809102a604d40a88f391e0904d603886590aa6072c081409184be024409a8199042e05746f7885902b205746dd421782ba36220ccc13501220abc12f81990be617ec61f812f02ae0baa0ccc13523ca178c2f9819900de02442fd82af0206036c17f847705de1ed40e282171bf60c6408d80e51ad10c666fd811b1baa370c6e68da3052a0da217fc5f30bf6055c1758476826b066404880270be617ec157825f1c5634a46a88d2105d606c442c8d2502b6356424f81350d6e1c542f1880d077635920ccc0271ac217cc2fb82b10bc60fa42c6818d811a00848c9412f9b2e380442c8dca8123024401390371ac102462fb85fb04e609b410280271ac2026400b85f70bf201bc02787d923ca00dc221927b06c5009e0c680e91e1a0abc30982f9025e0b5c16a82c7012209b40138017101a066434283c124860bfc11f85c51da10bfe30b8de502fa170c6d78e17033a034a0c6cf0d055e184c17c812f05aa0b1c048826d004e00fc7218e3f047e17149218685031904be7338f0d025e05547048f0d025e056c6e880e9004e0abc3098f0d05f20b1c01f86fb02f904be048826d1da2024403b8613055e3c34013826d05f20bfc18c81610c2e005c069819d058e097c0f4840701d204ba203ce4f1bba09ac708412f8122184c1578f0d004e09b417c82ff06323c7c01381e9012201dc30982af1e1a058430b801701a6067417c82c704be04bc7008e2f04d709ac2e1412f804e07a4048807702c2185c00b80d3033a00fc12f812f1bb21ba437192dd0b9904be0d9809100ee184c1578f0d02c2185c00b80d3033a062417c82c7080e076c363927f025d101e0d98027055e184c78682f9058e00fc2a189810df604d218cc2c7029a0b6c6d38db31b7e36bc074828f0f0d0bfe15786131e1a0be403b811302c22eac038810284d71abc95986e8831b20340414091901a169401382070502005c30b82b104be09ac17f812b0032366c07186df1d321a140488cfb1c6a0634733409181c6024403385e31cce3d8c78f818d052e06cc9468e350d5a071c21f8f5c85ff062436f8d9a84d7374430982af04be3c3417c82c704d604fc7338d9b10b23822135c5e30b4a009c1038281013a17dc2f982b1188e162c887928d0f9a08fc75b41119ec63d042bf8eb6820b127c08d40d380ae04aa051c05b0c2a185c0514027855e009c07480e31c764c446ba40b380be04aa051c35320e9009e03385f70be60abc12f85d90bc6203406980271c76394c735931104d601046ba88cd1c86) (ReplayFast.packedGroup 6 0x34b601e80e900f9313604a82852535311e6268c469a5303a40719000924716a449182010fc1126e24d849d20c1347e301860d0b19346e05d85ab1f9934662ab8dec8b2b2cfc2ca4d179f4e182c4a54b6988d613a4247918313e1041e279814302c62da40188473020e051c5cd4ceb88d61b5c27489f1154a0d442474ba3931e2e8a670c4d72379075600d81d499870be40b14c79a0ba0a0a62dd1e51799248e4918572970b00cc010812a96d3050c0b18bcd00a204aa5a0d1931c61248e48982110a65241610090528d771aec47ec90511fa248a58fd1a3016523f618d88fc8e7f038c39f4b1388724b3a588c46b16b12c3e6758a7c960f0ae413d4905862a0c4c4824aff8c1a0da2081c3eb230a38c2069c0d302052bd618d925c95d329b418488e895b7188430d8b628e33185c38c4acb96c218b45c24ab9946633f2552c11f024e00da2c0c6230b01051e31a81468d4f01043534a8f8c4a3cba136c26d1fb529de2c385d0849b03d41264255a47a095252fc4ef1cad28ae0718e9894070abc63c4a0180763d224f8c4e91fd51fde24d87f691330bc444c495989ca2562314c63d0c510f262d283c8932b11ac7b346758b4a19d2337c4fb0cdd18a630d862892a30b047c548f380ba472a445c1b7111512ae13984aa8de707149464295852a1bca413c129024215423edc37909ae26523d5cb4105051ea627f89508e9b0ce473046f79d2619120b8c17126391af62948e22859f16943d141938d7a0b320b8c2cf15ea064c56d87ab162605c458882cf15ea064c56d8529104d05c60c98adb16260b3c57a852902e22c3c37b87a88327345c0c982cf15ea135c4f846618c5619820c9c9f1059e2bd432287970d3a400c2a341719986241c574817115b61f6c1678af50a4a151c0b88adb059e2bd4188874d19a64974589417183262a940b88d16917b149c7114193859e2bd40968b110326135c68b47c18b4a0abc5a083c887bf147c3e04193825a2c441678cc315ea2c4c30d8ffd07bd05c64f88a0102e22bfc6f18eb082e328040b8878f117905c631e8a01032605c455c41938e561ad41e88371083e120c0cd8d1a82e31bd43958a0107a205c45658de315fe2c4c1678af5005223cc5748807032646f20b8ccc30c2e147485f817094030b3c57a84db13e31f4458849e38c5e38948f98e38904f0b3c57a8f7116251f6e1678af50f5713442678b110f53415c55246f7859e2bd417b86f70f5641546e08b068def0b3c57a84cf0ded0f7e3ed8b9687bb08cc10242cf92ea0f7458889e3160e18bc1ef8b0f059e148c589882714be1ea45158a8e8f53221415089f10f51278e1ef8b0f059e148c7c68b12904f0f744db8b10904b13ec43f43dd87ba2c4a3e2cce10c810f761678523104a209c97b8e550f1e0c4437a8a77062a2a3c1a1830705fa278c507853715b6470457442cf94020b3c9788ada859f0b3c1ee8d1916210f761ef8b0f059e2a3c69487950cfa2da42ef42cf9406297c58986251a3e2ae450083df161e154c22084c70a0a2a94588863f0f2a19f44ba87c50c4a0f7c587863f0f1a471c66987950cfa19cc188866514ee0aec16782cd09462c7c1ee4a0387be2c3c4db8b111a521e5433e8a03151e0bc462d8344940726dc5888b130c4a0f7c50189749a532c4c3128d1f1572110455284d30c7d280e5018b0e9a3f280444085531a3e2b2a692c4d905d905c60b888f3061e19742d589e29a43155c81a4d1f898e140c28284ef154a2c4456d8e2719ad153671e863e87bf15341ef8b108a9b14147dd854d1a332dec6ca4ce989de12f245ed1cd16250f7e5008b1b162615342a984c7239a1e5433988bd0c7a1134552802915fe111c55c83731bfa0f7c56580030f7122f62268aa50a9a196c2d085a30b4a2bfc55c89e306e622f43c7875722792da61508974917b2c4c30d863f098e154a440c517110105c647987e31c6e29dc0b88ae88a9b15345888447089a2ae45528b6915960dc445e853719d122f645e8ae899d32c4c40c8ada917b209c4128d1f24ce111c55c844d154a2da456583711a3215345888ce90a464cac3948cd316263bcc45e4d1f888e2ae45b48acb089a34642a689e3154a2c445898dfd061e2bfc68dc02911e52da630b844719d2346c0e6927b00222da268dc5410a9e11ac43f8b1a9a331134552854d1622134c26c8adb1a2f2b2c8df8b1a9a270e547bd454d83de153c2a64d0586ca3dea2a6c409160e2b6c674844d154a0f341d9854d0c263d0c32e4cfb89b237f2674c5a519874c7c4f1421b80c2086a626cc4d1a2e16fc68d4c4d8b6216dc6894c479a32347c2d78d1c8de710f42bf86f28b03156c2df8580987f0e34437477f8b621dfc6f8477d8efa176a60bc51d091d303604a92da97b7017c87e4bd78aba3dda1b4c36905d52e4e15d87888f031e045bfc6cb20692de628f81aa9683085410c85a5269d158e8dd82f880e72d040e681a7040601cc2e9809b0ac60bc4198407380e6080a5a1c4610c3e475a039c07500e6073419882f1182e06a42eb4b418a361dea2f0c5e10cb914b626d852d1ee1268e1c68f928d071a0c4cd89a2967f1e7c8c84b3b95422cde54b899d86f22a624cdc99b0d060dc44ce46838d06266a595c5b122152ca6178834089bf10ec2a2849b076a42b426f485b86260c6c5fe46a787b21a9c96f90d48f3b)))) (q (q (ReplayFast.packedGroup 6 0x13346084df38b420fac6ed46998c721a62242c4850c2137be788827e9bdb18e423588828bcb18342ff85e505d537962b08aa49bc313a43704b418abe2d022f2c5e5046d37761828a7297930e045e44ce7803a03025eeca41060e2f72666cccd19cd37660b181651bab01447734dcd92c20c1c4a648838c2e184432a849084ab220c12a4dc39ad600da6dfc45101bd264e4c987a49b770d948d24ca1a2f632826dac30514d536ce2d282829b5f147c30588270921317e13e8d5504fd315e62f84cd18ad07f60fe8c9b24a608226d5c017244d35ae6b58490953b186c54e4b118cb6179a4cac99509c60e84588446f858611ba6d3c2f10a0610726d1c2330351363e19380de884708d42114d8986f23dba5d1c36514cf138c5884a4f921a263e4c78ba314ce293c263812510fe36243038718953b149c8d74a6797462e745d18a4f949e2aac8e6878d19a6299c18d8a9f10862a725d1c67b131e293c5558a6706362a845d184c703c52e8e310844715321ffc54b4b35817614840d3498f95522434527898f0fe6299c5558aa7166a131c0928b86966b0c6c59a4b879b1202ec5bc498f9552299c7758aab154e293c18d898f166b38540b8498f898e078c5ce43ab8b620eaa20ecd53083a2dc20f1c1e31ca9216e4c78b35131e216c5c3498f97460c4c4c78b549233242448c4d898a3e124424a846d074235fe02d81aa9afb3fd454f40f184fa0a0407882b88b2b182c3078594926707140d2467b8a3e209409284fb0aa619ec0d2400f801e24ca375c00f0dd513b600784ec9ad3003c6b44ceb801e33aa479c00f11e52a960078aa49247003c4914905801e2412413c00f104d1bce00786f2883b003c20e48cd801e23322a8c00f0aa135c600791b684a7003c1294b31801e2cc2489c00f1225226e007889a941f003c5074bc9801e2f2269dc00f246928560078a149947003c8fc493b801e24ea3f0c00f0fc131ae007928c8cdf003c3374c59801e499a3b3c00f0ecd1dae007876a989f003c75240df801e037a227c00f089d00de0078036946b003c8b24939801e328a425c3ff22691d8e3b19034906f1db43b1482f921229fa414cbeb0b8a2fba125c24b0532212a401c3790fb617a42f58db50ad51f7e3ca87df06851ffe7ad89388fe7299c18389d2881f16ac05d8280875719f481685dc870b0ffc2d7855b10890b9662c8c4f18d501be1bc8bec80330e1460b400f8ffe006417b801900de0b94007840f0a0e200a0f1c52316e1006600c8df683bb13447ee407583a628d2012c2250755006603a844d00321fcc01282f10ffd032614e8da480e3078c06481dc8033140c038852316e2220400c4071905e20a431087ff106e3954188834305323692012c503004901be282802580e201bc0b24019804a00640958e028dff3bb427c86010dfd332684a8f9f047e425a59dd2430d0a020a51dc5a90f45213e30e85af0f891ef66be906481bb02ec380407580ea01c406e884f0f7928b6064807e944b35f48314a239e5a277a4adc373083d253e30686030c12183c2e485908823169c2084943821e06922d9c5b30bb524f628f8494926f17fc30084fd12791ade27f86b69267185c084848711e5249e51d879913e517962b081f30ae916265118a2d099a2892043c4d713ad003607b800d00a20232006c57901ee023400d800d028249d2006c087001a15e407b858702c613bc22b85a30b1209342f34589801a15e404380f702c613bc22b85a3011a006c3ec85871aca01bc06f85e7003e12d487f4191832235fa2bbc937126614c44a1427b96762b1c1b88ab4832306440ca818b1fd10036043827b001a03d466482b7011a006c2bb45859fde33fc571457780de283c25ac32706810c660a18162858b185c6298f54801b161c18c800d04f608cc04385850b1212d478682c4896b09ec18c82e3010e058c07b919109de117218cc5790b0e16242c2808704f608cc0a1895b03fa17ec162816309de15da174d019032a4282162c0511a760354046427b846a007c77341fd801a326a043c1fd1dce007c92d8087003a006c3ec815102ae01bc8c884b501be073c0c28851044e115a0fed19f03fa3b9c00f925b003a004418c82d1058907f6773801d0fb2055c6b281fd205e195c32c81ab04f60a040c28dd11ae210c4747427b8fb233e417885110cae35941418017199107f66b2805507ca0d440fe815702ba464c493919083fb0d441f2805500de09ec17481fd0466023406a813b006d07f61f2824d03fa0ba61f2918284f70d448bf83e505d209340fec0551aca01bc1a886b90b12161c820919108d613a4493811f129e07f401b85e5013a026413d84070e8e1fb24a7c00d1f51249e35c894f124e196c71c83a08d730e8c1cf85a71c710ba602a83e5011a0d441f286b900aa01bc06a8a1514160ba256dc61f15b51bae8b2844489db1bac2764d7d9afa128c24e91209afb448c24f91289aeb38c470c4d65a3ca07cc6b28d2e9ad32a942494d6580a608642ae8e188eb31d6405984968ff70bd431987fa8b3719043c7876d0f8a09842cd4ca78c3a329a6aac0590431354618488f694130ecc44b48d794120c2446b48fd893a222a35dc6bb11fa245a67fcafb0a622b52666cccd19fd351689f90e70b2e44da69ec1b5037e416269dc06f00a2409269cc20b13d134c657084cd15a1) (q (ReplayFast.packedGroup 6 0x3df46dc88ff009a045e31086410f1e1cac3c6830d0ea21ecc08b88e886df1e246ee411788c20dbc23e81170be11e262958621026619043c78db9040e3df41b2876d0ab20c140be840f1eb516163a68da48a5705f4099852b18da131c31086410f1a334c092867b127a0d947b785848a5704cc295867b18d914ae0998c6d0c4219043c68cd30a5616167b28ad68a571884320878f0eda1d5c2c18f7d06ca3ecc7ac8585235d100e1868f7309a223a21e3c503222d07961b28f928267266409986210c821e3c39584030f5214ac412851b034a06ac20d83c702fa042c05086b50c4218f42d48b6b03ca20a43c48bef181e30023c4c72b08c246943c48eb89053094474347898aaa213c3c4452b8a3618f4281852b1cb51ea6541841b8a36049427d87a9034a24f4085839b1fa60ea2201c6210c821e3c37a87570266100c20d882510d220a45b5817c90530f1c395882910c921a6099851b083620940d2810b0c7a140c66148258c4219043c7872b0a57044c23e8a84883704cc31086410f1e1d5c37a8a830807146c412812509f6117c0d581a5127a05a41b28df1184e45ac2168c02826714ac20d840302fa2a0c54285a90c4218fc3c7872b234a0d946ed8461151a213c099454d92262412295c41b0a561532432cc13183a2fd466b8c0290531cac3ab88651e7a20a2432cbff23522fb22a6c621080618fc3c78c11183630c4230855917262e42295c621083614ac201817d0c7e1e3c3b685830176304c60e8461121d14ae20d84031bba188431f878f0e56350a20dc6210836457c7598fb306ca1d5c37a8df110c9106e09286210c7a18fc3c786f50a9a24f41b28f7d10ca14ac014839508362a22295c6210c7e1e3c37a81250a9a24f41b28f7d10ca14ac6184865a1a237f46018c31183a36a4613454d89fe188431e852b10ca00a4619854d0b6230da432cbf31a3630c2295c51f0c2e18f4295802908360e542d38c251f0114ae092852b10ca346c5b590cc90cb18f44c7452b8c4218fc3cb869d0f1e1bd42958d1b183a3ca461e452b97de2fac5fe85290eea2fc220dc6210c7e1e5c34e87950cfa1e3c35a818910ca106c4368c0110d6301c2d991db0bb6177c2a5852b1f09106e28f81250356028420d83ff150d2196432886917f2152c2ed85470bbe06d46498f858b6a48c268dc6210c7e1e3c3ab851f1ede46a41b28f8108da05f468d8a80983f4c9c60f4f7794ce0d946f88dac9ee70c344764f69888600a27b3c30d11850486094812112253d965828f9515e13d6e53587ff14d13d6654f91a915650f7e6f883650c423d641ef8a8915021f6c5414f59a3562a026a1ca85150217145414ca79a863b3c58b484f85762992164c4610c420b222cfcac70b3e2a622c1cdb90ab23df4254c20706ca103a164c55b02660ecc2c182c90951092e653824b109d0d6e1e5835b091d011e0718046968315745a0480389ae200a565c61f159524ee717893a85ff159417f471b8caa1c6a717c55f1c5d3d2632981de809f1954027805103552c9603392008f0b03ac5924047808e1e124cdc415133506660bc8198851f03ac7b941f1851e07c22cfc5591be235cc8d48fa506ca081c556840f881e167c41d4f4791c223d478088f899ef33dc0b84f4395762a045288f01157d3cf67d285eb1ed13ce62d385748b2b18042ca4f37804202e402f8fcc9e5f4bdc1d587949e5b18441ab8487132d3cae1038db89e3b140c28d8e5a9287196c32986110212250a78cd32b234a2b4a788c9d7060e29aa6d7c87f1f6636bc30083e50b213c265488f05860a29e26eecddd15153c062d891e69dff05c4546905116193be60928f849cb7330c08581a49a87350c0b848df9cb6237c4634eed92de135c4b44eeb9592133456c4edf87fe2b0a46fc30711bd3b2e26b84cd15a93ac6461830912c1336e75f8818998f331c23d4ca99952133466d4ea78b6234226f7c2011a3f08d43aa4ccf871e2512666c60f0c06172468f4cc1998233320e7c17f0272073a5cacaf109ae2b1a5b6cedf151904be2d28def140502be057812e929f17ec4a747f58fea2e545b6907899433c7465046fb8df6149c6674ea5860e29ca488d1a122fa0fca469c91111a60c245024911861e0c1c4884cb39966135c6804e9b9e562b2274cc8c3061e2532749c30f141921c64388a7c9d1b292c18389cc9cd705040a34e6396ee135c5ae4e6194e60c1c4ef4d7181b2197e1988d7082fb05f432f89d0927340f449c4e5b861e0c244e74e5786f2302a3aac6350ea9394e6f7827c9c47388c22b4e4f8aba3e82725c9e5060e29e2721c0f320ba02fc222815b182d1b5e55286d6814b0ffc12780a5201d2cbe4fc8307165d38fe9958aea91af235c18788f4973b18f45ce4e3b9d9a163a64ac4d309b23252527c63d149d38de60984d917e938ce0ad8340890b18542b884849c5f0e1c7e44e2780b201740d54e258aba38941a88fa29c4703cc13f4ce9828633a234cc4730d3127864f0830714e9388655d817107fe2baa70bc2d50ba61632708c3450ed70d043b585529c1b16a44824e0581b20ada701c0f9056d34ae695933f1a560d12700ca35154a22da63ccc790a65320626b84cd190137f61c78fb29bf72a141828a6c976704ec31c84f308e60f842604baf975e13445d94a37823a28da6fbc3e51aca3892201c4031836) (ReplayFast.packedGroup 6 0xdb6241905115560db4577448395d60db4553447d80de063c23e863d1ed231b223fc09d01320a0223ec17d07bf01bc0c78c6d0c423774320878f0eda1d5c148418f831e18841ef8640880713a42358c1687bf3c241bd8c68852315647b784a91ae5063e0be818f00de18f47b48998831f01bc2238291022e01bc0c781170c4218f45448a8b0ea2135c7d28403105d0a4608b806f031e13a423587650a3a123c1b284470c422a24545882f09b63df20c7c621237e111c320878f031e30c46138ee31825063e3b6863d0b06110c5c7406f852201bc3108f4507be3f7a037c2911e26063c148811709de188428d85530a4601bc320878d19a622147a2406f8c7a113401491bf0c422a0403790cc8837156c2df9034857f24548288e0a85230afc14886210c821e346698c6920a23c22148c291057e063c31e886b18d90db626c91bc8523045c0c782bf0c4219043c7841b052236d431086410f1a334c1b68abf20a22aea1b6c6210c821e34669878f0eae3a5c1b690511601106e3ab91bf1eed0a4615f818f022e0a4420d87511dee1884320878f0eae3a5c6d6441b8c4219043c68cd30f1e1db43ab84ef0a3611342a98523110a167c1b68c891bea31421b6c6210c821e3c3ab8e9716090a462d2818f022e299c3278290857f0db415f8117031e13bc3a88ef708362a2c23e882f09b218f4604447d9bde3b1c31e82f90476373c4b1441b8ea218846c4436d831e0afc08b86210c7a0db420d80290c821e3c395847d06f6302c60c8c2f1a4a2ff223ecc1517f2301c6928c2a88cb19f4806441b8c4237bc3208a81089a1e3c3ca876d0cfa106c8068a90883730bc624904b18850db6540818f057e045c277862106da0e740378c131c6e2fd41b8927b1096309a037cf6f06e601ba1b6c621089a0db461e8c3b07bf19041bdc5b11c790db64438e9715050afe0c7811714ce0d948c68a8b0b520e2420682918f72075e1958010831f063c0eb8f12831f075c12f818f022e3bdc15f830d060a3dcc3db84db09ae24243a8829111de256408f892285231884320878f0eda1d5c3d985591ede35cc1bd836d05210afe0eb8ef70c7a0be454383ff24f644520ebc18f022e46fc0eb830514d6135c53841d7831e045c1ef84d71511063e0be82bf031e24843cb869d0f1e1cac35a811704be18f41868f731dee100c17c882f0a96075c88b84e90ea20dc473f841f08f6010c05384650e910a4647583ff22720a4215fc2bf031e0c1408b89210f1e1cac31e840314d2106c57182ed153d106e537902112350afe0c78117237e36d20c7c17d0c4218fc3cb869d0f1e1cac35a82bf04be045c77b841b105e2a242a5818f0ea20dc423e8482831f13a477b863d05f2376493d883d222642141ff818f123911f62a3854b083e065c80e441b8836045a234c03b03c10afe310863f0f1e1cac3c682bf022e0f7c4278a8708c64cac2f8855b151a37bc48d83711501106e31e840389e630221efd1bf15050afe0be81170c420afc1ef8a8b0ea21ffc77b43df9bba188431f878f0eae0f7a15fc25f022e46fc77b8dad0c423df41b68db9009a18fc3c7876d0ab21e3447083090ffa2a1c1ff829108d20afc2f842c9995a133466e429191fe466c4558291206104ce09984d909a62b02099ca9b099a2a6208bc2c9022e04cc201841b08061884320878d19a620a426684d9153611344128adc88071ea423e8d7d1bfa100a23ec4db09a62b521e3cc7d09a231ea164c13318da161408b81330c7a21ac1648fdf1e023d12164c133022e14ac2c282c90c7a21ac1e385a716d6354c089811d0246244c23e84611d8211fa23ecadd1e022b82125c6210c821e346698ca704963bfa1e3cacd1e022b42164c5850a56045c099847d10ca18f416482f9078d0b262a686210c821e3c395874d155e21a4164474d861a23a466b88e28a9b0c34473447d8b0a14ac31081330c821e3c395854d08fa3fcc8348c6119ae3cd223ec6210c7a3c7408986410f1e1cac7f9847d18c1153609981170a56161443686210c821e3c395863d1e8615343a68f0115c22aac66b8ad08e9b2b743a68acc8a9b16a46a98f1d023a048c2a6486d8c7a21ae22680288e9b335c553458582fa1d3429581170c4204cc320878f0e5616a4435886d234a0d946ed830514f2188432087950cfa40cc2c28af291db0d94420486d95aa161456e486b958a161456648699a0a469242cc92b125e0ecc492474d8a5618f40be8cd5022e1d34099863d04020be488b8df30c7a0be411c8f671b9e3b1a3a6c1170c7a3da43a642c98c4219043c687330f2a1a245568aaf152e0b2455b474d822e04cc295863d060a0be453486210c821e3c395886b040e1d341b2864f10d11d3631086410f2a1b6c7bd886f10b244541ff8ae315ce25b43a6915c90d716844a2889506ca21a688a8f191dbd21961868f468a5704cc08b852b0837106c636452b826614ac31083051e0a1614538452b822e04cc31e836f061a1884320878d19a623b44748f9511f10dbe6fe8028822f04cc295836f022e2b5c2668ac6822f1884320878f0eda1d5c2ac8f6f22e623fc1b2804d040e219426687cd155e045c2078ff290cb1884320878d19a620a656084d315321ea42268acd104b414469847a99d962b042688ac48f13325462b436f8a5604cc1b78dad0c4219043c7876d0ab2))) (q (ReplayFast.packedGroup 6 0x182c11b813b04624cb41774313828a0da2078c29505ce03c449c817c81e30a5431e80f105ce00a40be8b9d0c8a1e3c3ca872b0cfa3c2463488ed0bb6198c2db85b1265633c2078c2e701e2049427d893d07362de44e385a9109503c6314846f05ce146c14a838507ba16a433a887501e21aac2ff860d00c6244c08e813b185a0c4a031c0b50246018a33ac62907260b9c1ee83851aa6140c7fd891307da28da314c3dd0b5214cc173851b07ba16a41aa85e5824635fa237c76f05cd0f7614a817c869b015c45b432d88d613a46b44313865a0bba173cd03052b0e144698861052a157481787871c7218dc7fd865b242a0f74173809b11490b9e1c18615142a250c3f0429591a60a546fe88608243182c0908f8e852b0e1443088d31b4e0a5417385a913320c4423782990bca21041b2834d0c5218fc3c787950f1a1cac33e8cd30c520c4c99591a5198e332c5998cc48bcb0bc430a8639028626942ba446f85ce16a40c3827c869b325c69883011dd50c4e33185dd15990b9e14a838510c2234c6d382e706262422173c2f109e619d404582b706890a56430838505e2234c6d383d1058e18542d0870d131a11444a2895d05ce08dc2f288950c0a18342ff89a1064e11bc0a191fd0fc242c40a7814b111e175c8a4910922b243648a8834d05292696305860515fd0b9e386895d046e0b9a4cccb290709041e178810691a7234c430863d00523c9a4c7c2f1024a02f407781668253147c09481aa922f339c468477980220cec10447598a36377a18cc91702e10426084875882cb050c18c84ef0ef20592430c8d311be16a4156853310c2262e0c3828087bb0b041ee49898a822202495c46b09d218e40a1908c921318a431f87950cfa262c72545e58bca15d2469c38510cb0bc41a2458991ae22ac18088d2863313bc18c431386260c1c2c4467585e22f32232ce5920190e1623288650cea24041c2486580de263433ace8d08cb19d431e8465131224ac48485a910ca25da495c06f131224ac2328621131e25d432087950cfa16a471c903312e5219631086410f2a19f42ec8e3910c9263e4c689ab1386272c4d289b9119e26fa4c6d029120921964b9886516ea25ea4c5c17120662782495c6750c2a146c495898988ca3732495c5a9125619724a4c85710e124e64958a3a925f403443848ef9c7e2b32232c62111de119432087950d1219f42d481711c7224bc58b841b161124be335900d161924ae3028ffa88cb23bc31081710c821e54725846510e124864ea830714d124764ed830714dd245e566885715a1243e575885715dd2426667802891df40a403788ef120b175c5cb48efa05223ae0b88c670f2a21c44f0868908351dbe2d0861523c6181438644b18962277233acd030ede257433a88de8edf362c47788dd14a205c44758a5707fe24043b78a5c920316a471c48ef82e23ac433588ef11e238e42d488de91df0c241878a751c7216a44e748eb861e27321a7c43b069d0e165308a5114ba05c41c28a5691cf0c3c4ea473f91ce136c7fa46d38da61cfa474c62710b60ecc05748e795aa134c54f40f1935203c2471c6390c22130416b8010877b05541de48b784ba1ffa458c66b13f522be26c932a915722ac749891691570c1c18488da910b1e644f6487b853643820ffc1ff046d21d604e809901aa2c1a436c4e912a521a68c9870e8acf46542b3484d857621d241bc84d106e43d2335cd870cd643d2432c98d131640cc4c447638ab22f0c3b14863990a1324641484f82920582425cdbd116d1f1614e87c490530adc1a142e58ffa0b923d9c7b319191e8661088af1fcd0c4e5d784cd09ae2eea024c313164e01223cfcf5f0b7e2f0c3d240c18356030406c91e08c6311c431846638f3e32c4657431397aa30dc1898b768c4f1e845e041938c4e198c0c987a68f43252418d8b2317191e7e65e87a119711bee37d879e8fff40ec13e47fd8ffa1ffc655482597722ce418a831716411fd63fa8cb68fff0dc41bb8c868ffb0dcc1bb8c7e849f1fbc127885e8feb0de464547d3a65e33ba181c3031cee218a3dbc5af1d4d098e13190c48f670de465d46fb8df633d42928cde8f3f1bec68047819466240455c852519c9180e301860f25f91de602884c28d2f1e7c26042598ef21a5a116c1af036208b48ce82588e9b45443a690ec8e9321ec1eb88968323064443d470f8e921c3a051c0a30b211df601983a28ea73f5485590270ea642420c8c191047e1fd22a6d0b9219608fc7e344a98a9a12a23a8c05f07451d362cb91588ddf03ac14382a50dde4b749738a188b3f1d346a283d50b3d1b5601e803b1fcd153636a854c8e9b3f447da85971fb11d263e98e508e43182c30089388d531c840028c228ccb456c877859722a5167e8a791450b2e43a22c2c5b10ef9160e1ca84548ad7269c1ff89ba8a9b31bc63b452b8a621992254c6a918e912861a283411c0a0cc2241c7810bb511f65e5855116610d3e036834f094222c21efc2431649047e5e88e651296047c093891280df01bc526836d860a292a15fc0991a7d092e3ab872b0ad617b4240418f89ae152a037c06f2639045e2ed854b0a8e177c649828b036a48c2037c17d00de11f4310818f0c821e3466982be80df063c037811707be378423e86210c821e3c3c68cd30e562dac12581131d860db456890511599) (q (ReplayFast.packedGroup 6 0x5b488b90a1220e40640ac81b303c200ec7e2416d82ae056c855912b204e3f540d98468810f0eac4618087024605c44a48e4a8247168c8d94087824605c47258087062205b443840878632048c7258171033e021c3c782ee810f15a43ab80871ae5067e2ac86451cba1f7c2d88f7e8247197c18881230b5a45a44384123875610bc46185a30cbe14844998319033e048c2b482150fce35c42218b9d011a37344438235006a07f432e846f06763c32237c34502b611ba443c5210b46170c2c6465f918648540cf83430bc60eac29085a30b86163411a80351936463c32e8f631da23d3431fc59702e110be3f3865e833f0c640cf90090c7e1e3c3ab88a51b9a15a447586b2833f15a48048887033d048e09191408633235446185691a8205c4217831891ab111c461c0c9040e350467b48b7806a3a0a457c2070c8a1e3c3ab88a59ae605c23acc759122e478244ac2150191223e5bb8e6309b613445aa876516c52076892857f21950eae68183ab070910be7d2887487572c6c46f92f70f2a20742d583ab1b164bdc3c78757163635cc10388df103a15a41e480b9088610bc5278df51aae1c643038e431091166e97b878f0eae05c42ac8d731c96186c2d8859a90eb110452748618a5224c2425c377115d207640e87db040e0c2467b86211495207646e86210fb6081c67b434d869a077a240c37909011f6e0648d0282cb13ec62d8a66820f041c0b283448eeb2e8c0bd46318c2618c234cc0330d311dc624c8aca803311b400c476b926e4762101d19f00221dec32a81cd0a8212b4101833b0ed6006c64f80e08edf14e4220927b23be004235ec4ff1b5d1aae2d48c78825f0abc09742c58c260b1233ac6250d7912ae7c384aa8ce3069c3e381aa8cdb02c405e46639c0a313a314cd73163513de18488c288df356477482431d150f766b98ba8827718845ae40c98192018c5828abf07ba04ec57d880315a216e48df816915c22354577413b87ba03240318abf02e22c1433d8ad106f21bdc7b784c7027635021eec0c9070b23e41848a7c822f47d41a140c9822e032497b87950cfa0e1423784f702e20f7431492f70f1e1d5c6f883650f2a19f48d4900d1f662a9a1eed2f70f2a19f41ee8629a01a2aea27bc46f0192045c1c292f70f1e1bd43ab851b0cc618a40b88df12352215c1b28aa714ce13dc56e85230eea243a331c46f04622aea314d2f70f1e1d5c0b88e97063111be06482af0b4a0d0c1888ef322d10e1697b87950cfa05c4237838502e111be97b846f0f2915be53a830911e10f7680683dc88df1694205c2af1de615b21eecaf710062b321c2d00d1b15045e064811700c64bdc3ca867d03c62c0414ad00d02e1078e157886483370bc4786411783c64bdc3c68cd300c6296c5788117033646fc5398af515ad045e03181e315e2032440f881d25ee1e5c34e87950cfa0ccc5ca819b03120a5408b8b00852b296c97b878d19a60abc1a1831110862b920f1c0c900c6066c0f1824b960208c642b817083c7146c4838849062247bc48181e28337018c69b40c9819221c209dc2f10839032609d80c925ee1e3c3ab83dd052a066c11882e712cd08c646f92f70f2e1a743ca86730f1e1ad43ab838512de08c41258964870b4bdc3c7875705cf35dc0b8419b833604ea14ad2f70f2e1a743ca86730f1e1ad43ab89d50336277411889d311be092e27f898e846334641c2413b81920f7403192f70f1e1d5c30d824b027608c44b382e712d108c697b878f060e1d5c6e38a6b06f2248209dc24b04624bdc3c7813b0416369c14a424b84624bdc3c787570c3627544eb824b1b4e0b9a118ce9925ee1e3c20587570461102e97b878f0e5627544eb85c50496041c4ec43dd80c6277c0318ea481933734064887086d30c1c53e40c980c6032430d8e611ea205c2064c9d500c6032473092f70f1e1ad41b488de870b136c2a383732352149c294841908160f6a1b4c51f237e049405e80a101de0694085816109fe256c52740c98192018c1b48b0515a22afc4018afa86d3018c0648e6106d2248430d92f70f1e0c1c3ab82e714d50da603192f70f1e1d5c30d89d713aa0b9e3ed83790a7e15ba064c0c900c6066c4bd813ba5ee1e3c3ab897112d2259c74b8170819303241b484fb02763e0c27d813b05cd0da60648063160a34e41c283691b8e2b441bc8abe870b27ec5108a290c420de466843698ce21e54177cd410c810a563ab82950add0b9e46c88da819303240cdc8df09f604ea064c06325ee1e3c3ab861b03363a946e3829505ce0de422680c915750b9e30d844d01922b3214ac295219e2ab214ad1811339066e0cd89df25ee1e3c14a861b089a140c0f1831106860a646d289e4852b275c1258a1709b2378a125ccfb13a5066e0cd92f70f1e1d5c51182319b8e0c3c79d837911c9066e97b878f0eae277c79d819b086219b42b7419ba5ee1e3c35a88e706f2092c0cd841e8277049420e813b1cd1067e0cf8087810e3bb20cfcb991d35021e29f820b010d04ee077815710a103c67478eb7047e3582031c0630aba0da2031c2ef05ce0f740788295070a04ec35588750c0a261c35585610c1a182c2d48063122608c40cf81de82770a5417783dd05ce0e14078839310ea0da42b0813b12250da67fd83dc85df0b9c07883dd0ee2248c4ae870d052a0e1409dc5ff0c1a) (ReplayFast.packedGroup 6 0x2243869029134625142268063025a04f46c68102827b168409e809d0132036c19882811bae093a09ec70d128a0e4c09e8912847302244d1894520520e0c031812d0e1a158464782bf081a08e209ec5ff0c1604f46ce42398472347458585d707c239041ff8cfc857f02244a290290e1a0e4c4d18063025a2304098c913028a040a045c0890e1a25141c990291346018c09687e5122604f408140899346018c09684bf025a268c0318023040221047fd83650aaa15745858237011202840458c470f45022e4e289c9134e15ac2d783a70b3102262d4898a804704b404589a300c6008c044809d013203bc2d4828081df026404e8d47080e1fba044c08b1346018c0968089057e0f941f7815102ae38c42ba8ffb0cb603bc09842bf811613c404484f302a2236a098c1ab0e79022604484f3011604c427888cd0bfe04f446e4131825a022c4d1806302621d5458590c900460f942e788128263022c04483ed09e240bc2b0888f0471008e04589450e1a0f941c983ef1c62008c09e89128117022c46c80530262244c1f6886e8263022c011c3e909e64794437860b1c623f94011408b87da35943aa808b00a63594016809d1ab616a415f8e19026218345d087dc8117236402989130dd638342b9865b0116116c04592f10a6e1d6446f48139026446a46cc3ed11b123761f4869291b70fa471848d989e60fa4018813d1ae9012e02587610e221c548cb868f145a1bb2462c41700c9219e07e8e1e88d31ea42344863882a115a421c2690da51ef63c081e10f79033e1eb849f019e28aa056c81b01591f0e6e98dd10cb917362ac85cc8f83173c88d47a38baa20323b9c4cb10cd0c5618a838d8c0a16a47fd8573071a10b43b9907702ee09fa3b9c42104ab004412a933d041108b611683208e3716a430a80bb1fee181438d85728e5b1f0c04f80d51aa6353c41d838d08b9184628b8fb082430484014449b8e5a210a1e4c51b0792389c3e044978c4a16c47ce43b781d2437206bc615092e194c30840c18936289200ac457075e39ba004c0c10309001e21e857f0012035c00a800720f60eda391c0950ee501ce3b3809900e51bae4898fc88d7b08544bc8e8e8cdb389c10945e180423b9c07045958aba18bc8f98fa28adb081c064448786361982222c2f710910e6631b855d1c5e393c7e483991f462ec435c43619e72018a170c2e114fd08f6108820f006d08ce4318c7e845303a404241fd83fa27044cf88c5141226ba0fec19111ed04a6206835306c221ba05bc287047a08a205ac1e10c6e02dc0f084870ad204a405a80c882f3018402d81de8253078405b8125090e15a40fe84c70c8a1e3c3ab812902f20d9409141798a3e11140bc81a4825302dc09281e1090e46fc094856903fa131c322878f0eae1e5427f88930a3e185c499927b002215b40918365088a1bac11985948adb169428f86170b5a17842b6931c83fb19b44498b87025207f411986bd1756037a243c569042a03240be41239be205c205bc123016e121c2d187a2890f110c48f844b011a038205bc46d08d6183c30385a30a3e185c2218b3f231e02dc46c8a350e46121c5b587e691b3368c0f048d58f02021c3dec7bd198233723bfc3790efd230e2d38e28862b185418a489b824a3ec23e9c50718a91ef666087d28937126c3de42b981b20ae244bc97d130521ee59f870e90e743047eb823f21b51df600e877c90bf27f424943158b4e45ba036c06700da3f02127cf21013a1f9443988c110be1fbc127831510f5093e12788be908b16a431b8ddb1c7215746fb8a371c191f7e42287df113907ae0f5828d1819221e90681a282430e3c09085728f8738bc3e188868f431e8438283d3112d223e30a860b0c0a157c18948618a4e2182443c201006e084449d43138c7228541898036908b16a42b0820f092d1f7e3058e0714691f1e4f883bf1549171e31c85c68e33145c27d8e01146a0e2424743958a3604941ca8fb0820f13bc20e81068de3145c67546b78b4230d435b83f71bc9104620885611f41199631b8f7b205238940308bb0882338bc55284108b6f149c2a38b8319690e1e1c38399142905962db8d0c820f0594083465fa2da05e22e6c77f0b9a2112105c96d0416276a2e3c2c30b8d0d7e1af840c8b370ddc556453d9aa229ea25fc9e7060e29ea237c993151d10ce200853b086511a657c8c71159d10be6478379197d0f1e64083c688573a740b844278b5609d43ed4319813a026413f40b58c2e02f42dc80b504e6086464e889902f22542177c1430786051c76a877b0de1096629c8664825302d4094402f803600bc1d1872283fb2f2444d41e1810e01ba0ccc15b16d504765ec8307147904662908227034e047490640878756230c0439071010e0eac33d811882db10ac216871b23c5046608c8087237e0eaa08cc199010e230c1d5816d0b461c648bb8011024a02f4213811882db230c0b6819902e221c42cd89e50b621f7a0ccc3ab118614840438125034a24cc56d81790332111426383651efa05c20cfc20b1b9905b697b86450c82188444740ad916e23ca043c3ab1186021c05d8521034e2dac3e383ab1186021c05d825f06321054199818902da131c3d4819f2142406488381b301ca0964056419f817614840d38b6b0b5605348bb85c3097e071c29e416d81762dac12f83330312))))) (q (q (q (ReplayFast.packedGroup 6 0xe9e28d8ef911350b7e17b85050839095e2f08256811316841d38f7b05be0e2404443e58bae2c4205bc03f167602da1d4c25d05a50b8e2588edb05c62bdc5cb85ad120e0d5c57c831122d22bea1abcedb05c62bdc22284b085c705c41718edb10422be42ec835685c725bc52c83e515f20ea4578866b15e612c42d485d905c622cc727845485c70ea457883e515f229643358af30aba12c42d4857306ca361c3c7872b1db60fbc6f782e30e5a35721f7cac515aa1ea48d243e587ca2b1476d8ae308c625bc52c8ea915e6156c2d7862b109a29c21f2c4b107522bc42d483e515660e343df43e595c60ffc1f783651ace0f921f7c4b107522bc42d48a591bb62bcc41b896e87cb2b8c56a8cff0dcd0ea652c83a915aa18b457d8a71063616121d4cedb010e1f4457c43a7a05238bc2ca426384c64c921abcafb0c3605c457b83570b622bea1abce3d0c810bae32f81a485c7176422a42df8b2a38e216cc51d03710b4e1578e22857f0bdc19f8412851b089411d90c8850344142ee426b9ac209567a083d51e61093e85390a507aa3e7a11cc94b00c5084e20a87da83ff15b46b941fd99f247cc13e40cfa24e419c7e3901b224a033c89541678b7e106c3728ece819b033421b843f228d03368a184392299030e223844d0b42030c27d81670ae606dc1cf85e10199070e0148d0282cf030c30280cd8b420332061c5a102ce06dc2ff91b90b42059c0db80c3089a00842ae91931d8a154c00f85170a36070c22381ff00c6251482e899702c220f411b81fc83ff059c06185530a36084446f41b792fe15d20b3c447089a168406185530a2e146c32a8453038618541aa81ff0ae6059c2d081ff0ae6111c06185530a2e11341cf83512346114c28d80bf038607bc32889b705ee2c7c1d4883d0392084c12786bb036e44aa109c85b102e24620b3c39f2016084c58f816102ce08e417c82df05a60d5a127c7490e0907fe22681c30186154c28d8517088e16841aa84530abe15842ae91930ae21c3c0ff8161042620bc11ccd4f0eb6241a0ffc6cd120a20ba0e1c44d0186111c2d08615038615d44a286050c1a17fc02a88810f35070e226805308a60232061c0c30a821854223927b039a00440ff40c38b42185406186052311030e22984470472070c0f7844d0052030c93d85a10c2a15d4128824e8387114c0f7853718b221ac22385a1038508e6223927b0b42185404e801b01320354226808d04720a04127c255231108e6223823903de113412785a11e421d0c62e424f8052035404e812f003600b410988d3106508e606d854083ff16848c441c398d6394a0dcc38d130d06de7e383d7224904f681183d71ef104de87d90d320de429c89285931f9d04c630a8bd6825b3d7c3728580822b1acc4af41039efe2c12080c9791cf1006600c8dc280eb16c42e6400f9c962c5c0078acd00ea040c2d6842b022a0d9440c810115ba136415e8aa682072c5c97b878d19a629e457587911af63f8c7d5852314c22bdc56e8103233e33a208acb1700ea16a46ed842a820701d42d48b170c2a45a4188801123c6362a080c00f239a19fc477407582062c040808add001e2b3426688470f1e1cac0968af71712078416387970d3a1e34399861f08c220ac47a8115162e14a47db88c91c5a12942538297087a06f403a4103801e2b340808add099a2c04423878f0e563bc455d861f020504b6580810115ba003c56684cd108e1e3c395812d18e62a9a096c10115ba003c56684cd1602211c3c7872b1de2110455d41019602040457b8f09010e041e17881068203003c56684d71602200c3228abb0f1e1db4080812d06ca05c42ac8e4b081e362a096c00f159a135c37b8b008203003c56684d7115e2c02007cd8b162e4bdc3cb869d0202003c57b84d11e5104068df8adc801f145c007812d16020404671891511360d940bd4101825a06dc580400f826e04c409e800f239e37f416588d6801f04dc09e855d0202018c4168a671b0618d41c4800f22fa38847a7413d82622c04043813d036f299c1b28b170c3605ee7b78170826f04c45848137025a2c040438775027b473c6d38d8a826f145c080882d026e018c09e8a6707121b5c1078fde827b04c441691cf1bfa0e3c3ef88d6826f2c2428b8b0102f60d9444d89148263040458b861b025a2c0478480c91e5605c2096cd8b0202018c4168e4b0a2e389c10787188203362c58b92f70f1e1db43ab861b02e204b40808b00825b1c6c72541038eda1d5c0b881018522392a047c5b11f71022e07581c3007e1c0a044cddb1c72278c030873880db0f8c4f14023828601b401180890116171c31c8bcf05d63834160821300ba057a045c06d21920b1c011849907a2026c04e808f0132027c80c8fc521ca445484380e3051a040c5fd81430116417c88d81b702022c4a081c7171401022e0368755107d01b6044802309320f440f9808b0afa0f0c68f82c700da040c04d809d0132027c80c8fc521ca4454888908701c63ab421a87112532465c09b905f05c6441c0dc826a82071854045855d011207cc68f802304122f4c76187e11c1a13ac7bd8d2b02f9022e69780898046022438690290116040c0ff9108820708e4045812d1346018c044902916161c34302860b0046185416c8103117e175c2df880c82070224814870d020625141c981308207) (ReplayFast.packedGroup 6 0xfac6ff886f221a380c64c85111b92406432291e90f2a103433e91150bb6105c50f410d858e03ec086810f20be16ec843402380460362109c02304250886350821387ce036488b41958c6e174c2c54187987a395c60c4183966e0dcc2cd41638b42061a07fcb6719da373c4d940a98152099c1348ebc815339c41328e74808706d40ca848900860c2c0c14069832a1a4436183ac80cb03dc3ec9019011a094481c8051216e443482380692232019488882c10d2a1b1c054911702a634f485082e901ca088442a81d926ce43ca054c34908f20f4c26f90a080cb01a488c808d00a240e43ec80a9221a411c88b9019214206d42a28065118a10548d0911481530234028904700421f6480c815320be42848c8849909de286c35792bf10c62242034c08d00a200840349111232212e4256816280d31f6481c808d00a202a40349047221a03fc88b91410c7503fe263847907a624f454c40a985d2411a034c093011a01448239039221a094485b80390042006c00f80a92222464425c84ad23260cb482f9117205e003403480fd08f21c9c49690c9124a1a940f3836b0b9502a6046801d0152060484340a981261f6480c808d003e40e48868051208e4284072834904a242dc01c80ff0426445c0a9863b20be105432180a9058e1a4469382352191084e263847907a61944739821312510b0694c927f0fee445c0a9886720bd02169b0808484a73ebc7e7857f1fb1080e0438d3683a3230c03141218b4204820a3ce6f11a1051605d8850814b05c455e88f715da29ec05289e6812f074429785488127051404992f71071025606c864481270254049878f028e207a049c1450c7a0714061878f05c61bd404980971072144c40a41478eda23fc0b8409582e220e40a28097012a167497b4145828a051a0eac5391b3e358a0a3c801060a1fe20a2c145178a20c20a2c145106220547dd85010a0e0bdc3e881470e821b244078805101214943b98dc11045051e04980970a2a458c446414586ae22d2098ca81060a29a2093c36925ee1e3c183875705ce258206ac51700b6009c27186e114ce193c0eb898680b7009c8df805a81734d3c141405b9d6a0eac6d64027804e02b402d846b13e213a449f80b901aa0f1409386550406326c3bd848f247a10b44ca412793e20f1431c846b0c2e465440d87bb04a60cb206ac9f10c2e2da48c986551c3502e649f89f109d246fc0a18027015a016c31c846b0c2e1d940a383bf0ace18141018883130248f2013c9f1004e0f8405c4027804e13a48df814300b618e4235861712a6123c093865b0caa11fc3ff84391a662a9205cc02713e213a40a180ad0e6a39240ea8351154a00dc02a8160804f13a40a1846b0eca16ac2018745072e11fc056805b0c7211ac24584c1004e0d448c983a10172326c3bd81cd1a7502e62358617114211f44138144815b016c05688a10172050c2748b40817302e402d80ad11421584235863912b20e3c272889d029a423406d87c68173016c05688a10ac211ac09840ad89d2195481586051c0e0e342d4805b08d6185c6f6848f0c9e004405688e305ae009c101877b039a0c6491e8ca3130102b61048a0b0119016e306805b1bfe46fc02d82c30582182431c846b0c2e13a4201886d091e02b432d834c80b70b04304805b0de203540838d99080a1ee202dc05b05820b0c05c8473006d02e606d892a80b70b0405c805f00c2016c0bc84eb0cb6139c0d58386817311ac2d580b90f6a01740ef44eb8042006c2358d6b0cb605e4196447386a227c21c3c7db0a790c4e1498e08828b00cc0158031154a05145d991a30efa0e1c239815b062511ce23982c3006239ec0984387803a00ac0188387071a229a0a2c14505e2340a189c033003a1ae434c4145840e0c4c0a2413182622e6a0a2c2c3028a00cc00e803100562a9431c869317360f0c35c4313858600c4015803308e600742798bdb02b21854104813106250e1e30a83870ae213b2268c71b1a05129e5b0877119c912060f98d5488e312642bb8529094d109e3e685ed09010bae1ce83a300b61c02164c325009f013c77340d985d60b244c484c705d60b2426684d109a613ac178847111020e9c06c81cd09e2109c10a80c31051109e3dc8427068511c62388875019113c63038fa916b113ae16482eb099a19bc06d898889a30b2417584cd074e2ba2266c2eb059219ec68142c989a20b242668e6c89a30b2426684d1158e0bac16484cd098e0784178841d1aad0b261648c1f05d62ba428d84c70aa6148c0998ae1089a45c45df42c985d62ba426884c7083a0bc40f0878919b2113465488570591134617580c302e234c4232800e85d71ea427582e309b62a6c1758dfd09a10bae17581e115ad0bae26384f105e21504268851f05d621fa2a0c12509a335742688ae889e337ec275c4d105c505ae275816b0aee0c3c8bc8a3089d728bc1878577126a129e292894082d72184187816a83d7097c0f544a59c5e22da237c4c908dd11c668b806288c70a84836408986363292036c5a11ef601b404442278a42069411387d914221f4c27a810a8117090c045445b86e2251a208c5651b450c0e5e88410838b003c58a41b98fc6195464e866d04e622ec0e29321043206e44c2409b81360c0a1efc03f07bd11162668b42887311c434b440782ae202a1f7c2410ddd)) (q (ReplayFast.packedGroup 6 0x2d2c6f39203169e232c5a64013955604fc0968b4d0026148c2938b7b169d004e09f81630fe604b45a68aab02e216fc2be802b1542155c11d86231bd21e7c1ff80131f322d2a096caab02e216fc09f857d0fe625940158aa102c608ec112876302ce0b2409682af17e2480c2938bf283672a9c55587f30e3601d455041a98afa0a320bcca7f05c21e0a0bac317004a25920b1c91b027e3eec282813f0ca6196c3f987310b56115209fcaab121a04fc55481e1004e1e3c3ab81711be20d9430d87950cfa1db43f98291030640345538f810c0e0b3a09fc17115521fcc550891b025e2a9c2328aaa81cf039c13482a48253136411040e185c6377473688030261036e0ae8064819b0f1c11940b384e6032204dc7bb019101b67b082ea805700ac06181d4805701b406d88212376042c5d6802b20ae0bdc20985ff0e1a229c2d085730bfa06dc04d839f1f3202cc06684ab018604fc067911881b701b45d6802b20ae0bdc20985ff0e1a229c2d085730bfa06dc04d839f1f3202cc066817502bd03060608ad9103a44ba067c4710aee218449a40cd80da0bdc1a2409b804247a41fb8e2f06a901b60be802b81861854097802b02fe18142ff855d130e3fdc209816305ea3a2403689bd0ae20ca406683e480db16a429982010e3628ec0bc8354805705fc0618dff036644c48dd871b025e14e4195812903ae36c403680e101b6026c0158dbe8137058c6ff8383081204bc19581a91246052404c90eb0196026c8f280cf0c4e132441240db81b6073c49140e188120382036d1312376141c03680e181c20f920d9cfad168906a606182e282ff04bc68141779ca6097400f80bf017104be0f1884905ee05fc5cb812f055e16a430a80290d5609bc0bb865d035210a47bd85d6835316a4097820101860ea20bfc12f0b520abc13f80c30c2a0b4c1c68712825f353c2d4892308a22e5c22181a9140604bc483875b0662175c0bf855d113e253c39088ac8353080412e40e18b4205d407086150cba030c59e40cd8b4205d411c81ed0476030c2998573262218142ff8413237206a40aa852123763e24094853910b6189c057824f0766178c78b81b31f9e34a4066859f21a607ac874423983da08ec06191bb0a7244b437d881d0bc644ba0f6c0c3232638bc38441a98b42261c2eb81a8837744b42a290a283533c5c2f3417587fa41dc29941098fb20382011c2f102f900460088109059605d401189d1061a37f44634023804604220bac01102120c2c0ba802385e2008a0bac30f1bfa2382084c175001e04240d48ae115562a544bd84d3210506a60b88175001e0dec01341758212157400882390c6e030c7bd8edb0e7e38946b28fef0a7203848ab911905a21212084c0110c6e042400780c30b42344c7bd86651c4a4d1c16941098aba004411c8207004e1e5433e86db0f1e1bd43c681090a2e09944c382d902e2000c42b8ae1106a25ec5558aef14fa2afc30f8247049216cc23383ff22d60a1c0f682a302ea1bd435a9161083206ec1b3837503510996008855d047218dc01387950cfa176c2d691e92322162a084c73f05c6009c3cb869d1fde151a083c4d102f90046008863d020e3b0c2848c53222e041c761863d0022142462985a70aba18dc1b08399094a3d5c38d8fa302120b6c6b28160820f009c3ca867d020e16842d48171125e003a083c02700221ea4171878f0e56041c099800f1ef60d942ae81b702e209947db85ad02521a8417f873907c609743a64265804e1e3c3958ac126562b4a099c7950cfa0a52008c61504ca004428c85a707320e3432e4011818600441328133001e0c44013878f0e5605c470a8ae115a22afc66b8aaa84cb030c008855d0c6e385c0114011802221c400880c3001e08c6118817c80230044061800f004e1e34669878f0e5616a408382a7155e099455842a7804e1e3c39585a9020e030c007878d19a60a9c5608ad3058204cc1768a9a85832b4c5608811004e1e3c2d4872b1bb60d9499584c7108a2ba2153c26519b62b0a132c49702e1041e5708d3115a23afc8d2409582e2403463440118186003c008831510e2025429889db12da0c1c3ea8bc6812b030c007896b13b20c1c3ea8bbc80233b0c09980c3001e1854013878f0dea0254570897b15de45841fa9073002227a42248362812b030c00780270f1a334c7e18170804f0254083802725ee46fc455422189b62b12083c22105e2041c32286410c3a4bdc31e8b6f05de32ca110d2f718d1042630a81088127024c1ef421381260d3a0e8c0930f0906a604986be832b024c385410f812617d2086c0930d4503be04982a6818b024c35640a581261922011cec30aba185431b8f0f0046043c20881a9021a1c346e0902f1c721e1c7fd83830a2203bc3f08a15128603141af80a4821b157408781a922223b0c1e8857d1aca3f140ca864f222a3ab438a868f021a02645159018821b043c88883d10afa3b0c0ca864f222a3ab4388919707260e0c2ae84111e1e18543f0810d166106562ae886f0329043e011810f1d86468488a85871d860f442ae856907ce0fa41f0857b1f8a40bc6ff886f221a326480c837f082e2fec4448662821f008c761855d0c6e163435091a107ce0f842bd902f1bfe21bc7018c990a2237243a38a448047008c15e82208047084c2d6855d03a23b0c0d48023222e) (q (ReplayFast.packedGroup 6 0x8dc21b81d11d6d038e0068eef0486185430b839d085a10544218d9a814b3584052800d1dde3c7c14483431cce05f419b825f051d02960038e8e813f004c00686150c2e0f641eb8f251dc20e742168243082a210c6c840338cb2195c009813f0a7600cc24c805f02361f0a041c00d01d6038c6c2404d826a35340268d34800f008c003401782160582003c09f07a23c3400686590c2a195c00383e7209a35847778f550082005c3e18fed1d6e020c342868d0cf2003477786151fda3adc143824101d60294199878b054902961e0800d1dde053470486151fda3adc73385c1058e090407587ad1e3e02944458b9f1c69029624e88771eb9005e04f800707ce3d5408d84991e1a185400b88b71bf1005e00683e71eaa046c24c904d08f2044c6b08eef01d60f442be80170c8e0584052810b0282399a00bc0fd002e3822003c09f07a23c3432c86571ac20fcc0ad87c3000e0554704403d98be0852003c007058e0a4c73340079e8200f400387b11d6d001e0068eef0482001c07ac5d51ec500f62fb85f323e6164200bc03d0c2a1eec10a800d01ea0b1c16d81011d46005c76e40f584be0034309865705f203d4199849903fa046c75783ef1dd1040601e800d058e0b6c0808eaf002e3ba2080c479014903d6006861305f207241a140a58c2e0bc4736409f802609ac00986151ac204fc7aa88b72326464424c84ad09663d7470485d3037e003477780eb00ce19642fb85f30cae3d8c2c6828b087e045407787c3232e1bb2030c6150c2e0d4c21083a48067185430b83e10e0d008e030800d0c2a185c32b8215116e214c1d2842d0171005e1208287045e020a006c09f001a005c25b8d61049a066c0968c4e801b005c04f80230bee17cc0068fa31ac20084261400d907e005c04f8013004600346b080f520ee0234798802107963d041e9911d1ea9003600b809f0bee17cc2c68f3f1ac203d404680210019005e0b184b7013e008c30a85f70be603e48c883cd006a00cc22c80170bc6163411a8f17112a0402019c6170046027c309801302c63b3409f8f550a1203e422382b70c2a058c04f8023232222dc30984010c2e004c766813f1eaa14242238e8f0cb2195c219826d1da207a473380e90a9e3d740da8f4d086e04d41a380210066019c41d812b0f863b4478681551c1203f405287230ba63d8a0b1c09f0026008c32c86150c26185c32b8255073a10b420a8d9b1e823c341eb8f550a12153c2a1815b1eba399c83f87c2827f0f647984135808200fc740409f896e027a08ac05d026903c636c824481a3184c30b8468813f0454078809f002e03442e98f3e822b0f4401186590cae0454163819b1e1a04fc0ae815b02aa358473383130f85045607c8115089a01bc30a8659010e110452a8895089e071c05981a71a6d045608a816308ed0456011861715b618540f08ca1022a46ba080c2f102020ab46c7834082c71854786833b05e23c7c0f0890a8283062c71a40f1804603c406c83e71ea903c630980f1002e12fa078c1410666196430a85f70be6195c07c809f01be034407881ad0882140c2a983e90ba638440e581610b1a0bc47f683bb130206241f483d11cce41346b08e8f009a1862078c14101f2008c06880df0bee17cc2e9858d1ec6058c19381cd01e23d720b1c61306823c7c1788cf91da20bec5f48be50b622f820a0c613152504fe2668f54822b185430987bc81e3185430988d48047008c0cd80f08203185430982150201008e30a8141042a04fc08a80f10046184c30b85f902c63a3c4bc8895010e2b1c0b28f230882148c29f84d71ee1059600984d91ea9058e27784f30dc505060a080f1096e008c2fc8e6b141d050607882ad096e04545078a5f08b904fe078813f010e1854582413f8c262c6208acf0d002e03c415984b70046037c0a081ad0c2a085424c86590c2e195c2fc833b14be39ac009813f02523a3c7048f551cce3c7c08a81030a7e38cc0ae831d0a5a1f0c6b080fd01d2065209fc017013d024604881e101a504b66d582b881e33a8400b8f16813f185430986bc8047008c04f80d18c26173c6238f62813302642df85af1a1d027e01185cf1ec60a6404f80d11a2a344430d8da481a3185406887b71a0d034630981e1004e1e5433e82810389027e0b885bf0b5e2c5a04cc1651a1500b604e809f1da23d342e8863f1ec5008e30a80170046027404c881b1d1e3b446cd82670bae1fb43f887eb0b7e3d8a011c0230552008c00b9227028200b41a081cd031a0342016c023028217cc2fc815d031a1302011c023002e1854309802d025a08540788e8f12f2021c4b8412d805a008c00b86150c26085417c8e2b219239e411f8fe0805b005c2fd802317420bc478b4023802e00b40118237003e00d427986150c2e004c1d18f311ac2464c1ea8f40805b08dc07a802d04760ad46c791dc8047005c11d80231799004e09f80131d52246a027c1d70bc2463a009caa3121a013c00987f3025a212448d412d85ea04fa027c0130afa2aac09f8aa7095225943e082f302f1004e2be80130b9e12a4096804f07f504b60b1813f1da604fc0b19203025a004c5538aab02ce05d409f8fbb098e15f42548aa7155606cc63185b718c906ce553855b090625920bacbf717e22fcc4658bea82cf05d4555412d8afa004c2548aa71556058c09f8b510366) (ReplayFast.packedGroup 6 0x8ec07f820b2169012e0068043082a010422a4047806600f40158dc10476432411285df19e5003601982df0019010e0218ab10066003401e804105ee4bec11381190942067459a4043808200cc0158fbb001a00f417b88491b8208ec10a80ff04162ac41138f9902b20c8a020c03320ae3b5a01ed131006700f40198a86807b0c145374033807a01045768033010e078c575403d95da00f4019404195da00cc577800d007a05c404380270f1e1d5c6b980750ad900f604380270f1e1d5c10588a480672b9448e803315da2bbc09992f6806704bc575402d86ee004a011c211041e16a43dc8d6f0e3100367648a6e800f001c7868157005a008c00680070cb2195c1f48f411c1204143e1402da18e001a011c00723ca3c3400381570026003432c86150c26185c32b8f310f860f4c011811b1e821ff424c87d90865008e269811a801b3c34003815d1ea9001e0068023005a001c226877a801b00f402180330bf6184c006901300810036006803d1db200cc74f82871a9203ac026802307a2001c2ec8333010a0aaa01ec007001a008c22685fb006600b45db83430079010e0118007089a14e4016403d8c2a184c0484033800e003432b85e7268e00b42d68523001a195c01e827d1d1e1854309803312f1010617c8ef480671e44081402f87a201fa011c023008235840038447005d008e01180331ac101062f98023098e185c3098c530bf200b40098d6107ae010401984c08083015c30b861318a612e46e2814d1df9008e6b0802d00464d747aa4023804600be00986150c2e0e7412a40238026095420a800d0c2a185c0178ee1085a364401186d304be09a410d8e8480470034770824300463a12017c007088e184c30b86150cae19640178f55005a14242578007001a112c210842d01063bbc7048f4d0ece10d478f8289037a024c0118e8e805b001c30a85f30c2e17e46b0804b002600b402084bb0fae0e7422382c4808300b402580131ac2001c30a86170082111c1ce8042808300b402580131ac20104021c13f1ea90106023802d1eba012c6b086150c2e0e7421683510ea23d8403490451b2e372c0218e5e805b3d740258f0d000e003432c86150c26185c020839d0efa108421684470a12056c0aa8499035606140168e471dca36dc6f587251c3900b602586170c2a010478685f90be6184c003839d088e0ef41a88f61085a1c1c00f800d00da056c12d802d1ac21b54284849902aa020c20a8f5d1cce06d4034807d0da61a146b68fe707821bb2034c2431d1d01060258d61000e3cc402086170c2a004c22383d5001a195c02385e71e821a0c12082431d6e2d4c7474041809635847868f5d1e62184c30b850902aa12640ad8e670102115c07981b501d2010432c86570f8638240348d9a81033c340ad86590cae1f0c7ae81b50096184c30b850909323c340aa8d61010234b434283c10dda3822040cf0d02aa382420a804b0c26185c284849914361abc93f92bf1122366c00684251dde3d740da8d6101d2019c12082431d1e18549a684811d2a3aac21b8c4c80d3286c1e0806880973c346b080811eba0fac1f383d102aa056c32c86571e823cc470487c30876128c02540819eba001c2268e671eaa01862a282e280af184c30b8c530932046a026c00d1d3e090476c403d801a185432b81f30079011e0068eee805b00340548d851af209846c04007800e003404f83d1005a0f9c1f5804d1e6235847778e8f1e820184342871f008e12641dc87610afa10f407a4047813e0f440168d61000e0fac026800d1dde3a3c03086850e3e029411183e71e820fac798834907a23d7421d83b5094638240aa8f0c805b3d546b0809f000e00b4023805680c3090c0b7405787a200347778e8f07e63d0412180eb007e0204342871f1d5a45f47a64047805a358404f83d1014a001c00683e11dde3a3c026824301d6020434286870782490c95f822b1d6e015c768808b14ee011c7b185971e99015e006865703f6015c079828304b5015e04e87670eb61bcc7ae8e0911fa38d2023c00d1dde24448d684150156366a016cd61013e0f440528007001a196432b857d00c20f848268eef1d1e013412180eb01021a1c345864b0c9a00b41ac80cb1e9a00841a380470f8611e41be8415082e366c07980bf138e24cc635827c808f3d3430b8b850312011c6cd819d1cce38d435381af1eba076c0e68776805b027c1e8800700c20f840268d611d1e0034777824301d6020434686790d0e4afc826857d00ce029432c85f70bf6195c24c802d077e046c3e180e300ae03440638f4d1d6e0d2c14380b703ce043c16380fb08ee00dc1998205042e0a92071ce8f001a3bbc30a86130cae0a0c6cd817d12f2225420a80aa81a3003477780eb0486031c75b8287016e0b1c23b8333054a039c12f8f911b35031e11d82d5179901866b0809f07a2001c00686590cae3bbc74783f31e82090c075803f018e126408d879d0f863d3402f8060818f027c1f9857d01a2110406382370baa044204fc00701c635847478f550066027a071c013000e003432c86150c2e195c6b080671dde3a3c12180eb007e038c12a8f310d06266c080802f056215f40068eef0d0a1a1c92192bf045602ac75b8d9b0b0e03cc8458f6301be3d3414581ad115104060068eef0f262e948c989ff09663d7401a8f4d1a7a)))) (q (q (ReplayFast.packedGroup 6 0x9c3c78757007e07fa020c03b004e1e5433e8acd052a2b4201dc03b004e1e3c3958041002600344258e6c8083113401f803b0ad2038201dc1e3007500fe0f080270f2a00ec2d58171007e102c0f08171007616ac0078f2f004e05c401d878f0eae37c41b288a5040e1db42ac840f070900fe0f080270f1e1d5c45282070eda05c401d85591be20d942078d02807705c40be8087004e1e3c3ab85691ae6040c093800d02fa021c013878f0eae35cc01d878d19a61bd42b489cf061210c401f82e31fc63a444a687e905fa02d440390a8807f00ec0be8087004e1e3c3ab8d73040e111c064403b82fa021c013878d19a61e3c3b68757058e0ccc01d800f02e215646b98f7f0c3616c48b88b2b1666466c0e081f10be2142c006403b82fa021c013878f0eae067c45240398c7a05f401c805b01c100e60be814309de009c3c7872b0eae18f406a80390a6e39bc67483e902c2044c6ee8e6d084e04c201cc63d01aa009c3c786b51a06377473688d1026202841bc841e80673a441714023800619540068033004603744328343068a47bc3bd927b034a055c3684023806600e405d80230caa00ec0d280330072194c30285fd0c0e000c0ab87d902960d0482b8575007e2d5c6ce87bd1e1500fe01980390fb2195401d81a502ae415c0ac85b90296000c2fe8607096a3c1c8468468807700cc01c80bb0c0a194c3038f53233a008c3ec905710fa15d401d82f11cf623ec01f8efa807747bc4c240398caa194c0ef8c9d034d00ce32a80330caa000c0c4833310ca0d0c8f986710ef602ec137927b00720c8411683b1064a0fe41e7927d12aa01ac6918172807319541a18865068a055c614403384e606e40d34023a4f61de2001c51b05be0e9c00180390082008c172803305e2219425a80b31175008e01c8003074e01041ce851b0a86097c0c48333214a3ccc03880230d8e1b1496e92bf00ae214480f80e5014e011401d90bb080e3f2a02bcf330fb2015c13b8fcb21760ac487b4039800604bc38d814701621162001c50316e2146c2208d5300060d9401c85a9130e170c30386050c121dbc93d80d7113e41f45be823c8073000c2818b710a46146c2208da7089a0e9c16f8d53007e00e40f0809b019222dc713803703f207cc03b8c9b0dd217f418885d30132163472a8d0880ef146c291802304ea0d0c1888e55160900fe10380c915be2c0a01ccb03085e1ecc5ad87f4800711046d3851b07a20e9c2a1825f03120ccc04880710d8e4b74045807700061b7c1db82290046261c01c803f011e0e9401a88b7046a401c13b8ff0811f0f44199808e811706242a18333012201c436392990a0610746d3851b089a0f440498f330116023a049c3d123ca45f41f08fcf1fa23ab42be823b0b9e094a048c503083a150c0c483330122024c8f28f9e8127022c7cb409188820f441d3851b04be062419980030dbe008c4c380931ffe015c13b82712126427404890988127062412f83d10dbe146c2f283a5200a22dc13b8271212a427c84d8091850a0a3a047c25f214a3f2c36f83b7203e00fc02b90ba8117055c0a883e9209e41ac89990a522763d2c98a8070810b132c00940838b46008a040cfbb1e25001e00380a2802b001c00a407f800e391203ec0070b9101b60038ccc80d3001c59f405d800e3fda02bc00704f1010e0039194801300241c58f9b0085014e19580c1008f189c02480af0a4a1d3a021c00909fa3eec37c86070f7e16ac78940098eca003486884410012434429e400985c607745744005808e001402983fd00120234021880b1a05010e31e811705f1001601983030009008e003865c800b00a422a806f000e13ec019804700ae0e242b88043001200a40098333004622047348e0f043a1f9c22c871901f247d40fb81f304ae0cf479686a9029a46643a98137027a0f5c0028f9e80af001c00980570a2e13ec533848f0c02181c307887a80af00a422a40438012011c0148033003e006c010839b04220174196861115b622ac320878d19a618f400680d902d6235c78a8a9d16e500260038033001216a428f80bd02121972004c0430a3e011c0928e27034a229c00440438066004c1ca871b10e2010c25840478066018c08f803300c6011c38d80290026015c0f281290c8a1e3c78887970d3a1e5433e86730e5611ec2f588710962392c8ed818f0bb6177c1ed86770a5e16f4076821280af001c03185a723c6181c2fe86050c1205b406b404da5ee04ec32040478066018c08f803300c6004c02384d90b4e14cc1b286450f1e1cac995800c8097065c2a582e2808f004c0198063008e04a418a8f3a808f00a431e81c502e2023c56840298066011c31e802911bd011e019863d025e070a019c1e100663772021d2b700190106003851b0b5605147fb80bb166a3cdc64e821903bd00ce0038087002600cc020820302e239841d783c90bc21f6405d800d081a0f3c1ff8ab480830b8c26d8b05007b2a740064033810e092c582400d9dae00340198fbb098e00f45d687d125f62b1464883110cea2bba01ec03d008e00cc3e889ad001a010c020801315de116c4d8403d801a010c019803d0082004c5b287d116be116c5774047808e00cc01e87d105ee37040d48ad8808f010c020801306e211d420a8033007a335c39782f70cfa0d1414c8047073a012c1578dc1042a) (q (ReplayFast.packedGroup 6 0x1e4009401980f6004a007c4cf0025002e26a8012800f147400c40038c1201b2000c001000e0712000c00f001a012c02b800305c605c4465803300021c6c02540018002232c0198027061201d40054029807600a2020d12b093e419a01dc3f101b5005600a83f100530cfc8dc4015a262479401580f7011a09443ec91bb003e006c00e802100a215e47a48db30bc6036c42f824d0b1e46ec19580f70ca200a40a8912b223e412423c91250b1e0304627803b16d6005201dc01303021e8442c40298026189c47488250f96034a011cdf9007d001e02b8007009900462d287aa800f16940038003055e111c2298176800f001c157812f0b4a012c011805d0686115c07987c901721eec42e8886800f05c45cb85d7025e00042ac8d4f055e1694031844d172e110c22885ad00ce00ec011834306221d6c0398011078618d430184bd098a182c0fe800680230034020805b008a143c01480cd117a0042033c5a508a20abc221817680c711446a780df055e2262000c0011605016e00084a680af0004549404d800212fa025c0010a7901160008b46808300043c0403d8002137201cc00109c100ce0008abc805300046424027800229ea008c001191d003e0008b188017000447b4009a11244b42869126800b001451f82a11425001614d829d18810006019800f001600040028011015a009c3c68cd305c600344388fe30b5a0af495b80128003002c007800100ae18f402d8121025e1f9a000c385001a002400280270f2e1a743c68cd3058e003c02b83330066002c01e88df04be02b406c82e31d223f8c4da8c93012e0a5c000400991be001400780570066002c09780ad019e10ac3c8400580ae002c0048005025e016a002c00b001e00146fe800b001e001400480570fba1adc2c440098016003c002800900c600cc165804101b200a40b5853909fe455a014c00b001e37f4002400f807a002c0198057001e00e401481710c7a04bc19981c505c6011426b86450f1e1e543cb872b0cfa1a74806883514c61884026801323b6176c3d785b30a9616d415181b5021a031433486c303b2012c2228ce10a6901362d48def1bb636ec5704045801600a431e8057025e0714007817115a20dec026402982e200a443840419a3e07cc3aa402988ca21c40208e4b001600cc53880390aba003c2d08029187e40a458e8ebb25ee1e34669800d0a4e3f8c2d682bd04b1010600580390aba003c01983071c9600a461f804113e627bc02289ec80833dec97b878d238e186c18d8d7b057616b416682bd043e38ea01cc00f007a01bc01c80670082319c3c6811d17ba334c58487d50b62281404489f480cf00e4037800b0e3615ba01cc06f001e015c005803d007204bc38d8d8b00ce2c6a01cd0090082319c3ca878d0d12471c03580710072021c4fc8487149101c65218a4713ee2dd4503406b80d60c1c5ef908117c501ae63387950d12402401c8b2f060e01aa037c00f0066015c005803d00c6081c3d8805b025e2c740378c670f1a334c038807701160c1c53e85bf1fc60032045c307165a2f8c112826280ef01dc52389f70f32281a03bcc670f2a1a240438077110a2882043ca0d083627aa03bc55b18ce1e348e3878f0eda00341ff8d5f1e360bec33089fa80e301c45138a3d143a01145204071860e04745ee8bb5008a2e9a037ca7100de0c1c51c406f860e249a035c41b17cd016e31e8c670f2a19f402d4067860219ac531403980720c04458400f80ae0bc4007405b838a05c42ed900d21f1003e02d8057001e019c14c834480cf3684013405b80ae002c09780330c7a0b8c0b8887100b60c1c4eb88df1ed2003446789d480b70b8c199805b001a29ac26b80270f1a334c3c786f50e560b1c8de8e911fc61b04403405b825e0c3c4e7405780ae18f4019800b00b605f438d8c6902620b8c98e836f008a39b202dc057001605fc0be40579e1201bc01387950cfa0252019c05700660e14019800318d1015e0198870807f21a400940398b5e1f12019c00b0066030c0078b1b10ae340c019c00b018600cc0018f090006119498e40338462002c061800e801700cc01c8d368003074c97b87950db600e4184831f0dfa4dbc35880ef00d6019c000800b041a091a019c033007e015c01c824a80af00e4582403f80722c1401e8033007e003c2319326807f00cc03780270f2a19f401c8c39201a30ea019c0391bba00e401980031cc100ce02b803303c600fa019c03900de0abc0068343160a0c4401940578072398201fc0391bb900f601f803d0c7a1f3c758812112ee25ec97b87950cfa40344ba403f807225c201ec97b007e150c776803c808b233c0064041888600a201fcb8b05c637344b0800309ed00e60f080270f1e1d5c01f8039008a1f6a01cc1e1004e1e3c3ab88a5040e016c98e81e1004e1e3c3ab8041007246a46f8914b002501161038628808301dc02280868077008c167403983c200fc2b480270f1e1cac01d804100ae01c404585c5007229b2045c07100ef00fc09840718082009c3c7875700e20de43e685e902f501c601f80c9007e009c3c7875700ae081c1ee405b807e032202bc0410076009c3c68cd30f1e1db401f804500ae186c02d8071060a301c59982fb165501c61828c0480b70de40bd4057808a4c6c022803f004e1e3c3ab85691be20c140c3404582e2) (ReplayFast.packedGroup 6 0x15a404988931ae61d7c34f8025061a01dc0088009005200cc03680f10492087c0138019006a1eec45b873b1f46154402c801f030641ac827901f01fa1d2a00fc005003d00d60188077007600a41718025212a0cd42a68b571fde21ca019c30b004900be293905a804b0154010805b004a0184003806d00ee0204263802900cd009602d805f004600c40298d210ed21a042438046804300ac009401b8bb2004e00982e300f2028a009c01f0126150c04a8089006200fc03c8035003602940098b350102115200dc783004a014a009c0210026029c0174013806200d401b85430112008400d85230026010c00284548037001c04b81690036081c34d8807001900be00382110b5200c46ed808f06a201141cf4021812a024c0108089003e00bc03a8170805f001c010801b011202a43bf81708043024c0448031012e00dc48085cf02e216c401a912e802b25ec8fb805e801f0054003c031000e003c0259280801f003c0038037006a01ac009400f807201bc0368021000e150c01b804b0a72004c04d80ab001e4522009c1bb2255001e00380650091001e00380370026013404880631baa3f1c89580332249004e025804115a9001e01b804100d6001c23a806f0c023dd4247801307da44ac8338fc7214600f407481b10e6e00bc1e08c4a808300dc038806b000e01040098056808301ac003806f0c02123c1f0804080e300dc01c800700de18040368491004201c2020c041224901c689280130081019633d801e80c701340258ecd00e611b45ac400180ba019403680770002020400b84c70072018c033831705c619d4560802d09360032033c067003600b42308f6b02e1018e032800100ee131c00b805d00e2019c045867500c501c603b84c7062e0b8c33a8ad680cb008c052405d86da014a028c0790101008e2df8170803b00b400d40058332001200bc08d0009004e0a680048023056c002400982aa001604e801d0086004c0048011000a0074014823b0216053c0a980390056005c0d18082802f442473e8bfa80273ac400e802900e20014085814f02a6004416e8d4b034603cc22b875b085a004a004c01d0086014401180710012005c04f91068027027c0094051802208ea011c00502a60072002c011003a010c01180510142001422a805d1b9a00ac104818904be0b3c03f839d0d063efc0af81a10912405a02ec0a10046001422a802b0476017410a86cf17f50176011823b2211001600280510a42008c03d400581420144011820900ca1b8c00b809904761754864805d013e228c00290f08133464c1e6835d21ae0262032c051004608ec104805d1c062fea028c01d0072007405080ad1d620144015801100ca0564371823b17f50196028806502bd02b6028801104763ac4041d0c9003a020c5298a5b005a036c886873b2211020e112856e80a3010c00e401380263ef2002c00512ae014414f897680f708240414035806a2c3c02a4057892201ec24a4017802e015a002c0170009013e00b804e8157005c47440a9802e04c2053c017020d00068c38000805700ac00040a5802e2db2051cc45000102865c08000813f005c44b409d96920002024c0170091026e00b8626813318c40004097802e377204ac0171e11024e00b817c81231bfc000408f93c60002046c0170ac5022e00b80d28113005c634408783de0002040ce89000101ee7d6800080f30cfc000407788120002039c6dd000101c6282800080df46e4000406d8c5e0002035c4fd0001019e00b8a8480c7005c6184061802e2a3202fc01712c5016e00b8a8a80ab005c54a4053802e2932028c0171321013627c8000808f005c53240459ff20002021c507000100fe00b8b8a807314040004037802e0caa01ac017117247b2017c02f0cce00e2018d131000100a627a80008043001c02591a706b5007e00b8d02803739b400bc2bf000100560c1827a8023370400040098dc62fea003c001005200048dc860100420054246801b0056001c319862f0476012c00685170a72147c7dd905d22fa3b3400885e3002e007c0b087bb0392011c00440238052000200dc0012372180428f801b01010086000851f0101007e00a905d0002196c14187fb003600ac00a848d0a2e1474025801f1c9241dc0b089bd0291007e00a801b0702000432d82830ff6147400387ff08fe102400a848d1f76316400f8037027200a40b0401f801a147432789a90096145c29c848d0062061419591e500121aec0c88896803700040038015001a145c28e804b0ff6006c00f80010caa3eec3dd8219008607cc0fa862f0a723c0c6c982b90baa052438e8052803f005482e80010cb63eec75082828037005428b8044802b0004247865b16b2305c2498e131f76260400d80151d4202e442e8282802b000400d8981001a196c0258fbb002a102429c910f2372008c3198035116e007c664842300c221ca00fc001081225cc0008fbb1c1600047dd896f1dee3db46ca401d8ca2000200dc0010ed600ac22a40078002012c010800708120e4424980510045001e003849300a200fa003c0011ad6145c00f801b003a001c025848d00aa26f48dc8633109d00fe000802100be102401f400180020132009d1010026440a025d1bf1ace012a02bc32f08b901161c78582807b0f4401e403987a200e2009c3d5002500ce1eb8012804f))) (q (ReplayFast.packedGroup 3 0x2bf403b806d160a00c40518001000a0b8a004c003004a003c0158b05001200c452d400f8036009458b800900622982004c023044a0c5c0044005800e000c5828ac7004a005c56b830b1a6e11bc4ef8005001d002676781930f4e17bc5bf40038026022401880070ad2000401280510006017476787a50f4e1d5c3658d21159200b4091400380da020403680a301261694004820700ee00ec018800303fa21e2001c0310022178c0014011806201dc027802900da00440348e4c8023001c0128305009e01dc263817100da01f422f801d1ed629aa004c2e300ee131c0b880251ae61d7434e80090672152a004c00702e2) (q (ReplayFast.packedGroup 1 0x334c4bd8625001a005429540038026001c000896900a20b8c005897b005625c4016802f001900060018009000200840228afc8003004c00480030056) (ReplayFast.packedGroup 0 0x980010006021c4b58007000225a4028802b12e200b404291a50e52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37646 : (runProg 6 (evenMask 217) (s37646,get4 s37646 0) p37646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h80 h84 h87 h90 h93 h103 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s37646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4263 u26 26) u90 90),(R Z6939 u80 80),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z5227 u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5599,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6218,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z164,Z4506,(R Z7300 u80 80),Z164⟩,⟨(R Z1127 u94 94),(R (R Z5341 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5718,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,Z6370,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),Z4961,(R Z7733 u28 28),(R u1 Z398 1)⟩,⟨Z1458,(R (R Z5405 u26 26) u90 90),Z1458,Z1458⟩,⟨(R u76 Z2284 76),(R Z5846 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3611,(R Z6546 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5094 u84 84) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1740,(R Z5503 u117 117),Z1740,Z1740⟩,⟨(R Z2635 u52 52),Z6054,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3828,Z6741,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4294 u26 26) u90 90),Z7018,(R u65 Z23 65)⟩,⟨Z919,(R Z5267 u127 127),Z919,Z919⟩,⟨(R u104 Z1951 104),Z5622,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3022 57),(R Z6254 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,Z4602,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),Z247⟩,⟨Z1200,(R (R Z5357 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2200,Z5768,Z2200,Z2200⟩,⟨Z3388,Z6416,Z3388,Z3388⟩⟩,⟨⟨Z473,Z4988,Z7778,Z473⟩,⟨Z1577,(R Z5421 u93 93),Z1577,Z1577⟩,⟨(R u126 Z2394 126),Z5954,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3668,(R (R Z6596 u52 52) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z696,(R Z5138 u84 84),Z696,Z696⟩,⟨Z1761,(R Z5530 u93 93),Z1761,Z1761⟩,⟨(R u126 Z2809 126),Z6104,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3880,Z6794,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R Z7074 u80 80),(R u1 Z39 1)⟩,⟨Z976,(R Z5306 u127 127),Z976,Z976⟩,⟨(R u104 Z2067 104),Z5644,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6300 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R Z4732 u127 127),(R (R Z7564 u52 52) u116 116),Z296⟩,⟨(R u121 Z1276 121),(R (R Z5373 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,(R Z5790 u109 109),Z2239,Z2239⟩,⟨Z3447,(R Z6456 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5035 u109 109) u127 127),Z7819,(R u76 Z526 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5437,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z5986,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3737,(R (R Z6646 u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z725 7),(R Z5185 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R (R Z5558 u93 93) u127 127),Z1794,Z1794⟩,⟨Z2837,Z6136,Z2837,Z2837⟩,⟨Z4098,(R Z6841 u28 28),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4418 u93 93) u127 127),Z7258,(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5324 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6336 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4939 u26 26) u90 90),Z7634,Z334⟩,⟨Z1381,(R (R (R Z5389 u26 26) u90 90) u127 127),Z1381,Z1381⟩,⟨(R Z2266 u12 12),(R (R Z5813 u117 117) u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3519,Z6506,Z3519,Z3519⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1704 65),Z5479,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R (R Z6022 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3784,Z6708,Z3784,Z3784⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5203 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 Z1845 104),(R (R Z5582 u93 93) u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2908,Z6178,Z2908,Z2908⟩,⟨(R Z4180 u84 84),Z6892,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4275 u26 26) u90 90),Z6963,(R u1 Z7 1)⟩,⟨Z868,(R Z5232 u93 93),Z868,Z868⟩,⟨Z1895,Z5606,Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z182 76),Z4548,(R (R Z7368 u52 52) u116 116),(R u76 Z182 76)⟩,⟨(R u7 Z1137 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,(R Z5742 u127 127),Z2173,Z2173⟩,⟨Z3353,Z6380,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R Z4967 u93 93),(R Z7740 u28 28),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5409 u26 26) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2289,(R Z5856 u127 127),Z2289,Z2289⟩,⟨Z3633,(R Z6558 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z652,(R (R Z5110 u84 84) u93 93),Z652,Z652⟩,⟨Z1746,(R Z5510 u93 93),Z1746,Z1746⟩,⟨Z2659,(R Z6062 u28 28),Z2659,Z2659⟩,⟨Z3835,Z6757,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4302 u26 26) u90 90),(R (R Z7034 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z938,(R Z5276 u127 127),Z938,Z938⟩,⟨(R u104 Z1961 104),(R (R Z5628 u109 109) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3032 57),Z6266,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,(R (R Z4633 u109 109) u117 117),(R Z7483 u80 80),Z269⟩,⟨Z1206,(R (R Z5361 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2213,Z5776,Z2213,Z2213⟩,⟨Z3415,Z6424,Z3415,Z3415⟩⟩,⟨⟨Z484,Z5000,Z7791,Z484⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5425 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2407,Z5962,Z2407,Z2407⟩,⟨Z3707,Z6608,Z3707,Z3707⟩⟩,⟨⟨(R Z703 u94 94),(R Z5151 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R (R Z5538 u93 93) u117 117),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6112 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3884,Z6810,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4350,(R (R Z7143 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5311 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 Z2071 104),(R Z5651 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6308 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4923 u93 93),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 Z304 7)⟩,⟨Z1355,(R (R Z5377 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2243,(R Z5794 u109 109),Z2243,Z2243⟩,⟨Z3472,Z6472,Z3472,Z3472⟩⟩,⟨⟨Z545,(R Z5051 u117 117),(R (R Z7828 u52 52) u116 116),Z545⟩,⟨(R u1 Z1663 1),(R Z5442 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5994,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3756,Z6660,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R Z5190 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u103 103),(R (R Z5564 u93 93) u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2848,Z6148,Z2848,Z2848⟩,⟨(R Z4122 u84 84),Z6857,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4423,Z7265,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1088,Z1088⟩,⟨(R u57 Z2102 57),(R Z5692 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3318,(R (R (R Z6344 u52 52) u80 80) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4943 u26 26) u90 90),(R (R Z7671 u52 52) u116 116),(R u7 Z339 7)⟩,⟨Z1390,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1390,Z1390⟩,⟨(R u76 Z2272 76),(R Z5818 u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3525,Z6518,Z3525,Z3525⟩⟩,⟨⟨Z599,(R (R (R Z5078 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨Z1714,(R Z5483 u109 109),Z1714,Z1714⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3792,Z6715,Z3792,Z3792⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1851 104),(R (R Z5586 u93 93) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2939 57),Z6188,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4221 u109 109),Z6918,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4280 u26 26) u90 90),(R (R Z6980 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z909,Z5240,Z909,Z909⟩,⟨(R (R Z1922 u109 109) u117 117),Z5610,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R Z6234 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4562,(R (R Z7393 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5349 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R Z5753 u109 109),Z2185,Z2185⟩,⟨Z3372,(R (R Z6396 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4974 u93 93),(R (R (R Z7752 u28 28) u52 52) u116 116),Z436⟩,⟨Z1553,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5863 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3647,(R Z6568 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z657,(R Z5122 u84 84),Z657,Z657⟩,⟨Z1753,(R Z5514 u93 93),Z1753,Z1753⟩,⟨(R Z2663 u116 116),Z6074,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3860,Z6765,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4307 u26 26) u90 90),Z7059,(R u65 Z31 65)⟩,⟨Z943,(R Z5285 u109 109),Z943,Z943⟩,⟨(R u104 Z1966 104),Z5632,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3047 121),Z6280,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z287,Z4654,Z7514,Z287⟩,⟨Z1224,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1224,Z1224⟩,⟨Z2223,Z5780,Z2223,Z2223⟩,⟨Z3425,Z6436,Z3425,Z3425⟩⟩,⟨⟨(R Z515 u12 12),(R Z5021 u109 109),Z7799,(R Z515 u12 12)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5429 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2413,(R Z5970 u80 80),Z2413,Z2413⟩,⟨Z3713,(R (R Z6622 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5165 u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R (R Z5543 u93 93) u109 109),Z1771,Z1771⟩,⟨Z2827,Z6120,Z2827,Z2827⟩,⟨Z3935,Z6818,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4369 u93 93),Z7154,(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5316 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u104 Z2075 104),(R Z5662 u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6316 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4931,Z7614,(R u7 Z316 7)⟩,⟨Z1369,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1369,Z1369⟩,⟨Z2248,(R Z5798 u117 117),Z2248,Z2248⟩,⟨Z3501,(R (R Z6486 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z580 76),(R Z5064 u84 84),(R (R Z7838 u52 52) u116 116),(R u76 Z580 76)⟩,⟨(R u65 Z1689 65),(R Z5450 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2491 104),Z6002,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3760,Z6672,Z3760,Z3760⟩⟩,⟨⟨Z762,(R (R Z5195 u26 26) u90 90),Z762,Z762⟩,⟨Z1818,(R (R Z5568 u93 93) u117 117),Z1818,Z1818⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z6162 u52 52) u116 116),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨(R Z4142 u84 84),(R (R Z6872 u52 52) u116 116),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4453 u117 117),Z7287,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1112,Z1112⟩,⟨(R u121 Z2123 121),(R Z5701 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6354,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4947 u26 26) u90 90),(R Z7688 u28 28),(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),(R (R Z5397 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2276,(R (R Z5828 u109 109) u117 117),Z2276,Z2276⟩,⟨Z3548,(R (R Z6528 u52 52) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z609,(R (R (R Z5082 u26 26) u84 84) u90 90),Z609,Z609⟩,⟨Z1723,(R (R Z5487 u109 109) u127 127),Z1723,Z1723⟩,⟨Z2596,Z6038,Z2596,Z2596⟩,⟨Z3806,Z6723,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z828 1),Z5213,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1862 104),(R Z5590 u109 109),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6196 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4252 u127 127),Z6924,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4286 u26 26) u90 90),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5251,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5616 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3018,Z6244,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4582,(R Z7426 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R (R Z5353 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨Z3382,Z6408,Z3382,Z3382⟩⟩,⟨⟨(R Z462 u12 12),Z4979,(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z462 u12 12)⟩,⟨Z1564,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1564,Z1564⟩,⟨(R u126 Z2388 126),(R Z5868 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3661,Z6586,Z3661,Z3661⟩⟩,⟨⟨(R u30 Z666 30),(R Z5127 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1757,(R Z5518 u93 93),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),Z6092,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,(R Z6786 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4311 u26 26) u90 90) u127 127),(R Z7068 u80 80),Z35⟩,⟨(R Z967 u84 84),Z5293,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5639 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z6292,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z292,(R Z4696 u117 117),(R (R Z7537 u52 52) u116 116),Z292⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2233,(R (R Z5785 u117 117) u127 127),Z2233,Z2233⟩,⟨Z3441,(R (R Z6444 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z520 76),(R Z5031 u109 109),Z7812,(R u76 Z520 76)⟩,⟨(R u30 Z1620 30),Z5433,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5978,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3727,Z6638,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5169 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1789,(R (R Z5550 u93 93) u127 127),Z1789,Z1789⟩,⟨Z2831,Z6128,Z2831,Z2831⟩,⟨Z4069,Z6833,Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4405 u93 93) u117 117),(R (R (R Z7200 u52 52) u80 80) u116 116),(R u65 Z67 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5320 u26 26) u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z5670,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u126 Z3205 126),(R Z6324 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4935,(R (R Z7628 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z1374,(R (R Z5385 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2256,(R Z5803 u117 117),Z2256,Z2256⟩,⟨Z3509,Z6498,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5069 u84 84) u117 117),(R (R Z7851 u52 52) u116 116),(R u76 Z587 76)⟩,⟨(R u65 Z1698 65),(R Z5463 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6014,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,Z6698,Z3778,Z3778⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5199 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,(R (R Z5577 u93 93) u117 117),Z1833,Z1833⟩,⟨Z2878,Z6170,Z2878,Z2878⟩,⟨(R Z4166 u84 84),(R (R Z6883 u52 52) u116 116),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨Z157,Z4474,(R Z7294 u80 80),Z157⟩,⟨Z1121,(R (R (R Z5337 u26 26) u90 90) u93 93),Z1121,Z1121⟩,⟨Z2151,(R Z5707 u127 127),Z2151,Z2151⟩,⟨Z3326,(R Z6362 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4951 u26 26) u90 90) u127 127),Z7714,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5401 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2280,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2280,Z2280⟩,⟨Z3579,(R Z6538 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z621,(R (R (R Z5086 u26 26) u84 84) u90 90),Z621,Z621⟩,⟨Z1729,(R Z5498 u127 127),Z1729,Z1729⟩,⟨Z2611,Z6046,Z2611,Z2611⟩,⟨Z3824,(R (R Z6729 u52 52) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z847 65),Z5219,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,Z5595,Z1874,Z1874⟩,⟨(R u121 Z2952 121),Z6204,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R (R Z4259 u26 26) u90 90) u93 93),(R Z6933 u80 80),(R (R (R Z4259 u26 26) u90 90) u93 93),(R (R (R Z4259 u26 26) u90 90) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4266 u26 26) u90 90),(R Z6942 u80 80),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5228 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5602,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4510 u127 127),(R Z7303 u80 80),(R Z165 u12 12)⟩,⟨(R Z1128 u94 94),(R (R Z5342 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5723,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3341,Z6372,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R Z4962 u117 117),(R Z7734 u28 28),(R u65 Z415 65)⟩,⟨Z1461,(R (R Z5406 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u76 Z2286 76),(R Z5847 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3613,(R Z6548 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5101 u84 84) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1741,(R (R Z5505 u117 117) u127 127),Z1741,Z1741⟩,⟨(R Z2637 u52 52),Z6056,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3829,Z6744,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4295 u26 26) u90 90),(R (R Z7020 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z922,Z5268,Z922,Z922⟩,⟨(R u104 Z1952 104),(R Z5624 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3029 57),(R Z6256 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z259,(R Z4618 u127 127),(R (R (R Z7459 u52 52) u80 80) u116 116),Z259⟩,⟨Z1201,(R (R Z5358 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨Z3390,Z6418,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z477 76),(R Z4990 u127 127),Z7779,(R u76 Z477 76)⟩,⟨Z1578,(R Z5422 u93 93),Z1578,Z1578⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨Z3671,Z6600,Z3671,Z3671⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5142 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1762,(R (R Z5531 u93 93) u127 127),Z1762,Z1762⟩,⟨(R u126 Z2812 126),Z6106,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3881,Z6799,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4330,(R Z7075 u80 80),(R u1 Z40 1)⟩,⟨Z982,(R Z5307 u117 117),Z982,Z982⟩,⟨(R u104 Z2068 104),(R Z5646 u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6302 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z297,(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z7566 u52 52) u116 116),Z297⟩,⟨(R u121 Z1277 121),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,(R Z5791 u109 109),Z2240,Z2240⟩,⟨Z3469,Z6460,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z529 76),(R Z5041 u127 127),Z7820,(R u76 Z529 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5438,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2454,Z5988,Z2454,Z2454⟩,⟨Z3738,(R (R Z6648 u52 52) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5187 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1799,(R (R Z5559 u93 93) u109 109),Z1799,Z1799⟩,⟨Z2839,Z6138,Z2839,Z2839⟩,⟨Z4102,(R Z6845 u28 28),Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4420 u93 93) u127 127),Z7261,Z87⟩,⟨(R u30 Z1078 30),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2089 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6338 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4940 u26 26) u90 90),(R (R Z7641 u52 52) u116 116),(R u7 Z335 7)⟩,⟨Z1384,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1384,Z1384⟩,⟨Z2269,(R Z5815 u127 127),Z2269,Z2269⟩,⟨Z3521,Z6508,Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1706,(R Z5480 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R (R Z6024 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3786,(R (R Z6710 u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1846,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1846,Z1846⟩,⟨(R u104 Z2914 104),Z6180,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4182 u84 84),Z6894,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4276 u26 26) u90 90),Z6964,(R u1 Z10 1)⟩,⟨Z877,(R Z5233 u93 93),Z877,Z877⟩,⟨Z1897,(R Z5607 u127 127),Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R (R Z6228 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z185 76),Z4554,Z7370,(R u76 Z185 76)⟩,⟨(R u7 Z1139 7),(R (R Z5346 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z5748 u117 117),Z2177,Z2177⟩,⟨Z3355,Z6386,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R Z4968 u93 93),(R Z7745 u28 28),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5410 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2306,(R Z5857 u117 117),Z2306,Z2306⟩,⟨Z3642,(R Z6560 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z653,(R (R (R Z5111 u84 84) u93 93) u117 117),Z653,Z653⟩,⟨Z1749,(R Z5511 u93 93),Z1749,Z1749⟩,⟨(R Z2660 u116 116),(R Z6064 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3854,Z6761,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4303 u26 26) u90 90),Z7054,(R u65 Z28 65)⟩,⟨Z940,(R Z5277 u109 109),Z940,Z940⟩,⟨(R u104 Z1962 104),(R Z5629 u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3033 57),Z6268,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,(R (R Z4636 u109 109) u117 117),(R (R (R Z7484 u52 52) u80 80) u116 116),Z270⟩,⟨Z1207,(R (R (R Z5362 u26 26) u90 90) u127 127),Z1207,Z1207⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨Z3417,Z6426,Z3417,Z3417⟩⟩,⟨⟨(R Z491 u90 90),Z5012,(R (R Z7792 u52 52) u116 116),(R Z491 u90 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5426 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2408,Z5964,Z2408,Z2408⟩,⟨Z3708,Z6614,Z3708,Z3708⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5154 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1767,(R Z5540 u93 93),Z1767,Z1767⟩,⟨(R u126 Z2818 126),Z6114,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3885,Z6811,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4356 u117 117),Z7145,(R u1 Z44 1)⟩,⟨Z1023,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1023,Z1023⟩,⟨(R u104 Z2072 104),(R Z5652 u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6310 u28 28) u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4926,(R (R Z7603 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z1358,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1358,Z1358⟩,⟨Z2244,(R (R Z5795 u109 109) u127 127),Z2244,Z2244⟩,⟨Z3491,Z6478,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5053 u117 117) u127 127),(R (R Z7830 u52 52) u116 116),(R u76 Z574 76)⟩,⟨(R u1 Z1666 1),Z5443,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5996,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3757,Z6664,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5191 u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1815,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1815,Z1815⟩,⟨Z2849,Z6154,Z2849,Z2849⟩,⟨(R Z4123 u84 84),(R (R Z6861 u52 52) u116 116),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4425,(R (R Z7270 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z5696,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,(R Z6346 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4944 u26 26) u90 90) u109 109),Z7674,(R u7 Z340 7)⟩,⟨Z1391,(R (R (R Z5394 u26 26) u90 90) u109 109),Z1391,Z1391⟩,⟨Z2273,(R (R Z5819 u109 109) u117 117),Z2273,Z2273⟩,⟨Z3545,Z6520,Z3545,Z3545⟩⟩,⟨⟨Z603,(R (R (R Z5079 u26 26) u84 84) u90 90),Z603,Z603⟩,⟨Z1715,(R (R Z5484 u109 109) u117 117),Z1715,Z1715⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6032,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3801,(R Z6716 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z823 1),(R Z5208 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1855 104),Z5587,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2940 57),Z6190,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4236,Z6919,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4282 u26 26) u90 90) u109 109),Z6984,(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5242,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5611,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6236 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4564,(R Z7403 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z5754,Z2186,Z2186⟩,⟨Z3373,Z6400,Z3373,Z3373⟩⟩,⟨⟨Z440,(R (R Z4975 u93 93) u117 117),(R Z7755 u28 28),Z440⟩,⟨Z1554,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3649,Z6572,Z3649,Z3649⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z5123 u84 84) u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1754,(R Z5515 u93 93),Z1754,Z1754⟩,⟨(R Z2664 u116 116),Z6076,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3861,Z6767,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4308 u26 26) u90 90),Z7060,(R u65 Z32 65)⟩,⟨Z958,(R Z5287 u109 109),Z958,Z958⟩,⟨Z1975,Z5635,Z1975,Z1975⟩,⟨(R u121 Z3048 121),Z6284,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z288,Z4666,(R (R Z7520 u52 52) u116 116),Z288⟩,⟨Z1228,(R (R Z5366 u26 26) u90 90),Z1228,Z1228⟩,⟨Z2224,(R Z5782 u127 127),Z2224,Z2224⟩,⟨Z3427,Z6438,Z3427,Z3427⟩⟩,⟨⟨(R Z516 u12 12),Z5022,(R (R Z7801 u52 52) u116 116),(R Z516 u12 12)⟩,⟨Z1606,(R (R Z5430 u93 93) u127 127),Z1606,Z1606⟩,⟨Z2425,(R Z5972 u80 80),Z2425,Z2425⟩,⟨Z3716,(R (R Z6624 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5166 u84 84) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R Z5544 u93 93),Z1773,Z1773⟩,⟨Z2828,Z6122,Z2828,Z2828⟩,⟨(R (R Z4057 u26 26) u90 90),Z6823,(R (R Z4057 u26 26) u90 90),(R (R Z4057 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4371 u93 93),(R (R Z7156 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5317 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u104 Z2076 104),Z5663,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3197 126),(R Z6318 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4932,(R (R Z7616 u52 52) u116 116),(R u7 Z317 7)⟩,⟨Z1370,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1370,Z1370⟩,⟨Z2250,Z5799,Z2250,Z2250⟩,⟨Z3503,(R (R Z6488 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5065 u84 84) u109 109),(R (R Z7840 u52 52) u116 116),(R u76 Z581 76)⟩,⟨(R u65 Z1692 65),Z5452,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6004,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3762,Z6692,Z3762,Z3762⟩⟩,⟨⟨Z773,(R (R Z5196 u26 26) u90 90),Z773,Z773⟩,⟨Z1820,(R Z5570 u93 93),Z1820,Z1820⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z6164 u52 52) u116 116),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R Z4150 u84 84),Z6878,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4464,(R (R Z7288 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5702 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z6356,Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1427,(R (R Z5398 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u76 Z2277 76),(R Z5829 u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3550,Z6532,Z3550,Z3550⟩⟩,⟨⟨Z615,(R (R (R Z5083 u26 26) u84 84) u90 90),Z615,Z615⟩,⟨Z1724,Z5488,Z1724,Z1724⟩,⟨(R Z2607 u116 116),Z6040,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3818,Z6724,Z3818,Z3818⟩⟩,⟨⟨(R u65 Z840 65),Z5215,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),Z5591,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2949 121),Z6198,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4254 u26 26) u90 90),Z6925,(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4288 u26 26) u90 90),(R (R Z7007 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),Z5261,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5618,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3019 57),Z6248,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4590 u109 109),(R (R (R Z7432 u52 52) u80 80) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R (R Z5354 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2194,(R Z5763 u109 109),Z2194,Z2194⟩,⟨Z3384,(R Z6410 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4981,(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R Z464 u12 12) u26 26)⟩,⟨Z1566,(R Z5418 u93 93),Z1566,Z1566⟩,⟨(R u126 Z2390 126),(R Z5869 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3663,Z6588,Z3663,Z3663⟩⟩,⟨⟨(R u30 Z669 30),(R Z5128 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1758,(R Z5519 u93 93),Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6094 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,(R Z6787 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4313 u93 93),(R Z7069 u80 80),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5297 u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1995 7),Z5640,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u127 127),(R Z6294 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z293,Z4700,(R (R Z7544 u52 52) u116 116),Z293⟩,⟨(R u57 Z1248 57),(R (R Z5370 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z5786,Z2236,Z2236⟩,⟨Z3443,Z6448,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5032 u109 109) u117 117),(R (R Z7813 u52 52) u116 116),(R u76 Z522 76)⟩,⟨Z1637,Z5434,Z1637,Z1637⟩,⟨(R (R Z2449 u103 103) u109 109),Z5980,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3732,Z6640,Z3732,Z3732⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5170 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R Z5552 u93 93),Z1790,Z1790⟩,⟨Z2833,(R Z6130 u28 28),Z2833,Z2833⟩,⟨Z4082,(R (R Z6837 u52 52) u116 116),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4406 u93 93) u117 117),Z7220,(R u65 Z68 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5321 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5671 u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u126 Z3207 126),(R Z6326 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4936 u127 127),(R (R Z7630 u52 52) u116 116),(R u71 Z324 71)⟩,⟨Z1375,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1375,Z1375⟩,⟨Z2259,Z5804,Z2259,Z2259⟩,⟨Z3512,Z6500,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z588 76),(R Z5071 u84 84),(R (R Z7852 u52 52) u116 116),(R u76 Z588 76)⟩,⟨(R u65 Z1700 65),Z5471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6016,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,Z6700,Z3780,Z3780⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5578 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6172,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4170 u84 84),Z6887,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4486,(R (R Z7297 u28 28) u80 80),Z160⟩,⟨(R Z1123 u94 94),(R (R (R Z5338 u26 26) u90 90) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5708,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,(R Z6364 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4952 u93 93),(R (R Z7716 u52 52) u116 116),Z387⟩,⟨(R u30 Z1449 30),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u76 Z2281 76),(R (R Z5836 u109 109) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3606,(R Z6540 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z623,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z623,Z623⟩,⟨Z1731,(R Z5499 u117 117),Z1731,Z1731⟩,⟨(R Z2612 u116 116),Z6048,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3825,Z6732,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z849 65),(R Z5221 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z5596,Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6206,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R Z6936 u28 28) u80 80),(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4267 u26 26) u90 90),(R (R (R Z6944 u52 52) u80 80) u116 116),(R u1 Z5 1)⟩,⟨Z859,(R Z5230 u93 93),Z859,Z859⟩,⟨Z1893,(R Z5604 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z6222,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z166 u12 12),Z4514,(R Z7358 u28 28),(R Z166 u12 12)⟩,⟨(R u7 Z1132 7),(R (R Z5343 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z5736,Z2164,Z2164⟩,⟨Z3351,Z6374,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z4965 u127 127),(R Z7738 u28 28),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u76 Z2287 76),(R Z5852 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3620,(R Z6554 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5102 u84 84) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1743,(R Z5508 u127 127),Z1743,Z1743⟩,⟨Z2655,Z6058,Z2655,Z2655⟩,⟨Z3830,(R (R Z6746 u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7031,(R u65 Z25 65)⟩,⟨Z926,Z5270,Z926,Z926⟩,⟨(R u104 Z1954 104),(R Z5625 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3030 57),Z6260,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z267,(R Z4630 u109 109),(R (R (R Z7466 u52 52) u80 80) u116 116),Z267⟩,⟨Z1203,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1203,Z1203⟩,⟨Z2210,Z5772,Z2210,Z2210⟩,⟨Z3412,Z6420,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z479 76),Z4992,(R (R Z7780 u52 52) u116 116),(R u76 Z479 76)⟩,⟨Z1579,(R (R Z5423 u93 93) u109 109),Z1579,Z1579⟩,⟨Z2402,Z5958,Z2402,Z2402⟩,⟨Z3672,Z6602,Z3672,Z3672⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5145 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1763,(R (R Z5534 u93 93) u109 109),Z1763,Z1763⟩,⟨(R u126 Z2813 126),Z6108,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3882,Z6800,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R Z7078 u80 80),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5308 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 Z2069 104),(R Z5647 u117 117),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6304 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z298,(R Z4919 u84 84),(R (R Z7576 u52 52) u116 116),Z298⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5375 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2241,(R (R Z5792 u109 109) u117 117),Z2241,Z2241⟩,⟨Z3470,Z6464,Z3470,Z3470⟩⟩,⟨⟨Z535,(R Z5047 u117 117),(R (R Z7821 u52 52) u116 116),Z535⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5439 u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2461,(R Z5990 u28 28),Z2461,Z2461⟩,⟨Z3739,Z6652,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5188 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,(R (R Z5561 u93 93) u109 109),Z1805,Z1805⟩,⟨Z2840,Z6142,Z2840,Z2840⟩,⟨Z4114,(R (R (R Z6846 u28 28) u52 52) u116 116),Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z88,Z4421,Z7262,Z88⟩,⟨Z1079,(R (R (R Z5327 u26 26) u90 90) u93 93),Z1079,Z1079⟩,⟨(R u57 Z2093 57),(R Z5689 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6340 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4941 u26 26) u90 90),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 Z336 7)⟩,⟨Z1388,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1388,Z1388⟩,⟨Z2270,(R Z5816 u127 127),Z2270,Z2270⟩,⟨Z3522,Z6510,Z3522,Z3522⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1712,(R Z5481 u109 109),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,(R (R Z6712 u52 52) u116 116),Z3787,Z3787⟩⟩,⟨⟨Z811,(R (R Z5205 u26 26) u90 90),Z811,Z811⟩,⟨Z1848,(R Z5584 u93 93),Z1848,Z1848⟩,⟨(R u104 Z2920 104),Z6182,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4184 u84 84),Z6897,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4278 u26 26) u90 90),(R (R Z6969 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R Z889 u26 26),(R (R Z5234 u93 93) u127 127),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5608,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2962 121),Z6230,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4555,Z7384,(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5347 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z5750,Z2180,Z2180⟩,⟨Z3357,Z6392,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R Z4969 u93 93),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2310,(R (R Z5859 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3644,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z654,(R (R Z5112 u84 84) u93 93),Z654,Z654⟩,⟨Z1750,(R Z5512 u93 93),Z1750,Z1750⟩,⟨(R Z2661 u116 116),Z6068,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,(R (R Z6762 u52 52) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4304 u26 26) u90 90),Z7055,(R u65 Z29 65)⟩,⟨Z941,Z5278,Z941,Z941⟩,⟨(R u104 Z1963 104),(R Z5630 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3034 57),Z6272,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z271,(R (R Z4646 u109 109) u127 127),(R (R Z7499 u52 52) u116 116),Z271⟩,⟨Z1222,(R (R Z5363 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2220,(R Z5778 u127 127),Z2220,Z2220⟩,⟨Z3422,Z6428,Z3422,Z3422⟩⟩,⟨⟨Z493,Z5015,(R (R Z7794 u52 52) u116 116),Z493⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5427 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2409,Z5966,Z2409,Z2409⟩,⟨Z3710,Z6616,Z3710,Z3710⟩⟩,⟨⟨Z705,(R (R Z5157 u84 84) u109 109),Z705,Z705⟩,⟨Z1768,(R (R Z5541 u93 93) u127 127),Z1768,Z1768⟩,⟨Z2825,Z6116,Z2825,Z2825⟩,⟨Z3899,Z6812,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4360,Z7148,(R u1 Z45 1)⟩,⟨Z1027,(R (R Z5314 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u104 Z2073 104),(R Z5659 u117 117),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3120 u128 128),(R (R Z6312 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4927,Z7609,(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R (R Z5379 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,Z5796,Z2245,Z2245⟩,⟨Z3498,Z6480,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5057 u26 26) u84 84) u90 90),Z7831,(R u76 Z575 76)⟩,⟨(R u1 Z1672 1),(R Z5446 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2482 104),Z5998,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3758,(R (R Z6666 u52 52) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5193 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u103 103),(R Z5566 u93 93),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2850,Z6158,Z2850,Z2850⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),Z6866,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4427,Z7274,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R (R Z5331 u26 26) u90 90) u93 93),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z5698 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,(R Z6348 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4945 u26 26) u90 90),(R (R Z7683 u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1392,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1392,Z1392⟩,⟨Z2274,(R Z5823 u109 109),Z2274,Z2274⟩,⟨Z3546,Z6524,Z3546,Z3546⟩⟩,⟨⟨Z605,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z605,Z605⟩,⟨Z1718,(R Z5485 u109 109),Z1718,Z1718⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6034,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3803,Z6718,Z3803,Z3803⟩⟩,⟨⟨(R u1 Z825 1),Z5211,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1857 104),Z5588,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2945 57),Z6192,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4240 u117 117),(R Z6922 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4283 u26 26) u90 90) u109 109),(R (R Z6990 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5243 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,Z5614,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6240,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4566,(R (R (R Z7409 u52 52) u80 80) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z5755,Z2187,Z2187⟩,⟨Z3375,Z6402,Z3375,Z3375⟩⟩,⟨⟨Z447,(R Z4976 u93 93),(R (R (R Z7757 u28 28) u52 52) u116 116),Z447⟩,⟨Z1557,(R (R Z5415 u26 26) u90 90),Z1557,Z1557⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5865 u117 117) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,Z6576,Z3651,Z3651⟩⟩,⟨⟨Z663,(R Z5124 u84 84),Z663,Z663⟩,⟨Z1755,(R Z5516 u93 93),Z1755,Z1755⟩,⟨Z2665,Z6080,Z2665,Z2665⟩,⟨Z3862,(R Z6780 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4309 u26 26) u90 90) u127 127),Z7061,(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5288 u109 109) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z5636,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R (R Z6286 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z290,Z4667,(R Z7523 u28 28),Z290⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5367 u26 26) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2226,(R Z5783 u117 117),Z2226,Z2226⟩,⟨Z3428,Z6440,Z3428,Z3428⟩⟩,⟨⟨(R Z518 u12 12),(R Z5028 u127 127),Z7804,(R Z518 u12 12)⟩,⟨(R u30 Z1609 30),Z5431,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2427,Z5974,Z2427,Z2427⟩,⟨Z3719,Z6628,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5167 u84 84) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R Z5546 u93 93),Z1787,Z1787⟩,⟨Z2829,Z6124,Z2829,Z2829⟩,⟨(R (R Z4058 u26 26) u90 90),(R (R Z6827 u52 52) u116 116),(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4392 u93 93) u109 109),(R (R Z7168 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z1047,(R (R Z5318 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5665,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u126 Z3198 126),(R Z6320 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4933 u117 117),(R (R Z7621 u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1372,(R (R Z5383 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2253,Z5800,Z2253,Z2253⟩,⟨Z3505,Z6492,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z582 76),(R Z5066 u84 84),(R (R Z7842 u52 52) u116 116),(R u76 Z582 76)⟩,⟨(R u65 Z1694 65),(R Z5453 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3763,(R (R Z6694 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z774,(R (R Z5197 u26 26) u90 90),Z774,Z774⟩,⟨Z1822,(R (R Z5571 u93 93) u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6166,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R Z4154 u84 84),(R (R Z6879 u52 52) u116 116),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4467 u127 127),(R (R Z7290 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1115,Z1115⟩,⟨Z2136,(R (R Z5704 u117 117) u127 127),Z2136,Z2136⟩,⟨Z3324,Z6358,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4949 u26 26) u90 90),Z7706,(R u71 Z366 71)⟩,⟨(R u76 Z1430 76),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),(R (R Z5831 u109 109) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3572,(R Z6534 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z618,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z618,Z618⟩,⟨Z1725,Z5492,Z1725,Z1725⟩,⟨(R Z2608 u116 116),(R Z6042 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3821,Z6725,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z843 65),Z5217,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6200,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4256 u26 26) u90 90),Z6928,(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4289 u26 26) u90 90),Z7009,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5263,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5619,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z6250,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4594,(R Z7436 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1195,Z1195⟩,⟨Z2196,(R (R Z5764 u109 109) u117 117),Z2196,Z2196⟩,⟨Z3385,(R Z6412 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z467 76),(R Z4983 u109 109),Z7769,(R u76 Z467 76)⟩,⟨Z1571,(R Z5419 u93 93),Z1571,Z1571⟩,⟨(R u126 Z2391 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3665,Z6592,Z3665,Z3665⟩⟩,⟨⟨Z683,(R Z5132 u84 84),Z683,Z683⟩,⟨Z1759,(R (R Z5520 u93 93) u127 127),Z1759,Z1759⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6096 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,(R Z6790 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u93 93),(R (R Z7072 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z971,(R Z5303 u117 117),Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z5642 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6296 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z294,(R Z4706 u127 127),Z7561,Z294⟩,⟨(R u57 Z1250 57),(R (R Z5371 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2237,(R Z5787 u127 127),Z2237,Z2237⟩,⟨Z3445,Z6450,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z523 76),(R Z5033 u109 109),(R (R Z7815 u52 52) u116 116),(R u76 Z523 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5435 u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z5982,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3733,Z6642,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5555 u93 93) u117 117),Z1791,Z1791⟩,⟨Z2834,(R Z6132 u28 28),Z2834,Z2834⟩,⟨Z4086,(R Z6839 u28 28),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4408 u93 93) u117 117),Z7241,(R u65 Z69 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5322 u26 26) u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5673,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6328 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4937 u26 26) u90 90),Z7631,(R u71 Z327 71)⟩,⟨Z1376,(R (R Z5387 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2263,(R Z5806 u127 127),Z2263,Z2263⟩,⟨Z3515,Z6502,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5072 u84 84) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1701 65),(R Z5472 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6018,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3782,(R (R Z6702 u52 52) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5201 u26 26) u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5580 u93 93) u127 127),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6174 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4172 u84 84),Z6888,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4490,(R Z7298 u80 80),(R Z162 u12 12)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5710,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3335,Z6366,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z389 1),Z4953,Z7727,(R u1 Z389 1)⟩,⟨(R u30 Z1450 30),(R (R Z5403 u26 26) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2282,(R (R Z5837 u109 109) u127 127),Z2282,Z2282⟩,⟨Z3609,(R Z6542 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z625,(R (R Z5088 u84 84) u93 93),Z625,Z625⟩,⟨Z1734,Z5500,Z1734,Z1734⟩,⟨Z2613,Z6050,Z2613,Z2613⟩,⟨Z3826,(R Z6733 u80 80),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z851 65),(R Z5222 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1877,(R Z5597 u127 127),Z1877,Z1877⟩,⟨(R u121 Z2954 121),Z6208,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4261 u26 26) u90 90),(R Z6937 u80 80),(R (R Z4261 u26 26) u90 90),(R (R Z4261 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4272 u26 26) u90 90),(R (R Z6957 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5231 u93 93) u117 117),Z864,Z864⟩,⟨Z1894,Z5605,Z1894,Z1894⟩,⟨(R u121 Z2959 121),Z6224,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z178 76),Z4530,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u76 Z178 76)⟩,⟨(R u7 Z1135 7),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨Z3352,Z6376,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R Z4966 u93 93),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2288 76),Z5854,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3632,(R Z6556 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1744,(R Z5509 u93 93),Z1744,Z1744⟩,⟨Z2658,Z6060,Z2658,Z2658⟩,⟨Z3833,Z6750,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R Z7032 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z928,Z5272,Z928,Z928⟩,⟨Z1957,(R Z5626 u109 109),Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6264,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z268,(R Z4632 u109 109),(R (R (R Z7472 u52 52) u80 80) u116 116),Z268⟩,⟨Z1205,(R (R Z5360 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2212,(R Z5773 u127 127),Z2212,Z2212⟩,⟨Z3413,Z6422,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z481 76),(R Z4994 u109 109),(R (R Z7785 u52 52) u116 116),(R u76 Z481 76)⟩,⟨Z1585,(R Z5424 u93 93),Z1585,Z1585⟩,⟨Z2404,Z5960,Z2404,Z2404⟩,⟨Z3675,Z6604,Z3675,Z3675⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5146 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1764,(R Z5537 u93 93),Z1764,Z1764⟩,⟨(R u126 Z2815 126),(R Z6110 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3883,(R (R Z6804 u52 52) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5309 u117 117) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z2070 104),(R (R Z5649 u117 117) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3107,(R Z6306 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4921 u26 26) u90 90),(R (R Z7586 u52 52) u116 116),(R u7 Z303 7)⟩,⟨Z1341,(R (R Z5376 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2242,(R Z5793 u109 109),Z2242,Z2242⟩,⟨Z3471,Z6468,Z3471,Z3471⟩⟩,⟨⟨Z538,(R Z5050 u127 127),Z7822,Z538⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5992 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3754,Z6658,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u103 103),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2842,Z6144,Z2842,Z2842⟩,⟨(R Z4121 u84 84),(R (R Z6854 u52 52) u116 116),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4422,(R (R Z7263 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R (R Z5328 u26 26) u90 90) u93 93),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R (R (R Z6342 u52 52) u80 80) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4942 u26 26) u90 90),(R (R Z7665 u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1389,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1389,Z1389⟩,⟨Z2271,(R Z5817 u109 109),Z2271,Z2271⟩,⟨Z3524,Z6512,Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5077 u26 26) u84 84) u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1713,(R Z5482 u109 109),Z1713,Z1713⟩,⟨(R Z2556 u117 117),Z6028,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,Z6713,Z3789,Z3789⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5206 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),(R (R Z5585 u93 93) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6184,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4192 u26 26) u90 90),(R (R Z6899 u52 52) u116 116),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4279 u26 26) u90 90),Z6976,(R u1 Z13 1)⟩,⟨Z897,(R Z5239 u109 109),Z897,Z897⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5609 u109 109),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z6232,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z194,Z4556,Z7392,Z194⟩,⟨(R u7 Z1143 7),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R Z5752 u127 127),Z2183,Z2183⟩,⟨Z3359,(R (R Z6394 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4971 u93 93) u109 109),(R Z7751 u28 28),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5861 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1752,(R (R Z5513 u93 93) u109 109),Z1752,Z1752⟩,⟨(R Z2662 u116 116),Z6072,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3859,(R Z6764 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4306 u26 26) u90 90),(R Z7058 u28 28),(R u65 Z30 65)⟩,⟨Z942,(R Z5284 u127 127),Z942,Z942⟩,⟨(R u104 Z1965 104),(R (R Z5631 u109 109) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3046 121),Z6278,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z272,(R (R Z4648 u109 109) u127 127),(R (R Z7510 u52 52) u116 116),Z272⟩,⟨Z1223,(R (R Z5364 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2222,(R Z5779 u117 117),Z2222,Z2222⟩,⟨Z3424,Z6434,Z3424,Z3424⟩⟩,⟨⟨(R Z514 u12 12),Z5016,(R (R Z7796 u52 52) u116 116),(R Z514 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5428 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2411,Z5968,Z2411,Z2411⟩,⟨Z3712,Z6620,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R Z5163 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z5542 u93 93),Z1770,Z1770⟩,⟨Z2826,Z6118,Z2826,Z2826⟩,⟨Z3931,(R (R Z6816 u52 52) u116 116),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4366 u127 127),(R (R Z7150 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5315 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u104 Z2074 104),Z5661,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3121 u116 116),(R Z6314 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4929 u109 109),(R (R Z7610 u52 52) u116 116),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R (R Z5380 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,Z5797,Z2247,Z2247⟩,⟨Z3500,Z6484,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z576 76),(R Z5063 u84 84),(R (R Z7832 u52 52) u116 116),(R u76 Z576 76)⟩,⟨(R u1 Z1674 1),Z5447,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u104 Z2485 104),Z6000,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3759,(R (R Z6668 u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5194 u26 26) u90 90) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1817 u103 103),(R Z5567 u93 93),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6160,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z6867 u52 52) u116 116),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4450,(R (R Z7276 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z5699,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6352,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4946 u26 26) u90 90),(R (R Z7685 u52 52) u116 116),(R u71 Z361 71)⟩,⟨Z1393,(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),Z1393,Z1393⟩,⟨(R u76 Z2275 76),(R (R Z5827 u109 109) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3547,(R (R Z6526 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z606,(R (R (R Z5081 u26 26) u84 84) u90 90),Z606,Z606⟩,⟨Z1720,(R Z5486 u109 109),Z1720,Z1720⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6036,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3805,Z6720,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z827 1),Z5212,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1859,Z5589,Z1859,Z1859⟩,⟨(R u57 Z2946 57),(R Z6194 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4248,Z6923,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z6993 u28 28),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),Z5247,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6242,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4570,(R (R (R Z7421 u52 52) u80 80) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5352 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z5758,Z2188,Z2188⟩,⟨Z3376,Z6404,Z3376,Z3376⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4978 u93 93) u127 127),(R (R (R Z7764 u28 28) u52 52) u116 116),(R (R Z461 u12 12) u26 26)⟩,⟨Z1560,(R (R (R Z5416 u26 26) u90 90) u127 127),Z1560,Z1560⟩,⟨(R u126 Z2386 126),Z5866,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3656,Z6580,Z3656,Z3656⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5126 u84 84) u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1756,(R (R Z5517 u93 93) u117 117),Z1756,Z1756⟩,⟨Z2735,Z6086,Z2735,Z2735⟩,⟨Z3863,(R Z6785 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4310 u26 26) u90 90) u127 127),Z7064,(R u65 Z34 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5291 u109 109) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1992 7),(R Z5637 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R (R Z6288 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z291,(R Z4670 u127 127),(R (R (R Z7529 u28 28) u52 52) u116 116),Z291⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5368 u26 26) u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2232,(R Z5784 u117 117),Z2232,Z2232⟩,⟨Z3430,(R (R Z6442 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z519,(R Z5029 u109 109),(R (R Z7806 u52 52) u116 116),Z519⟩,⟨Z1614,Z5432,Z1614,Z1614⟩,⟨Z2434,Z5976,Z2434,Z2434⟩,⟨Z3725,Z6632,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5549 u93 93),Z1788,Z1788⟩,⟨Z2830,Z6126,Z2830,Z2830⟩,⟨(R (R Z4060 u26 26) u90 90),Z6832,(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4404 u93 93),(R (R Z7170 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z1049,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1049,Z1049⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5666,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u126 Z3204 126),(R Z6322 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4934,Z7627,(R u71 Z319 71)⟩,⟨Z1373,(R (R Z5384 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2254,(R Z5801 u127 127),Z2254,Z2254⟩,⟨Z3506,(R Z6496 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z586 76),(R Z5068 u84 84),(R (R Z7849 u52 52) u116 116),(R u76 Z586 76)⟩,⟨(R u65 Z1695 65),Z5462,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,(R (R Z6696 u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨Z778,(R (R Z5198 u26 26) u90 90),Z778,Z778⟩,⟨Z1827,(R (R Z5576 u93 93) u127 127),Z1827,Z1827⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6168,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R Z4162 u84 84),(R (R Z6881 u52 52) u116 116),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4470,(R Z7293 u80 80),Z141⟩,⟨Z1118,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z1118,Z1118⟩,⟨Z2145,(R Z5706 u127 127),Z2145,Z2145⟩,⟨Z3325,Z6360,Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4950 u26 26) u90 90),(R (R Z7710 u52 52) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u76 Z1439 76),(R (R Z5400 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2279,(R (R Z5832 u109 109) u117 117),Z2279,Z2279⟩,⟨Z3575,(R Z6536 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z620,(R (R (R Z5085 u26 26) u84 84) u90 90),Z620,Z620⟩,⟨Z1726,(R Z5493 u127 127),Z1726,Z1726⟩,⟨(R Z2610 u116 116),(R Z6044 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3823,Z6728,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),(R Z5218 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z5594 u117 117),Z1873,Z1873⟩,⟨(R u121 Z2951 121),Z6202,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z4258 u26 26) u90 90) u93 93),(R Z6932 u80 80),(R (R (R Z4258 u26 26) u90 90) u93 93),(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4291 u26 26) u90 90),(R (R Z7014 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z917,Z5265,Z917,Z917⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5621 u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6252,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4596,(R (R (R Z7442 u52 52) u80 80) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R (R Z5356 u26 26) u90 90),Z1197,Z1197⟩,⟨Z2198,(R Z5766 u109 109),Z2198,Z2198⟩,⟨Z3386,Z6414,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z470 76),(R Z4987 u117 117),(R (R Z7774 u52 52) u116 116),(R u76 Z470 76)⟩,⟨Z1574,(R Z5420 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2393 126),(R Z5872 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3666,(R (R Z6594 u52 52) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z687,(R Z5136 u84 84),Z687,Z687⟩,⟨Z1760,(R Z5529 u93 93),Z1760,Z1760⟩,⟨(R (R Z2744 u54 54) u61 61),Z6100,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,(R (R (R Z6791 u52 52) u80 80) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,(R Z7073 u80 80),(R u1 Z38 1)⟩,⟨Z973,Z5304,Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z5643 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6298 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R Z4716 u117 117),(R (R Z7562 u52 52) u116 116),Z295⟩,⟨(R u57 Z1251 57),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2238,(R Z5788 u127 127),Z2238,Z2238⟩,⟨Z3446,Z6452,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z525 76),(R Z5034 u109 109),(R (R Z7817 u52 52) u116 116),(R u76 Z525 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5436,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5984,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3735,Z6644,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),(R Z5175 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1793,(R Z5556 u93 93),Z1793,Z1793⟩,⟨Z2836,Z6134,Z2836,Z2836⟩,⟨(R Z4092 u109 109),(R Z6840 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u93 93),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1076,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1076,Z1076⟩,⟨Z2083,Z5674,Z2083,Z2083⟩,⟨Z3231,(R Z6334 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R Z4938 u26 26) u90 90) u93 93),(R (R Z7632 u52 52) u116 116),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1377,(R (R Z5388 u26 26) u90 90),Z1377,Z1377⟩,⟨(R Z2264 u12 12),(R Z5810 u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3517,Z6504,Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1703 65),(R Z5473 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3783,(R (R Z6704 u52 52) u116 116),Z3783,Z3783⟩⟩,⟨⟨Z782,(R (R Z5202 u26 26) u90 90),Z782,Z782⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5581 u93 93) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6176 u80 80),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z6891 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4494,(R Z7299 u80 80),(R Z163 u12 12)⟩,⟨(R Z1126 u94 94),(R (R Z5340 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2160 u58 58),Z5715,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3337,Z6368,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R Z4958 u109 109),(R (R Z7728 u52 52) u116 116),(R u1 Z392 1)⟩,⟨(R u30 Z1455 30),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u76 Z2283 76),(R Z5842 u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3610,(R Z6544 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z626,(R Z5089 u84 84),Z626,Z626⟩,⟨Z1735,(R Z5502 u127 127),Z1735,Z1735⟩,⟨Z2632,Z6052,Z2632,Z2632⟩,⟨Z3827,Z6740,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),(R Z5223 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5598,Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6212,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4262 u26 26) u90 90),(R Z6938 u80 80),(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37646 ok37646)
