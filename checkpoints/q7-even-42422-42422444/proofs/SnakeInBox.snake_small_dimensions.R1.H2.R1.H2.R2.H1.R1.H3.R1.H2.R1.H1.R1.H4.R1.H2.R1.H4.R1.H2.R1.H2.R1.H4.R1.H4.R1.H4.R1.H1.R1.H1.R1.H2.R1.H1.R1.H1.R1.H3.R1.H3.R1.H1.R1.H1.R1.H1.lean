import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s23300 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 9150566962934502342742) (lf 548883) (lf 548883)) (node (lf 132504104607889) (lf 7010528436916257636364) (lf 132504104607889) (lf 132504104607889)) (lf 5973385289) (lf 3244315)) (node (node (lf 3288473613) (lf 1130488178931875862) (lf 3288473613) (lf 3288473613)) (node (lf 13624729795) (lf 882793494874718240) (lf 13624729795) (lf 13624729795)) (lf 843875) (lf 3359091)) (node (node (lf 1302559) (lf 1130514568553513002) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 972874283515314224) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 126458065109076)) (node (node (lf 3288653833) (lf 8191093033839028895752) (lf 3288653833) (lf 3288653833)) (lf 16174915785) (lf 16577781975) (lf 8855392013067104190508))) (node (node (node (lf 4630683653) (lf 9150666050922397696102) (lf 4630683653) (lf 4630683653)) (node (lf 16711688377) (lf 792724797103849492) (lf 16711688377) (lf 16711688377)) (lf 51133398212635) (lf 3547567)) (node (node (lf 1812111379) (lf 1130500273828397082) (lf 1812111379) (lf 1812111379)) (node (lf 117111747289283) (lf 855785095276511268) (lf 117111747289283) (lf 117111747289283)) (lf 129757741858980) (lf 3506557)) (node (node (lf 12819095707) (lf 138004682702958) (lf 12819095707) (lf 12819095707)) (node (lf 5167996995) (lf 8781623061066245931070) (lf 5167996995) (lf 5167996995)) (lf 15906480301) (lf 2031736)) (node (node (lf 26941055131661) (lf 855785093397463048) (lf 26941055131661) (lf 26941055131661)) (lf 14295916691) (lf 893021) (lf 117660629778496))) (node (node (node (lf 109960827576452) (lf 1130511267736879112) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362592303) (lf 972878684648833046) (lf 4362592303) (lf 4362592303)) (lf 6241869853) (lf 3424599)) (node (node (lf 14362534034) (lf 1130512368859136032) (lf 14362534034) (lf 14362534034)) (node (lf 8412670170696942895236) (lf 909828290939273254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108016365720846534) (lf 109962706092076)) (node (node (lf 105563922071696) (lf 1130534361910591562) (lf 105563922071696) (lf 105563922071696)) (lf 14832738507) (lf 1657386792527921200) (lf 9150485866255372320796)) (node (node (lf 1433647) (lf 8781623031379431981064) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 3219847) (lf 125357748158536))) (node (node (node (lf 918828892453707908) (lf 1130507969470382092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 141300197695665) (lf 6494001599448057430048) (lf 141300197695665) (lf 141300197695665)) (lf 12913148743045081579550) (lf 3514795)) (node (node (lf 1286173) (lf 1130496976098770982) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 8781650069469870669862) (lf 127008023044291) (lf 127008023044291)) (lf 66528037642341) (lf 1572928)) (node (node (lf 15369281699) (lf 74773770174472) (lf 15369281699) (lf 15369281699)) (lf 7449731147) (lf 2056403) (lf 8486367059599694495788)) (node (node (lf 12819226795) (lf 1071933684510261260) (lf 12819226795) (lf 12819226795)) (lf 122609976631447) (lf 3162383) (lf 9150611993433217990732)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (node (lf 1080969475564880016) (lf 7969786150348663422988) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 12691900403601495457864) (lf 3277089)) (node (node (lf 9731940489) (lf 1130496975025029142) (lf 9731940489) (lf 9731940489)) (node (lf 8338874188302428700867) (lf 999887085186564128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007363) (lf 3424633)) (node (node (lf 6375612447) (lf 1130534359763107882) (lf 6375612447) (lf 6375612447)) (node (lf 110514274869385) (lf 1071965575314260038) (lf 110514274869385) (lf 110514274869385)) (lf 892973) (lf 119861129461846)) (node (node (lf 7046832165) (lf 7010510420318724866056) (lf 7046832165) (lf 7046832165)) (lf 113263389507728) (lf 1693419988264583272) (lf 117659287601196))) (node (node (node (lf 11074117765) (lf 137999850315814) (lf 11074117765) (lf 11074117765)) (node (lf 4228210715) (lf 96764002959380) (lf 4228210715) (lf 4228210715)) (lf 12765570287955625000986) (lf 3342661)) (node (node (lf 14161207443) (lf 1130512368456482842) (lf 14161207443) (lf 14161207443)) (node (lf 125907840344261) (lf 8191327236412815376420) (lf 125907840344261) (lf 125907840344261)) (lf 1892455) (lf 105563585773596)) (node (node (lf 14966841503) (lf 1130522266477199422) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 891820485338775620) (lf 120410282221763) (lf 120410282221763)) (lf 13503521126143398363182) (lf 7822194192156302082076)) (node (node (lf 97318390292645) (lf 7305766411889671651336) (lf 97318390292645) (lf 97318390292645)) (lf 14698569923) (lf 2056429) (lf 131954281152576))) (node (node (node (lf 9887797112474236461060) (lf 1130525561388253192) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105565935485086) (lf 8191210135125922136086) (lf 105565935485086) (lf 105565935485086)) (lf 6241820749) (lf 3391835)) (node (node (lf 6107144219) (lf 1130534359092019232) (lf 6107144219) (lf 6107144219)) (node (lf 56630687899719) (lf 1071957877524906022) (lf 56630687899719) (lf 56630687899719)) (lf 1108016365720617126) (lf 119858310889516)) (node (node (lf 11476967587) (lf 630578715964833800) (lf 11476967587) (lf 11476967587)) (lf 112713566560397) (lf 16175177905) (lf 8855355975473992138780)) (node (node (lf 7449485359) (lf 738667307118788620) (lf 7449485359) (lf 7449485359)) (lf 52232641470535) (lf 3482023) (lf 9150666034429723279432))) (node (node (node (lf 647199) (lf 1130525561656688652) (lf 647199) (lf 647199)) (node (lf 1153027620231119024) (lf 7010555469509138186272) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 122610177982622) (lf 3506533)) (node (node (lf 15944730714125) (lf 1130507971215212582) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575462789314) (lf 891806191687614506) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8121032805) (lf 119860189937736)) (node (node (lf 15369281669) (lf 6125039683181291503624) (lf 15369281669) (lf 15369281669)) (lf 1695947) (lf 1728691) (lf 8855337969871575646252)) (node (node (lf 16040583343) (lf 7969687071156861091852) (lf 16040583343) (lf 16040583343)) (lf 8191327264458147414166) (lf 3293455) (lf 131955086458956)))) (node (node (node (node (lf 106663500726404) (lf 126458467762266) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416606373) (lf 855768595756695572) (lf 12416606373) (lf 12416606373)) (lf 136903762026697) (lf 3359035)) (node (node (lf 10805715081) (lf 1130514567211335702) (lf 10805715081) (lf 10805715081)) (node (lf 55531042054213) (lf 8191102056431446442020) (lf 55531042054213) (lf 55531042054213)) (lf 57731139018789) (lf 3539321)) (node (node (lf 4228112407) (lf 1130512369932877872) (lf 4228112407) (lf 4228112407)) (node (lf 14564270277) (lf 882809987549134910) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 1753174)) (node (node (lf 3020251171) (lf 747672311913824264) (lf 3020251171) (lf 3020251171)) (lf 131955087179920) (lf 136905775325369) (lf 8855473077860397006892))) (node (node (node (lf 1122313) (lf 1130488177992351752) (lf 1122313) (lf 1122313)) (node (lf 499757) (lf 107759119400980) (lf 499757) (lf 499757)) (lf 122610245001371) (lf 3260743)) (node (node (lf 1243008891726479364) (lf 1130534358689366042) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 125907571875973) (lf 7010555472807673069606) (lf 125907571875973) (lf 125907571875973)) (lf 65428391780423) (lf 117658213859356)) (node (node (lf 10625612834976808796176) (lf 1130512371275055172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119860459299010) (lf 972886378143219782) (lf 119860459299010) (lf 119860459299010)) (lf 131957436235950) (lf 8855211860285916020764)) (node (node (lf 130304007577765) (lf 7305793433487435923464) (lf 130304007577765) (lf 130304007577765)) (lf 102762974726248130400632900) (lf 1941725) (lf 9150539933640156676168))) (node (node (node (lf 95118293082253) (lf 1130485979237498892) (lf 95118293082253) (lf 95118293082253)) (node (lf 1441187619047702576) (lf 7231844337501482516506) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 14832853197) (lf 3244383)) (node (node (lf 87421711769747) (lf 138001058660388) (lf 87421711769747) (lf 87421711769747)) (node (lf 12027736550504854519879) (lf 855775195645329446) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 57731273498697) (lf 1409068)) (node (node (lf 12013854883) (lf 6493884492663606050824) (lf 12013854883) (lf 12013854883)) (lf 14832738445) (lf 974931) (lf 9150539909450900865052)) (node (node (lf 4228243495) (lf 101164465160204) (lf 4228243495) (lf 4228243495)) (lf 122610110882003) (lf 3211529) (lf 8486457149184428113996))) (node (node (node (lf 1695889) (lf 137999446966292) (lf 1695889) (lf 1695889)) (node (lf 1597507) (lf 891813892027105312) (lf 1597507) (lf 1597507)) (lf 6376103969) (lf 3457383)) (node (node (lf 33537050976269) (lf 1130525563401519142) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 101166881767472) (lf 48933166964805) (lf 48933166964805)) (lf 7584161865) (lf 116561923440716)) (node (node (lf 843815) (lf 7453205256490795139080) (lf 843815) (lf 843815)) (lf 13893198023) (lf 958549) (lf 8412634126500250615852)) (node (node (lf 4362477613) (lf 7969714092754625363980) (lf 4362477613) (lf 4362477613)) (lf 9076798001593970114710) (lf 3326229) (lf 9150566961834990714964)))) (node (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (node (lf 1507492) (lf 855771894291628052) (lf 1507492) (lf 1507492)) (lf 1117012018962530504) (lf 3375425)) (node (node (lf 1319057) (lf 1130491477735243802) (lf 1319057) (lf 1319057)) (node (lf 97926681115941660810297348) (lf 765702103586127908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 107598678076773038304034852) (lf 3391869)) (node (node (lf 10805829783) (lf 1130534360165761072) (lf 10805829783) (lf 10805829783)) (node (lf 972888033719779464) (lf 8781541996272953114686) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175177933) (lf 1867876)) (node (node (lf 11544125602) (lf 7305703361494888349704) (lf 11544125602) (lf 11544125602)) (lf 6107619411) (lf 1153058410315055288) (lf 109964048269376))) (node (node (node (lf 109960827576452) (lf 1130496974085505032) (lf 109960827576452) (lf 109960827576452)) (node (lf 4094009373) (lf 7010555464011580047382) (lf 4094009373) (lf 4094009373)) (lf 9224371956382669815962) (lf 3440973)) (node (node (lf 1237015) (lf 1130500274231050272) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 792724800862027814) (lf 125908377182341) (lf 125908377182341)) (lf 127008828350631) (lf 131951865233436)) (node (node (lf 88521290514576) (lf 1130534361642156102) (lf 88521290514576) (lf 88521290514576)) (node (lf 59928551661581) (lf 972888577166475338) (lf 59928551661581) (lf 59928551661581)) (lf 1974385) (lf 9150449837458353291292)) (node (node (lf 1062946280693907620) (lf 891787499989942280) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 120960776315090) (lf 17248952513) (lf 119860189937736))) (node (node (node (lf 774704907479523460) (lf 1130494775330652172) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106115691389089) (lf 8191210137324945391642) (lf 106115691389089) (lf 106115691389089)) (lf 14832738461) (lf 3408225)) (node (node (lf 981871590655615122) (lf 1130514568150859812) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 118211393167559) (lf 891803992664358950) (lf 118211393167559) (lf 118211393167559)) (lf 7584161895) (lf 119859653066816)) (node (node (lf 1351717) (lf 720650709317615624) (lf 1351717) (lf 1351717)) (lf 8707854107422429315212) (lf 2023651) (lf 8486484144393913319452)) (node (node (lf 11879702695) (lf 909804095509004300) (lf 11879702695) (lf 11879702695)) (lf 122610110881943) (lf 3178765) (lf 9150548943038434689100))) (node (node (node (lf 113261375897744) (lf 138001460477972) (lf 113261375897744) (lf 113261375897744)) (node (lf 13356277955) (lf 7969849211738563002400) (lf 13356277955) (lf 13356277955)) (lf 193520355475488) (lf 3309935)) (node (node (lf 120957017759898) (lf 138001058709546) (lf 120957017759898) (lf 120957017759898)) (node (lf 48933166964745) (lf 7969885249331675054128) (lf 48933166964745) (lf 48933166964745)) (lf 7449698347) (lf 136353133035596)) (node (node (lf 15436464295) (lf 6493992579054663139336) (lf 15436464295) (lf 15436464295)) (lf 16040714439) (lf 7986798679) (lf 7896161321232462676012)) (node (node (lf 106114751783085) (lf 6494001588452941152268) (lf 106114751783085) (lf 106114751783085)) (lf 66526426882133) (lf 3277079) (lf 125358553464916))))) (node (node (node (node (node (lf 1161964990027153412) (lf 119861129461846) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 864788446912544912) (lf 7969759128750899150860) (lf 864788446912544912) (lf 864788446912544912)) (lf 8120901717) (lf 3178785)) (node (node (lf 2214731785) (lf 1130491477466808342) (lf 2214731785) (lf 2214731785)) (node (lf 14161600707) (lf 7453376406470775062560) (lf 14161600707) (lf 14161600707)) (lf 15504023779) (lf 3252619)) (node (node (lf 2214846491) (lf 1130522265135022122) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745161) (lf 999895881279586352) (lf 57730333745161) (lf 57730333745161)) (lf 925805) (lf 131955623329876)) (node (node (lf 7046832167) (lf 738665112659066888) (lf 7046832167) (lf 7046832167)) (lf 16174915729) (lf 136356019618006) (lf 116559775957036))) (node (node (node (lf 9463472261) (lf 131956831289446) (lf 9463472261) (lf 9463472261)) (node (lf 16644571321) (lf 101166210138132) (lf 16644571321) (lf 16644571321)) (lf 52232909840411) (lf 3178821)) (node (node (lf 1812127763) (lf 138001058578458) (lf 1812127763) (lf 1812127763)) (node (lf 125907840311491) (lf 101166076461092) (lf 125907840311491) (lf 125907840311491)) (lf 125909249589412) (lf 3539325)) (node (node (lf 14966579355) (lf 1130511271360757822) (lf 14966579355) (lf 14966579355)) (node (lf 6107537483) (lf 999903577860980798) (lf 6107537483) (lf 6107537483)) (lf 1957999) (lf 7084324429206577840156)) (node (node (lf 24741897609229) (lf 972878683709308936) (lf 24741897609229) (lf 24741897609229)) (lf 14698602707) (lf 761917) (lf 119859653066816))) (node (node (node (lf 1155085) (lf 1130512367248523272) (lf 1155085) (lf 1155085)) (node (lf 12886466734) (lf 1071957876451164182) (lf 12886466734) (lf 12886466734)) (lf 761941) (lf 3178841)) (node (node (lf 14362591383) (lf 1130514567882424352) (lf 14362591383) (lf 14362591383)) (node (lf 8412670172895966150788) (lf 972878685722574886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720846502) (lf 112161729380396)) (node (node (lf 1335331) (lf 138003608305758) (lf 1335331) (lf 1335331)) (lf 15906480331) (lf 16175194349) (lf 109961632350236)) (node (node (lf 3288719403) (lf 675616911396077580) (lf 3288719403) (lf 3288719403)) (lf 52232775721031) (lf 3227907) (lf 8855473093253559795784))) (node (node (node (lf 253969) (lf 1130511268005314572) (lf 253969) (lf 253969)) (node (lf 141300197695649) (lf 828753601639006240) (lf 141300197695649) (lf 141300197695649)) (lf 122610245099727) (lf 3391845)) (node (node (lf 18143888236565) (lf 1130500274633703462) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 7010555475006696325162) (lf 127008023109831) (lf 127008023109831)) (lf 62129454227529) (lf 112163608428616)) (node (node (lf 11611185285) (lf 675614717875765256) (lf 11611185285) (lf 11611185285)) (lf 6375989319) (lf 2056371) (lf 105564659515436)) (node (node (lf 16040452267) (lf 7010456379322219577356) (lf 16040452267) (lf 16040452267)) (lf 135804653068487) (lf 3211535) (lf 125358016593996)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (node (lf 1080969475564863632) (lf 792710507210866700) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 119311441764553) (lf 3522861)) (node (node (lf 10805715085) (lf 1130500273559961622) (lf 10805715085) (lf 10805715085)) (node (lf 1613893) (lf 6494001601647080685604) (lf 1613893) (lf 1613893)) (lf 15504007331) (lf 3449251)) (node (node (lf 2080595991) (lf 855780694075883568) (lf 2080595991) (lf 2080595991)) (node (lf 14564270279) (lf 118759604682840) (lf 14564270279) (lf 14564270279)) (lf 7584194661) (lf 125358687682646)) (node (node (lf 7046733833) (lf 7305658325498614562824) (lf 7046733833) (lf 7046733833)) (lf 1080977173958426768) (lf 1693419988264583256) (lf 119858310889516))) (node (node (node (lf 13221601413) (lf 1130480481410842632) (lf 13221601413) (lf 13221601413)) (node (lf 172627486801962) (lf 972881979022753812) (lf 172627486801962) (lf 172627486801962)) (lf 12765561280206010400794) (lf 3162439)) (node (node (lf 12013756563) (lf 1130514567479771162) (lf 12013756563) (lf 12013756563)) (node (lf 112713432342661) (lf 972867686445547556) (lf 112713432342661) (lf 112713432342661)) (lf 61029942616135) (lf 109961632350236)) (node (node (lf 8191210140627843104918) (lf 1130525565012131902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 981897982156300482) (lf 972885278631592004) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507192058063) (lf 8043555121041219354652)) (node (node (lf 97318390292621) (lf 7969849198544423469064) (lf 97318390292621) (lf 97318390292621)) (lf 14698569875) (lf 2056413) (lf 136352327729216))) (node (node (node (lf 9887797121270329483268) (lf 137997836943368) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819218590) (lf 855766399552307222) (lf 12819218590) (lf 12819218590)) (lf 6241820701) (lf 3440987)) (node (node (lf 6107160603) (lf 1130494776941264932) (lf 6107160603) (lf 6107160603)) (node (lf 12027664488512367419458) (lf 7305766428382346068006) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 9076870067985174806694) (lf 125355869110316)) (node (node (lf 12013838499) (lf 5682227753418909384712) (lf 12013838499) (lf 12013838499)) (lf 14832738501) (lf 17248952497) (lf 9150503880653881835548)) (node (node (lf 3154468903) (lf 747674506507747340) (lf 3154468903) (lf 3154468903)) (lf 65427317907527) (lf 3514795) (lf 131954818023496))) (node (node (node (lf 1216014783430770704) (lf 1130534357749841932) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1153027620231119008) (lf 7305703374689027883040) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 122610177917086) (lf 3539301)) (node (node (lf 33537051025421) (lf 1130511269750145062) (lf 33537051025421) (lf 33537051025421)) (node (lf 1035945575865450695) (lf 972870984980430890) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7047258185) (lf 125357748158536)) (node (node (lf 1026915284114751620) (lf 6493974564656153624584) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1695943) (lf 1126035161941164210) (lf 109962706092076)) (node (node (lf 8781505959783715651750) (lf 7010483400919983849484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798002144061571222) (lf 3178773) (lf 136353133035596)))) (node (node (node (node (lf 1089541) (lf 136354072559706) (lf 1089541) (lf 1089541)) (node (lf 12349489316) (lf 882790193923571732) (lf 12349489316) (lf 12349489316)) (lf 1117012018962530504) (lf 3391803)) (node (node (lf 11879456905) (lf 1130525562327777302) (lf 11879456905) (lf 11879456905)) (node (lf 55531042086981) (lf 747687705076613156) (lf 55531042086981) (lf 55531042086981)) (lf 107598678076773038304280644) (lf 3187075)) (node (node (lf 6375596055) (lf 1130514568956166192) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 7969885257028256448574) (lf 13490495625) (lf 13490495625)) (lf 7315693613) (lf 1785946)) (node (node (lf 368683) (lf 7969759126551875895304) (lf 368683) (lf 368683)) (lf 1728595) (lf 141303956054201) (lf 126455380754476))) (node (node (node (lf 4899020805) (lf 1130491476527284232) (lf 4899020805) (lf 4899020805)) (node (lf 499741) (lf 118754235842580) (lf 499741) (lf 499741)) (lf 9224371956933029675210) (lf 3342663)) (node (node (lf 10182981046450943836164) (lf 1130493677161185312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125908377247941) (lf 7305703377987562766374) (lf 125908377247941) (lf 125908377247941)) (lf 61029808136231) (lf 119857237147676)) (node (node (lf 106113677910173) (lf 1130514570432561222) (lf 106113677910173) (lf 106113677910173)) (node (lf 119860593516738) (lf 999907975907491910) (lf 119860593516738) (lf 119860593516738)) (lf 1080995317645164718) (lf 94568469331996)) (node (node (lf 130304007577741) (lf 7969876220142187741192) (lf 130304007577741) (lf 130304007577741)) (lf 119311307530437) (lf 140754267504860) (lf 116561655005256))) (node (node (node (lf 112710479126669) (lf 1130488178260787212) (lf 112710479126669) (lf 112710479126669)) (node (lf 1441187619047702560) (lf 7305631313796454940698) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 14832853149) (lf 3277151)) (node (node (lf 120407060603027) (lf 1130507971080994852) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736550504854511682) (lf 8781505954281794551846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7047274597) (lf 109964048269376)) (node (node (lf 15235080355) (lf 7010393326728413020168) (lf 15235080355) (lf 15235080355)) (lf 15906480269) (lf 811091) (lf 116558702215196)) (node (node (lf 7449468967) (lf 855760899175251980) (lf 7449468967) (lf 7449468967)) (lf 119311441748167) (lf 3227913) (lf 8855392030659290234956))) (node (node (node (lf 1433759) (lf 137999849668628) (lf 1433759) (lf 1433759)) (node (lf 4765294659) (lf 7231979448788838760480) (lf 4765294659) (lf 4765294659)) (lf 6376071201) (lf 3391851)) (node (node (lf 88521223397517) (lf 137999850209318) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259987013) (lf 8191210149419573297200) (lf 57729259987013) (lf 57729259987013)) (lf 8121032777) (lf 117661435084876)) (node (node (lf 11678310562) (lf 8191075019440519381000) (lf 11678310562) (lf 11678310562)) (lf 14966972619) (lf 8121147495) (lf 8486421102795223040044)) (node (node (lf 7583703085) (lf 7010501415318493364236) (lf 7583703085) (lf 7583703085)) (lf 1777753) (lf 3162391) (lf 119860995244116)))) (node (node (node (node (lf 4630585349) (lf 9150666049822886068324) (lf 4630585349) (lf 4630585349)) (node (lf 4228177943) (lf 882793492458504212) (lf 4228177943) (lf 4228177943)) (lf 136354006221000) (lf 3408193)) (node (node (lf 1450129) (lf 1130493676758532122) (lf 1450129) (lf 1450129)) (node (lf 112713432342723) (lf 7010555471708161441828) (lf 112713432342723) (lf 112713432342723)) (lf 125909316706469) (lf 3416479)) (node (node (lf 12819112095) (lf 138001998348358) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 909831585313407038) (lf 1663051) (lf 1663051)) (lf 16175177901) (lf 131956831289446)) (node (node (lf 11678343330) (lf 7969786148149640167432) (lf 11678343330) (lf 11678343330)) (lf 14430150867) (lf 136905708208312) (lf 8486421113790339317824))) (node (node (node (lf 109960827576452) (lf 1130500272620437512) (lf 109960827576452) (lf 109960827576452)) (node (lf 1564735) (lf 7305703369191469744150) (lf 1564735) (lf 1564735)) (lf 1810525) (lf 3457357)) (node (node (lf 1252047977422446610) (lf 855771897982861344) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 8412670172896167502018) (lf 855785095410728998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805726941383) (lf 136349911810076)) (node (node (lf 105563922088092) (lf 1130522267282505802) (lf 105563922088092) (lf 105563922088092)) (node (lf 12249124504285601153092) (lf 999917871512141912) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129856913457) (lf 105563585773596)) (node (node (lf 1062946280693907596) (lf 7969903241739952013320) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 118761551708356) (lf 141303889133760) (lf 8486529204579442917448))) (node (node (node (lf 918820095555379332) (lf 1130496974353940492) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 141300197744825) (lf 855768598575562778) (lf 141300197744825) (lf 141300197744825)) (lf 995415378645057692) (lf 3440993)) (node (node (lf 119857371906203) (lf 1130525563267301412) (lf 119857371906203) (lf 119857371906203)) (node (lf 127007486189767) (lf 8191327237512327004198) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755017) (lf 125357211287616)) (node (node (lf 6778363941) (lf 747672307484491784) (lf 6778363941) (lf 6778363941)) (lf 1695823) (lf 2023635) (lf 119857237147676)) (node (node (lf 12819243183) (lf 972854491231715340) (lf 12819243183) (lf 12819243183)) (lf 135804250415303) (lf 3195149) (lf 8412697194487219961932))) (node (node (node (lf 1187857) (lf 138002265882644) (lf 1187857) (lf 1187857)) (node (lf 13624713411) (lf 8191210140623480274976) (lf 13624713411) (lf 13624713411)) (lf 193520221224992) (lf 3441009)) (node (node (lf 990879889489084556) (lf 1130507971483648042) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259986953) (lf 8191246178216592326704) (lf 57729259986953) (lf 57729259986953)) (lf 1630363545496207434) (lf 1671244)) (node (node (lf 3288653861) (lf 828752500516749320) (lf 3288653861) (lf 3288653861)) (lf 16040845519) (lf 974951) (lf 8043735273822407524396)) (node (node (lf 132504104607919) (lf 828753600296828940) (lf 132504104607919) (lf 132504104607919)) (lf 5973401673) (lf 3326231) (lf 126458065109076))))) (node (node (node (node (node (lf 1204357) (lf 8855464093750886432854) (lf 1204357) (lf 1204357)) (node (lf 1080969475564880044) (lf 765688909446594572) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 66526426865737) (lf 3211553)) (node (node (lf 3288473609) (lf 1130493676490096662) (lf 3288473609) (lf 3288473609)) (node (lf 15235342531) (lf 8191246169420499304480) (lf 15235342531) (lf 15235342531)) (lf 15369789635) (lf 3375481)) (node (node (lf 2214846487) (lf 1130525563669954602) (lf 2214846487) (lf 2214846487)) (node (lf 13490512069) (lf 972881985465417790) (lf 13490512069) (lf 13490512069)) (lf 893029) (lf 136353669906516)) (node (node (lf 7046750217) (lf 6494001586253917896712) (lf 7046750217) (lf 7046750217)) (lf 16174882961) (lf 2039929) (lf 8043744281021662281772))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (node (lf 4228358187) (lf 91266444738580) (lf 4228358187) (lf 4228358187)) (lf 50033349713947) (lf 3195205)) (node (node (lf 10403111059) (lf 1130507970409906202) (lf 10403111059) (lf 10403111059)) (node (lf 125908377182403) (lf 7969849213937586257956) (lf 125908377182403) (lf 125908377182403)) (lf 1062975421309026468) (lf 3383707)) (node (node (lf 12819095703) (lf 1130512370872401982) (lf 12819095703) (lf 12819095703)) (node (lf 6107553867) (lf 1071961172301643838) (lf 6107553867) (lf 6107553867)) (lf 7584211047) (lf 7379472334386467536924)) (node (node (lf 26941055082509) (lf 101164197412872) (lf 26941055082509) (lf 26941055082509)) (lf 14430134467) (lf 1711431637323710524) (lf 125357211287616))) (node (node (node (lf 42334217805837) (lf 1130514566271811592) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886466718) (lf 7305766419586253045782) (lf 12886466718) (lf 12886466718)) (lf 761933) (lf 3277145)) (node (node (lf 1269787) (lf 1130525562998865952) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167501956) (lf 999900283486847014) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1071983720075411622) (lf 116559775957036)) (node (node (lf 2886000675) (lf 1130534363252768862) (lf 2886000675) (lf 2886000675)) (lf 13758980237) (lf 17248952559) (lf 7822338307344378200092)) (node (node (lf 3288719399) (lf 693631310173995020) (lf 3288719399) (lf 3288719399)) (lf 52232775720983) (lf 3252619) (lf 9150620998433449492552))) (node (node (node (lf 385041) (lf 1130512367516958732) (lf 385041) (lf 385041)) (node (lf 141300197630113) (lf 7010510433512864399392) (lf 141300197630113) (lf 141300197630113)) (lf 122610177982670) (lf 3424613)) (node (node (lf 18143888236557) (lf 101166210785318) (lf 18143888236557) (lf 18143888236557)) (node (lf 963883583378350274) (lf 7969786166841337839658) (lf 963883583378350274) (lf 963883583378350274)) (lf 7584161893) (lf 116561655005256)) (node (node (lf 15369347237) (lf 5903651732698609958920) (lf 15369347237) (lf 15369347237)) (lf 7449731143) (lf 1859795) (lf 7527172396562072010796)) (node (node (lf 12819226791) (lf 7231817308207136849932) (lf 12819226791) (lf 12819226791)) (lf 122609976533143) (lf 3244303) (lf 8855473095452583051340)))) (node (node (node (node (lf 1597587) (lf 8855464095949909688410) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 855760901994168332) (lf 1466531) (lf 1466531)) (lf 136903762043093) (lf 3309873)) (node (node (lf 11879456909) (lf 1130507970141470742) (lf 11879456909) (lf 11879456909)) (node (lf 46734412161093) (lf 828753601907441700) (lf 46734412161093) (lf 46734412161093)) (lf 1035953273856082082) (lf 3473785)) (node (node (lf 4228112411) (lf 1130507971886301232) (lf 4228112411) (lf 4228112411)) (node (lf 13490512009) (lf 7305793463174249873470) (lf 13490512009) (lf 13490512009)) (lf 7584194637) (lf 131955757547606)) (node (node (lf 7046832137) (lf 7969741112153366380552) (lf 7046832137) (lf 7046832137)) (lf 131955221430416) (lf 1693419988130267224) (lf 8855464070661142249516))) (node (node (node (lf 13221798021) (lf 137997836255240) (lf 13221798021) (lf 13221798021)) (node (lf 172627486801946) (lf 999903577189629972) (lf 172627486801946) (lf 172627486801946)) (lf 122610379350171) (lf 3211591)) (node (node (lf 14161240211) (lf 1130525562596212762) (lf 14161240211) (lf 14161240211)) (node (lf 125908377215173) (lf 828755801064947750) (lf 125908377215173) (lf 125908377215173)) (lf 61029942616103) (lf 112160655638556)) (node (node (lf 1318945) (lf 138001460822078) (lf 1318945) (lf 1318945)) (node (lf 113263389532354) (lf 909835983359918150) (lf 113263389532354) (lf 113263389532354)) (lf 132507192058031) (lf 8412490002516081475612)) (node (node (lf 95119232770189) (lf 8191210127429340741640) (lf 95119232770189) (lf 95119232770189)) (lf 1744981) (lf 2105581) (lf 7896161336625625464904))) (node (node (node (lf 9887797121271134814221) (lf 1130534357481406472) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1581121) (lf 972859989864153110) (lf 1581121) (lf 1581121)) (lf 6241755165) (lf 3473755)) (node (node (lf 6107127827) (lf 1130496975964553252) (lf 6107127827) (lf 6107127827)) (node (lf 12027736546106405347394) (lf 7969849215037097885734) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 62129454243941) (lf 131952938975276)) (node (node (lf 15235063971) (lf 5903588682303826657288) (lf 15235063971) (lf 15235063971)) (lf 15906480325) (lf 1153054011731837104) (lf 112160655638556)) (node (node (lf 4228243499) (lf 765688905285664780) (lf 4228243499) (lf 4228243499)) (lf 52232641372183) (lf 3383707) (lf 136352864600136))) (node (node (node (lf 1302673) (lf 137998775795732) (lf 1302673) (lf 1302673)) (node (lf 1153027620231053472) (lf 8191147090228696973344) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 122609909481630) (lf 3359079)) (node (node (lf 18143888187405) (lf 1130512369261789222) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575865442498) (lf 855785096081817648) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 66528037642313) (lf 136352864600136)) (node (node (lf 1368103) (lf 828750301493461000) (lf 1368103) (lf 1368103)) (lf 1827023) (lf 991349) (lf 7822338316140471222316)) (node (node (lf 1450033) (lf 7231844329804901122060) (lf 1450033) (lf 1450033)) (lf 9076770979996205891734) (lf 3195157) (lf 8412679184486756958292)))) (node (node (node (node (lf 872488965) (lf 8855473108646722584676) (lf 872488965) (lf 872488965)) (node (lf 1507506) (lf 891797393312530452) (lf 1507506) (lf 1507506)) (lf 119311374647496) (lf 3473723)) (node (node (lf 1187977) (lf 137998776467478) (lf 1187977) (lf 1187977)) (node (lf 97926090784102505085681668) (lf 7010528450110397169700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 107598678076773038304280612) (lf 3219847)) (node (node (lf 6375858207) (lf 1130525564072607792) (lf 6375858207) (lf 6375858207)) (node (lf 119310502109321) (lf 8191246185913173721150) (lf 119310502109321) (lf 119310502109321)) (lf 7315497005) (lf 126459138850916)) (node (node (lf 95669055742114) (lf 828759097586614280) (lf 95669055742114) (lf 95669055742114)) (lf 5839167571) (lf 140754200477912) (lf 131952938975276))) (node (node (node (lf 1188989885118226436) (lf 1130493675550572552) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4362575917) (lf 6493974572352735019030) (lf 4362575917) (lf 4362575917)) (lf 9224371956933029675162) (lf 3195211)) (node (node (lf 1243039678052057092) (lf 1130494776672829472) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 117111747289221) (lf 7969786164642314584102) (lf 117111747289221) (lf 117111747289221)) (lf 108203214782563847118798886) (lf 125354795368476)) (node (node (lf 106113677893777) (lf 1130525565549002822) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679437) (lf 8781650087062056714310) (lf 1679437) (lf 1679437)) (lf 131957436039342) (lf 8043645193033766928412)) (node (node (lf 130303739076749) (lf 882780300735184904) (lf 130303739076749) (lf 130303739076749)) (lf 121510599237829) (lf 17249018097) (lf 9150548940839411433544))) (node (node (node (lf 112711552835717) (lf 1130491476795719692) (lf 112711552835717) (lf 112711552835717)) (node (lf 1441187618913386528) (lf 7969714100451206758426) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 14832804045) (lf 3318163)) (node (node (lf 120407194820755) (lf 1130511269615927332) (lf 120407194820755) (lf 120407194820755)) (node (lf 118210990497987) (lf 7969876236634862157862) (lf 118210990497987) (lf 118210990497987)) (lf 66528037642343) (lf 112163071557696)) (node (node (lf 12013887651) (lf 630578721601978376) (lf 12013887651) (lf 12013887651)) (lf 121509793800333) (lf 1666396741098553426) (lf 9150548916650155622428)) (node (node (lf 7449600047) (lf 882782497342128140) (lf 7449600047) (lf 7449600047)) (lf 122610110881991) (lf 3260681) (lf 9150539935839179931724))) (node (node (node (lf 1695903) (lf 138000118136852) (lf 1695903) (lf 1695903)) (node (lf 5033730115) (lf 7305766425083811184672) (lf 5033730115) (lf 5033730115)) (lf 193520355475544) (lf 3457387)) (node (node (lf 121506840682637) (lf 1130534359494672422) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 855780693203468336) (lf 40136939708425) (lf 40136939708425)) (lf 7449976907) (lf 119860458373196)) (node (node (lf 126455515504802) (lf 720650714149552136) (lf 126455515504802) (lf 126455515504802)) (lf 16040714443) (lf 8121147479) (lf 8855355984270085161004)) (node (node (lf 7583834161) (lf 7969732107153134878732) (lf 7583834161) (lf 7583834161)) (lf 5973401685) (lf 3211543) (lf 8855464092651374805076)))) (node (node (node (node (lf 1409392645) (lf 131956697071716) (lf 1409392645) (lf 1409392645)) (node (lf 7986470935) (lf 891800691847462932) (lf 7986470935) (lf 7986470935)) (lf 136354006204616) (lf 3506497)) (node (node (lf 1204243) (lf 1130494776270176282) (lf 1204243) (lf 1204243)) (node (lf 117111478853827) (lf 7969786163542802956324) (lf 117111478853827) (lf 117111478853827)) (lf 130307497435301) (lf 3441021)) (node (node (lf 14966595743) (lf 138002266783818) (lf 14966595743) (lf 14966595743)) (node (lf 5302231115) (lf 8191327250706466537534) (lf 5302231115) (lf 5302231115)) (lf 15906676941) (lf 1884262)) (node (node (lf 1417261) (lf 8191147077034557440008) (lf 1417261) (lf 1417261)) (lf 14698586323) (lf 140754200232120) (lf 7896161332227578953792))) (node (node (node (lf 13422895236) (lf 138001058430984) (lf 13422895236) (lf 13422895236)) (node (lf 532543) (lf 7969786155846221561878) (lf 532543) (lf 532543)) (lf 761947) (lf 3391829)) (node (node (lf 10604437650) (lf 1130507970812559392) (lf 10604437650) (lf 10604437650)) (node (lf 7822338331541218279556) (lf 882806693175001126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143297191) (lf 1277980)) (node (node (lf 864779649745649808) (lf 1130525565817438282) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12249124504285601153036) (lf 1071975465952804952) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1657386792662171752) (lf 7527172387765978988572)) (node (node (lf 1062944631225090188) (lf 8191327221019652587528) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 120960574963908) (lf 3187075) (lf 8855464086054305038408))) (node (node (node (lf 918828891648401540) (lf 1130500272888872972) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106115691323553) (lf 882790196339834906) (lf 106115691323553) (lf 106115691323553)) (lf 1826911) (lf 3473761)) (node (node (lf 119857237680274) (lf 137999715991588) (lf 119857237680274) (lf 119857237680274)) (node (lf 127008023060679) (lf 972868785957175334) (lf 127008023060679) (lf 127008023060679)) (lf 8121032807) (lf 126456722931776)) (node (node (lf 11611185315) (lf 792708304429285384) (lf 11611185315) (lf 11611185315)) (lf 5302214727) (lf 2023603) (lf 126454307012636)) (node (node (lf 16040468655) (lf 999876089398591500) (lf 16040468655) (lf 16040468655)) (lf 119311441649815) (lf 3244301) (lf 119860458373196))) (node (node (node (lf 1140957193) (lf 138003608223764) (lf 1140957193) (lf 1140957193)) (node (lf 14161584323) (lf 855771897110446112) (lf 14161584323) (lf 14161584323)) (lf 6913040483) (lf 3457393)) (node (node (lf 120956816408716) (lf 1130511270018580522) (lf 120956816408716) (lf 120956816408716)) (node (lf 57730333745221) (lf 891809490222497840) (lf 57730333745221) (lf 57730333745221)) (lf 1630363545496207402) (lf 117661971955796)) (node (node (lf 2617548809) (lf 7010501413119470108680) (lf 2617548809) (lf 2617548809)) (lf 16174932173) (lf 16712130791) (lf 8412670155297269645356)) (node (node (lf 106114751766673) (lf 7010510422517748121612) (lf 106114751766673) (lf 106114751766673)) (lf 8120901719) (lf 3162395) (lf 131955623329876))))) (node (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (node (lf 1080961229026328720) (lf 7010555458514021908492) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8120901705) (lf 3244321)) (node (node (lf 3288604689) (lf 1130494776001740822) (lf 3288604689) (lf 3288604689)) (node (lf 15235375299) (lf 972865487422292000) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3408249)) (node (node (lf 4228128799) (lf 138000118644778) (lf 4228128799) (lf 4228128799)) (node (lf 119310502125765) (lf 104465953521726) (lf 119310502125765) (lf 119310502125765)) (lf 893005) (lf 1736788)) (node (node (lf 3288637449) (lf 828753600028393480) (lf 3288637449) (lf 3288637449)) (lf 131955221430472) (lf 13872496543863466164312) (lf 9150548925446248644652))) (node (node (node (lf 13221568645) (lf 136355548954736) (lf 13221568645) (lf 13221568645)) (node (lf 4228358171) (lf 855780690384781332) (lf 4228358171) (lf 4228358171)) (lf 12765570287955625001034) (lf 3227973)) (node (node (lf 12013723795) (lf 1130511268944838682) (lf 12013723795) (lf 12013723795)) (node (lf 117111747322053) (lf 855774096133701668) (lf 117111747322053) (lf 117111747322053)) (lf 129757741613220) (lf 94568469331996)) (node (node (lf 14966579351) (lf 1130514569895690302) (lf 14966579351) (lf 14966579351)) (node (lf 12175256455500821782594) (lf 7969885260326791331908) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 7449927727) (lf 7527046286976412385308)) (node (node (lf 90673421238059478307651620) (lf 7231979435594699227144) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430134419) (lf 2105595) (lf 126456722931776))) (node (node (node (lf 9887652997286160605188) (lf 1130522262853320712) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105565935485086) (lf 7969849206241004863510) (lf 105565935485086) (lf 105565935485086)) (lf 761885) (lf 3359067)) (node (node (lf 50029725442067) (lf 137999447556128) (lf 50029725442067) (lf 50029725442067)) (node (lf 1630279) (lf 101166210678822) (lf 1630279) (lf 1630279)) (lf 1108012517094375590) (lf 117659287601196)) (node (node (lf 11208532131) (lf 138004682096744) (lf 11208532131) (lf 11208532131)) (lf 130305886871749) (lf 16175194289) (lf 8412634117704157593628)) (node (node (lf 4228259887) (lf 720652908340871180) (lf 4228259887) (lf 4228259887)) (lf 48934106488855) (lf 3318163) (lf 126457259802696))) (node (node (node (lf 647185) (lf 1130514566540247052) (lf 647185) (lf 647185)) (node (lf 869299194036617376) (lf 747685506053357600) (lf 869299194036617376) (lf 869299194036617376)) (lf 1004422578034032798) (lf 3457381)) (node (node (lf 33537319477275) (lf 138001058676774) (lf 33537319477275) (lf 33537319477275)) (node (lf 1035941177416278210) (lf 792726999885283370) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 66527500738633) (lf 117661166649416)) (node (node (lf 125905692565637) (lf 7010456377123196321800) (lf 125905692565637) (lf 125905692565637)) (lf 7449862223) (lf 1859763) (lf 8486403088396713525292)) (node (node (lf 16040452263) (lf 7305604284502109274124) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061571270) (lf 3260687) (lf 126457528238156)))) (node (node (node (node (lf 1597603) (lf 125358956118106) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 972854492306014220) (lf 1466515) (lf 1466515)) (lf 136903762043081) (lf 3359031)) (node (node (lf 1187981) (lf 1130512368188047382) (lf 1187981) (lf 1187981)) (node (lf 55530505183301) (lf 7969741127546529169444) (lf 55530505183301) (lf 55530505183301)) (lf 1876069) (lf 3506553)) (node (node (lf 6375596059) (lf 1130511270421233712) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125705) (lf 7969876249829001691198) (lf 119310502125705) (lf 119310502125705)) (lf 7584194605) (lf 136353804124246)) (node (node (lf 1400875) (lf 8191102041038283653128) (lf 1400875) (lf 1400875)) (lf 131955221397648) (lf 141303956299961) (lf 125355869110316))) (node (node (node (lf 882795696314450053) (lf 1130485978969063432) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 532541) (lf 104460584468500) (lf 532541) (lf 532541)) (lf 121510733373595) (lf 3227975)) (node (node (lf 945853788618670227) (lf 137999044902938) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 117111478853765) (lf 828759099599880230) (lf 117111478853765) (lf 117111478853765)) (lf 57731273252903) (lf 116558702215196)) (node (node (lf 4362346525) (lf 1130534361105285182) (lf 4362346525) (lf 4362346525)) (node (lf 119860593524939) (lf 8191327255104513048646) (lf 119860593524939) (lf 119860593524939)) (lf 131957436235982) (lf 8486276978811053899804)) (node (node (lf 97318390243469) (lf 855758702970912776) (lf 97318390243469) (lf 97318390243469)) (lf 48933972254741) (lf 2105565) (lf 8412670170690432434248))) (node (node (node (lf 9887797121271134789636) (lf 137998104690700) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 35738356162593) (lf 7010483408616565243930) (lf 35738356162593) (lf 35738356162593)) (lf 14832853205) (lf 3490139)) (node (node (lf 10404368998033204142098) (lf 1130500274499485732) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12027736550504451858498) (lf 8191210143922015158310) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 66527500755045) (lf 136350985551916)) (node (node (lf 11476983971) (lf 6124949611188743929864) (lf 11476983971) (lf 11476983971)) (lf 13758931085) (lf 974947) (lf 8412670146501176623132)) (node (node (lf 7449468971) (lf 792710503452540940) (lf 7449468971) (lf 7449468971)) (lf 103367511432038939215151174) (lf 3178761) (lf 8412670172889455689804))) (node (node (node (lf 1433745) (lf 137999044263956) (lf 1433745) (lf 1433745)) (node (lf 1153027619828400288) (lf 792721502327144480) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1004422578034032798) (lf 3424615)) (node (node (lf 33537319477261) (lf 1130514568285077542) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 972878686393663536) (lf 1646665) (lf 1646665)) (lf 8121098345) (lf 1638472)) (node (node (lf 319523) (lf 7010483398720960593928) (lf 319523) (lf 319523)) (lf 1958095) (lf 958565) (lf 8043699245025388494892)) (node (node (lf 4362477615) (lf 7305631306099873546252) (lf 4362477615) (lf 4362477615)) (lf 9076798002144061472918) (lf 3227925) (lf 9150548947436481200212)))) (node (node (node (node (lf 1409359877) (lf 9150621013826612281444) (lf 1409359877) (lf 1409359877)) (node (lf 1458340) (lf 972862187813158932) (lf 1458340) (lf 1458340)) (lf 136354006221012) (lf 3350935)) (node (node (lf 11879587985) (lf 1130534358420930582) (lf 11879587985) (lf 11879587985)) (node (lf 97926681079912863791333380) (lf 7969759141945038684196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 10805829787) (lf 138000521297968) (lf 10805829787) (lf 10805829787)) (node (lf 14564270217) (lf 891817186803892286) (lf 14564270217) (lf 14564270217)) (lf 16175177957) (lf 131956697071716)) (node (node (lf 11678351531) (lf 7010555456314998652936) (lf 11678351531) (lf 11678351531)) (lf 6107603027) (lf 140754200477880) (lf 136350985551916))) (node (node (node (lf 9664798852) (lf 1130494775062216712) (lf 9664798852) (lf 9664798852)) (node (lf 4362575901) (lf 828753600967917590) (lf 4362575901) (lf 4362575901)) (lf 9224362949183415074970) (lf 3375437)) (node (node (lf 1243039678521843716) (lf 1130496975696117792) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 125907840311429) (lf 8191147093527231856678) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526599) (lf 126454307012636)) (node (node (lf 864779649745649808) (lf 138001997692998) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 42336231399437) (lf 1071965570348154950) (lf 42336231399437) (lf 42336231399437)) (lf 131407076245678) (lf 8855301932278463594524)) (node (node (lf 792728653582860428) (lf 7969885227341442498568) (lf 792728653582860428) (lf 792728653582860428)) (lf 990910679573217476) (lf 17249018049) (lf 117661166649416))) (node (node (node (lf 112711552966797) (lf 1130493675819008012) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691389105) (lf 828753601236353050) (lf 106115691389105) (lf 106115691389105)) (lf 14832803997) (lf 3375457)) (node (node (lf 86871888846994) (lf 1130512369127571492) (lf 86871888846994) (lf 86871888846994)) (node (lf 127007083520195) (lf 8191246172719034187814) (lf 127007083520195) (lf 127007083520195)) (lf 62129454243913) (lf 117660629778496)) (node (node (lf 15235113123) (lf 693629111150739464) (lf 15235113123) (lf 15235113123)) (lf 130305886822541) (lf 2056439) (lf 8412697168098940895260)) (node (node (lf 11879702699) (lf 891789696731086860) (lf 11879702699) (lf 11879702699)) (lf 135804653084887) (lf 3326217) (lf 116561923440716))) (node (node (node (lf 1695919) (lf 138000520839188) (lf 1695919) (lf 1695919)) (node (lf 5033746499) (lf 7453340377673756033056) (lf 5033746499) (lf 5033746499)) (lf 1585318752055656480) (lf 3285391)) (node (node (lf 87971467575436) (lf 1130500274902138922) (lf 87971467575436) (lf 87971467575436)) (node (lf 57730333745223) (lf 7969876242132420296752) (lf 57730333745223) (lf 57730333745223)) (lf 7449894987) (lf 125358016593996)) (node (node (lf 15436406946) (lf 6125057697579801018376) (lf 15436406946) (lf 15436406946)) (lf 14966972615) (lf 991351) (lf 112161729380396)) (node (node (lf 91882494649641645491191824) (lf 738667311682322444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48934106603593) (lf 3227927) (lf 9150611997831264501844)))) (node (node (node (node (lf 2483134469) (lf 136354743648356) (lf 2483134469) (lf 2483134469)) (node (lf 170432221659174) (lf 972865486348091412) (lf 170432221659174) (lf 170432221659174)) (lf 1794139) (lf 3522881)) (node (node (lf 1543675923) (lf 1130496975293464602) (lf 1543675923) (lf 1543675923)) (node (lf 125907571876035) (lf 792723701350400036) (lf 125907571876035) (lf 125907571876035)) (lf 129757741859012) (lf 3473789)) (node (node (lf 10671579287) (lf 138003608961118) (lf 10671579287) (lf 10671579287)) (node (lf 50032947060803) (lf 972881980096708670) (lf 50032947060803) (lf 50032947060803)) (lf 15906676909) (lf 1966192)) (node (node (lf 26941055131685) (lf 792708308187611144) (lf 26941055131685) (lf 26941055131685)) (lf 14295916739) (lf 2056411) (lf 116561118134336))) (node (node (node (lf 13422952585) (lf 1130507969201946632) (lf 13422952585) (lf 13422952585)) (node (lf 4362592303) (lf 8191147084731138834454) (lf 4362592303) (lf 4362592303)) (lf 6241869901) (lf 3490133)) (node (node (lf 117658348609682) (lf 1130511269347491872) (lf 117658348609682) (lf 117658348609682)) (node (lf 8412634141899923931268) (lf 891813892429758502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 135805189808295) (lf 105564659515436)) (node (node (lf 105563922088080) (lf 138002266128458) (lf 105563922088080) (lf 105563922088080)) (node (lf 13758980293) (lf 1071978764487688286) (lf 13758980293) (lf 13758980293)) (lf 13577312605488510992432) (lf 7822320292945868685340)) (node (node (lf 1062946280693858444) (lf 972852293282758664) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 120960776315076) (lf 3195139) (lf 9150611991234194735176))) (node (node (node (lf 918828892453732493) (lf 138001058463756) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106115288670369) (lf 972862188887408666) (lf 106115288670369) (lf 106115288670369)) (lf 6376087639) (lf 3490145)) (node (node (lf 119857371898002) (lf 1130534359360454692) (lf 119857371898002) (lf 119857371898002)) (node (lf 118211393151171) (lf 999890383721447462) (lf 118211393151171) (lf 118211393151171)) (lf 7047274569) (lf 131954281152576)) (node (node (lf 125905692565667) (lf 855758700151996424) (lf 125905692565667) (lf 125905692565667)) (lf 6375989323) (lf 2056419) (lf 136349911810076)) (node (node (lf 11745452199) (lf 76972793430028) (lf 11745452199) (lf 11745452199)) (lf 122609976631495) (lf 3260685) (lf 8855464088253328293964))) (node (node (node (lf 2214731789) (lf 138004682096660) (lf 2214731789) (lf 2214731789)) (node (lf 15235326147) (lf 8781505950983259668512) (lf 15235326147) (lf 15235326147)) (lf 827491) (lf 3482023)) (node (node (lf 120957017759884) (lf 1130512369530224682) (lf 120957017759884) (lf 120957017759884)) (node (lf 48933166948361) (lf 8191327243009885143088) (lf 48933166948361) (lf 48933166948361)) (lf 1630362445313294378) (lf 125358553464916)) (node (node (lf 7046750245) (lf 7969732104954111623176) (lf 7046750245) (lf 7046750245)) (lf 16174932169) (lf 16712130775) (lf 8486457131592242069548)) (node (node (lf 132504104607917) (lf 747674510937079820) (lf 132504104607917) (lf 132504104607917)) (lf 66526426882121) (lf 3195163) (lf 136353669906516))))))
set_option maxRecDepth 524288 in
private def p23300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f344804c3b813204fa61cc87f113930de03a824a986b167c5cd832f068a2192619c087010a20ca618c10502162262617c19f10ad30b608d824a985723bc259893296af1a542ed46818b3e227445584b3173622a22aac5550b4a2d5c3404c298052016201cc30d00712e5e1bb8b96984f040c072806b009230962f086930bb1308e0118058984300e460fc5ab004603f2609c369182530761b083651265306e2e28c198bca01aa60bc6830c5d305648884b304ee0b4a609c59f17a530162d38c04982309dc1e682d2972f167c5cb4c0f8016066a606cbd71171302e2cf836106ca2ffe4898b9b122117063c285c117fe3022306c60d00d530262b18214980f0da403c4bff97ea2f340f285ab0b3e2f845de824b02e601d40948121000e003c0a380fb06662ffc45c88a110ba233c47b89151226039421181a30e552ffe60384f917fe2362603c5ab01f6167c42d88cd113e22dc4808905034a0394211872a8b83079433e85c0980b09bc1214c038d0617da600c5f70d0617925fdc55f0aae0dac260460d8bd207dc2e3c5c70c192f2634985f28b8317044354bc580d62f142e7486b83ca05ca2e0c5a903ca2fec0dc87850b3e001c005800f10fe2ff40368075020204a408d8059066603842e0812510d51706005887f000e073c5e485c117fe13e44894bff830e13e401b88448b83233c44d88b311b6236405180870b812ff60f2824a97930794125800f0b3e01d4092833309f22242435c86b1111248646a883505ea235a435c8b711ee227c4828901010e072405185c186ce17023c2c5a90f0a2f2443581e5124206e45fdc14f033524865f9892097f309340984bf384ae090a435cbc911be21ac5f988f502fa2f444264bf7849a090a5e4c86b0f0a06bc48c802917e62ee447a818117912f5e0798be4979300dc426486b90d61e145fa8be9119201fc0ed8bf712122fe45eb8129024a04844a28897116203945e08bc917ba01ac0e5817311e92f5e3c28bf503b62f5a5fcc78517ea076c5fc8bd797ae091a5fcc86b0f0a2fd45f488c9001621fc45880e517ee24242d481bd028e23d40e5800f00fe2f242cf8075025204941998945112e25045e080a30b83108c2e045ff8d2a17fa5fbc86b0f0a2fd45f488c900fe2f240ed819d0b3e06a40cd88df0016003c00f887f1162039402385d90b7a17f45fb824700ea04a40928333128a225c4a080a30846033a5fbc78517ae2fd62d481bb037e07845f64bf38f0a16a4036806f048e07f40478bf183762fbe0df8bed8292066a315c6930c55170606785ff0b822fae2f1806a97d3046c0ed825d048d1e163c2892097bb028c5ee4be7810e04c40358bc50c052f962cf80da97c701b41014be1823609641234bdf814601ac5eec5e30bca17042e285ff0bee033c22f80ba97b7060447a487f824209123c2c785179a24242d58243177a093412c8257119224645e48087033e068446f886b0052016443f803701c203e44268121048a005c04e8bd9826202c43028bd58d2a17b23c2c785049601bc5ec478597aa1e125ecc1e503b623d448c818102f6213446f8bc3804a00da3c2c59f0ac2155c09481250242046c4a28897178625045cd893907e20f343c24bd58b3e15842ab8129024a04844a288971162108c4a08b9b17aa24e25ebc25712412f561f883cd0f112f4e1a2832e97a3008c01b46738d3619ca5e7c59f178d2f360f08196979709641214315862a00f25e4c1010b3e040c08288b1112e2f1e05280de978b1a4c2f04bc3916223245e185ab0b3e108c07c872a9787038c43f4bc18b3e0d8c1af8bbf92722e6c4a04bbd80da2eee037824a9773079433ec14702e517262e4867c976f009c5b342458b3e037a121c24500e6090a5dac2a7175311541db4ba382a2054c2b545cb8b961a3a30cc61904a515e65d18610879f15e416483ce88f3169423c8ba90d31187632f85cb0c3a094a5d9c5b50b2917362e6861897630e6c20683b8975f0e6c5d6c4570771183e352860e975701dc2364ba98d3619622c5c56d0b152e9e22885b2974b02ac2b546478d4a191a5d1c6a50d092e8604b82028cb708040fd8078872311d4344868b0cb50e1e1c3807107212e7e002800d05792e76049803687df0a041f74b9b86e20a041994b9980da01c42354b9787ca119a5cac07100ea04e25c9c09100712e4631885f98cee17e2332c5a50cca1a2c34e414b829605342b54b8f86e20b925c6c37306652e2e2bf8464971316542be857f05d92e1e04c8b85862e00e25c1c37b00f12e062ac856507d52dfe1b68b7d823a119a5bdc5b70b392de60488b77823204e25bac091006d05060488315007104ee0a0806d02752dce29085b296e3024c01d43ef86e20caa1f4c3ef0ab60fa25b7c845084621225b2c27b16c911a61b5830504f20b9a232c46900ea11925b0c36b16c12db608e8b6b86da11aa5b4c36b061a0b9a5b3c095062600e25b2c33f06d20caa5b1c36b061a0b925b0c30d071d2d7e2d282510d321a6c30d4b5d82d205840084b5b8ac22d6622c85b296af1a9434b4b558ada162424a8b538d0e198e34d866296a310fc191842a969f15a410a4429887a10a25a6c0ad01b12d2e2b2855b098e13045a4c1e702e52d1e2b685770b151cde11782330e6d2d161cf83a100212d0e11e822f04552d0621e845f0732109a2c3c56d0b0d) (ReplayFast.packedGroup 6 0x236c0c58942916705bc08b8121020201cc2cf88b3189223a445a88d710e624c44708c4f03360674005814901ba232c0708bc10d2a176c0238859192e30fe0c388e29783178c302806b048204c2498c16f11ae04844748c49020201d403981cd00d61794341862f126223bc27c88f50a6a23cc0c6854711c521ce00b8872926f006c1808034926305bc46b8c6b00ea167c5cd833311da09c413d83cd05960bd447548d78b3e30fa459c07500e6167c63f88b306be0d9c1b18bc118ba14dc29a84bd126624dc1978333186a0cfc2a3800d002a24c448880dd060206840708c909167048445988d7031624b246bc8b318fe235c653492183aa242246bc8b311ae18bc34185e5022e040403a8073006207340358083186622e465484f918e22322459c8d70c5e1a0c2f28117024204046528cad11a622cc0e6808300d5235e6358073194632ac33e80750062167c46c8b9b0666235c138827b079a24841654cad98fe32944664cab994632a603a80730b3e05cc0078333031624fa651cc7f194613e465288cd194f062c4834ca580e619f2651cc6b00e605cc0bc81470952304465188df0316251a651c4bd11ae062c49b48dd830e063446e4c6b979e2254635818d1115328617a82cc993f12a40ba4c6b979e05bc4438c6d110a062c44a4bed86ce2f02436c8c317362302428c8b7035222ca0b7c12102de086c0c2892c82df04845e7816f064306045fc416f979e2fb442880150246224c6358121111a074408b888301060404039806b0bc61a542df85e10d26180c2ec806d0b3e05bc19080dd01c204c4023824d033a080a190cbcf022e220c03a859f001a0274199800310da224419080ed00912fb65e78123112631ac090888d03a2045c4418083020201ac2f086930c0605f44428bed185131ae2cf835f06c622445cd888e97f3243410d888a97db038408b8bcf020222144418bf918d5233e4678bed11ed326664c88b0835305240d44c9d80ee0e3a64dc119027d326611489088c4f1a0c31346338c2e18ca64bc1ab032d3096612806a992b005c04180e3006a17b40584c49810601f445a8c4910b1324e47b82291219217e07080e51852217a0d4c1a90331324603e8047006a323e2e985dc991b076c1234bfb8a562fea645c23503e20952644c5a9190f06fc0de8c8583ae066a309c69b0c25320e04681af040530a604681af1851320604b813e98ff053c0ef819a98fb07640b94c7b8b1231e62d286870d361a6263bc037004a085a63ac005004631ce07f80dc98e3151c29a4c6f85ba0fc22e5c5cb0c7d31b60ec867c98d716ac039806d022e080c324c1af01fd17162e288e28c331a6c324425183ea0942308c6110d4a1862344c68b0d1117a62f4806a98cf2fa45fa463d8d3618f262fc19b11f5173612885cd0c21314e4938361125d313e0cc8197001601cc1224c49822e2f5a5e7c11f179d311e0b582168bdb17b434a85d0980b227c27c88aa91ab07b460285c111aa239c0bd818111a220f4622c02518a12dbe5b78830980b07a4602824a987b0dbc29b4c0591aa07b408d8c0497c30dbc03c41c58386071447048d583da23542e28c3d17c130fe1b1835f188d2f860f48be10b5603e461f8bbd02e6001c02c884f0e6530fe2d580f9116a227443980e30d4d30f60f685c503d2308e090824a90e3061c465486f8112308a427c87110de213c071885290df03b4072886e90e321c444c80e910a9235646a8c51000a21fc0bd859f0d92009460f889b01921a9a5e5c125017923565e5887f11aa07a45f08181106216ac2cf86c9019203e43534bcb8ac615845e58125186304840574bcb91aa07a412548d58b7a040446a8bcb048a00145ba85bd11aa2f2c0808245000a167c06d85ab189603fa5e5c101187e001460f8bcb017a30c25e5c259012204da46ac5bd02021e145e68bcb187a311446a8077049530c661888810206220a622c5bd179604045e78c490206311261ec101116e040c082889f179e222246ac4f9030204042cf882f108a042c1998831001a09122dec1ed0f0a17140e48c4f010e317c6338c3d00d617842de85d918d6004c0118025004e2fd45e68c2f02f6215c46a8337009530be6298c2f10b531ae62f8c3f977a00da61ecc5f18c617142e085570abe132c3c2859f012a00dc0048023004a2fd461f8793187a31a61b4833298cf167c1ad836706ca318c49a8c65825211aa631c09518c30c3401f4c5f8b8a06040c1884a98bb167c4808b9b11fd313e2e28c4f1796311262dc59f065e30d419a8c59802a012262bc085010220aa61ecc3d11b131560bd81811069314e0d281a11199313e627811b04b2024409b8037183e00141224c4f989e314604a8036989f00940bd88b2989b181c2e9c6830ba531260c08830988b06044194c4381c604c261cc59f108a2e6c42145c58f0a17042e28125049601dc0f088e1017a167c0068333189d17162e08c390b3e221c2e281050226311445a4c3980f6310a2e2c5c1110e1e1462481c900d617942e285f7189a238461c859f01760f0423288f1079a23b45cd8c4f89f223ba626c1e1032e066c5fa80070292232c0c388371897022401b4c498b3e0d841b28c4791de2e6c4764c4596da23c2621c085010220dc5e88858987302740518c389883167c1e083cd08de23c261fc4ad096624da61ec19d033e)) (q (ReplayFast.packedGroup 6 0x31fc47f84bd05a1223e44781cd039e249425e892e911f31fc47d88ff097a2482066c10100d604ac064888f0bca1a0c2fb812908ba04042cf80cd0452320a447c5e10d26180c094801318fe23ec62488b690fb23fc11489248b871a0c2e142d198ba0d84484412b87920b440b7801318fe040464888b3126a04ac48d8785039e01ac2f086930c0621f44478bf71189223e43e801318fe0f24648816f126a04ac48d8785039e0b4445981010b3e108c4478b9b17be2242447c3c902022f7c447487d90fa0f242cf842311822e6c46180e310f523062118075118224cc0728c3492370b44009816f02562fcc1e4807500e612f448d493580260f2463f8c91024a08a464f48b380ea01cc2cf8c7117da24d44598c2c90fb2314071887c977f167c5df4c9f8b3e24944958b9b0846249a648cc5d08462412641cc83127d2fde5fb813098d7222448283cd1005317e19a832e87930f2400982c700e6157c2ab84c102f1316e0098c7f02de316660288b08aab089c2aa4c49820208f4098475b8b3e108c3ad4921839a248248bc5e50d0618bc138800f05ea327c16643c987920b4200cc0191256046c462486597e6247a168c01302de040403a807310ca2284624890d024a04a42e0888b122a14dc25e80a30952245c48882fb06c60f3405d8b9105a131260098c7f10ca23dc0b782291141087610e8554987f0a8c2524c2d973624f260ec1f10f512f0660e893906ba250249fc92b024e223246ec5e100d5236e609892691a3063449f48cf91ae071c47d48658026329446e401390ca228c03a807318e2004a463c0850a8e22e2432c0130302061448b83c980ea01cc63840338b3e0d7c1b1892717362492009c013024a00cc0e9c3c903a6075447443c991ea0744497403380260494039803311ea24bc1e48909033605240be88de879305bc11488b08067004c09288d102de00cc478892b115a0f24428c22912090f26039819b029205f446d4033918e004c08c81250202167c2d38367079209b4019885100d61794341862f10ca233c45a88e911de2f044714bdd849e1e8a467c073030205f44674bc1849e215e21187a290a305bc2384033879205bc0198471913a060445043c986ce231c0b7810100ea167c1e4889d08e2227c602806b09f22e6c19985e50d0222a4138827b0d06229c3178ca088e305bc1e5c1a902fa226a1e4c013023200cc1e488b502fa21421e4c367118e040403585e50d0618bc01988650bce19dc32985e10d261764009811902de01cc1e483cb08e2108c4808197192e06745e0886688e3004c08c810100ea157c2ab8461078211cc23888ff12060c2c26182ea88e305bc03985ab0b3e325c0d480fb0eb603940be8856879716ac2cf88ef11c2108c64b80fb10b203943ad43c986ce231c080806b0bca1a0c317803310ca179c33b8653002604942cf855f0aae0b1c2658bdd105223a4477842308c2204424084f5044e0f2c1e484710aa92f761b3810100d6178434985d900e612cc45f8197192e06a40ce817d1782215a45fc59f1202108c408486580ea01cc2cf831b0666003c138827b033623f4470891d18b900ce1b388c7020201ac2f286830c5e178434985d90026046409280750b3e23e45cd832f06660cd4138827b182622fc431803310ca039462d486391d6216400d80e5009100ce25982cd00660bd46138862917f22d446088bf123b12cc65048f9845223ce27c8926918f004c08c812502de01cc041808500fa226445e88b910aa325c11488b68027004c46348d18026049c463c887030a2252436c59f06c20d944364019823a04a445e401391a200640098073030a24b461688c691a3086c00cc01300e622d461688e9047a0062466c59f0f45006600988b500e630b4474816f113a00642efc22911c1006600988b5023a23c4039816f113a01d42cf819b001e052419988cb11de108c3d188e704be30fa009c0190026177c4668bf311cd233600980190bbe228e471818d11e5177e2ef885f8302061448b45df82522fcc48f85df02fa23422efc16f1146020c08080750352217c47c813117ba072c304806b0cee0d7c1b185df18b62472009c01311d2233442c816f113a01cc11488e10336325c0a4887111c523360b7889d0032020c080807301ca04c430482290cee23842ef8197033a17ce00a8046802704b40b785ab01f2086c0094019849a090c624821b0032004e466816f114a028c09680b90256020c080859f002600d42e786930be6320a009c06d0026005400d886118d6248a494c0730286051462f48cd825a02e40b7812b0b3e0bbc466892305ea0bfc492892907aa1192466c16f114a028c09680b90256020c080807500da233405d85f30d2617646488389066a0d3c62c88609923038c43c4c6b869e016a466c59f18d500662d5812d02de03ec121821b114a028c05c812b020201d4036859f08ca0f0405d85f30d26173c00c82ef192224a41ea892505ea2332648c2ef00ea01b417f88cd87120d3c49140198b5604b40b780fb0486086c45280b9025611740418035003206044668bf8990702ec635c3c108c931261268243047a23a25e0c01501ca011a466c073192e320c46d88cd025208a4469494398262402498cc7111ed235e0e681c3121922ce03a807306ba0d8449a8945097b12f429b416f9166048c0b788f1194a) (q (ReplayFast.packedGroup 6 0xf344044c2d809a01dc009859f07962f3c06f800b184f066c61343cb806622c444e83cb1809309e5ed8c0f09f2306e5fb88ee981f225c605c21b11e93006088889711222ffe27c888897ef086c4484bdf921212cc4704bdb91c2086c4444943879a02ea49cc1d111c124d65f28079011a025c07f49318c56173a026c36f0099224e01980130b3e229447d8c0f01bd0456088811511262f3c4564033806604aa466c23d119924be4848c7f17b524ae6058918923f0dbc29a491d8b3e2ffa48dc36f06d624e248bc36b11fd2446086810f125523f604d88f091f303943ad48f38c5a18d634a863491e3075c03c48eb91c2218c42c48d189662042463c86110c623ea459c06b180202ea033c2c70abe155c033488f811a219243ec59f066521960ec8078863f157c2ab831e90a3079c47945c186e611aa25ec1e709790c7e0ee8066852f167c5b5403380660db4009859f08d5031e0e381d111c501360ee8c70806700cc02680c7045224ac18f85c0818f0134063890518fe23c414b801303ae01ea063c04d018e020c042807d118a24544348be912562144431c1d7192d031e019804d127a031c49588630b8323c443285c090c7013418fc2970026076c4758246818f01340638c7f10a1031e019804d128a031c27c8904818f01344788033128a0d8408681d500d6031c14bc1811229031e2f186950b7e178434985d9009a075c64b8197033621a40ce8143002a2444023831f018e000a026c033002623e402682970452218c03e888f03ca01ec2e04863809a00cc47c8297045208ec0e78bed021e167c03585e10d26176443e85c1121a218c447487d91f20a5c00981d900f5218e0d0836918be24422e2c07104110a5e02688f9052e08a42e2807d111e076c48b45c5806623e40268297045208ec2cf8077066609ec13881c117362fb4087806b0bca1a0c317886303b6234446384b30b89218e019823b193e23a448e8922852f23e4009829700f6245a14bc04d00660a5c11d81cf0b3e23e45cd8bed021e004c03585e10bca1a4c34185d910fa23446098b6506d20cbc199833504e201e445980990966218c45a487d91f2004c03d429784520132066c369019901ee1b4809b00f10136009804d00f631fc5fe88fa80f7013403d829703c2075c474818112190a5e03d88f90b3e246a11dc785125d01ee02688fb00f6013447d81db10a901ee009824a809b23e40198bed021e167c2d4807b00ee07041978333066a003c004827104f6013463f81d9192223f447b801b05ea021443e806b008617840dd86930bb2188c0258297185e123c0b5404d91f2167c03d80770666003c0e0823b03ae0664026891798262302026c19d006623e45f6810f182601ac2f086930bb2167c19783350192013442c818110b908ee11d807d10f901ee47c803317da043c2cf807b123e31fc648892100d62d941b488fd122e0cca03dc01300f6301a48fc59f11f208ec48dc19b001e31a2488c0150095243e292875c847700cc5f6810f0476074c03585e10d2617642cf88f9019221f41b4801518be012247cc42311f2243c49381e503b60f22487c423120623e421181d7122631fc16849038452240247cc42311f2240400982290496249a47cc42318fe066c477814902fa2362479c375019a14d2475c257123d234647681811221231e1b18c1b11652306042807d10b922ce31782cd05ea23ac0c0890e90ab23dc0c088e08793244c168c18111dd03362cf83c881970b2c1e080be806700cc06581e905a224aa065c01305a2092c49540338192032c0668855038207740f481e3111e23ec019890d00fa00540d08c25008d21561b780130b3e14d442a83c987920cba42ac36f0a6a151c21188d11225200e0cf88d485a3004c2d48229120a078c0cb819b02920dbc16843c9870601e2066c423002616a411480cd1922078c0cb819b029205bc499836b05a314d403c8547011e06fa0b7c1e30336003c2cf83750665033611484230192032c009859f058e0d8c0b7809906de0334480887d065e01f400a8079066a01240e08c2482df0d8c16384230b3e0dbc0668901116e21f41978083002a0cd461381c1038e24c2066c36f0abe155c63f81e300cf131c29b401380e601d40b780cd010a01f400988a110a6304c6388c5a8027019c0398075002603340428855118201f461a83c902360b42328c8f3125d019e03a801310aa22cc1e4811d023231fc2cf88ff111224140338803078a240c18587b905ca09e447e8301120d019e00980cd18fe0f2408e89050232222405188b300ce04041e084610ca21a0c2fb80ba918314d425e8547122121561e4811d02360464066807d002631fc42a88b3118208a446348db928a0f3444b48c7925e218460988f2918315842ab82c707e2167c63548b38792047408d80cd00fa004c63f887d0452223e49588610846236a43ec90510b6108c4a148558792046c0668085002631fc03a80730a6a151c64943c9819a020c03e88551826230c0098c7f116e0f2427c88c887930334041807500e6231c29a40cd802605bc03a80730b3e0f2406688a9173612f462d42d191f208a449740cd819a04ae2cf8712819b0f240098c7f019a046c08e8c9f04523242066c3c9002601d4039859f025604a444780cd05a221f45cd84bd0452314a43ec1290792004c63f887c85a3) (ReplayFast.packedGroup 6 0x74a11dc06d0075074e114885b116e23e448240b9802616ac4248833045220e443180fb11f220aa00cc033020201d418f8bc103a6170c49388e9047624944948277096602e444680a309f223ec46381a911a6007c00185bf0d2a178c316806b182201fc00c40b991d201d418f823b124a12cc2ab855f099616ac2cf80b9023224fc45e842309f223ec463886301ca03ec3ac45c38066170c4778bf700ea0c7c4a08c2b0aae157c26585ab0b3e04644088229019224043ae886301f5170e01980730d02194408e85df031e06a40cb819b033a050c42c88ed110e22d447588cb04ee028c072801f00fe000c2e1804690b3086c442817f1129177e42c85de8ca300cc03a831f00da01cc114865104e2032c0cd4859843608a44444851802608a441c4681806601d418f8073024e1944114868104e309c448240338066075c428885581360dac03c46818d02066a428c03303ae066c02686810ca2210e04d878586da01e2340c093019519462ab855f0996004c2cf8837109a210c5b788d08b87170c2ee40cb800e00da025cc25009500ce065803318b204342ecc9270b8223ea019c5d9114a044408a803311011766086810b12222234019cb970065032e065804d0ca201342ec80cb81962f6c47d45e1804600ea065c0cb009a19442ecc22918b1170627c823a88e302f40028b748197167c02680cb16da004c41c8093113e241463082708793240448483610b3e1794341862f08e20f24482447192020b4444f4325920a0dac138c55f0aae23fc2658bdf117d032e480804d12120d8400988390126227c06588b704e20c94035807f17a2216a192c90906c2167c2f286830c5e0c941e4cb9708de23fc1e0827717be0b4a192c90505a3108c09542718abe155c48b836d06d62f7c48284cb117d010601380408397008c62540cb819607340e588e8819724e447d403386f60c7a009c0330196004c5fe40cb8196004c2cf827101be003419980770649032e019801317fa032c019832503c207a41e4878510aa13e416843258026092c019427188e2032e019801300cf076c12540338066004c2cf8067114a037c00686810066019c452859f0026037c005885f11d231fc47d84f9169208ea03dc35b06ba12f4492406780f600cc009859f00ce176463f83cb10a2032c2e081148197167c5cd80330026032c19288a88197167c00980cb064a00cc009859f11422204458808506ca01ac2f286830c5e0da443e827104f6229c17a82cb07820f3423788ac819700cc0098bcf114222c4042836500d61794341862f06d221f4006827104f6229c17a80ca8bb301ec033859f002611c4192c0df06430034634406780ce176463f8c05179e300403385d918fe30142cf801301be0274006800b00f623045e783c912420c842d38325177e24cc448887b002e17840358bed127a2db4136886d049e1b822f0c5e10bca1a4c34185cf0bee21c2192c0670bb231fc602859f0026037c04e800d001601ec4608bcf0792248419085a710b201ac1af8361064a25145b6826d17ba232242ccc7f112617842f286930d06173c2fb885909f223fc43a801710e300d405d82ef078205cc03b82e490b306344a345d980f600cc2cf8471179e220c03d83210bb20b4448e45d980ce074c03d847110ee063c2ec892b06c224ba2eccc4f033a004c5f280e111822f3c03585e10d261764451818110e6011c42c81ad10e1228e445821b11c521de47e8c128643019c03d832118fe30145e788c11802167c009892116d621da44bc24f026121de602859f0026037c04e8bcf058e2f0443b806b0bca1a0c2fb8893112e13e446d80ba912f250c482489397fe225a43bc891127a0f3445943c9922623dc27c8918864300cc190811506da233a190c06703a601ec2388bcf1182167c00980df001602741e482c7178201ac2f286830bee21dc03d8471179e0c821e4c077184d019e019801306de019c44981e7097a22a41e48be491070444083811516da220a449c07b1146217e03d885e879301e42d583c880cf0dbc00985ab11262f9403381e700f20f2604c8145811e03fa033c36f1126233c03d88c100ce078c0a283c8919f00cc009859f08d60452460c0130106021460688c0828b09dc1ae80c70b3e004c06f809d179e01ac2f185e50d2a1a0c2df85f710aa051443bc887188202ea0a2c59f0026037c04e81450006005c0c08876912701ec01988a1031a22ba238c03308e10f2e46b88cf11ed01ee01980130b3e013403d88a50476037c00683cb09f21a066348926879701ec44981d711f501ee026801312360f2c63f81d9126a01ea1e5c91b0066004c2cf868107962e6c19988a9181f003406f43cb809a246c00983cb181e24d2609c8f5030a251a607c1d7179e303c60d88fd979e13e45ed46819236167c009846b009a074c48d80330026167c08a88fd06360ccc006827104f6091445388b10d020bd41b282cd0c5e1a0c2f2806b00fa304c42948fd8aae01342af82c70996246c009856111fa2f3c49a83f103ae2f6c60784f9185624f46178890981f2f3c60748fd802623f460249358b5624d2602c03318b1246e0098077185a31fc6028c351235301603b804d18fe01ec2cf801301be002c0ba855f0aae0b1c260407b8066004c458807b180930d648b84f900f60dac4994c2d80ee004c03d8c2c985f)))) (q (q (ReplayFast.packedGroup 6 0xe34a80028c4b1a5431245a58d4616922fec6a10b4917de34c85a48bcf1a5c2d245e58d3e16922dfc69d0b49000e2df80028bc7115c5d845e1812a2d8221ac59f086910de2cf84368867167c21944398b3e10e2019c31b0065045608681148bbf004c61c45db8afa2eca2ecc281171d170e0128b708283009c0a045c18026213227bc013109112f6009884688e3004c422446f80262102230c01310750f2e00988388793004c41b4325802620d218fc01310650b46009882e852f004c4154271802620c2122c013107d089e009884a843b07a45f04197823202f2065c40f0afe1652063c11908e101ee2d78268806700cc604406b8d2617f2019cbf3003301ec00c80130b3e00cc08b80df000a2dd4422883f022e2f940708bd7179e004c2cf883b105e315c415882d038e044400e80c7008e176c34a85e300d60d7c5b68848818f004c0ce81a1189e20e2019c0190026065c00c8013019601ec0198c7f0796169c1368019018e2f3c009883b186620bc4198111049e20b404f821d024621241af806b0bca1a0c2fb80bb08be233210ec013179e20bc2cf8be501c204c430386090d0619dc2fb85e7017601ac1e0835b06be11bc42440338032004c0198197818e20fa065c0c7108900ce00c8033018f065c2d58037189601b4065407b80f6006463e800700160914036803700f631fc06341a9801a0b0a03dc0190b3e01ec08b80df0016321400c807b0b3e045c06f80050351074e009883c8353025c01b80c78026211441c84f9009a213203dc019018e004c03d883e832f16ac2cf8c74819703fc5f240c7803200cc03dc0930b56167c01b8bd1000a31ca019cbcf063d00660198019002620c462288a11136062445740198066006463f804d18b100ce0638019006601ec4868013107e024463f88fb124e16ac2d4801f006e234c0dc8023183e009c0cf887910c2032c491407b802601ec41f40c78066031c2b1801f042d031e063801881970d6407483370e4d01ee03d800718f902e608c807880f7025c01b4033803231fc05c80cb124e23ec2e0890d117a021c0818013107e31fc1e581e7006601ec492827700d61794341862f06de14dc254892d059a0bcc5db89228197006463f8903003202e40638229019505d60a3816a819702542d3826d18fe23dc45b824f01960c342f08175116d032e63f88f7116e093c065890506da02542cf85570ac2065c011846508d6049c5c283ec832f23dc45b824f02eb16ac07d85c310b5032e2cf88568173006463f804d0bb2013405c801903b2167c2af85570ac2031c0498197098205d4003803b10860c5c065419786da024c2d585a9061a00ec011802706b20e22063cc7f10a102e600c8c7f0172249c47d804d0b8102e605c801918fe24044618013108a16ac2d480c70476219c07d81bd11b203940d187328173006405c8c7f0b56031c07d81d2818f024c5e8403386f212f200cc033113a00644508183115d00ce0198019018e23a2080c1e30a6d032e232812707d9031e4868183125900ce2cf810116da00ca01cc08b027d00ce0808019002600cc42288ef1226007c0bd88d8806700640808039032e08740638033063e04642b180bd001606640d68216818f0d840d480c7021a16a4340806f00e6089c00f81bf01960662113c01316de212462b806b0bce19dc32984610782030c18f421d8352004c426801f0eb506a6009883b0122007c0d48007004632240cc41a9802600dc41d4197832e19440804197807232640808361032e022c01c801903d601e41148324832f00640cb8039018e04342ef822910b609c4040836b079201aa0cbc22911ed040600c85a704da04040cb88ef1226230c12781a9127a049c5fb4197820201cc2d3801904da00e414b812705a2065c34081ad119a108421287590eb613dc27a87a31052221c113821c8f4705ec10d88848eb723d40bd88de8eb32fe447142d19126302c27c821b11c10a5e00c875905a22452080c5a7003209b42cf81011226230c12781a916d624f20d4c013108a230c2d5859f0f46032439d8c1f01f602242398b851275040600c8039020206a414b87598b4e006413687590396004c2cf883316de2f723acc5a704da16ac07d87590b5603ec462884f0eb51d6612782d10b8621a20d4c0c711c622e4495891905a224540d4810d0b3e217403f806b0bca1a0c317868100ee11bc1e0821b11162e5c60a46818b522fbc0cb4101852e04022e1c0e50e7500e600c85c303c6066c0a480070abe155c340806d00ea14dc3ac80390e691d6600380130abe155c01c883a8d0316a40f18197033605240df80070d02312c39ac01318aa20da340c013107602245f046518232177a01cc039098d170e00c822911ee23840c189068353004c0e5883a8203169c00c826d10a2072c2d580fb0452167c47b885b116e2414072824f08461cd2019c02316e9007e0128b74803300cc039810100322294455889d03a2013462c88b10352218c0cb819b06c2226c429819d000e007c2e1804b00fe226408c821b1101170e0098831066e2d9c453401980660064009883f00da158c63b423b804a2e7200cc23b0032004c63188448477155c11d804d003200cc039855f0bbe066c007831f09862da218fc013106e086c417423b803200cc03680730232049c05c830d184208ec00380230336) (q (ReplayFast.packedGroup 6 0x2d624a1c11312852b660c08ad8983f0cfc5b28c1b915e0af260ac0ed00fe0122609c01d01d202ca417c01d00fe20ba608c49f181b15941de4c0b883a106c22a839b077930165ad8459077930060c98b4297ff15d42c54bfd83022b72594c99b131a060c4df49b185ee0bf44d84b2797fa2c9c1818b2897fb0bfc1808b3097f30bd417d82f9165526d64dc82f113692fde28d85b29007200c1e54bef806611c25f6c47f0a0a12525f2c483094125ae2b2855907d913264b58990898b13242ac84c493df1154450482f81da20ba4f3c9e714a603a44f749e781da038c4f34bdf89361e8a5eec39b08aa226259fc3c108d92566218846a91e723cc193495788ae0ef24a6c277064d252e4a58959129203944ab494b929625340748964929703b4071894a905f012441780b2966b145c24f4b3383fe09ba570c395076121d6139887482f705ec0be899a95bf15f42ca4ad78a320e224cfc99f15be2b5c2558ae0933f267c59984ad1669267e25784b3167d25ae0bd899e92d325a40c1896a97b706140c68a609453114c2d9495d945225740c28a2097af120c2634bd1806e001c0b94bcb84e60bc416546558046195218ac02706292f06004800f177f2d141dd4a6794de06045334b9780ea01c409f4b8f80e201bc29b4b85814203a40674b83974605ca32ac0890075193632a864c8d2f1a5c18c4b7588fe124a5b8c11b11d12dbe241849e96db083c10b4b678a42015c0dd4b61853e0ac400841a9800a06a2527c57f128128664c38abd05ea2afa508caad158227ce27c8ac893e305c456349e38afa25024a3c4a10ace084a490c40f124125162be8596928316dc2cb493f8c7e0ec249ec5170b6524ee32f847a927315dc5aa49358b6206ea499c515111322242df492f8346067c503492d8ad2085a495c9f303422a6a494c24b04d9249e2778588924b0c8c2134923864613fa30ac6550c2919462f28651092524762b382169237247448d8a1901d227aa48ec91d149d24862bf8598916b22d41d8491d942203b44f1491b81c603944e9491981d227c20abc02b00b905560aa81570ad5070e0e185e8922f026c1c64915812e097c1014913865a0ccc22888ce92230d7c3104909831a2b1a483c08d03560172482c12101ad240e04b8901823601e247fc09711fb047403c48fb83ae065247cc4e709c21f0a26ac4d509b6133c3de48f789c2126447acb530b11125e23f849691df00b441948ed8b921a32475c65f0bf91a76010869c91d3078403c45ed85fe0ebc01a85ed0165238e1a9805d0a360e32470c02d0021237e038806f0a6923761b284ab0599236e08f80a5017d23661ea837705d523061b888c08417023402e4205841601bc10241b5836a085a46bc45911a7015c07f48d18b6e16ca467c3a30869233615383be9197155c2d948c9876e231e2b2849e918b0e745da48c3873a0eda460c28105cd22fe08b8c3a858b16d42d942bb8576002416248bd811e017245cc02b069209ec15e48b78b2a156425048b58c7e17f2458c5590b2922be227839d077122b631e86630926154c1d848ab873a0ef2454c165042d229e15688a587360eea451c2ad077d22861cd83b8913f0acc25246598cb211d244ec4870021226e2dc85b291330acc1de4895890e12140084893873a10ca448cc790b0d223631d864c911710445d948898d12162a443c1e118450d861b08620910b022c03c488388a210da440c279060e0b9243dc02b00b521e65ab862c8f0b047404c878490ef03b4023487580360bd41668931006921ce011805a8a67151c1b7853288c7118c1d1843290e3047c05280d690db14841ac48698156035a433c11f0179218e0b5820d042920b613c83e51059218606b80db015a10ca1c5c20700ee0e2a25dc317007d12de25b84bb0ad51236246856a90bf01cc09f485d88ae16ca142c285050615aa42dc35101ea016a42cc66f0579215e07a885704ca16ca42bc0f50b66152c104820b00ee015c1c6469586d60b9a0d9c1b30d29214e13085b28d27008c61481af0d25214610385b904d5213e6478048909b049c05e484b979621260028036908f077410148458a9615242d948438406210603b8388907f14642d9483d88aa16ca41dc1db0252210a41cc51916b120c60948830906f102c1cd8bb4906b09cc165421d824a0872419c66f058120c60f48b82905f17bc2ee482d86ee0b9234fc69f016119d62e985ef180619d401a482b88aa0ee2414c36b05c91e8e108856a8eb70dac1c4424780de01b41234759836a16ca352c27905791a8e00782be8d43052c0b5469f979217aa34ec3af01651a6e13c82ec8d33046c09f46838d0602f234bc36b05d91a561a9805c8d27017422c80f88d17199424b4683814e0852340c0470cff17742f780b08cf309e415f4677811e0d3c02e467581660fdc05d4671813204e2129c5a50c3e094a337c27f04fa15aa336c0990711199e0508c948027004c5b744978ade125a2c4c56d0b1116362b6858c876315c41d844998ade1262249c56f092512562b784948cc31a2c33746418d1619022fbc69b0bed17be34185ee8c431a4c46e461f8c42187a305c6210c15197e330865e8c9f1984327463f8cc218fa32ac67f0ce9194e33f86708c7719fc31d46518cfe199a314c6a50cd9185e30b86288c8b195433c462f8cee1912304c6770c11) (ReplayFast.packedGroup 6 0x1f1c3e684430a1215cc26e88909a0b13743e343d79ade19da1e8c3d107ae052a3cbcd050f2d35e648e84a09aef083410780109aeb0a946b448898ada15dc4444677805619da202c3a31ab5100620284008f171e2c22f87889ae70dbc1c44d7186da0e226b7c1651ac52ade57a89af03022b424cec99d156e06344c7499d830606144ce4d6d86da11b26b5c44508f535a65b68217041a00423ebc443088a1f5a578c9a515e206045634d6781a203da544cb031646093c5444d6588ae32e23dac7b50801358e11182189ac305940df44018f9a10043ff4d5f8e26357622f87109aaf03d42d949959aae2abc0c2899490db11644364c4b81be03da3e1cc4b0f8613743e44d5b88a610ca6acc0a707d915d62ba85731011355e0c1818d130d35560b284a4909b00a402e44058d8a101436047b588061ed21fbc7070dde0fdc38844ff87da21341f3418f831e0c6c27f482184f20ba2268c4d11041354e56e8b01030226fa6a8c22304251fbe110826a872f0e5c1cc87ee9a9f0ff43854d4d87fa1fb2533c56d14cd32ce6938cb28bcf10fc2f34d4b8aca0e7c6774d498b0215ac61ac4891869351e2bb89389a8b0a841de4d43873622841de840b1a8300b415f8d3f801e05aa49cc47f0a0a24e23bcc3fd08061de25e8c40b114124e62748bd0911b11fc49c463f8446085224bc63f092d0cee446833a8fe7110c21e87f29a7b116469b4d3b8afe103c5d94d398a061424282878c8ef7110c3bd4d378a320b1269ac09101fd233620888cc8c9b12042bd8525096b05c425a44fb8c9a13ea49fc293127d34ce1f583ed06ee11aa698c1e7170534be03a838891db13bc0fa88ec9a5b02a40604d2b813204fc03a838c9a5319ec29e4d2786e60cba29fc1f30a7d34965ea862c9a471e6411a876a9a4305a410b459d8b2e16742bf84149a3f341c01580fc9a3b0ac42514d1b828e131a68cc3730659345e3468653096934462418d1099db03146764d0b8b02342a68ac14911f5344e24184a29a230b7465f4ca18aea3282687c51717c9343628b84a69a170b742634cdb8886336a1c8c3910b15342628385090ed9341e07c80fd01160172682c76b09b61e4a15ec007001e0af2681cb9b07cd1ed620387b28f630dcc23647ad8f6a1eb43d84d01887a1fc23d8c7ef07f61ec267fc56d11111b9e1fe84070dcd33f6038846699f701dc038820699672e6c1978cb307e100e607c803901f931a663483588bcf179c3238b5099f309ec1964cf78a0e14243bb4b418a12140c3ca465988be19645a04cf58a0e1424281877499e716b42ca4cf18ab60ecc2ca4cef898e130c1bc82e4995314746544ced825a03e212ac5f70c360952657c27b0661192e1cd8cae8c8319043254caf881a32ba675c5b50a5a13140ec854c912315b44484ce985160ef2673c3b7051623d25a9cb530b0d339628b8b6e99c716042b54ce1888a111c3a34cdf888a111c3a64cdd888a1f8a66dc7f3087e1f5a3bdc43d0ef523d628288f516e924fe5ba8669927e19a2400c395100133661b4832e99af144414988b499ab00b41604cd38ae62222668c29311592f460ad8b54913b024c5e846298c521a1215bc4a709420adc44e48b58ae222d2660c5731981333e0148060999714146654ccd8136080a665c5090a0e1dc23a2c443088e11143a24cc98052016a663c12f04a51f8628385050fc13316047805a99870da41964cc1899e162265fc581098132f614083710659199633284948dd70ffc3754cbb84be00dc0e94cb9968a0ee265bc4070dd532d622a82b5077932ce03a80bc94cf15d45334cb1801600340cd8077066532b603980751959196630c8658995f15fc1f3463f8c7e19a2656c19b001e0cca655c5650ab20f9a654c2a916dd329e08f80a501b1328e04c838e99430fe44444c9f86ea14d264cc5f70d0e163264bc4831925325604d8208992715f426047ad87fa101c3d64c91874e15aa647c813104a1f3440582c908be2cba025c1d50095195e3238656991307f40df47fb8a4a1fea641c2b702ce129263cc11700f1169628585a498ef0a4447b4c7583ae0822639c6870b0d31c618584c48f6b100420183f50f691bf61fe86fc9827086c5644bdb83c614d2533c3fd11111a4e0468692925f2f6c533492b925e24aa4f8c4dd13e1125e282849697f302846094bd183b22f42593cbf9164d238e04788e291f3133c47c490383b6240a635c11d08d921de00e887698cb05440bb49598246256260ac01d18292cce2dc8b3298c3046405f4867814a219a0d9c08f0365216e045885a98bf167c06e800d01b601d4199812100313176197832d073a09ec1de4c5b86f6078c03c4c5986ee0f544404c5583b205e2629c14702ed23b62a088ed0b190b3e13982ce80bf023c02f4a5586f6319224bc293092d27a628185070a0a1f7a48cc6af0d56101435d44ed93d2246452a44d789c6135c2768816989f14943e34c4b89de13643e24c4981260822620c4f109de1efa270c4cd09c613843e244d58f7e13543dd4873862e1952044c08910e530e61ce8434986b122c0084c2f84f220a24acc37312b114c62608581017d14be29780770a61124e2888492985b14445aa4c2b88b203fa613c45507793096079805a816b02ec2fa8bd5016923ae475847a9847041404388b28493095c12449e981da038c4f44c218a3a))) (q (ReplayFast.packedGroup 6 0x37be296854c9b2300846c84bff97fe31542a64ded845e2d7a6accd5909fd37ae0f28bb91bd305cc0a882129bcf056c5f64de587aa17620d3c231034d22b64568c728d47001c3514de3801e05ca6f0c20d0425377e1028ddd8a3e05945f24d2f8a3e1282549c45505660eda4c1c37b1a5d087e0b8821e89932a4c264898295272a4c0c0817d153d2a4e549818715710c962d481b90649011e076801d00fe011c28a8c149bb71e2c13d8018924b0e6449249278aee249a6bac51d094d078e0f18d749bb30ca41444dd7878e36126eac1e30335374e1b582ea8b9b2d0c11e85cc94a311541df49ed8ae2112c2fb49e593ca03a407189ec93cb27940768a50942b28544eb4a1f9052285e004803a93b7276c50b80e5143d374650980e51435285650e80e51429373e275881a93ff06044ff4dcd83d214d2051c0a3017531360828c4c9b97107c06c4b319662063457c427f84fe0afa617c305185d372613b835d0599371e00a803499f30da467c4dc1800a37026e2c12301ad370e09380c29b83003415f44bb812a12ea6dfc12716d502a66cd8179015201cc05e4dbd8afa15fc6ddc17900e6030a6dcc039023203e26dbc005007536d636b812f0d6111d6370812f0d790d9e1b384749b67146c0dc4bff83ce05e22e5c5cb17fd36c624482e1098d36be2cf8453058936b61b9832a9b5715a42ae83ea8d8b100c3624da9874e0fb26d3c4411b4b08cc2fb4da383fe340e2dc826c974f167c5d34b8d971a340a6d0c42314ad367e08b8099180d367628c85210409366e5d1817697d3005c05080e30106033c5f480349b33044c1e288bc9b2f0d8c5e54d9586ba09dc1654d93860a20b22f6c0170bd9364613982f1075e0a52536c08f06d20d1402d8009065528d65368a6b079a28d261cc44f18712c16561821b1609363e2228474989b020c0988c4d006936361568b349b172afc1e68ac49b13146c2dc81ff0a99361e28b82ad16dd21b602b886c990714846414b758a0a2dd244fc51d113d21de03f8876952b147c54a48c3889e230a42bc08f10ad361608288bc9b0715bc2fb4d7f887e16fa6bdc20f042935d604c8be09a5f077447f4d21837e06f40fc819a9913014464449b780e601d429a49b3964e26cc4db89be99fb1f1c1f54b2f96762cbc17d89bc997f0b8c2958cbe995b079c2a64c918ab615740574c57890a0a9424f4be98bfe1742572c369071105be15c8d74819b05bc0b280cd1ac5299e2228a6695c70e741d080de952f0cc400c4a95890e057c250485f80de217a504c11701bd280e08d80f6917f2aac4df817d15b90f9e0b48d22834f064c0d3429788c20f9c14b4321887a19620b7c0cd02de0c8407e88bf01fd2806152839f077927d62c08c908fab110c22287d49267145c250492b92562b8c50081a51529200e4018ae51412068c54e48039006067c0d28a02900727d40d08a96864b118400c88030649045603b811482df24cc22c85af0a2e05bc04c8d7297c7145c44c4bcd804e00f2499c51702de116422b84530b5e0c846b9889900da33945cf8c4a91ab01b469748999ae6210e5c7854c88d72e3c6b94401841e312a0b7c0cd08b205ba101c07317c505be04d884282932e3c423411580e2080a066c5b9049a0c8428b85390292115c2d9859f019a06740ff83d717ea06ec0b3815f0032066c0b7803d063632b41b481c10b82118412285df08d60d9462b81150c1903362dc851708ae16cc2cf856101fe04d4099803f052e033423083e70032226466c43e7979a23540d083ca819b07ec5f480cd003105262dc83210a2e334c49985b302ca03fc099841d07ce007c25e8461052e10040d083cb029206621f3c59f0aae15842e1820103f62fa400c84bd173601e43d6837307cd24ce66981650f6a116421d86d10e421bec2bb82310ada24ca420c06f10812d6e09080de925309ec00848bd813e02ea1ebc1ff037d0c861eb85b90642145c22b85b30ac2158c1de8d21042e0acc45e432187ae16e432a851719a600a40b28929026a04cc07a841d00ba16cc25e8b5b0aae158c2cf87ad042a34cc12c819706420062494c16102ca00a42dc8517125216cc0cc83cb083a12f40c98400925316e422c805d00de01b4046892899a7145c6bc48bd82ca22f2647cad51366060457b4aef8b7207fc0dc826d151307840cd4803979a200a43fc00f0016167c06f887f00ea1e2e43e801887af0f5c3c58457077a0efc1cd841a9347268c577818115851ec60368cfc8f2f1ec421b478b8f1635ec1eb85171afa114c014816116ba35dc3f880d307561e5c07c8053027d20060f485368f8f0ddc173479781a22a2407c478b900235fc6c1805308b200a46bd83d719ca145c3da87f319a62d746bb849f0aca157c2ac85b30a961a541be878b0f2e1f1c64780af193603e2647c7b5014a034423583f1082613cc647478b84861e2c079813f15130464057478b8f6a03e405280d108d60fc454484130f1607c45804d839afe00a440088bc9b03049c0574d7f8a2e0f5c6bec91d094932662b68c989af7145c1eb8485093d334e3b1879f0f561e9c11885090ae2334a400c8011aab159c45449b785e626da3f8c4530fe1200628b83d71aa91fc61d580d30fe2346421b47f188a610d40698010872f0e5c40087f0991f11946474d739ae61532691cd7704291f1e0ce87b31a46) (q (ReplayFast.packedGroup 6 0x1af4073857707e6162c227845506461f742b686870d1203ac3f185051b4d03ae22a843b067a16fc0758cf68647113c191871281cf1af407386ef089e10ec1f9840b0e26196438840ef89d21f02073c45501ce03bc2828cf701d61f8a077c455076a10ec1f980ef0fc6139c2bb8233112103be22a844f0fba15b421d85b101de0cf42fe88910c9e1544064842a867b115411c80eb0eed03be26d849f09061f9a073c44f01ce1c4a075c1651035039e21d83f309e6141c2b680e7067a03ac2a8858711221a3c077893a81d7141c07588eb01ca179a075c0ef01d611ec32b8b5081cf141c2b686390c6e18ec34486470cba17942c3847b01ce15445a8481b8b6205bc6be47a38f46165a26bc3ab07522d72268cd770f1615aa123c24709ae134427384db1029134626b881b091e135c26849cb8a1631da4e4c00b000a05aa4e3c0250079271622a8d3693032a440c289808947247425149c3890634724a4c2dd17ad23f61b48bd28e03100c38041a386e623f20cfc1a3141627dc0cf8a048dfb1be438283f50e1d1be620186fc8de31bc420186f8922307fc134433b887e141c191833b124924061cd8a929153083c45448f9854e294244ec2ad0776159459a48658a3e1292425c19315d5212620d83b88f3b115c1dc831112ad0ec61ca829308920ec23c2c163042d19160088b450542255a298c4431a0114a62d785ad06b213860478058849307a448041a5810e09220d1c1a515ce068c54f41a5834a068454c44d58b5e03fa25fc1211405091e26a88f909c21f220efc3fd08061e72062c1df018a382a0efc9cf13be03144a481850316272c63689c8818b031425f89ce818b025406289e113be077c1b78246897f03144f081df02210b360138036848f01e40f38e14818b277c06284a90956275c04a8644818b14a406289df18aa314c57840c598c6275c1b289df176e27541798273059a305c291889d138e03140ef84c5048e00940a38011091214c44e18c6d18fe2ee408289cf139a274c5b18b92848f148c63184c518fe091a124c1c91831091e4ef809503be2734578886506d213e44ec41e582122442088c09b17c1031625f89d7018a2714088836306ba27744ac89d883871e1403b8c6a822304444e581c313a607940ed8e1683cb04444e589d10386274c0ef8aa30491070e12389c31092044670d884b03b2273c5b18247138607944e98111038528961b98b7c818b03144e58e17144a091c70789c2944b03144e58e17048e270c06289cb13a2086c70c89d2818b0314425c00b02ed031612384bf018a212c0f38e1a9097324470284c10aca02ba25cc0ab015a12e225fc247138612fc4e589d10436274c425894903be289467c82498492273a67cc84b1c3928960ed8e12897f212c4a4800b18fa12fa425c30d000a00f2424c21b139512fe67c89ce848f091c25f89cf03b2272c5128e1f129112fe705824700de2122123c1df109601e425f89d31c36272c55189cf13a2095c123484b80e212fc4e98e1b1396387c42589489c3f06144ef4e1d8302252225fc0a5138a002c0cd8229139912e625c84bf0ad5386e00581729c33077c1244be183ba2f8270bcaa3139d383604180349443025401f41df9442272c706894913be077c4ef8a211c2b060c4e54e0d9c1a277a709c181139d384603a806d071d3836510818513952da62a3838e8b9b08bc2e6415582aa066a5b1c087010a271c44e8948944301b40398173000e051c01b89491c1a27220a8c15102e5285e0948b62913b14a44ef801f1392062444e89ce8c8b0c3450b8b688a53272c4ef8aa303bf28844e741c38952077c4e681d9139e079c4f081c103861914294853b13bd383e0ec81db1396086c4e94e0d8316277a705c94919f306344ef4b93839a30625b1c36f08d92d7e1408b6291c319bc4704151828e054410b4af1939206244e74aab800a2e4a551c18313bd2a2e19f8cf8944b277c510c17f047627224ffc18d13f3061c55549a5847a1e9a1edc23d0f490f4e1ed83d30ad5265611e86e09267020c09846cf89ba1e4a362c6c50d9d054e007815312660b0a46ec27311b925ee01682c292f30d1465e497580020b2a4aac95115462b1c0be89a492a325440c2817f12f52546546818b130d253e4aa897512a2060c4a74975830a06344fc4955941627fc4aa4969932a2bc2497c92f12d225d24bbc08f06a235c24aec567042208341078289005e00424adc95d12b625840c08a2492b728840c1895a899313245af8a8b12ee13245af8a8b12f11b961d782f10dc91ebe24887ae99c708f43cf47a1847a1e825afc4c90312062c0bf898492ef060c4bb4b43845e1e62020c0930081276e1cd8ce28af315b45af44fb968e15e45a144ed89da276a213c3230a0e13ec2134a21830a06345104e098442278a703c52116b138162ae856709812a2e0c2818d03162a2a50ac5350989279e4f38a1491e709dc1ae82f3066e23cc16642b78a3a0ada701c51d093d303628d82c4913f11541598c0d113d3716283844d0bed220e00683a9110637142194b5396a62dd2700c44708861d3a6ffc1bd011a016a0afc48702be227a6fec239088e17da437c1ab10dd37ee11d826e9bf3027c08980ba96fb10c45be4df790ca130a47bc50b11ed190e3158642926324c46ca4df596ae30526f9c08f069e21ea6f8c1111179) (ReplayFast.packedGroup 6 0x60c2304def98da37bc0b944fb832613ea295c52b05c61312170cb9305c235da718c49b1c6139161518e029c8713743c84e41805203fa71fc48317ae09e467747918a061e423f2c4dd0a06141c3f24e3d8566380a71dcb45076d0eae1d584328fa7110c22287d29c73100c3814e3789de13cc3e54d618a3e3582103c097040d1e462848790941701bc03b838c91bf237c505475d89ba1d7271acb61112a127a719c4dd0fa1342627686bc8e7b100c68447258e4a145439e4e31876615aa549ccc90375231e15988c7152538be6c4864d0c811f1e24287c69c5b0e0c1be80789a0b13cc68247ed869624f21fcc3f908061fb23e8c443088a1f423b0c2310ec111ee223847a9c57100c37f4e29875610e2215c2330855389e007800902d51f3e22687ce9c4b08c43c94e2389d2137440c4e2189ba1c0270fc3b906220ef23ddc4e909e61eea70eccbd0031386e41489b29c3314ac17184c09c2f16e432d8def00f1385632d826c9c2704d407c4e0f889e1192334c7850cd1382e2b585ab0771373e07383bc9b8f0dfc6e34d4d89d21fe2155c40309d235320d4c0050352276202ac331055601546344dcd89d21e3a6e3c38500f136e62748718886f11b409184369b6715941dc40ef89e603ba6d8c5b10b5e15326d3c3fd0e21365e1b583989afb04a403c4d4589d235126bac3fd0e190fe61fc86fe95df034c5774d4589de20724f6c23713d90e961d28d489a6f26fc45f89ff18fa2c0239fc443088e1cfa698c44d1b4920e62cf88389a3b15441dc45bb8b762d62328c56f0ca1345e6e08b689a07111c5784d01805a2d123ddc4dd0f7533e61de8c7b07420e7c0b1815d0021331e6e088e0826f01c403a813698e7115c45783b907421e6666380fc8cd305745a2463f90ce36e22a8c5690c7d124e29088d08527112414987990a9e154433484928c9f193c63941a7834e2fb2668c52100ae06f2335c57715e1069e0d3866a8b7f08c42df461d8c3a11ea663ca0901fd31d604b8c74994f088410c45998b3232862ae82149923059428f894698f72f8410b4c77842e15a44ab4c63842e15a41dc4c418b7224f2612c519113530462268af09157113c4554be9925e03b44a74be18ad20ef25b1cb2515a612bc58c4a4996c629225e3c0570a4206fa51ec3cd14792c1603180348f3314443cc45cb87f2172c2258bc694832c145204bd3969e255a23ec47d1a2d2f1e1fc8ae0969b061c4c64a4796c6291a40bc39d16991f1622388908f7f1efc40b84eb0f891efe26f84d30f7d2e4e2b3855d0ac615a42638d311c09218e016886296fb08c4119872482ab07840aa4a818a3a0acc22a8c1094bb0aa470148c9855a10442ca85ad0b5e2322518c457077d1f260bb8487890e051c250460b950229740718a30834f182c0d347bd8f9213a462084f30f791f265be8dcf0f912df62728c4096d32d141de4afb878e0f1457d4b6396c60f341e28b1296c72c541e38b1c85330ebc010829896b7167c2b583ab87560ea400849e18aca278243dc35510f52d4616489e68e931114223874895e315b463d4aef875602ba573c12110d12a8e22f87b68f8f1f1c5c04a9f87460faa123c24716152146039806d024a04644288202953303dc07f845316b502ae0558451065235da54ac09b071d059e28f8167152a2d82522c3c3078a2912548c55d0ace130a173c0dd01b6329c056800d00ea0b9c1f846118246036a116c23d0c2208b2505c36f071d28162b984dd0b111f8e286850b0fc5059e0b3849e8f8f1f1c4b54167912a059c2534a03847a1cea4fbc447198d27860578c34845b08f411649df888e1d4a4eec4430ff9276601b831883a3140c2828716839b07440e68aac93af1b7c09786b882ab15742b1856902a90f3e1e78436815702ac06e49d588aa20fa327c5110c9d193604c864c81cf115c073488382062fa2194c3291105069e28481a69267041449949d3823a04fa3f8c00b0fe124260c08908929b0d744a647e786161f9a31dc09b0c7527462908ba6908f026c42349cf88aa351214bcbf5052d233622a88cc939b01f46e3493f83fe36ca492c5811b6124861e18d96914f102c45343d78a360f5a449c44f1125244608f8bc691d7155c2af852f098e0de42cf8b9b1b9a006246ec51b15dd22b62b88ca08ceb027c33a485d8a0a24fa3f8c0050fe11fbe13c828307791f9e1b5866c8fbb0c143ad45f381163092051c10b014506860d085f28f9b0c2c3ad47c185e623722fec5b70bf91e662228293080622b2391c57f081a16522bdc51b10b9087e2bd821e8cbb0d2c42946598afa325c5eb8be503ce19f232bc36d00da11b229ec50d0a79193e2248cd08c9b0dbc124464785163392320c5b9122118ee1b78b688c730aa459a463789b2193230acaad04522aea2fec221042615742cc45ed8b6e088449043b187ea0ec22f3c7cd07fa1eda2f2c65b1a0513f61ec88da89cf16dc3f744db855235d2215c231045e1c8a1e7c0d701ba048c2194399850a0b9215ec00b001e0af415b82c0867b08f43cc433b814217b2147c02901f908ae27e8615045503ae44a816510c9039e073872101d6103438840eb88aa1bec07380eb0e42104437740eb889e10ec075828e86472e54336428f87e60f043898d5f0e3a0e644928641079d03ae1e083b5089e16c45b787131abe1c64147833a81cf))))) (q (q (q (ReplayFast.packedGroup 6 0x140c4764579938e086223dc03f0caa34d220bc57901de105c2bb85870d1e197c097847a882f105c2bc85850f8e35bc07785770b0e1a4430f86a708ea322a2bcc0ef0b0a1f1c20b8d6f0aee1cec45686bf0a121f1227dc2a51aed105e3e38585019a161411187c7070215e46b7857710ca05840778b0b082e054462989f10bca1f4427d48658a2e161411189468f8f1f1c07785850446090c1ed8b0690c708644318bd28f8f15dc2c2822301de161c343866301de2fb40ac821882cf22a40b340eb96da03ac43285670f0915462b485508f7f120c3e3429388060a4a3ddc7bb0f7d068603e81a0856f270c15b416f82de13ca4e9c45718c50ca62288328939f02644e947f1801a1fc24e1c4851c8925761cf89ce90db15a44ae4675802e19d215ec0070579109e21f842690bb112442e43e787ce08620c7ccd1031e21b24dbc50512771ad409786da8e5308cc1188728918f35ec060489d845e2272456c6a904721afa44ec2330d51203611a82370d4d132e58b89af05ea2c42144c5670aba15a41448c9f09951b5e1ff86d6900b31dc15582168fcb167c1d18d488933056467484988fb7110c3fc46c988821b223e9c44115e11d5e21e84470ead1f3e2b489cf0aa11df6221877c8aa332d46bb40ef9b721dac277855101de1e7e11887948e63314418c472d803e37ea381c23104661cb21d4c23304621cc216bc4470d690a6e24482d705360ea46ec40ef89de03ba26ec161152505463cd8b491a2103be2bb879f02a2137422b855101de1c0c4f48d39054e33e2381c0ef0aa2054426e879f08ae2f446ba87db19fe299c21e8805054e22ac381479f82a21374077870d855a13ce63b895702d213ca26ec55109ba1e7a381c4e9101913762a880ef09ba32a471c87d30fca2222105c1af041513762a884dc889702b45ae8283801e0a0c5a541518f9e054407782ad094605840b48b450e06112c2bb83f30fca33fa381c43b0779112e15683ba82a3154435c87cf0fca1544077870309ba112c456870d0f3634440f381508fcb1544077889d0fca390c0b284da913b32a46ee8cf4900b13a43ef47db89d220123e7c5510f3f13a438b477982d2270a3b9cb9305ae35da3b0ce37089a1f6a26ec4dd0e351d7628e88c68b17079c48f455181de03542c585510e7b115c67c82af053a35a40ae83111ac91b3e2b4855d17062a422c5cd050e7a0354077837f1c661b3c6c48577100238842c58da30d1e04b449d46cf81aa1b3c711873d81aa37746dc455181de0e14077837f0aa11b3e2c28d6e8aa303542c28db91bba324411185511b111796117876089f713ec67f44d784d209ac099865a847b135c36740d581de179411e875d0e7a33dc3eb80d51c42222426e8e248ebb3634156856512ad1d3e2b3820d041e2d8459a473d847a1794077858508b2136c31c855f090a310470c46cf8f9e1d3a2f2c5e501de08f444e83f30d9d154629b880100e61542397c23104661cba2f2c5e50d9f0354077875d088e0e043ae873d04721b3a39eccf7111113ee28384fa8bcb035471045518b7204e470a423d81aa388a0a9c00f0012311a06ac0ef01aa054c22b8585047a0fcc1c085e5077201c42a845e59462055c639457997a60854155c2af053a35da11ec15301de15dc6c38d0519960aac67f84e919b9054e11e8d0f01de339414f80d51952054c66d87f116b90b86221879e847b054c2218d4c83bf15a46ac415382a634142f2873d0ee60b840ef8779046a07c411e85788ec708c411787628bcb054c68280ef0b0a17946728d0f053e38622f2cccb0aee0aac67f41539a0a0354077807102a6145c1bf8ce51a1e385c14f81570266359c5ae415382a60aae1188dcc835304cc13641539a0a332c077856d0bee1a1c0a9407180de01b40388135049617920a9c3850aee162c1f982ab0b020b740a981a9136d054e1c282dd0b0206a427f85651696131c003815313b134161c080ee81ab03bc06a8d051b0e0e042748ce09a0b035407783810e89135e22584490e8d035606a842b01de36e46548cf701aa0b846c385770df233fa06acdb901de361c6548d0f19ca0ac414f837f065a145c1c28e1702c216e46f7879b1aee38d42c2803701aa105c37e845b097a226a06ac4d701aa360421c4a93841a085a4dbc4ff0aca252668d8b4a8c9b160416e896b098d01ee6d8807b0c9a09ba3cdc58112911dce2018d4c81df03bc682476b82ca355469744fb8ee613ec3cd4765952606e2077ce4901dd022e04581ba89e705845a2433388ae280463183b907422d72077c4f3136e0ccc0778ce50572343c0b08b450a2e315c6bb84f31c7a1d942c280cd090615b42bb876b07e6179c2c08e0a8ecb142428387648ed7162c3a1c6870e8637f43b54e4f8a4220f271ec4831c79393641484c49c97023c6644297852e09b271bc757087e1d1a3edc4410fb5386611183e686670ccc71b49b789de1f2a3d9c51d174d1da64db824a8b97140c284876886670ccc27987b2866703bc19982e119ca0a2c2c280cd09e6172a170cd0f02c2339401684830b020b8470c82431bb615ac1d388e0866713cc19987b29c933774077433381de13cc672828b0b0a033419985cb8f6e172c3a1452b985e1312199c0ef0a2e343c2dc81611bde33945db802d09061604492852b05c22d6c5ae8333074e15ac1e48bef1c8f) (q (ReplayFast.packedGroup 6 0x15e401f8221042e01b4100809108321eb4434819909da200c35341538ede06540aa8ca708321eb42dc8a930e7e237435982eb04da066412e819502aa329c20c87ad0b722a4c39f88dd0d660bac13686ef1366054c414836b03d20024125806d00b214aa175c155194e0bac0ca46b382aa334c0ca42eb8f5a106437784bd0a8e2114359815393660dac1758a9102a51dbe0aa8a93082a17f43d6876f04be05ec3e9c72b02e51dbe0aa82188e7f31f4435826c82f71cfc0bd897f03022a7239fcab5169a2a3a12ecdf31006085c57384ed0d4d05564e381550ede1cfc26e87ad032a16e425e825d0fa608442a8815390520dac1758ce502a51f4e0168467127a19c41a588d48e7f14f420c425d832a05542dc825d0e7d16662dc82210b311dbe20a825d02aa06540ae81630a361dbc3d684bd1136216c395819b12691dbe0ca825d02aa16e4110873f84d21bb608d867084bb05540ca85b904be097463688c7082a16643d68a408a5707a403c81211a1105560ca8155044210643d6852b0b7209b4376876f1ba61cfc4d9802d0fa6119a39fc73f04711f4e2dc85170a9a07a461e476f832a16e4295826d02aa088420c87ad17721bb425e82110ede06542dc85b3127a150c0a98e4c8edf10643d684bd032a16e421d8db1047207a4125806d11aa1f4c1a581531c351bb62dc826d097a05740b1851b17ee2a240dd835119891b06544824b03760d4446a452b82aa08843d684190a56002401685839c361bba295c155032a07fc636822108321eb425e8211108a14ac6e985830f7215464d986ee84731bb406a82388a57151c262876f0a5620a42ac8b3502a508e635586c10dda08e42a84155832a16e4599826f04d60854614815515ce15744a084190f5a13b435d86a701aa212a3e9c51719ca24f41a58d728f730d2c42c476f8a8e365c262476986822b92359c34b0575172e1a08cc289bb08845bd44679a7e0b020caca2103290d566e989b2832b065435980ef0b0a10643d6846709ba172c10c835503321da22e5cd1302ee22fa0cac46709ba1acc0b285cb0b0a1eb420c80ef032a1da63b48aea832b31fc0ca81d71aa51da654588df16721d0e27c8b3c8b971acc233857702ca16143d684190b961ab64d98387138620a2233c6b30b0a1eb407784190dde15dc23385870d0e18f41458b531c021bfc570870a88cf26cc1c38e111052119c1948d5f16750d5628f86b30b0a10643d684bd06aa214c6b081b9005613740cd806f0c26016a1aac51f09ba3484015835510f622e45cf845b00da195c06b8e28851b13b464786ab0d5e0a3435645cb81de172a395c06f0e55099e13385411c222eec1c7472b80e604e2387c2b7070d172e2e5856d0e86161a384c36b15291bde14280108deb07a43b446f395461ee2378c017002a0312375c993138213e44dd46e3964e26d236dc5650ab625221c5c09b07151b6659b8b2d09f22ba216bc2a105ad0fee1fd870e8daf0acc1c346d58a3a20f2365c9c7179a1b2610b856907751b1e4d983870d8b0d3441e46c3989e1f2a359c6b304421c82359c721082a2dea358ca95194609ba2a0c077186d119e1bb82e50652119a29ec22109c332844a0444d844216dc220826f04d638440334441972a328a0afc89f0566115428e8a0118d200a45b4815f09c110fe220844d087e1caa220c72708821dba1b3c50d0a7a35ac6c7854106ce07240848be68c8f19544c3461382ca148410b86130ace30fa309c165042e35a42b38c828aa3142464c4417940231ec15c8d6887ff191c57043fd856622aa15bc9c316ba0ada16bc5510429063e16b818f082e1b842bb80ef0b121a1c309858518021b1216bc18f082e0fcc07782d70dd60ffc40683fd120233dc215ccdf0cd50ff62bb80ef0b121a1c40683f30ada0ff437b8dc50eba1b8a1fec0ef101a0fcc1fe85090cd610ec45143fd87fa1b1a1ffc6eb05ae063c2bb841701de1afc35488ad0a120fcc1ff890118221b521ffc3f30dae1b4c15688c30fa61b6216bc18f0aee105c1f980ef05ae1624343866307fe0e6c21586b30d622ea2359c80d0aee03bc66586b30cd510ae1f98bae87ff063c2bb841701de1bac21586c30dee0ffc36d46c3882e063c375842b01de15dc2c486870cc60fcc36185090cd61acc364815917da1c62364c41707e62ed42b485851aa11ace2c486890d0e15b467088f50516230c3598dc508821bd2359c6b31afe1ab2361c5770b121a1c2b686a70d96371428286c30cd6231436446eb882e0fcc2c288648db71bac38542d7831e1afc6a386da831f16146b782d7031e1b8435e86f10a0a1c62378c57701de162434389ed0e0d1ac61458b750e310ffe1f9850511ea2bc4145844111861ba41ff870885af161416b816501d60a9415c8d771aa10b5e0c78577082e0fcc07786e10d620e6c3788407046e0b5c3358505196d0b5e21d8ce705ad101e20386aa8de315dc41b86f10de61af2358cd4f0a0a1ac4379c2371a051ac61fe86b08dc71bcc1ff86e28def1ac41ff86aa8de3141428386f6831f1b842bb80ef0b121a1c3398585082e0fcc4328d6f1c56141423f88f516aa0a2c0ac818f0de21114117866a90cb115c68e47d18f9e08522f2c48313b5105e20b85e50dc1105e20b871e8f8f107427f47c58aba10740ef473b91ae2f1c63a8cd08d232f4c15283e68bcb) (ReplayFast.packedGroup 6 0x26c4371428d851a246216bcbe912b50b061e984c6851b182c17f894a80c30c8c1108061083a1ed4038828d18a610641608386851b0884030841d0f6a12f4038821100a60a340b48161052f120c13e428d8442018420e87b5097a01c41c385b9051a09b40ae8d890a362fdc29686c0851b333c4e482bb0f6a10742dc826d177224141464061864601841c340e5880e1aea030c07100a60844072816502d2018414b85e5058316e45f142978b4e0a5a072c07100a6039416083870b72146c44c42c19a8616c42d78899070d03960298071042216040728dc11a821a8c01688e10fca1bb2072c0710422014c1cd80e507790a8e0b8871c84ff05c435b40e58b02039c13f40d393ce252c17a89e5018a034c0728a1284ff0eec705802d04fd09f64fa83a50021054e4ad894f125e03b435e40b5813e02d2069ca1b05ea2872038c0710aa201c41108217041a1f3c20e87b501a616e41eb40d3844201c410b87cf083a1ed410680d280e301c40a941b19036105a0a9c217041a1f4c26440d38fa605ea05bc581124a30d426840718b720e1a029c05302a600f401f8655000a04d404984d5153209b2029c15300a601c40d88221082a0b5c5e940718836014e26e8053036202dc03882a307cd01c602984b7005a054c0d880b705ae0b0413d827904fa0fec03886ef1c2235b45978d5b1abd02de25b815303621164029807107f612f42c180b718420adc0b0826301f2034c2328d5f167619c44de40b787f600b43de8467016e1bba2c1c45911ae098c5b940b7937e28cc00b84bd005a1164070824d075a0a841dc80b71aca156c2b283a10bde051c67780c10c0e208452689330d8e098c54344b78362154425b45799856235c33b45518a3a35e225bc15313a61eb402982bd00e20f5a226c23905761a8c4e98d01077107e60fc83e680a7014c0a98a310f5a1bbc03886ac83f30034387405382a628c40fc87ad00e216b42d78551070e17641b5835900a60e3a0fcc44d02a606c451887ad097a11645b981f8889b01c40a98a310f5a1bbc4d9836b152a1ef435741b1870e01c60a985b90362106c11080710d221672038c07102a606c420d84150472088410c82d7042a35042b18c0c848f115c07c85b913aa0a8446b887f02d635a20d8c599036108e622b8459057506c603885b902a606c4066823913a61d741dc423982a6033403885b90f5a0aec25e883e836301c40a9845708b2033415d407b8b7201ea038c07102a6106c1108bd3082901c60a9807109ba03342dc81b114621eb425e8bf703f106c60a9807109ba16e463b87ad097a16cc37789b3042e14646e9875b0a8601bc367407182a6115c20a815300e2137406640718362091c038815308ae0fdc0fcce270b0506c626e807102a6115c1fb845908a616ac10881b10dde26cc4148803050612da038c5fd02a6115c1fb845908a61dbc4d9880306f201c41c441b18f760d540fc415580e21d6a0a9c15302aa08840d8841b0d9506c622681b1101a00b42bc85b902a608e41dc8561073e275449e82be8473054c0d88155101a08842bc88af08aa1b9c152882902ca10ec1fd84651abe2cbc11c46e787f637046a08d8906de37cc46a866d0dcd20360a981550442106c496880d07711f4e3e9873e901b054c0aa8579036208842d8881b042e0fec20d85b9185e2e4c5ff87bb117d06c60aa880d0af208840a9841b17820eec2b28b3510521b6c0d8480d82aa08841fd815318f6054c0aa8221089e106c3b789b3178220a2401cdb103f6235442a476f88ca106c37981f91552062c4de475d8ac20e7c01689d5057d1bb6657801917ea2ef466446e781b23422359c4ed0d7515e6377815302aa15e411086b302c2051c3de82270dce1a8c22a844d069a214c1fd8d528dcf05541108579001e11341fd8e1a8d672a4c2bc46af960219e64ff89be8af315e43774671831a061457f8c7d15b515e60a981550af2088433887bd044e1abc0168b45089a0ee41fd85af08aa19e436346af82a615e45b686af00220ad41c346af82a615e415083868ce315e436b815282fb2a9c568817d135d179e4b1821b132115e60a9844d14a20e1a226c1550442106a0aac57902a9091e7178b3282ab086412381530b72138420d83fb097a27540aa844d005a35041528d22889b054c270841b0d5d0a2646a867104dd091e1448153089a179c123875d070d091e1fd82468bcf1acc37343fb87f6179a373c2890d5e054a0aac15504310a26226841a82ab1b9c0aa41b189ba1eec144415582a605940aa8163036213743dd8289070e0a846914289918607e41fd835483f3179c3798465167506c6270841a82ab06c40a981631a4609ec0aa81ff03f105560a9815d02c6348c13d8b45051205542d88cf88513230c1db8ba9065e16bc5ca826e83f307e40ae8163168a17644558215184e31f41448330836306c4373cb330dda19020d8c1b10d6730bc46f86b2836306c40b1815d0dcd055620d85b702aa09a43958b950236221454481ba8dcf054c220838702aa115420d8e3a8d67381410a43fb8dce0fea357cb4f077506c6614815303fe06c41c3845505ae0d62295c52b095a12bc584452b957e12ac56444198f76354a1ebc7bd1a6d0bae3de8d5284bb1ae435a86bb0d5e15dc4e5419580de32720aac2210b6e09ba0a9c19502aa054c32a83d71526))) (q (ReplayFast.packedGroup 6 0x37fc0dc41fd8ade15c437f41f9961e26ac1808b1e83c3046434141df8ade19920aac99502a9066e4d582f5162505562328d5f1639051622f880e82731e5c21a41338266143c286850b0ee104ce099878d0a2a1f7a099c5110a261dd2047c81108be202203dc81308be202a038c55d0ad231ba030c5770b11014e4e38216805f28840178c0900c200bc02980710b722fdc0ff8b330c8203d449a813303c2092a038c02f00a602dc038808f00f502de10c81631a45023e030813500a6003c1c38b67071e01dc0cd407b805e099a038c05300c201c42d7826511a60e1a038ce07070d014e030802f00a601c403d8a4f019901ee01781f900e30184017807100f616e4134826f026a15041248ad70a9901ee0178215041e15742b48061005e014c03d8a4f0f8e0e1c22c836b071e328c0a24071805e0854017806103be01c47138d770052023c03a85670aba15a44e4807b00a602f465f8a4f083a33f43e3408f8b72196c25f84d680f70184017886280e300bc10c4061805e074c0178061149e014a030c061011e01c4017807b184901c6038808f03fe01840aa80b70d2a270c71340b7805e02da038c08f03fe07ec2dc8155027200bc029858105c6196c428821500e215a4135841d11fe0faa047c15500c200bc0fe88c106d611a4358838f0b5a16bc047835883fb07f40aa802f00a60b8c651826683fb1c240aac139005e014c3e282148273018401787d081ab1d241d48890816f084c4aa820d18f90186030838681572d7462b85b1140101c6094841d1b550186030820111aa04e403088d50b7200bc033826a80c316e401782888097040c0828271179e0b42017c04b00c200bc110805300e210740558bdd0f7a089a055c56112ae0a8465a855f0aae0884066824704b20df42684071975e1ed425e404b80c2014c2cf85610aae012c00c8541177a0e22030c061005e088402980711842098c2bc851d08b213cc20e80f910ce02da038c061005e1164612807104c2381c0ef4071805e018422c822100a601c40aa841d01560e6c65a8583139219141e881fd06ae0d1c06a41fd805e01845ac82630af10556038822100c200bc22c8c250f7a014c5d787b5160226fc2c1821b13f101c61108061005e116461287bd00a601c420e87b5137e2c040aa81fd0dde0e941a9836b04b7328c61541fd8b0611645ac82631c8205d45fe41558f7a19e205bc7bf093d01860178061070e08840664061805e018411c8dc1016d03564498798816f014c1c388d50b722fdc68f86771516037c07f84630cd9018601780610442014c20e80718736255a030c387005e055405b402f8442014c0308257005e15842ab859f0032012c038833f181501c65cd84ff001a2e32025ccb3001a0cc2017c06100e2012c01740ab883a1f3c10b404b869a1972017c07100c209841108053005e270c36a87b31c06107424187bf0d2a36fc655402f80e20184130825f044200bc0ff85210f7a20f420e87b516562a1c4df80830036097c5438257163e041c0fe81ff033a0cd41c780ab0c760d6c507804b167900be017807100c2098411080d503bf33ec54a40d593aa1072017c06100e20974029802f114a272461482211a2a077c038806104c2097c11087bd0a3203545d387b501ba1aca0efc8a50c761ed412d40b7874a1bba017c07100c2095c130825f0442014c10b8a930aba077c377873f06d600bc055c35306a2214a017c20f0ad2229401780b701561eec14688be84bb0d0c1a0885284b72ce43a18aea80e3096c3b5806104b601c41308221071624f4073841c84b70184038825b05760ed412e425b80c20bac110807100c2096c614825f13920e2c42285471006107446a88ab01b21bbc06986bc84b70184175806101360e2c02f88450a8e200c3b4886d042d01c612d826d00c2014c6f9825d0b6235e4108816902c20a5c234806100a616c46bc81650716151c0b0809b04be08846b8876907d223ec43386ef00e2342418182f90db109b6030826d04b63504175c1ff070d096e13680610136014c4528c2904be08843a287b50eb60e1c6b883a503fe0fa4433825a84db018402982170aba09b40ef42b781361f72136c09b0eb50976422838684b713b4392874116fa2222072c7470e4e351c3a5407192960394375406180e20184113825b04b2006418d85df044e1bbc1798a8b08dd096e23085a704da2ee40c183c880c30184220825a843700b4233406184b6098c12c806100e2088428c889b13aa1cac1c1834b083a1ed433e8b770dde086c175830115ee060456a421b963e2b7410d8a4c84b7018403882110442014c12d816902c214745ee82b713860a5c20e87b5074e314c12e8d5305d61f0c17d869516610bae4cd8183131909762dc83e704d9096e038822104b609b4030825d181600b420e82a10b5a37cc175815d002202740dd8c7f075a0cd44ad894f105e24ba1ebc5e7135d0bae0ba815284bb088412d826d0b721ef403080710422056402989ef0f6a1bbc5198a8704ba038c0768a5f141e219c0148d53194a051c62980d704fa12e44b5425b84b6018411082eb18161b1420e42eb80e22ee412d80610422088402989ef0f6a0f5c1d389c90a420bac1f3c54d07060df40f4821d186201e21ebc22100c2014c03889ef0f6a2ee4175825b0a32226c5d3835101ba34221d2c9b3164e) (q (ReplayFast.packedGroup 6 0x8440b7802d18a602ac017822302a605745a2835310560e1a0a9c02f040a2f346f98152848f02ac37783eb02de2f3412382bd02ee0fdc20a88be86a716441ac416f82de0d4c20a43eb89e2137c275881487530ea45914353805e088c0b78593048e314c4e38387107a0d4c6ce8152858b2b3c4d681851645091e10b87cf070d05be017822302de271c0bd829307ee091a15cc097041105ee1dd83bf0ab616bc2ca416f805e088c364817b042e15742ca85ad07ee0ae40e5816f007d0ae6121815f03f326540fc417b8d9200bc10283f7042e3194510817a82bf090c19e8b1f154a062c4d540ab805e088c1f5815f0a2e02ac6d78d3d0ed60b1422b8b9f0cee23546258267972e19b2055c02f04460fac0558591082a0ed413382a505720acc1d9856b112a330c46a80c31ada218405740ab805e088c0af80ab07d5054e09d81528157145c16285b5116e16542ae855b15160d2c0558b9f08b6235406b8d6d087102ae05588af07f5057e0af8613070d057e0af83eb005e19dc1c38c2b07fb2e5c65143f9923a085c250855d19e5057e0af83eb07f2059428f8a931be6321a1fcc3eb10422f3401782230dae0fe40b48161093a084424d83f7048e0e1c1a585b30b1e38446b68b5b1abe2cba123c2430a5e091a16bc2d714050fe601783eb0dae08145e682bd02ee13221f5c3f907d50fee46a80c301b602ba0afc15f0829034e0698a0304d1057e0af838687f3128c0b08169082a039c5b443eb805e088c1f585b511622cd21f5c4a3138e00bc1f583f59ba6090c1fa43eb8a5e00bc251816902c22efc361824307d50fd64ca819a87d70cf41fb8b2081931ba435580c9045b1b4c11686aa87cf2afc1b18ac4818b031427682f113cd022e04587648757167c228849284cb045c640426389a620920efc8b50aa619420b1c4430ffd04e66b282b5077d04d61ce81388267110c3c1407580e601d429b40df844602da06ac18f00ab13a402a85b9005e077c2c2826307e6099422b8805115e03541dc8c7301be15843ac40d58b7214641538c0480ab015406a813302c605740ac81df04ca115c5a28b69051615dc47b85890d0e198c09a849884cb0f9c131c05501aa05642c686870cc62fb209ac5110fd104ce02a80d502b2123c099888c80ab077c1d5802f11ae04d402a826304ca2f1c5b3801f18fe25a202ac0570a42116470389d118ce006402a8037044d0f9e20187068757018434386d10cc6379a07cc45901f22b8c61341df83be063a1c5cb1709662b420efc48f03be0e2c6a241df8aee077c2c486870cc623d45f6828b02b20f9c28283ab0b4614142c486870ade369435e43e788aa31ea1d5caf10886340c3a9438b805e0e040efc4e903be0e2c119874c83bf09c40ac850503bd0e2e274838a83bf337c0ef438b84e2056423f8577185909c62c280d51ac50156004805481ab03bc01780d5100a09c41d540d581ca15b466f80d50aee1624343838b0fd21d343f18da48717039438c85110ada15dc2c4838b0d0d0eae072871881ab0354549893f03fe16e428d8dd50a990e2e69886bc83bf077c57840d581de161406a82710fae0394665856d0f1e38ac2c686890b7d0356017880501a90d6e49483aa8593115c0028798847b006412b81d282df024c0df40eb8f420cf416489a481cb03941c580ea81cb03941c58d1281cb0e2c68680e502de24741ad823d01ca05bc07787d719ea32641e8c79f066238921c5c18f005e0ac414f8d68847b38e4198870081cb161406a818f09b600ba06ac0d501de0e2c665842a81ab0354072818f005e0e2c3a28a9302a215dc67b823c871708c41198732847b2bc47108cfe81cb03540c788a7005d035639080d50716332c11e84e90df21d142bb8cff0e52193c072423d8aee1c0c11e83f919fd0e2e10b80d51ac600bc15588ab0715035610b818f005e0d0c3a780d50ace083c106802f16c212942d88be0875326040c5817f131d0e2e2bb838b0e0624e4368438b8aee332c1c5843f1a8e1d821c5caf119fe13a46a74383830a2ad212ec28f0f3200a412e437d88861e021acc66f06b10d6e28e84a0846f08dc4fb435982961232147c28f1a0d0b4622284430ed9037e22b82d106b21e6402e806d01be384a02ec05d02ae0d6a105c02904150d6e0148c7686b327245b642d1805e05bc22b833308160b421abc16f0d220ccc27982111c610d1e4bd821686871de43b943418ace2782072c23301c905ee4d1821102f50cc649386290c6d0bd61ca83f510b90bae0bb8c531bc108b6097822c82bf0ff40af40458f0e01143ec42e381360e2206accf50e8a1bf42ba80ef0b0e1a343298cff01aa1cbc292848109690b460b0816916d22d14156884885131e641448d1e845f08bc119873885431ad438a8b510e150a5e2b7868a818b27946e880c48527374c1d241df8a9e077a146c44313bd0a26015825c84e31bec149870684df08bc2248cd684db3174449426b877222842ad8d4a84c31bcc1304269899609a44d382fb161909a618082f3135109865168a7b14b2199c4d6419b84d209840cd4269961a269c17c8b0e84cf0ae427d426185fe0bc44d44137826e328a0aac24302a909763cc805d00da037a125c4430429092625684ab1595091e19e86c31641086e2cf8a28843300240078b5b065d08563fd87fc84271ff428787828403) (ReplayFast.packedGroup 6 0x13940d340df81be04cc3b5829b0fb601540b1429b85360b4415f87d701be16dc146877b0b3e30843be82c906fa149426685a10c6e198469442d181be278c11080de85371f5c06f83ab0fe5037e3eb81330a420ba414680df05a216ea06fc7f30b3e04cc21d8bf7051a04cc17480df0a960e045b38bc7138e1ed420e8c7f1aa5037e1a5876b01be110c3fb40df86961f5429884d309d62094377829b01bd0d2e3b580d50fb50ba609982e90ed61f6c4ee87d705c2139414685a10b46110c67182510c36198c23f849502b21cea19ec4c3098e0de45ed4329823a320218fc4430fe90ba62da82c908763034168c59f0fe50b26146877b10720b4215fc4430efd012e025831e82cf059c01742bd8bda00ba15dc33f070d02460488a46802b005400e8960857310c46d642a186da35f2057c5650ace02ba149c57308fa3302113c41f08c900f621684648067002401e803305260024006800f063624a42ef846f05e6089a149c289003100ce004803d001e00cc3e5855f0aae089c14988eb0b82130c627429398fa05cc23081e70a761702019c009007a074c004803d001e0a4c15083c90b3e157c2ab82b917e632145f78033048a0f2c5cd85df067a131c25781ff03261d9a15cc293001200f472342a18b4e16a463e8cad02e50a4e004803d044d0a260178242850700bc0c7426d8a1e14fa135c4830afa33bc33e807703ce0b9464b426982ca0392130c5b50072165a12ec13b08ae0e841ce879884731bc401a422d93422aec0c28b06844725bc0c28a64841f0b5c0cd42098412083c4dc81831315083e0c68ad884132bf44cc8185156507e606b8af883372adc0cd818d030a2ac20cdc997030626220c4c35d1831061e1f683e907462e620b7ca69030629920afc5ad040a014c47881bc82ab115c4578bad14620e841444145828a201a0a6c695074904e61218018826b0f8c1ef814a81f315fc2cd40eb979218ac1e6836312ea250a060c0c101860014036803681bb035c57f40c98156032435f40d795f628fc1e18a3a80a701cc02940c983ea07c436640ab83e63072048ca451491014e0368208807300bc11180530afa00e42af82430032176464984c706ea079c6f1887c807300bc11180530afa032404883570906035c1088155015615ac2d78ca5089600e206bc0d707f1024601782230192014c04880dd0afa0844075802d027205ac0ba814d015503ae4ab817b0aca164c0aa40dd842e31dc4e98b6d041a2e4c13c8c5900221764449802b05910246017822300a615f4048821111de271c20a80eb0ddd0246017822300a615f410b85690ace2e4c048827919de04d41724091819200bc048841501b903160628aa715ea061c4d740c5818a265c0c58a9a81bb090c1fb81f902bd0326017822300a615f4064859301f205542b28483091203740b7802d057e393c350416f805e088c02980c90b2603e40aa85651b9e03720aac2110afa1e8c05586db0cfa01dc1cc40f981ba00bc11180c900a615f410b85690ace2e4c07c8279110233bc09ac077170503e60738c7a81bb105406440d78afa128c71f82bd02e6079c03b8881192d0326017822300a615f406482110b2a16bc06b826b02f60ee40a3802d0db60e8437b40d7805e088c029857d0b2a16b40648211138e037406b88ef01d7365c1d240dd842215f46cb865881af0fdc01780d6819300bc11180530afa16542d782170ad2083c5c983b90bb20fdc13040c5831206344be40ab8ad60a0c677405d80ee1712029c02f00ba158c029824300320c6c12280eb0bbd01760178223015603e42da805d018a34f4064857b08ae35044e488ab04b9032620a80f900ba00bc11180c51a7a02ac15d89c7052601744e38c53005e0cf412183f713562b340c28b1e818b017410880f9015600bc11180c50b220324016866f1066271415f40c9938e00bc20a88ab04d22d0c06440c580ba08444e3802f044603e405580c5104204d44e288af1b821a8c06e88e102de04ec5c582431be6357c150899509d62c8a09accd505760ca41fb8154818b01744e3802f044603e409a89c5115e0eec5e083a105d204ec06e816f1c9603141218a03033505be19e824302dd04d602e89c7005e0fdc1fa80d782760cf45a1824304590176017822301f216d4055823901ae34f463b857b08ae2db4351828908ae04d407f805d0056195c1ad4135972e31ac13640d7944208e4017822301f202ac15c859106a60ed41d98d9b138a370446a80d7048604d4232834a86a700bc37782699ba6090c4ca8268857308e436488af005e088c07c85b501560ae4678882a85731a8c15c817704860d2e4ca8d5f07510ae63d88d70847300bc111823901f109861e78154847310540a9422d945629e44d58667045905be09d846504c1054e2da82170aba165207cc0ab005e088c0a980f9057204e411c816e82730844016815d0272164c2c88e07198d04e611c844d0272381c2c788328573054c05580f9005e0ae439d838684cb03fc13280fc857308e4017816f8cee0ff407f40f982a600bc0b789c70dde0a4c20a83871c2230ec07c4247990201cc15c416f98ee02440b783f7082a0d520b7c09118ee00bc0afc3f7082a057a048c1cb007e11ec10b806d0122114c2004153815600bc111816f048e00b410881530576119c41985210b1e0d2c4654153848e)))) (q (q (ReplayFast.packedGroup 6 0x2de4a183cd016b17ec3198834814b0294630406b8752009e01389fb032e008c05b806b157a0d24184827a80d7069407080b705020dc40788a57016a2b140878a230142009c4fd8ac30d3a17ac03580cf083e0d1419541a5804e27ec0cb80230136069205bc02713f6065c011809b016e06961a2805a816f02d45628ac3157e288c0788a570142009c4fd80e106ae02dc55e4197816a2b1401389fb15860c6c04d88e7130e07a40428083155e298c1b483450792082c55f82f9032e03d4422838c832f0f0c5118df304e22af41d782bf124102d601389fb068a02d40048d18816b069455e8373144603c452b80a1004e27ec561809b00b6038434e85eb00d602d4531832f0fe2107c067810b032e28da05aca23158603c452b80a10d3a17bc05a812706b5069601380b713f503c601389fb01360da41a280f101c2043602d8009065903c60d2842f115e239c04d802713f603c4562834506d22b0c18d8a23021a022402f8df31992261c0f48abd04e202141d78751155e303448b410d804e27ec0788ac5021a2b0a0d2c02713f603c45628ac314da0436079847314c503c61a284310246303c15c4027804e298c1f18ac501e2009c53183e3158a288c0768ac306b6049c05a85ef06e902d630381a4804f2b0c5118027130e01f405a8abf05f227341398a5701d20cec0868363157909ce0138987158602d455f82f9139a175431785d10c4a173c315831b079e2b14511843116ca2dfc55e83c1075e09cc5e582cf08120a641b284cf052502d618d8027079e2b144c38ac3016a03c64ac8a56816b01f451180e906760e8455e4027804e00fe186803e804f0e6455f8ac301e2009c51b82f10169009e5618a230136046401d8005004e02fc55e88a50dc903c655f8ac314460bbc1bc8abd158e0ebc05a8a3701e22b14490862d17aa2fe44338a5681e3273c5bc8b7b146203bc38240b5957e09cc51183af025a0074472809f078e0fac0788bcb00d202d2078c3af003a18b43128bd5052a1a74222833901e211e21f5cd99172224821f1c47315850f3e4c3807d03d10f2604d834507920c34563898707970214557820b12a10f261a28371071107ee22e837101360c2c2ec83ab0bea2d5c1e481fb14c60df61be838883f70c2c1b881171b3e1f9c1a28ca313f6020455781fb18750f2614083710616244c2ec433f86160c340f4c1e91581092e5118119023e092c53141e99586288c4c3801701360da40f4838905de00d42e7862b15162b0c55e8921197a2afa0f4ca23002e0cd41a2833f13f62af417f803505c2173c07080e91792295c6cc81e8878b24c401a427b84f6306c1f743ab94460f041ee8df9146d02de04d834904f602dc0ab43a986220e841b4833f006219b453143a59446026c04f8113116622f40e085f518f22d5c60a8a6287430cfc04d87dc821b288c07480a10b9e17440358b57021a033a0d0ca2314ae03a44c3807d0142026c55e833b15861f3450c89cd0b9e17440358b57021a033c20f8cd8821b288c074809b021e04345628abb06e62dc448181a08643026c3ad8d711b150486511809f01da007434f8d8480630da404d80310742261a018c321157e288c01883a50b9e175431586090242038407689fb14da37cc2188a19158a03ac0f4c871146d04861b4809b07522af41c68ac70f822b242a3816303d22abc603835902410ea61b4809b06220e221d2c0831446005c55f803507470bec56343219446295c05080e302060e8c4c3801701060c8430386050ba617fc01a80cf06c62862190cabf0746261c0418a23002e295c07183f306d20c6c04d838905de0c4401a8883157a173c2e983210c562f240d280a3106a28dc09383e687470da404d83a1862e0e221baca2301c6028456183750d3a261c1ccc37915790df65118335068a30544fd41a58136301c1b481a5155e23c40ed8614834b288c05081030c02033c20f809b180e07a456481a517362afa0d2c10306ca06920f4c1dd03d22abc1ac8aba86f309ec0138313183d0dd6511835b010611cc19d8ac5157a364c5b28abf083e0be4441435b8206288c0508a3706b6261c04186750676180455e80cf06c7107c5b2435b946e288c0508bb7157a1a742f58bc91bae028c55f83c116bd0d66043889686af2484692869c86ab108c5c243538caa27ea00dc01b1c1904860908aba869737cc4fd431f976e261a0d0caad03422aba174cbb715790b864e6807d109d08fe00d8abf01060414626893710ea173c2958621142e08fc55d42d1930e27344b48955185227ea165c36d167d00063158bc90596000405d42c987820f14172837715890afe321840885370be41e3828d92622732136cac3062e00fe04d803e8497220c52b422b979a2af20f8ca5709fa28da0d3c09f0cfd064e1818ac682c704240838105158a2aec51b83d9142d056e1ec8a36813702544c3809b12122aba06fc4871691015602a80df032607c42e6405580aa0b82099c5b5128901563eb813300aa056c3ed8ca9005d056e0ad813300aa1f6a0adc43b0fe6167c62089dd0fe610ec2cf8c41049604cc06f84ef04da19ec344858d140a1c02099c1630fae088414689e305d610ec3f9859f11a2147415e88c71a7a037c2d085a3032604cc18f847f0a5e092c5218c13045504ce06f813308761fcc2cf88d10a3a1f6a099c1f302b6) (q (ReplayFast.packedGroup 6 0x2b04006835f05de00d42e7862b106a2afc18583e2810f0034043831707c5021e02c8a37001a11740138a23010e02740508a57023e24444388405017d021e02c8a3700c62abc0438aad039e18ec564408780b228dc0318aaf0382006c55e800d004e2b04511863b1592075455d812510aa2afc0438357158621cc4fd8337158e305443c87c0810f288c07080ed10de27ea031c09b038e072455d821d1591016600d8abd144600346c28041130e04844fd86551446027c0138ac106be0bbc18680b7157d01062fc85d500ca006c0748abc803700340848a23003601641778087146e027c0318d850bea300c5ea860700820704032847302622b0c1268bb7130e005c05981ef075a2abc20e8c950a961672020c00d010e28dc0318a23013e0164177802715820d7c08488b31846020c5578041130d018e1e083cd00c5021e02c8bb7130e2b1c034c30305f62b0c55f83dd185d018e6178abe80b3018c52b8059023e0c7c0138ac1001a288c04d8017010600d42e7862b03ca070403c836f06d62b2455f85271b9101660068a23146e2edc4c38017010600d42e78bc901d60162031c00d004e2b04511842311060c7a02ccd85157e00ee1e08c2e8037288c07080ed069500360138ac114462b140318ac300360d7455f803b001a261c00b8e0d0b9e2f2402c8abd060a20b413c8a370592361202cc063004e2b0400d803b1586288c0068987002e38342e88625075e09d418e8294801b2b1403180271582006c1ae8abf061a2edc55e8059024e0f94414800d017d01665118ac3075e009c5608a37013e195405289fa80772b0c0c98987176e00ec55e401b80c62b0c00d8193130e0ba40318ac3003600ee17e8ac68037006c56480691576041c0318ac3158a288c04d803b130e005c0418e0d020617442ea81c7039a2d5c3048aaf18b602d409189fb14ae06ac071833b0cee2af201dc01b159201a455d806315862b140138ac11446026c02c803b038e07345578c5b0476048c5468a570142038c5db8ac7157a124413a869d0532185c2f84059958a0dec0318ac3025a288c03f808713f62abc01181110a8e06cc0918ac70d262edc54684a70caa2af448b849111f20ebc37f403b958a006c564837b00d22aec08380631586288c04d8c1917d617a4310862716ae171c30180b513f6008c05c80e101c6016c02c8a57066a0674091807903ba2abc12781f70a7200ec2f08313157e364455e40b9820e2fac5ab86210c0602d44fd8c190c4e0d64557863b06262b1c0678abc816b041c51180ed10ee0d64098819d155e0934423401b80d22aec0838a2303aa006c55e80b513f6007403f80b902060c7a05cca23016a27ec076807f00362af40348abb03aa041c0318ac3158a0bbc05c898705f2306455f8675105a28da05cc2ef003608aa05ac01b157a018c56180b9016a026c17c8abf069e1f7205cc069157607540838a230172261c00b808302072f1470640b980362af4562809b06da0d3c1898388814b0cdc417401b804e2b040318ac300d22aec08381d50036261c51180b9014a27ec078c07f066e37d45f540b980c62b0c0348abb020e075400d898714460ebc1458ac5017201fc04389fb155e008c0d98ac7019e188c31587c1157e0c342e18977151a129c1df87ae819f009c560827514460ebc0108299052a124419a820b151902e60138ac1020e075400d898704ea288c1d7802118320d843138603052a0cd419b89fb004602240708359155e241c27c8aac80370bfc0418bc5003501ae0508a5680d32b14094809b06da23a45568027158220c44f9406380d22b140318abf00d603c455e406b958a01a40318abf062a0e8c4c34069958a01ac034807f0106191c4fd406986da009c5608063157e0d7413b806b00d202e43028a230136033c5f581c100f20a840918abb14ae090462140cf820604140f840b98c6a009c560809b06da0e2419a8227064d01a60318abf004e2b040348a2280d7018c55f80271582288c177831100d601a61e083d91b2a01a451b406b85de009c5608063157e0d74511809b157a0db418b8987158e020c43a89370a56173c0b18621038201e4091812714ae28dc071823e80c7026c0184043886e1192018c3d506ee0c2c1c4838f05ca236423284510fde04cc2094027804e00c418580b91bca2b12018c06313f6010c5318a2301da01ac55e8021004e00c419a84bb130e286417040b98086298c1b4802701360c2c06783ab0bea2d5c1be40b5930e0296177865480c70d14031406997223612031c04314c6009c4bc8030808701ac55e80270136239c02189fb06d20d143f3866d071a2afc18b8987158e01a40e080b5159214ac3e0836510ea018c05240b5868a0da42a285431aae0432052c987182e0f2c60c4069804e0da402189fb068a19b417787e7157e01ac55e8a230136068c6cf80b9158a0f9c52b8a37079a028405a89428087009c25d80a5008601ac55e8027130e01f403483d5158a0eac2fc85d501d324dc5634069930e0f040358abd004e288c55f8a190472173c3158bc9106a01a41f388bd02b5029603580270976029417785d914310296013806b1446029452b80e90976261c55e802105c20cd40d040a580d62af451180a5146e027c5128ac5019e2afc1f38943079a17ec319883501e30bcc56340cf804e0c6c2ec81fb067d) (ReplayFast.packedGroup 6 0x2c0204ecc45036d026e15681b102d202260b08b6901ce2efa043c56f0b4902162dc857a810724ec27289d68103020426984d90e2d020638a84e50e3501f60e58bc3037d01b61a6838680d700cc3c540699c12377a032c40d082200e2031c6a7025e1afa00dc15d037d004628b8ce50022006a02fcc4517c901665a2882a809f184417340498b3e00cc54b4041976216bc391403784220f4a00dc5170082339401b82a5003501162d7846b1b61010668789c304d500fe283892280770a7c5b7403784d62f9201ac0450ea900c64ce8b02805b31fc5dc81b880572c6c52589af141a2c5c14d8b1e804f157c49e40258f5604bc3af402185d6000200dcb6f17ca196401686a480230c1c32c400d881e032c2bf85a7001a004400283a71b52029c2b5821709361cc2008c00d0afe103c06585ad0022006c4b58187059a127a00dc0cb0b5a004400d8025006e01b405e401b894e12841588894802300342078d3b0afe032c2d685a700220c6415882a906da0e340c38b61112a0f840a584a0802300342078319053e032c2d68cab0035003620780cb0b5e15fc0068011153e219c467401b96ba1282008c011019616dc4ca40119a76103c06585ad05ba2e6c006857f119216dc121801b0ed6004410283090f92066a00dc13b048614bc02a801b0e6e275c45d8a7714fe13d412986de8037090c29785030036085448785250ae222744fb87a6803704ec23a8a7e802316bc2d685b7093e18fc5c0400d801a05a40068165019616b469d840f01f215fc2db85a705aa0f7c0068bdf093e159c09a83e505ba0b646cd8199003634cc00880af15de2564294805f0486081429781eb00f20254010402382de29f2010c13b041d006e09180af0021003606585ad060a129a001c06f03ba37da000c0010036000c1828abc8007006c1778003130e00040068a6311ce0dac563818b151a00842e889cd05a227ec4b4802911c6215a010ca2300422b0c1d78003130e009c56082750036005c1778ac703162a340068a63013618945ea8295066a0cdc4fd8cc901c203cc035869c8043006c185800080371bbc00d8abd000602944c3401b800200ec00189870002003453180271582288c04d8ac706d630bc00d8a37004227ec03e802306062b0c01887e7158a0cd41af811307560e942fa8a570bfe0d52011ca23013e000c4c389cd0b9e2f2405d8df102262aec562883b12d100861a7875a80372b1c001898700d21bba001c03f0003000400681e114c5000655f8a37003600041e3826c8003006c0008a23146e027c0138ac1157e09dc0068a630046365401085f50c6a2d5c4a6841f00562b142118a57006a038407989fb003a0124040804f00062abc0ce8143032223ec5564035801a298c08b82ef15560362015cabf004e2b0413b835d146e000401182d3004217d431a894d083e2d5c254800d14c6026c08e802b18b62ab401a8041157608a43088a5680830dec4004035801a298c08e809b18b62ab401a8a570452295455d403581c200345318a2301e6260c4fd8aaf003a0204024402b957e009c560827706ba28dc000802305a600842fa8635090225346ca801b1592284425884f50056295c2108425001a298c04d803506da2dc201ac8e50aaa2aea015c027158200345318635129a107c177809b1b6e2822010cabf146e288c04f8943014637c45628a571576026c41880270041008e511809f004e026c31885f91286028c6f88ac514ae2aec4188021910e284200dca37157e009c5608a23130e005c00d802100463652010c98707462afa00dca37157e0f041e68ac5001a070c5314001944628dc04f802715822afc1ae800d14c60cd400d8abd066e27ec0008987143202dc562811d0596008441a80238c6218cc2fc85d7160a22f2000ca23013e009c560835d001a298c01180890be62e1c0708a571586042c17883c70d3a00042f5401b946e0cd455f809b003627ec0158987062635c45628113001a298c015898702822b0c1e38a23004e2b0445e85fb0c66365417b8ac68057009c560802b05362b0a015c02715820c4419083a30519006e51b8335004e2b0455f835d001a298c51188e71be619dc07980f514ae042c00d8aaf176e261c00b808500562b0c188866d070e0dbc60684c5158e03343dd402b85f20f1c01a80010b9d006e6f9802b0366215a006c00d0212009c5608a2300362af401080410142016417783170616261c55f8083006a174c0c440598082006c55e8027158200341af810900b227ec0318065130e30642e980e880cb01641a940638106191a02cc04100362af40138ac1001a0d7c08480f114450106006809b00b20f04020898700c6019450f8abe80cb00341e1826c80c70c3418b8abf07862b0a020c0650382288c00d8abd0042009c560800d06be010404e82ef006a173c0598abf10ea03ac51b8063010e2b1c55781110a5502ce1778a2301360c2c1b58ac31b3228dc0438078813b006c55e80a50036028402c83c1157a003404d809d157e0dac414838912ba105204eca230042019401a85cf0382009c560835f058e21d407584a9146e018c55785330a562b1a043c0271582047c6d0824a80b30194511801b157a00840138ac100b228dc0438987013a02840598abf14320f12059c3dd0f6e02961808ac681430f8c006409d9446006c55e8021004e))) (q (ReplayFast.packedGroup 6 0x15f415782b5070e01041304019803202e400c80eb09ca00fa00dc08b0095006606d828b003600fc0128087055e0a7418280cd00f200d400c8d6902b2036423f80d5052d00d606d8025055e0c143b980350db6085a01ac0db0036009418882af0ee6037c2458305019a37cc0438bb701c205d468584c50a8e08244a780a1006a0f0c70f8e0f1339038606d8025055e1dcc10b40df855e311a066c8050db61e72012c0e10037036c6c3802f01b6361c159884111aa03346878bb70036009433e892f0c760adc26240db81ca037c06d80cf055a00fa072c0e509a61c72072c0e500221c62072c0eb01ce0392075c2ad0dad039e04a82ad01cd03a6030808b0771039e27284d91031039640e84d310450386057803e81a70bec37740cf89be1bba057c4eb0ddd025627886ee8123138c377408f88a61c4a045c44f0e2502261998090800701cc0014069802201a203dc287043101e6223808880e3025425d8bc302a501465378a3514c212bc404402d8d2e033a00dc0991b8e033409e4019805e0e046c4801b03fe16e428d837f1002368c00c81010115006600c85b3035203d40f189348037059c01f847f03fe16e428d8d8907020e141bf85230a5a01e400d8051011e00640d4821d106201ec16e858100e20fa41f88565005a0b0203dc71300f6034c21380ae8037146c1c28d8903fe0e0400d403f807e207a01ac03f0069009601f802481bf00fc41240db807e098a06cc03f0fc1035601f822e81a700fc1cb407b807e01ea05dc03f0e4102e601f8826815f00fc3f54089807e1d7a042ca5b1646108c58d4061873a1c4a01fc0b9007e0a0c07282ad010a022201fc0b904d202e401f80610a060a0c07280af1b4e05440a3879a815f02e401f80ef050632a402a818f049a163464c868d0d1e08c411985c90cbe0d9c3bb406180c2015407780af0aee034a057c0b9007e120c141863919ee0154077866a80c300fc02a80b901de0a0c072816102a2369c2c686870c7a08c43ca878307fe1e2201fc05501de00fc03080bb015e1e4406a4061807e02e413480af00c20cc43ca406181de0182069cb4115e1018602a8060807f01540c780b901de034c28b81670b72036401f80618a1208c4335403f81de01543bb85070cd6120403086850c1e1a1c339856d1b4a1ccc10d8713007e089410f40d98f260154077850901ab389433540d380aa03bc2b680610d0e034c2fb826907a1034e1348cf4819f053437740bb84d202e606a8718815f0e04141408582d20392028c0190109012e2198712803f30e43894019803216a400f81bf039600642d4801f037231fc39a8460803f16a400c8c890096321c00f80071975012e02b81cb015e13dc2cf85570ac2012c5e781d31abe095c70e83f08097167c38988fd0025007e2d585a9190e21fc07d4019803216ac00f81cb01fd00660e9804b003201442d5825f0c9101462cf8cd90b56167c02b8b6719621e62025c5ab0b3e0674126825901fe095c5dc804b00a2015c0d68461038a16f4619883109ee1bd429c8cd90c1a0d7c23840af8b3e349c11e408f8b72023a051c00b1a2d024651889d3175a055422682ab0cd1023e28d821a811b05745494087919a1c8406a808f010e20dc2bb8a811a9e1d5c0468390811f1c3422a82a7077a0e4c1df83f3106e021c389808d0e422d1c343868f0c32197c21e842919da11da046c07b01aa0512043c2a7115501d608c80f680b715a4051404f85221bba022c3470d2d00ce30f8086804f04e40198bfb10f900462da8027070200bc008805b0a2e02343d9804e804f01d400880270b6a35b41b680cb008901d6008802700b616d428b80730252047427380748023009c28b80110bb60f5432c408d80e601d603a80ba809f2dac01340458b6a145c1c482e31085009e29e8026806f03645b14027808a016c1018c8d0b6a145c6408037094e339424f8c6d0476156424281490b2a2d7401385cb009e032c1c0830b0186023405780911b5e033c05c80d3011e0b12069c0d915a612bc59240cf8f4226944cf845f0e25024606d841f132a11d453a89eb14fe29dc53e8a7301b223ca027c517006e127c022805b022a16d467285590b2e009c2538203191a08ec64080cf05c600e4228845906a2013c06986ee806f011402d8203191a04546ed85b5006e1fb417140378b6a011402d8203191a04546ed803708d2032c18880c3132a024438840378b6a145c00885db1a1e120c4a280370cb102e658c8b1501b2023a022c5170b6a15341b780450bb613742ca8559093e037c5db80e0808b145c2da84bb0a9a037c02280b9004e0c4401c8968804f16d428b8027093d02e628b85b5008a15341b7840f057a090c035893c808b145c2da854d01be12ec073840f057a10342bf859d099208440b480b919ca011205cc5ab0f7101161b78517093e200403a8b8f008a066c09f80b906a20b5a073c5170b6a153406f84bb06de00444b4822101c320044ca819a802300442ed405b82ca334a00dc7651baa001c02d801a81b309241c540cf9ba61a5416f89c305c502fe50689fd030a254a050c0a1165102ee666854c811b082c0468157094d02e62af838f1a7a107205bc02f07f902d613e848302d502ce33e8de8814f16dc3968ca6814b125c1d840a38f0a2d12032c5db00ca04ca050c0a10302063456e40a18706) (q (ReplayFast.packedGroup 6 0x5443b80ed034d008e0098095000606bc010801d00ce014c02e8041005611b4036822300f2023c09140038192014c02e82170ace2e4c0018854803b1dac04a401380760404053819b0046072c51080310056004c0218a2f1496283457a809f003a03b403f80ab0d01010e0cd81cb0076008c03c80f701fe023c01e8d5d15e6060c5674013819228841a18ca901b2017c00982db050a16b405d403b804200c638f871d009613640b88ab8805f00846328c53042d009600087068037000402a400b8086289a000c01b0072000405c800b07710006000855b00b2034a000c5af00d60efc03282af016601340358083003600940008087013616bc07483b9044e15a410b81750db6022404a802f0076044c018404d80ca16bc035804d055e023465c404d8b5e01ac1df403180a229aa000c06b00020dac02640018b5e169c000806b00b636cc0488007041a15ac01883be80c3025403c819f00c500c600d8061044e02cc04a806501360c2410b807d02ea3574018409180ca026c2d7806b077e0aac06f405b80ca021c2d78001016616b4035873d1b66024402d83b88123001c0ae820118fe0cf2022c0ef0a36146406d855d008a389c2a480c481172b4462a8c530189020e00583b90ab6036c043811680030344000407b84220002035c0830001015e49586d0807707e406e80d714790086000803b01ca046c07881250146020c064806b06162e4c04883810116015c03d851b0042151c5f840918076028c072811b00d60c2c0788125142a05cc29a848b01cd022e01d80a301ca046c035830b172612ec0454021861603240108c708117000409289150236085c65280858202066a035c0f100d602dc075812680f706d46ab406d9aba0b1202bc563023e01ec3c5403b8192034c05180f1024a00ec2d780e1022e026402b8c7901f900ee06480d3007616bc08883b90cee046201dc0ad0192034c09880a30076038409282070122022c04281f300da13940808af4815b03240698131014600ec0708055025a02b43c182351916186c3fc82131b0502b609880a300aa04b408680c901a600ec0708d390ae201f412a403b8b5e169c2d680c917ca120c52e803b16ba02b414741318192034c2d380e119460654097c36f06d6008426240a18d72094405040f9811e03e2094c5b10245019e029806680db2ef403640ad815a2e9206cc0c917ad02ee18780d8809b002c00d82ed0d360e7c1db404b809a012a01ac04d006901c603880ba8033013400c4013809a004a013c04d004d004600880ba824f01341334125809a217a091c04d04c901a603480ba82432b7c05d411f809a04e2031c04d00c5003600680ba823b01340af4119809a097208bc04d1a550456026824680bb013402e40ab809a02aa029c04d00a5044e0268db4822305ec05d410f809a3332086c04d0ec5042e026889c821301344db4107809a24ea081c04d13490406026899481f7013462440f9981a02ea07acdbd017503ce0268ba081e301345cb40ef9a7602ea075cd3d0175039e64980ba81cb013461d40cb819602ea070c5db0175036e5d980ba81b32e2405d40d5881e02ea069c595017503462c780ba819b15fc05d40c98afa02ea05cc411017502ce2da80ba814f013412140a3809a04ea050c04d0d51025e02686e0812b01341024091809a1afa045c04d0f51021602687a48107164c05d407d809a032203cc04d010501d6026832880e7013404b8c9a80db013434c4065803600e202cc0bb0036104401cc0390001013629e80ba808728bc0c6895e808302540578716804302ec0bc8b830aca324a000c0bb09c2090c0108041016601640004021804237ac02681db008625a2026c243004301040268059017604cc010404d817601bc020804d0afa38242cb8b070b5a016400081d915da03240c6807d13410166583816d02fe060c1168aa104762bb2026c2a30041012e37081f50e3d010e05380ba808302ec2708994807f32a462984da805702ec207864c804b002c69683b8801702ec22b801b0116089c2d785950aba156c22a83bb042e2edc725800b06c630bc05d84dd0486009446d802a806b134c1ed402f81761374064402b932a0212012c9950055007e0398baa8037010405d40198d6e08dc36e4013997a04e2005c01900160044075400b8032004c06d857d0016006c03b836f192613142af8b828017006400585e3185d006e00c800b004a004c22b80db003630d470f80a3069e007c01a825a803f30d406880750681006e00c801301b615f45db84c1098e079c0b9800f1746053c0a3887d009a0c92009c0db003215f42b28cf1073616d461784c10b16131a005c00b0622006406d8adf0b5e0c142be888b010e282c48f8db31925002e00c800b06da004c1d983b5081a2a2c021401380160db400c80db0bb63844020846c801700640058041185d002e00c8bb70016007c009801b064611541a688d10275004e54580128037006c017803f0095002e00c864b0015006e00c864b0036002e017800a80372edc00f836300ca006c0698a830846294a00dc965084625c2005cc2f003200fc1c3813700da38440128c5f0036372c0058059176e012c41e859314e2034c4b6406592e6034c542401b807e384440b82bb1ada006a025c93b0122275a01fc01900ca036a01ac34d19d638b2012c01901b6) (ReplayFast.packedGroup 5 0xc038800b004a0014001800f00021c4400986fb05ea062c052400580121c62000c00b001200441f9800d0002029c00a80ef070200146298006802b029c00081010096265a000c0a702020002003c009003200441f9800d0e321c7426983d68003002c00b80ef00220fcc0068c55000225bc0928075014603cc036800680030024005801107e6005c06d800d000231544c4801512be03bc23989ad007a007c113810f12ce001c071827e802f00441f9800d18aa005a00cc00b0022029c080801900e625bc23989ad001e370a00cc00b0022029c1f9800d000603bc6dd8084802f1c740b8898900ce012c4c24011801600240088003012e03543888025072a1c641c0826f0df5004e1c0800a8023004400680a7020626aa008c009137e029c01a89aa8017025c1448019001601240808841002e0b8c1448a21018a19f40cd400b8032000c28c80270026040400880250016006c085801d020e042402780af03bd0076005801b0c39006638e8101019e0a2451081710115005e064812e80030004022400d801a048200ac00d1195004e0068b58801f032c006c0b30005002e000800307e60fdc06680da801300440014007825603e2002c001099205dc003800f058600b2001c0010012219c0538101000a002c001819b012a00740d78055022a03dc48d810b0d72028401986b48007002c00280a7020213240be801d00060202005c0010012029c43381010396288406080c701ee246c006810b0d72028435a80550065001663f8013000a002c0e5809c8017000400b80058026002407a80a7020201f448680a90016031403d8ca5028e030c05e80050169002e03e80130012029c433810101ea2434054802114d231fc0e58a210182311407b800d00c100260048c7f0202029c009800b039631140db80568017002400980a702020314122800b002a000400bc101014e004c062816503fa074433e807700de31fc00b8b670719005e00080550202042c2fb861b014208dc04b4015805219f4037814718a601ec4268175016a00fc01c400b8002002408080a700260154017800b002a01f451c890b132e29a4503809f020a005c03f80ed01622f642f78ded0bba011a00ac101014e004c062867d00ee01bc63f81bb0a420e32009c001020231fc0f6805d00a6025462a8c6d111e01a40de805503fa14046f68096801304040008013003a07f404a806700ba00540e58a2101f6024c5ce823b03ae077408e8009042e06f40e880bb152200dc0948018802b004c00e8067002a02041518ad0802b004c04a819d00ce008400181af017e008c5178a4b14fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23300 : (runProg 6 (evenMask 217) (s23300,get4 s23300 0) p23300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h74 h76 h84 h90 h91 h93 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u27 := (R (R (R (R (R Z4812 u12 12) u63 63) u76 76) u91 91) u127 127)
  have u29 := (R (R (R (R (R Z4825 u12 12) u63 63) u76 76) u93 93) u127 127)
  have u48 := (R (R (R (R (R Z4888 u12 12) u63 63) u76 76) u112 112) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s23300 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1228,Z6973,Z1228,Z1228⟩,(R u48 Z2253 48),Z3445⟩,⟨⟨(R u7 Z337 7),Z6172,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1698 65),(R Z7466 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3833⟩,⟨⟨Z705,Z6472,Z705,Z705⟩,⟨Z1834,(R Z7728 u116 116),Z1834,Z1834⟩,Z2772,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),Z6803,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u104 Z2068 104),(R u121 Z3058 121),Z5274⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1433 90),(R Z7096 u74 74),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2304,Z3620⟩,⟨⟨(R u1 Z392 1),Z6252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1743,(R Z7522 u28 28),Z1743,Z1743⟩,(R (R Z2608 u116 116) u122 122),Z3878⟩,⟨⟨(R u71 Z745 71),(R Z6568 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u53 Z1877 53),Z7793,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u126 Z2818 126),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1079,(R Z6839 u28 28),Z1079,Z1079⟩,(R u121 Z2119 121),(R u62 Z3191 62),(R (R Z5624 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6000,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u27 Z1558 27),(R Z7253 u28 28),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u62 Z2358 62),Z3719⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z6324,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1762,(R Z7591 u28 28),Z1762,Z1762⟩,(R Z2660 u116 116),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6672,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u104 Z1952 104),(R (R Z2904 u40 40) u64 64),Z5000⟩,⟨⟨Z1129,Z6880,Z1129,Z1129⟩,Z2189,Z3320,(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6068,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1650,Z7412,Z1650,Z1650⟩,(R Z2427 u63 63),Z3763⟩,⟨⟨Z652,Z6404,Z652,Z652⟩,⟨Z1805,Z7631,Z1805,Z1805⟩,Z2677,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u90 Z899 90),(R (R Z6746 u74 74) u116 116),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u7 Z1993 7),(R u121 Z2959 121),Z5242⟩,⟨⟨(R u71 Z1169 71),(R Z6900 u74 74),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2228,Z3382,Z5741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5810 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1233 u84 84),Z6988,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R Z2266 u12 12),Z3472⟩,⟨⟨(R u71 Z361 71),Z6188,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1706,(R Z7486 u116 116),Z1706,Z1706⟩,(R u121 Z2547 121),Z3860⟩,⟨⟨(R u7 Z714 7),Z6492,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1848,(R Z7753 u28 28),Z1848,Z1848⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R u20 Z983 20),Z6809,(R u20 Z983 20),(R u20 Z983 20)⟩,(R (R u104 Z2078 104) u112 112),(R (R Z3093 u28 28) u64 64),(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5902,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1461 29),(R (R Z7126 u74 74) u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2318 u61 61),Z3641⟩,⟨⟨(R u65 Z428 65),Z6268,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1750,Z7561,Z1750,Z1750⟩,Z2613,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z6588,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R Z7801 u116 116),Z1902,Z1902⟩,(R Z2850 u63 63),Z4927⟩,⟨⟨Z1103,Z6849,Z1103,Z1103⟩,(R u121 Z2126 121),(R u126 Z3197 126),(R (R Z5651 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6020,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1604 u91 91) u127 127),Z7262,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u62 Z2365 62),Z3735⟩,⟨⟨(R u29 Z609 29),Z6348,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1773,(R Z7596 u28 28),Z1773,Z1773⟩,(R Z2664 u116 116),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z6713 u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1957,(R u104 Z2920 104),Z5009⟩,⟨⟨(R u7 Z1139 7),(R Z6887 u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2200,Z3335,Z5705⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6092,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1654 u94 94),Z7435,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2450 u112 112) u127 127),Z3782⟩,⟨⟨Z657,Z6416,Z657,Z657⟩,⟨(R Z1815 u67 67),(R Z7671 u116 116),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u20 Z2681 20),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u90 Z910 90),Z6780,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u104 (R u71 Z2007 71) 104),(R u121 Z2963 121),Z5255⟩,⟨⟨(R u71 Z1175 71),Z6928,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2237,Z3388,(R (R Z5751 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5831 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u90 Z1316 90),(R Z7059 u74 74),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2282,Z3589⟩,⟨⟨(R u71 Z365 71),Z6212,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1726,Z7498,Z1726,Z1726⟩,Z2576,Z3864⟩,⟨⟨(R u7 Z722 7),Z6508,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1855 104),(R Z7774 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u62 Z2789 62),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u53 Z1030 53),(R Z6816 u116 116),(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R (R u104 Z2082 104) u112 112),Z3107,Z5304⟩⟩,⟨⟨⟨Z141,Z5968,Z141,Z141⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7150 u74 74) u116 116),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2336,Z3647⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6292,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1754,Z7579,Z1754,Z1754⟩,Z2630,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z6604,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7828 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z2873 u117 117) u127 127),Z4934⟩,⟨⟨Z1115,Z6856,Z1115,Z1115⟩,Z2157,(R u126 Z3207 126),Z5670⟩⟩,⟨⟨⟨Z287,Z6036,Z287,Z287⟩,⟨(R (R Z1628 u28 28) u64 64),Z7299,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u126 Z2382 126),Z3753⟩,⟨⟨Z626,(R Z6364 u28 28),Z626,Z626⟩,⟨(R Z1790 u3 3),(R Z7603 u116 116),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2669,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6720,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 Z1965 104),(R u57 Z2940 57),Z5019⟩,⟨⟨(R u7 Z1146 7),(R (R Z6891 u28 28) u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2216,Z3352,Z5712⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6112 u74 74),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1659,(R Z7446 u28 28),Z1659,Z1659⟩,(R u48 Z2458 48),Z3789⟩,⟨⟨Z669,Z6440,Z669,Z669⟩,⟨Z1820,(R (R Z7695 u28 28) u116 116),Z1820,Z1820⟩,(R u20 Z2685 20),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z6787,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u71 Z2016 71),(R u62 (R u57 Z2971 57) 62),Z5262⟩,⟨⟨(R u20 Z1193 20),Z6942,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2241,Z3420,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5856 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z7073 u74 74),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,(R Z2292 u76 76),Z3614⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z6236,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1736,(R Z7510 u116 116),Z1736,Z1736⟩,Z2586,Z3874⟩,⟨⟨(R u71 Z736 71),Z6532,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1868 u116 116),Z7781,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z2812 126),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6832,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u57 Z2095 57),(R Z3120 u122 122),(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5984,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u62 Z1520 62),Z7239,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2347,Z3674⟩,⟨⟨Z493,Z6308,Z493,Z493⟩,⟨Z1758,(R Z7586 u116 116),Z1758,Z1758⟩,Z2655,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6652,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1943,(R Z7838 u116 116),Z1943,Z1943⟩,Z2878,Z4989⟩,⟨⟨(R Z1124 u94 94),(R Z6867 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2185 u74 74) u122 122),(R u126 Z3305 126),(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6052,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1638,Z7367,Z1638,Z1638⟩,(R u126 Z2394 126),Z3759⟩,⟨⟨(R Z647 u69 69),Z6380,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1796,(R Z7616 u116 116),Z1796,Z1796⟩,(R u20 Z2673 20),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨Z864,(R Z6733 u74 74),Z864,Z864⟩,Z1975,(R u121 Z2955 121),Z5031⟩,⟨⟨(R u71 Z1161 71),(R Z6895 u74 74),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2222,Z3372,Z5723⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6136 u74 74),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u65 Z1689 65),Z7457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u48 (R Z2478 u40 40) 48) u64 64),Z3824⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z6456 u28 28),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1827,Z7714,Z1827,Z1827⟩,(R u53 Z2735 53),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6795,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u71 Z2022 71),(R u57 Z3032 57),Z5268⟩,⟨⟨Z1210,Z6960,Z1210,Z1210⟩,Z2245,Z3427,(R (R Z5778 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5795 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1229 u84 84),Z6978,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u48 Z2254 48),Z3469⟩,⟨⟨(R u7 Z339 7),Z6176,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1700 65),Z7468,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2535 121),Z3854⟩,⟨⟨(R u7 Z707 7),Z6480,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1838,(R Z7730 u116 116),Z1838,Z1838⟩,(R u62 (R u53 Z2774 53) 62),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u20 Z977 20),(R Z6804 u116 116),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u104 Z2072 104),(R (R Z3069 u91 91) u127 127),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5867 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z7097 u28 28) u74 74),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2310,Z3632⟩,⟨⟨(R u1 Z398 1),(R Z6256 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1744,(R (R Z7529 u28 28) u116 116),Z1744,Z1744⟩,(R (R Z2610 u116 116) u122 122),Z3879⟩,⟨⟨(R u71 Z746 71),Z6572,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u53 Z1879 53),(R Z7794 u116 116),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2825,Z4924⟩,⟨⟨Z1082,(R Z6844 u28 28),Z1082,Z1082⟩,(R u121 Z2121 121),(R u62 Z3193 62),(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z6004,Z247,Z247⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z7256 u28 28),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,(R u62 (R u48 Z2360 48) 62),Z3725⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z6328,(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1763,(R Z7593 u28 28),Z1763,Z1763⟩,(R Z2661 u116 116),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z811,(R Z6704 u116 116),Z811,Z811⟩,(R u104 Z1953 104),(R u104 Z2907 104),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z6884 u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2194,Z3321,Z5699⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6072,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1651,(R Z7413 u28 28),Z1651,Z1651⟩,Z2438,Z3776⟩,⟨⟨Z653,Z6408,Z653,Z653⟩,⟨Z1808,Z7634,Z1808,Z1808⟩,Z2678,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u90 Z907 90),(R Z6762 u116 116),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u7 Z1995 7),(R u121 Z2960 121),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u71 Z1171 71),Z6923,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2232,Z3384,(R (R Z5742 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5816 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1234 u84 84),(R Z6990 u116 116),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2270,Z3534⟩,⟨⟨(R u71 Z362 71),Z6192,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1712,Z7490,Z1712,Z1712⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨(R u7 Z716 7),Z6497,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1849 104),(R (R Z7764 u28 28) u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u62 Z2783 62),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨(R u20 Z986 20),Z6811,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u104 Z2079 104),(R (R Z3094 u28 28) u64 64),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5956,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u29 (R Z1469 u25 25) 29) u61 61),(R Z7141 u74 74),(R (R u29 (R Z1469 u25 25) 29) u61 61),(R (R u29 (R Z1469 u25 25) 29) u61 61)⟩,(R Z2320 u61 61),Z3642⟩,⟨⟨(R u65 Z430 65),Z6272,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1751,(R Z7562 u116 116),Z1751,Z1751⟩,Z2619,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z754,Z6592,Z754,Z754⟩,⟨(R Z1919 u69 69),(R Z7813 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2857,Z4929⟩,⟨⟨Z1105,Z6852,Z1105,Z1105⟩,(R u121 Z2128 121),(R u126 Z3198 126),(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6024 u116 116),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z7263 u116 116),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,(R u62 Z2367 62),Z3737⟩,⟨⟨(R u29 Z615 29),Z6352,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1787 u3 3),Z7598,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2665,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6715,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 Z1961 104),(R u104 Z2924 104),Z5010⟩,⟨⟨(R u7 Z1141 7),(R Z6888 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2206,Z3337,(R (R Z5706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6100,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1655 u94 94),Z7437,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2451 u112 112) u127 127),Z3783⟩,⟨⟨Z660,Z6420,Z660,Z660⟩,⟨(R Z1816 u67 67),(R Z7683 u116 116),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u20 Z2682 20),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),Z6782,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u104 (R u71 Z2010 71) 104),(R (R u121 Z2964 121) u122 122),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1177,Z6937,Z1177,Z1177⟩,Z2238,Z3412,(R (R Z5752 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5837 u63 63) u127 127),Z35,Z35⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7060 u74 74),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R Z2289 u112 112),Z3591⟩,⟨⟨(R u71 Z366 71),Z6224,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1729,(R Z7499 u116 116),Z1729,Z1729⟩,Z2581,Z3866⟩,⟨⟨(R u7 Z723 7),Z6512,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1857 104),Z7778,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u62 Z2790 62),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6825,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2083,Z3116,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5972,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7168 u74 74) u116 116),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2342,Z3651⟩,⟨⟨(R Z462 u12 12),Z6296,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1755,Z7581,Z1755,Z1755⟩,Z2632,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z787,Z6632,Z787,Z787⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7830 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R Z2874 u117 117),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1118,Z6859,Z1118,Z1118⟩,Z2164,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5671 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,Z6040,Z288,Z288⟩,⟨(R (R Z1629 u28 28) u64 64),Z7300,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u126 Z2384 126),Z3754⟩,⟨⟨Z632,Z6368,Z632,Z632⟩,⟨(R Z1791 u3 3),Z7604,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u20 Z2670 20),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z6722,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 Z1966 104),(R u57 Z2945 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R Z6892 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2217,Z3353,Z5714⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6120 u74 74),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1663 1),Z7453,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u48 Z2461 48),Z3803⟩,⟨⟨Z680,(R Z6444 u116 116),Z680,Z680⟩,⟨Z1821,Z7702,Z1821,Z1821⟩,(R u20 Z2686 20),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6790,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u71 Z2018 71),(R u57 Z3020 57),Z5263⟩,⟨⟨(R u20 Z1195 20),Z6950,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2242,Z3422,(R (R Z5767 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1358 27),(R Z7074 u74 74),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R Z2293 u76 76) u112 112),Z3615⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6240,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1739,Z7513,Z1739,Z1739⟩,Z2596,Z3875⟩,⟨⟨(R u71 Z739 71),(R Z6544 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R Z7785 u116 116),Z1871,Z1871⟩,(R u126 Z2813 126),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6835,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R u121 Z2112 121),(R (R Z3121 u116 116) u122 122),Z5603⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5988,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1553,Z7241,Z1553,Z1553⟩,Z2348,Z3675⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z6313,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1759,(R Z7588 u28 28),Z1759,Z1759⟩,Z2656,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z6660,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R Z1945 u40 40),(R Z7849 u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2885,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z1126 u94 94),Z6870,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2186 u74 74) u122 122),(R (R Z3315 u112 112) u127 127),Z5693⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6056,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1639,(R Z7368 u116 116),Z1639,Z1639⟩,(R Z2396 u112 112),Z3760⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6392,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1797,Z7627,Z1797,Z1797⟩,Z2674,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z6735 u74 74),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1977,(R u121 Z2956 121),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u71 Z1163 71),(R Z6897 u74 74),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2223,Z3373,Z5726⟩⟩,⟨⟨⟨Z334,(R Z6148 u74 74),Z334,Z334⟩,⟨(R u65 Z1692 65),Z7458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u48 (R Z2480 u40 40) 48) u64 64),Z3828⟩,⟨⟨(R Z702 u94 94),Z6460,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1828,Z7715,Z1828,Z1828⟩,(R (R u53 Z2740 53) u61 61),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z971 20),(R Z6796 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2023 71),(R u57 (R u27 Z3033 27) 57),Z5269⟩,⟨⟨Z1217,(R Z6961 u28 28),Z1217,Z1217⟩,(R u48 Z2247 48),Z3430,(R (R Z5782 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5804,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1230 u84 84),(R Z6980 u116 116),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2256,Z3470⟩,⟨⟨(R u7 Z340 7),Z6180,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1701 65),Z7471,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2541 121),Z3858⟩,⟨⟨(R u7 Z710 7),Z6484,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1845 104),(R Z7737 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u20 Z980 20),Z6807,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u104 Z2075 104),Z3071,Z5277⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5868 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1449 29),(R (R Z7105 u74 74) u116 116),(R u29 Z1449 29),(R u29 Z1449 29)⟩,Z2313,Z3633⟩,⟨⟨(R u65 Z424 65),Z6260,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1746,Z7535,Z1746,Z1746⟩,(R Z2611 u122 122),Z3881⟩,⟨⟨(R u71 Z748 71),Z6576,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u53 Z1885 53),(R Z7796 u116 116),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2826 53),Z4925⟩,⟨⟨Z1088,(R (R Z6846 u28 28) u116 116),Z1088,Z1088⟩,(R u121 Z2123 121),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z6008,Z267,Z267⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),Z7258,(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,(R u62 (R u48 Z2362 48) 62),Z3729⟩,⟨⟨Z599,Z6340,Z599,Z599⟩,⟨Z1764,(R Z7594 u28 28),Z1764,Z1764⟩,(R Z2662 u116 116),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z6708,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u104 Z1954 104),(R u104 Z2912 104),Z5002⟩,⟨⟨(R u7 Z1135 7),(R Z6885 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2196,Z3322,Z5700⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6076,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1652,Z7414,Z1652,Z1652⟩,(R (R Z2448 u112 112) u127 127),Z3778⟩,⟨⟨Z654,(R Z6409 u28 28),Z654,Z654⟩,⟨(R Z1813 u67 67),Z7639,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u20 Z2679 20),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u90 Z908 90),Z6764,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u7 Z1996 7),(R u121 Z2961 121),Z5247⟩,⟨⟨(R u71 Z1172 71),Z6924,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2233,Z3385,Z5744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7007 u116 116),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2271,Z3550⟩,⟨⟨(R u71 Z363 71),Z6200,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1723,(R Z7491 u28 28),Z1723,Z1723⟩,(R Z2556 u117 117),Z3862⟩,⟨⟨(R u7 Z719 7),Z6500,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1851 104),Z7769,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u62 Z2786 62),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨(R u20 Z989 20),Z6814,(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R u104 Z2080 104) u112 112),(R (R Z3097 u28 28) u64 64),Z5300⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5960 u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u29 (R Z1470 u25 25) 29) u61 61),(R Z7142 u74 74),(R (R u29 (R Z1470 u25 25) 29) u61 61),(R (R u29 (R Z1470 u25 25) 29) u61 61)⟩,Z2325,Z3644⟩,⟨⟨(R u65 Z431 65),Z6284,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1752,(R Z7568 u28 28),Z1752,Z1752⟩,Z2620,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z758,(R Z6596 u116 116),Z758,Z758⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7821 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2858,Z4931⟩,⟨⟨Z1108,Z6853,Z1108,Z1108⟩,Z2136,(R u126 Z3201 126),Z5663⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6028,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1606,(R Z7288 u116 116),Z1606,Z1606⟩,(R u62 Z2368 62),Z3738⟩,⟨⟨(R u29 Z618 29),Z6356,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1788 u3 3),Z7601,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2667,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z6716,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 Z1962 104),(R Z2926 u116 116),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z6889 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2207,Z3341,(R (R Z5707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6104 u74 74),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1656 u94 94),Z7441,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R Z2452 u112 112) u127 127),Z3784⟩,⟨⟨Z663,Z6424,Z663,Z663⟩,⟨(R Z1817 u67 67),(R Z7688 u28 28),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2683,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z917,(R Z6783 u28 28),Z917,Z917⟩,(R u104 (R u71 Z2012 71) 104),(R u62 (R u57 Z2966 57) 62),Z5258⟩,⟨⟨Z1182,Z6938,Z1182,Z1182⟩,Z2239,Z3413,Z5755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z7061 u74 74),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R (R Z2290 u76 76) u112 112),Z3594⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z6228 u116 116),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1734,Z7503,Z1734,Z1734⟩,Z2582,Z3868⟩,⟨⟨(R u7 Z725 7),Z6524,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1859,Z7779,Z1859,Z1859⟩,(R u62 Z2792 62),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6829 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u57 Z2086 57),(R (R Z3118 u116 116) u122 122),(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5976,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u62 Z1515 62),Z7191,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2344,Z3663⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z6300,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1756,Z7584,Z1756,Z1756⟩,Z2635,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z798,Z6644,Z798,Z798⟩,⟨Z1924,Z7831,Z1924,Z1924⟩,(R (R Z2875 u117 117) u127 127),Z4983⟩,⟨⟨Z1121,(R Z6861 u116 116),Z1121,Z1121⟩,Z2173,(R u126 Z3301 126),Z5678⟩⟩,⟨⟨⟨Z292,Z6044,Z292,Z292⟩,⟨(R (R Z1632 u28 28) u64 64),Z7303,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u126 Z2391 126),Z3756⟩,⟨⟨Z638,Z6372,Z638,Z638⟩,⟨Z1793,Z7608,Z1793,Z1793⟩,Z2671,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z6729 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1968,(R (R u57 (R Z2948 u25 25) 57) u61 61),Z5027⟩,⟨⟨(R u7 Z1149 7),(R Z6893 u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2220,Z3355,Z5715⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6124 u74 74),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1666 1),Z7454,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u48 (R Z2475 u40 40) 48) u64 64),Z3806⟩,⟨⟨Z693,Z6448,Z693,Z693⟩,⟨Z1822,(R Z7703 u116 116),Z1822,Z1822⟩,(R u53 Z2722 53),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6791 u116 116),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2019 71),(R u57 Z3021 57),Z5265⟩,⟨⟨(R u20 Z1200 20),Z6955,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u48 Z2243 48),Z3424,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5861 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1360 27),(R Z7075 u74 74),(R u27 Z1360 27),(R u27 Z1360 27)⟩,(R (R Z2294 u76 76) u112 112),Z3618⟩,⟨⟨Z387,Z6244,Z387,Z387⟩,⟨Z1740,Z7518,Z1740,Z1740⟩,Z2605,Z3876⟩,⟨⟨(R u71 Z740 71),(R Z6548 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u53 Z1874 53),Z7791,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u126 Z2815 126),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1076,Z6836,Z1076,Z1076⟩,(R u121 Z2115 121),(R (R Z3123 u116 116) u122 122),Z5608⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5992 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z7244,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,(R u62 (R u48 Z2351 48) 62),Z3708⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z6316,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1760,(R Z7589 u28 28),Z1760,Z1760⟩,Z2658,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z808 u112 112),Z6664,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1948 u40 40),(R Z7851 u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2899 u40 40) u64 64),Z4991⟩,⟨⟨(R Z1127 u94 94),Z6878,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2187 u74 74) u122 122),Z3318,Z5695⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6060,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1640,(R Z7375 u116 116),Z1640,Z1640⟩,Z2401,Z3761⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6396 u116 116),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1799,(R Z7628 u116 116),Z1799,Z1799⟩,(R u20 Z2675 20),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u90 Z895 90),(R Z6737 u74 74),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u7 Z1990 7),(R u121 Z2957 121),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u71 Z1165 71),(R Z6898 u74 74),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2224,Z3375,(R (R Z5731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6160 u74 74),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1694 65),(R Z7459 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2509 57),Z3829⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6464,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1832,(R Z7716 u116 116),Z1832,Z1832⟩,(R (R u53 Z2741 53) u61 61),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),Z6797,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u104 Z2059 104),(R u121 Z3046 121),Z5271⟩,⟨⟨Z1222,Z6962,Z1222,Z1222⟩,(R u48 Z2248 48),Z3441,(R (R Z5787 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5806 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1231 u84 84),Z6983,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u48 Z2259 48),Z3471⟩,⟨⟨(R u7 Z342 7),Z6184,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1704 65),(R Z7484 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3859⟩,⟨⟨(R u7 Z713 7),(R Z6488 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1846,(R (R Z7739 u28 28) u116 116),Z1846,Z1846⟩,(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z982 20),(R Z6808 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,(R (R u104 Z2077 104) u112 112),(R Z3092 u64 64),Z5283⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5872 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1450 29),(R Z7119 u74 74),(R u29 Z1450 29),(R u29 Z1450 29)⟩,(R Z2316 u61 61),Z3635⟩,⟨⟨(R u65 Z427 65),Z6264,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1749,(R Z7537 u116 116),Z1749,Z1749⟩,(R (R Z2612 u116 116) u122 122),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z6580,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1893 u5 5),Z7799,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u53 Z2838 53),Z4926⟩,⟨⟨Z1098,Z6848,Z1098,Z1098⟩,(R u121 Z2125 121),(R u126 Z3195 126),(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6016,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7261,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u62 (R u48 Z2364 48) 62),Z3733⟩,⟨⟨Z606,(R Z6344 u116 116),Z606,Z606⟩,⟨Z1765,(R (R Z7595 u28 28) u116 116),Z1765,Z1765⟩,(R Z2663 u116 116),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z6712 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1956,(R u104 Z2914 104),Z5006⟩,⟨⟨(R u7 Z1137 7),(R Z6886 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2198,Z3326,(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6080,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1653 u94 94),(R Z7421 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2449 u112 112),Z3780⟩,⟨⟨Z655,(R Z6412 u28 28),Z655,Z655⟩,⟨(R Z1814 u67 67),(R Z7641 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2680,(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z909,Z6770,Z909,Z909⟩,(R u7 Z1997 7),(R u121 Z2962 121),Z5253⟩,⟨⟨(R u71 Z1174 71),Z6925,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2236,Z3386,(R (R Z5746 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5827 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7032 u116 116),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2276,Z3572⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6208,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1724,Z7497,Z1724,Z1724⟩,Z2560,Z3863⟩,⟨⟨(R u7 Z720 7),Z6504,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1853,Z7772,Z1853,Z1853⟩,(R u62 Z2787 62),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z1023,Z6815,Z1023,Z1023⟩,(R (R u104 Z2081 104) u112 112),Z3104,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5964,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7143 u74 74) u116 116),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2330,Z3645⟩,⟨⟨(R Z436 u74 74),(R Z6288 u116 116),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1753,(R Z7578 u28 28),Z1753,Z1753⟩,Z2623,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u48 Z774 48),Z6600,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R Z1921 u69 69) u117 117),Z7827,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R Z2872 u117 117) u127 127),Z4932⟩,⟨⟨Z1114,(R Z6854 u116 116),Z1114,Z1114⟩,Z2151,(R u126 Z3202 126),Z5666⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6032 u74 74),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1614,Z7298,Z1614,Z1614⟩,(R u126 Z2380 126),Z3739⟩,⟨⟨(R Z621 u5 5),Z6360,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1789 u3 3),Z7602,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2668,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z6718,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 Z1963 104),(R u57 Z2939 57),Z5015⟩,⟨⟨(R u7 Z1145 7),(R Z6890 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2210,Z3351,Z5711⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6108 u74 74),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1658 u94 94),(R Z7442 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z2453 u127 127),Z3787⟩,⟨⟨Z666,Z6428,Z666,Z666⟩,⟨Z1818,(R Z7693 u28 28),Z1818,Z1818⟩,(R u20 Z2684 20),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z6784,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,(R u104 (R u71 Z2013 71) 104),(R u62 (R u57 Z2970 57) 62),Z5260⟩,⟨⟨(R u20 Z1187 20),Z6939,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2240,Z3415,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z7064 u74 74),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R (R Z2291 u76 76) u112 112),Z3613⟩,⟨⟨(R u71 Z368 71),Z6232,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1735,Z7508,Z1735,Z1735⟩,Z2585,Z3873⟩,⟨⟨(R u71 Z733 71),(R Z6528 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1862 104),(R Z7780 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 Z2809 126),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6830,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R u57 Z2089 57),(R (R Z3119 u116 116) u122 122),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5980,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u62 Z1516 62),(R Z7217 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2346,Z3671⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z6304,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1757,Z7585,Z1757,Z1757⟩,Z2651,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z6648 u116 116),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1931,(R Z7832 u116 116),Z1931,Z1931⟩,(R (R Z2877 u117 117) u127 127),Z4988⟩,⟨⟨(R Z1123 u94 94),Z6865,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2183 u122 122),(R u126 Z3303 126),(R (R Z5679 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z6048,Z293,Z293⟩,⟨Z1637,(R Z7322 u28 28),Z1637,Z1637⟩,(R u126 Z2393 126),Z3758⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6376,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1794,Z7615,Z1794,Z1794⟩,Z2672,(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z6732 u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1969,(R u121 Z2954 121),Z5030⟩,⟨⟨(R u71 Z1158 71),(R Z6894 u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2221,Z3359,(R (R Z5716 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6128 u74 74),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1672 1),Z7455,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u48 Z2477 48) u64 64),Z3823⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z6452,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1826,Z7708,Z1826,Z1826⟩,(R u53 Z2731 53),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6793,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u71 Z2021 71),(R u57 (R u27 Z3022 27) 57),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z1206,(R Z6957 u116 116),Z1206,Z1206⟩,Z2244,Z3425,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5862 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z7078 u74 74),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,Z2295,Z3619⟩,⟨⟨(R u1 Z389 1),Z6248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1741,(R Z7520 u116 116),Z1741,Z1741⟩,(R (R Z2607 u116 116) u122 122),Z3877⟩,⟨⟨(R u71 Z742 71),(R Z6560 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1876,(R Z7792 u116 116),Z1876,Z1876⟩,(R u126 Z2816 126),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1077,(R Z6837 u116 116),Z1077,Z1077⟩,(R u121 Z2117 121),(R u126 (R u121 Z3156 121) 126),(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5996,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u29 Z1555 29),Z7245,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u62 Z2356 62),Z3713⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z6320,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1761,(R Z7590 u28 28),Z1761,Z1761⟩,Z2659,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z6668 u116 116),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u104 Z1951 104),(R Z7852 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z2900 u64 64),Z4992⟩,⟨⟨(R Z1128 u94 94),(R Z6879 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2188 u74 74) u122 122),Z3319,Z5696⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6064 u28 28),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1649,(R Z7393 u116 116),Z1649,Z1649⟩,(R u48 Z2402 48),Z3762⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6400,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1802,(R Z7630 u116 116),Z1802,Z1802⟩,(R u20 Z2676 20),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨Z897,(R Z6739 u74 74),Z897,Z897⟩,(R u7 Z1992 7),(R u121 Z2958 121),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6899 u74 74) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2226,Z3376,Z5740⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6168 u74 74),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1695 65),Z7460,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 (R u53 Z2512 53) 57),Z3830⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z6468,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1833,Z7727,Z1833,Z1833⟩,(R (R u53 Z2744 53) u61 61),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u20 Z974 20),Z6802,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u104 Z2062 104),(R u121 Z3047 121),Z5272⟩,⟨⟨Z1223,(R Z6969 u116 116),Z1223,Z1223⟩,Z2250,Z3443,(R (R Z5788 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23300 ok23300)
