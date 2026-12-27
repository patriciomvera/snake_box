import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s16008 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123159530176596) (lf 155653) (lf 155653)) (node (lf 1396180759832092710) (lf 7010528436916257636364) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 129757943210148) (lf 117656804573195)) (node (node (lf 95118293049477) (lf 116553870213174) (lf 95118293049477) (lf 95118293049477)) (node (lf 56630151028807) (lf 7453367393773962166294) (lf 56630151028807) (lf 56630151028807)) (lf 811091) (lf 117656804573242)) (node (node (lf 10604437638) (lf 9150611993433217990732) (lf 10604437638) (lf 10604437638)) (node (lf 6375989319) (lf 882809992917844030) (lf 6375989319) (lf 6375989319)) (lf 3178773) (lf 15301640216)) (node (node (lf 126455515504774) (lf 8191102041038283653128) (lf 126455515504774) (lf 126455515504774)) (lf 52232909840411) (lf 3424597) (lf 11543199788))) (node (node (node (lf 2483101701) (lf 917594) (lf 2483101701) (lf 2483101701)) (node (lf 4362592315) (lf 1071967771384430604) (lf 4362592315) (lf 4362592315)) (lf 66527500755045) (lf 963856087935844363)) (node (node (lf 1302663) (lf 136347495825462) (lf 1302663) (lf 1302663)) (node (lf 44535120437257) (lf 909828290133966874) (lf 44535120437257) (lf 44535120437257)) (lf 1693419988264583272) (lf 1026930675263766600)) (node (node (lf 10478164998020038606860) (lf 9150612004428334268512) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101553901350691461298487312) (lf 130855843856464) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326235) (lf 125351842578456)) (node (node (lf 33538393350181) (lf 130854232850440) (lf 33538393350181) (lf 33538393350181)) (lf 15101305045) (lf 3490145) (lf 15033172022))) (node (node (node (lf 13221666949) (lf 94562295431212) (lf 13221666949) (lf 13221666949)) (node (lf 5570601027) (lf 7674728321559367811092) (lf 5570601027) (lf 5570601027)) (lf 136355080093896) (lf 13690830859)) (node (node (lf 11879456909) (lf 123152416636986) (lf 11879456909) (lf 11879456909)) (node (lf 927853687049044106) (lf 936838887815823396) (lf 927853687049044106) (lf 927853687049044106)) (lf 210014640521278) (lf 116557561593940)) (node (node (lf 1302679) (lf 7231754255613330292744) (lf 1302679) (lf 1302679)) (node (lf 46734814781461) (lf 8560226106682844512324) (lf 46734814781461) (lf 46734814781461)) (lf 3359031) (lf 774704902110019612)) (node (node (lf 3288719403) (lf 8560226073697495678984) (lf 3288719403) (lf 3288719403)) (lf 123160269340830) (lf 3408241) (lf 917562))) (node (node (node (lf 79174032212100) (lf 918828889097732140) (lf 79174032212100) (lf 79174032212100)) (node (lf 125908377182403) (lf 7674593214670058078230) (lf 125908377182403) (lf 125908377182403)) (lf 7315497005) (lf 94567328645164)) (node (node (lf 10182728842672787832836) (lf 8412670170690432434248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 130305886871693) (lf 8191291208715307974694) (lf 130305886871693) (lf 130305886871693)) (lf 3211529) (lf 123152819290123)) (node (node (lf 2886000675) (lf 6124994647185017716744) (lf 2886000675) (lf 2886000675)) (lf 14967038103) (lf 3162439) (lf 85769021030428)) (node (node (lf 1450033) (lf 1071938084570038284) (lf 1450033) (lf 1450033)) (lf 17248821457) (lf 3375485) (lf 13422510152)))) (node (node (node (node (lf 286731) (lf 14227996756) (lf 286731) (lf 286731)) (node (lf 34638576050203) (lf 7674611223571009454092) (lf 34638576050203) (lf 34638576050203)) (lf 1892455) (lf 9060171800)) (node (node (lf 7526974222789667537028) (lf 125351036977206) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 98531217785703672605851654) (lf 999881586957139990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958549) (lf 7516667915)) (node (node (lf 153933305790484) (lf 1117004865827897420) (lf 153933305790484) (lf 153933305790484)) (node (lf 14966972619) (lf 1044939579503476798) (lf 14966972619) (lf 14966972619)) (lf 3162391) (lf 16643981336)) (node (node (lf 90067113590792198824411146) (lf 765686708141637640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12765570287405265141786) (lf 3424599) (lf 117659287601196))) (node (node (node (lf 4630618117) (lf 126459138850916) (lf 4630618117) (lf 4630618117)) (node (lf 4228309039) (lf 7674584206371291693076) (lf 4228309039) (lf 4228309039)) (lf 66527500755017) (lf 85769423388683)) (node (node (lf 1695903) (lf 117653516058682) (lf 1695903) (lf 1695903)) (node (lf 12101532526851584983048) (lf 7674728324857902694426) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 16712016057) (lf 954875280517398604)) (node (node (lf 10537312397) (lf 126451354255462) (lf 10537312397) (lf 10537312397)) (node (lf 8265082710607389065360) (lf 8560172060188781084734) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3211559) (lf 10469457948)) (node (node (lf 97318390292645) (lf 1071961174046130184) (lf 97318390292645) (lf 97318390292645)) (lf 14832803997) (lf 3424613) (lf 917558))) (node (node (node (lf 188423) (lf 1026915279751823404) (lf 188423) (lf 188423)) (node (lf 1613893) (lf 1044916484390305812) (lf 1613893) (lf 1613893)) (lf 1630362445917274154) (lf 737287)) (node (node (lf 14026940553) (lf 112157702848576) (lf 14026940553) (lf 14026940553)) (node (lf 1679437) (lf 936849888703545382) (lf 1679437) (lf 1679437)) (lf 3187075) (lf 1026938371845161046)) (node (node (lf 12819095707) (lf 5534689829625983565832) (lf 12819095707) (lf 12819095707)) (node (lf 12544308438262509764628) (lf 1044949469739221062) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3391803) (lf 85765799723036)) (node (node (lf 4228243499) (lf 5682263784414951669772) (lf 4228243499) (lf 4228243499)) (lf 193520556818524) (lf 3359091) (lf 14227767360))) (node (node (node (lf 106507) (lf 1026915280557473836) (lf 106507) (lf 106507)) (node (lf 117111478853765) (lf 7674638250666331865110) (lf 117111478853765) (lf 117111478853765)) (lf 16040902862) (lf 9060171830)) (node (node (lf 10537312389) (lf 1117002666804641864) (lf 10537312389) (lf 10537312389)) (node (lf 121509793800333) (lf 1071961176327831594) (lf 121509793800333) (lf 121509793800333)) (lf 3326217) (lf 85766202163224)) (node (node (lf 1315106069256880132) (lf 7674521149379438624776) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 16711868629) (lf 3342663) (lf 7822320292945868685340)) (node (node (lf 11216124826914795126800) (lf 7231799293808627335180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6913024067) (lf 3473789) (lf 13422641224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125358687682646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362575931) (lf 7010555458514021908492) (lf 4362575931) (lf 4362575931)) (lf 13208400238713586335814) (lf 117656804573208)) (node (node (lf 1187979) (lf 112156226453558) (lf 1187979) (lf 1187979)) (node (lf 1646665) (lf 8191291199919214952470) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 117653516058635)) (node (node (lf 85231410240267290920763402) (lf 116555749605460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62127843434569) (lf 1044942878038360132) (lf 62127843434569) (lf 62127843434569)) (lf 3293463) (lf 4295442456)) (node (node (lf 11544125578) (lf 7674638242969750470664) (lf 11544125578) (lf 11544125578)) (lf 6241869901) (lf 3440987) (lf 136350985551916))) (node (node (node (lf 9463472261) (lf 15435907174) (lf 9463472261) (lf 9463472261)) (node (lf 12819218590) (lf 792714902975676436) (lf 12819218590) (lf 12819218590)) (lf 66528037642313) (lf 442379)) (node (node (lf 1140957193) (lf 7516717114) (lf 1140957193) (lf 1140957193)) (node (lf 13490495625) (lf 7010555471708161441828) (lf 13490495625) (lf 13490495625)) (lf 761917) (lf 1008918473160097803)) (node (node (lf 1302559) (lf 104465953628222) (lf 1302559) (lf 1302559)) (node (lf 5839167571) (lf 130854634963006) (lf 5839167571) (lf 5839167571)) (lf 3326247) (lf 116558702215196)) (node (node (lf 97318390243469) (lf 8191237149027105013768) (lf 97318390243469) (lf 97318390243469)) (lf 6510338139) (lf 3309929) (lf 13690830906))) (node (node (node (lf 1237127) (lf 954857684640202796) (lf 1237127) (lf 1237127)) (node (lf 55531042054213) (lf 6125012669280108625942) (lf 55531042054213) (lf 55531042054213)) (lf 7315742821) (lf 15435874315)) (node (node (lf 1812111379) (lf 7516930112) (lf 1812111379) (lf 1812111379)) (node (lf 44535388872717) (lf 1071961176059396134) (lf 44535388872717) (lf 44535388872717)) (lf 3318163) (lf 123151745499147)) (node (node (lf 15100780689) (lf 828743704423596040) (lf 15100780689) (lf 15100780689)) (node (lf 120960574849172) (lf 8191291228506517274698) (lf 120960574849172) (lf 120960574849172)) (lf 3350935) (lf 918820090991296540)) (node (node (lf 12819243183) (lf 6493920523659648335884) (lf 12819243183) (lf 12819243183)) (lf 1843423) (lf 3408249) (lf 15301640256))) (node (node (node (lf 1155211) (lf 4295442486) (lf 1155211) (lf 1155211)) (node (lf 125908377182341) (lf 936849887629803542) (lf 125908377182341) (lf 125908377182341)) (lf 131407076245678) (lf 109960223064118)) (node (node (lf 30238247673875) (lf 954875278705459276) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707854107422429315212) (lf 936849889374634032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260685) (lf 475160)) (node (node (lf 125355869642884) (lf 828752500516749320) (lf 125355869642884) (lf 125355869642884)) (lf 15101239497) (lf 3375437) (lf 954848888949997596)) (node (node (lf 97318457409680) (lf 8559964867118130970636) (lf 97318457409680) (lf 97318457409680)) (lf 107598678076773038304280644) (lf 3383707) (lf 13690945612)))) (node (node (node (node (lf 1597575) (lf 15033172058) (lf 1597575) (lf 1597575)) (node (lf 4362575901) (lf 936849886958714892) (lf 4362575901) (lf 4362575901)) (lf 15571148966) (lf 126452897726488)) (node (node (lf 1695889) (lf 125351439925302) (lf 1695889) (lf 1695889)) (node (lf 57729796874311) (lf 7231889373497756303386) (lf 57729796874311) (lf 57729796874311)) (lf 7986798647) (lf 7516717067)) (node (node (lf 10604470410) (lf 9150611998930776129622) (lf 10604470410) (lf 10604470410)) (node (lf 62128917192777) (lf 127555697705030) (lf 62128917192777) (lf 62128917192777)) (lf 3490073) (lf 1117010363385823256)) (node (node (lf 33538393350187) (lf 101164197134344) (lf 33538393350187) (lf 33538393350187)) (lf 6510321693) (lf 3342687) (lf 13690830902))) (node (node (node (lf 10000375941) (lf 16643981418) (lf 10000375941) (lf 10000375941)) (node (lf 175926223028272) (lf 936849887495585812) (lf 175926223028272) (lf 175926223028272)) (lf 136904835915977) (lf 1105984)) (node (node (lf 5435957257) (lf 963886874261880890) (lf 5435957257) (lf 5435957257)) (node (lf 1044949476249731208) (lf 8560145024297365651492) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1941725) (lf 116557292978260)) (node (node (lf 4228112407) (lf 5460866824533992112136) (lf 4228112407) (lf 4228112407)) (node (lf 5839151123) (lf 936856480001867844) (lf 5839151123) (lf 5839151123)) (lf 3375405) (lf 10469851164)) (node (node (lf 1062946280693907620) (lf 999873890375745544) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232909938719) (lf 3457387) (lf 15033172026))) (node (node (node (lf 9739988966106397196292) (lf 7527172396562072010796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 117111478853827) (lf 8191048005539336503318) (lf 117111478853827) (lf 117111478853827)) (lf 7584194637) (lf 16644137080)) (node (node (lf 1220629) (lf 7822338331533634011208) (lf 1220629) (lf 1220629)) (node (lf 114912724082829) (lf 936839987327451174) (lf 114912724082829) (lf 114912724082829)) (lf 3482023) (lf 7516930059)) (node (node (lf 15033680016) (lf 7674512142180183867400) (lf 15033680016) (lf 15033680016)) (lf 52232641372183) (lf 3506497) (lf 1116978477548388380)) (node (node (lf 16040452267) (lf 7453151215494289850380) (lf 16040452267) (lf 16040452267)) (lf 15101305041) (lf 3506553) (lf 16643981376))) (node (node (node (lf 1155085) (lf 123151745237046) (lf 1155085) (lf 1155085)) (node (lf 8412670170696942895236) (lf 7674701301061115166742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1657386792527921200) (lf 9060614198)) (node (node (lf 47832447000599) (lf 1008918474234003532) (lf 47832447000599) (lf 47832447000599)) (node (lf 5436465223) (lf 882802288686039088) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 14227767320)) (node (node (lf 10847144912192639614982) (lf 828753600028393480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 123159665344712) (lf 3342673) (lf 1008892085954936860)) (node (node (lf 1515669) (lf 7010501415318493364236) (lf 1515669) (lf 1515669)) (lf 130307766132901) (lf 3506559) (lf 13691125836))))) (node (node (node (node (node (lf 286725) (lf 125358553464916) (lf 286725) (lf 286725)) (node (lf 1396180759832092694) (lf 7231889365801174908940) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 127558718357668) (lf 1105944)) (node (node (lf 112711552835717) (lf 117653516058678) (lf 112711552835717) (lf 112711552835717)) (node (lf 56630687899719) (lf 7674728322658879438870) (lf 56630687899719) (lf 56630687899719)) (lf 1666396741098553426) (lf 117653516009483)) (node (node (lf 117658348609670) (lf 1035940071595622476) (lf 117658348609670) (lf 117658348609670)) (node (lf 14027448523) (lf 104465953243198) (lf 14027448523) (lf 14027448523)) (lf 3195157) (lf 15435874328)) (node (node (lf 1400875) (lf 8560036922513145774088) (lf 1400875) (lf 1400875)) (lf 12765570287955625001034) (lf 3490133) (lf 11543248940))) (node (node (node (lf 4630585349) (lf 16643981402) (lf 4630585349) (lf 4630585349)) (node (lf 4362592311) (lf 675621312663830548) (lf 4362592311) (lf 4362592311)) (lf 57731273498697) (lf 85767946993675)) (node (node (lf 1433735) (lf 109955995140154) (lf 1433735) (lf 1433735)) (node (lf 57729259970569) (lf 936849887898239002) (lf 57729259970569) (lf 57729259970569)) (lf 206716307161204) (lf 1026930672914726923)) (node (node (lf 10537361557) (lf 1117015860944175200) (lf 10537361557) (lf 10537361557)) (node (lf 101553901350691461298454544) (lf 130856783380574) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3490077) (lf 7517061144)) (node (node (lf 26941055082509) (lf 855758700689211400) (lf 26941055082509) (lf 26941055082509)) (lf 15101305037) (lf 3514795) (lf 15301640246))) (node (node (node (lf 13221798021) (lf 900814488306401324) (lf 13221798021) (lf 13221798021)) (node (lf 6644342851) (lf 909808493555925012) (lf 6644342851) (lf 6644342851)) (lf 136355080077512) (lf 14228185172)) (node (node (lf 14026940557) (lf 125351439925306) (lf 14026940557) (lf 14026940557)) (node (lf 113263389532298) (lf 1044925280483328036) (lf 113263389532298) (lf 113263389532298)) (lf 17249018081) (lf 1117009264881107028)) (node (node (lf 1564831) (lf 630578719320277000) (lf 1564831) (lf 1564831)) (node (lf 12544308438262509879364) (lf 936859778536783942) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3408183) (lf 7379472334386467536924)) (node (node (lf 3288719399) (lf 1071971069650927624) (lf 3288719399) (lf 3288719399)) (lf 123160269275294) (lf 3441009) (lf 16643981370))) (node (node (node (lf 900799099506311300) (lf 918828889500385324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 117111747322053) (lf 8191102048734865047574) (lf 117111747322053) (lf 117111747322053)) (lf 15906676941) (lf 963864887317676076)) (node (node (lf 83418980732527781374738436) (lf 9150593976835685220424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 121510062301381) (lf 7010555475006696325162) (lf 121510062301381) (lf 121510062301381)) (lf 3227913) (lf 9329049706)) (node (node (lf 6644097059) (lf 828744803935240200) (lf 6644097059) (lf 6644097059)) (lf 14899929238) (lf 3211591) (lf 85769423683612)) (node (node (lf 62126769446959) (lf 6124994649384040972300) (lf 62126769446959) (lf 62126769446959)) (lf 6913040483) (lf 3391869) (lf 123158724870216)))) (node (node (node (node (lf 548875) (lf 136353669906516) (lf 548875) (lf 548875)) (node (lf 1414164371881812010) (lf 8191120057635816423436) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 57731273252903) (lf 109960223064088)) (node (node (lf 7527046280383705464964) (lf 7516717110) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 98531217821732469624815622) (lf 1044917583901933590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 991351) (lf 136348502523962)) (node (node (lf 153933305790472) (lf 1008922871206723668) (lf 153933305790472) (lf 153933305790472)) (node (lf 16040714443) (lf 130854635896894) (lf 16040714443) (lf 16040714443)) (lf 3211543) (lf 954857684640038936)) (node (node (lf 90068884478223274941366282) (lf 8560054936911655288840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1810525) (lf 3490135) (lf 11543461932))) (node (node (node (lf 2483200005) (lf 15301689444) (lf 2483200005) (lf 2483200005)) (node (lf 12819218590) (lf 747678906701889556) (lf 12819218590) (lf 12819218590)) (lf 66528037642341) (lf 11543085067)) (node (node (lf 1695919) (lf 123151745286202) (lf 1695919) (lf 1695919)) (node (lf 12101532530700077006856) (lf 936833390257684506) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 140754200363192) (lf 963882479503720524)) (node (node (lf 14832345237) (lf 74774642999304) (lf 14832345237) (lf 14832345237)) (node (lf 941365585509941392) (lf 1071964476204941374) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227943) (lf 10469507100)) (node (node (lf 95119232770189) (lf 882780298453483528) (lf 95119232770189) (lf 95119232770189)) (lf 14832738461) (lf 3457381) (lf 16643981366))) (node (node (node (lf 319495) (lf 94565114003500) (lf 319495) (lf 319495)) (node (lf 42336097181763) (lf 7674755343157132083220) (lf 42336097181763) (lf 42336097181763)) (lf 13355929156955920744490) (lf 15033491552)) (node (node (lf 1450129) (lf 116555346772032) (lf 1450129) (lf 1450129)) (node (lf 44535388921925) (lf 1044936279760633894) (lf 44535388921925) (lf 44535388921925)) (lf 3195139) (lf 1035945571099918422)) (node (node (lf 12819095703) (lf 6051198663690790535176) (lf 12819095703) (lf 12819095703)) (node (lf 14832804037) (lf 130855843004486) (lf 14832804037) (lf 14832804037)) (lf 3473723) (lf 85766202376220)) (node (node (lf 4228243495) (lf 6051198665889813790732) (lf 4228243495) (lf 4228243495)) (lf 193520556818512) (lf 3391859) (lf 14362001472))) (node (node (node (lf 221195) (lf 1035922479409578028) (lf 221195) (lf 221195)) (node (lf 125908377247941) (lf 8560081966206000955414) (lf 125908377247941) (lf 125908377247941)) (lf 16040902830) (lf 3892756491)) (node (node (lf 14295474325) (lf 954875277229064268) (lf 14295474325) (lf 14295474325)) (node (lf 130305886822541) (lf 882798990151155754) (lf 130305886822541) (lf 130305886822541)) (lf 3178765) (lf 85769423388696)) (node (node (lf 11611185285) (lf 8559964864919107715080) (lf 11611185285) (lf 11611185285)) (lf 15101255881) (lf 3457353) (lf 900805693421453340)) (node (node (lf 97318457409680) (lf 675616914617319436) (lf 97318457409680) (lf 97318457409680)) (lf 7181459523) (lf 3506557) (lf 13422690376)))) (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (node (lf 4094124077) (lf 7674638245168773726220) (lf 4094124077) (lf 4094124077)) (lf 13208400238713586335782) (lf 9060433944)) (node (node (lf 1187975) (lf 117655261069366) (lf 1187975) (lf 1187975)) (node (lf 44535120453701) (lf 8560226081394077073430) (lf 44535120453701) (lf 44535120453701)) (lf 974951) (lf 9328869440)) (node (node (lf 85232590831888008332066826) (lf 1117010363385856086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 53331750395977) (lf 130855038550084) (lf 53331750395977) (lf 53331750395977)) (lf 3326231) (lf 116555749425176)) (node (node (lf 11678343306) (lf 8191147077034557440008) (lf 11678343306) (lf 11678343306)) (lf 6241869853) (lf 3473755) (lf 475190))) (node (node (node (lf 10000343173) (lf 15435956326) (lf 10000343173) (lf 10000343173)) (node (lf 12819218590) (lf 7674638249566820237332) (lf 12819218590) (lf 12819218590)) (lf 13282160193960349040712) (lf 1138742)) (node (node (lf 3288473613) (lf 136347495432250) (lf 3288473613) (lf 3288473613)) (node (lf 15638077641) (lf 8560081973902582349860) (lf 15638077641) (lf 15638077641)) (lf 1711431637323710524) (lf 112157300195339)) (node (node (lf 2080595991) (lf 114361558278224) (lf 2080595991) (lf 2080595991)) (node (lf 6107603027) (lf 8191291221909447508030) (lf 6107603027) (lf 6107603027)) (lf 3162411) (lf 10469720092)) (node (node (lf 130304007577765) (lf 8560172030501967134728) (lf 130304007577765) (lf 130304007577765)) (lf 6510338135) (lf 3359083) (lf 14227767354))) (node (node (node (lf 1368199) (lf 963864884029161516) (lf 1368199) (lf 1368199)) (node (lf 55531042086981) (lf 7010456384819777716246) (lf 55531042086981) (lf 55531042086981)) (lf 7315742797) (lf 1138800)) (node (node (lf 1812127763) (lf 1117015860944044096) (lf 1812127763) (lf 1812127763)) (node (lf 100344827939109294114947084) (lf 882796791127900198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3326211) (lf 125353654517850)) (node (node (lf 10604478608) (lf 7231790284410349322248) (lf 10604478608) (lf 10604478608)) (lf 1761367) (lf 3375425) (lf 954848888547131420)) (node (node (lf 16040468655) (lf 7010429357724455305228) (lf 16040468655) (lf 16040468655)) (lf 15101321425) (lf 3424633) (lf 15435874368))) (node (node (node (lf 1269899) (lf 109955995090998) (lf 1269899) (lf 1269899)) (node (lf 8412670172896167502018) (lf 1044936278686892054) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407076245678) (lf 112159246352438)) (node (node (lf 47830433718291) (lf 1008918473160212556) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707854109071898083468) (lf 1044936280431722544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293453) (lf 524312)) (node (node (lf 56628540137507) (lf 7231862342004387381256) (lf 56628540137507) (lf 56628540137507)) (lf 16711950549) (lf 3457357) (lf 954848890426392604)) (node (node (lf 11879694480) (lf 6272586616372495335436) (lf 11879694480) (lf 11879694480)) (lf 107598678076773038304280612) (lf 3408255) (lf 123158993305676)))) (node (node (node (node (lf 106661890015364) (lf 15301640282) (lf 106661890015364) (lf 106661890015364)) (node (lf 4094009373) (lf 7674701295563557027852) (lf 4094009373) (lf 4094009373)) (lf 15973802150) (lf 9060614168)) (node (node (lf 1302667) (lf 125351842578486) (lf 1302667) (lf 1302667)) (node (lf 44535120453641) (lf 765696603746287642) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 9329049664)) (node (node (lf 1286173) (lf 123152819290202) (lf 1286173) (lf 1286173)) (node (lf 62127843385361) (lf 15973417030) (lf 62127843385361) (lf 62127843385361)) (lf 3162395) (lf 123151745499160)) (node (node (lf 26941055131661) (lf 936849886690279432) (lf 26941055131661) (lf 26941055131661)) (lf 6241820749) (lf 3375457) (lf 14227767350))) (node (node (node (lf 11074117765) (lf 16643981424) (lf 11074117765) (lf 11074117765)) (node (lf 175926223011888) (lf 1044936278552674324) (lf 175926223011888) (lf 175926223011888)) (lf 136904835899593) (lf 524299)) (node (node (lf 5436219409) (lf 116555346772026) (lf 5436219409) (lf 5436219409)) (node (lf 1663051) (lf 1071961175925178404) (lf 1663051) (lf 1663051)) (lf 17181802716) (lf 116557561413716)) (node (node (lf 6375596055) (lf 5682227753418909384712) (lf 6375596055) (lf 6375596055)) (node (lf 102157552558725185994768402) (lf 999906875724578884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3178801) (lf 10469900316)) (node (node (lf 1062946280693907596) (lf 1044909887320539144) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 105784551419033653416149022) (lf 3506539) (lf 15301640250))) (node (node (node (lf 79791760533807327459983364) (lf 8412616112101741101100) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125907571876035) (lf 738672806958759958) (lf 125907571876035) (lf 125907571876035)) (lf 7584194605) (lf 94567060127788)) (node (node (lf 46730922074131) (lf 918844281186779208) (lf 46730922074131) (lf 46730922074131)) (node (lf 121509793849541) (lf 999890383050162214) (lf 121509793849541) (lf 121509793849541)) (lf 3514795) (lf 9329049690)) (node (node (lf 15033663632) (lf 8191020976244990836744) (lf 15033663632) (lf 15033663632)) (lf 65427317907479) (lf 3522881) (lf 900805692213428252)) (node (node (lf 12819226791) (lf 7674512144379207122956) (lf 12819226791) (lf 12819226791)) (lf 17248821457) (lf 3539321) (lf 112163608428616))) (node (node (node (lf 80999653353768227677749252) (lf 136347495383094) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412670172895966150788) (lf 8191210135125922136086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13577312604388730732592) (lf 136348502523958)) (node (node (lf 84022336846697872777953286) (lf 9150593979034708475980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6376005711) (lf 7674728336952530599984) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 14362001432)) (node (node (lf 10847144912193109417990) (lf 7231871349203642138632) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 136353804878024) (lf 3342675) (lf 9150593952646429409308)) (node (node (lf 12416491669) (lf 8560027917512914272268) (lf 12416491669) (lf 12416491669)) (lf 128108474179749) (lf 3539327) (lf 136353133035596))))) (node (node (node (node (node (lf 548869) (lf 126458065109076) (lf 548869) (lf 548869)) (node (lf 1396180759362191382) (lf 765688907164893196) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 129757741613220) (lf 94567060045848)) (node (node (lf 112711552966797) (lf 6040322102) (lf 112711552966797) (lf 112711552966797)) (node (lf 56630687948871) (lf 909809593067552790) (lf 56630687948871) (lf 56630687948871)) (lf 991349) (lf 9328869434)) (node (node (lf 14362534022) (lf 1035940071998275660) (lf 14362534022) (lf 14362534022)) (node (lf 14966989007) (lf 936853188446388286) (lf 14966989007) (lf 14966989007)) (lf 3227925) (lf 868376)) (node (node (lf 58827831877675) (lf 6494019600652427411464) (lf 58827831877675) (lf 58827831877675)) (lf 12765570287955624935450) (lf 3539285) (lf 109962706092076))) (node (node (node (lf 1409392645) (lf 126458870415456) (lf 1409392645) (lf 1409392645)) (node (lf 34638576148511) (lf 7674521155976508391444) (lf 34638576148511) (lf 34638576148511)) (lf 66528037642343) (lf 1035913685262712860)) (node (node (lf 1695879) (lf 112155286831162) (lf 1695879) (lf 1695879)) (node (lf 57729796874249) (lf 7674701303260138422298) (lf 57729796874249) (lf 57729796874249)) (lf 17249018089) (lf 1035937874518523976)) (node (node (lf 10537361549) (lf 125351842627684) (lf 10537361549) (lf 10537361549)) (node (lf 123709085556937) (lf 130857454469224) (lf 123709085556937) (lf 123709085556937)) (lf 3227941) (lf 94568469331996)) (node (node (lf 33538124849165) (lf 7674701293364533772296) (lf 33538124849165) (lf 33538124849165)) (lf 15101304989) (lf 3375461) (lf 15435874358))) (node (node (node (lf 1105927) (lf 954857684640153644) (lf 1105927) (lf 1105927)) (node (lf 5033746499) (lf 936830091722801172) (lf 5033746499) (lf 5033746499)) (lf 1630362445917470794) (lf 14227767307)) (node (node (lf 1187977) (lf 918844280247222336) (lf 1187977) (lf 1187977)) (node (lf 112163810721930) (lf 855785095410728998) (lf 112163810721930) (lf 112163810721930)) (lf 17249009888) (lf 117656804606038)) (node (node (lf 1826975) (lf 7674476113383164837896) (lf 1826975) (lf 1826975)) (node (lf 12544308438262509879316) (lf 999910174259494982) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424567) (lf 774704904928591900)) (node (node (lf 4228259887) (lf 8560289124092278980616) (lf 4228259887) (lf 4228259887)) (lf 1843297) (lf 3457393) (lf 13422362688))) (node (node (node (lf 900799099506311300) (lf 7896161321232462676012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125907840344261) (lf 765694404723032086) (lf 125907840344261) (lf 125907840344261)) (lf 15906676909) (lf 94567328989228)) (node (node (lf 10182981044251920580612) (lf 1026930673720262728) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 130306155323589) (lf 8560081977201117233194) (lf 130306155323589) (lf 130306155323589)) (lf 3260681) (lf 10469212184)) (node (node (lf 1351717) (lf 7231799291609604079624) (lf 1351717) (lf 1351717)) (lf 15101255893) (lf 3227975) (lf 1116978477548437532)) (node (node (lf 62126769446957) (lf 6272568601973985820684) (lf 62126769446957) (lf 62126769446957)) (lf 7181475939) (lf 3416479) (lf 125357748158536)))) (node (node (node (node (lf 286739) (lf 14362034262) (lf 286739) (lf 286739)) (node (lf 1414164371881811994) (lf 8560054939110678544396) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 56631493189671) (lf 112159246352408)) (node (node (lf 647199) (lf 136347495432246) (lf 647199) (lf 647199)) (node (lf 98531217821735768226848774) (lf 7674755344256643710998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121147495) (lf 116557561364544)) (node (node (lf 153933305774088) (lf 116555749474388) (lf 153933305774088) (lf 153933305774088)) (node (lf 16040845519) (lf 107764488126532) (lf 16040845519) (lf 16040845519)) (lf 3227927) (lf 3892756504)) (node (node (lf 95669055742090) (lf 792708305905909768) (lf 95669055742090) (lf 95669055742090)) (lf 6510321755) (lf 3359067) (lf 11543593004))) (node (node (node (lf 4630683653) (lf 15301738596) (lf 4630683653) (lf 4630683653)) (node (lf 1564846) (lf 7674593213570546450452) (lf 1564846) (lf 1564846)) (lf 62129454227529) (lf 11543863340)) (node (node (lf 7600842271574581133446) (lf 125351036977210) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 14027399365) (lf 7010528450110397169700) (lf 14027399365) (lf 14027399365)) (lf 893021) (lf 112156226453515)) (node (node (lf 14832345229) (lf 936830094205911060) (lf 14832345229) (lf 14832345229)) (node (lf 1008921229322158224) (lf 936853181466984510) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260711) (lf 109961632350236)) (node (node (lf 130303739125925) (lf 7453367386077380771848) (lf 130303739125925) (lf 130303739125925)) (lf 1826911) (lf 3506533) (lf 524346))) (node (node (node (lf 581639) (lf 1116987273641410604) (lf 581639) (lf 581639)) (node (lf 46734412161093) (lf 8191291198819703324692) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 15033171979)) (node (node (lf 1712273) (lf 116555749425216) (lf 1712273) (lf 1712273)) (node (lf 44535388921869) (lf 130854233096230) (lf 44535388921869) (lf 44535388921869)) (lf 3227907) (lf 117656804786262)) (node (node (lf 14966579351) (lf 6124985639985762959368) (lf 14966579351) (lf 14966579351)) (node (lf 14832803989) (lf 1044957166320730182) (lf 14832803989) (lf 14832803989)) (lf 3506491) (lf 1116978477548355612)) (node (node (lf 11879702699) (lf 6124985642184786214924) (lf 11879702699) (lf 11879702699)) (lf 193520556802128) (lf 3252619) (lf 737344))) (node (node (node (lf 352267) (lf 1035922479812231212) (lf 352267) (lf 352267)) (node (lf 117111747289221) (lf 855785094336987158) (lf 117111747289221) (lf 117111747289221)) (lf 131407076245678) (lf 4295409675)) (node (node (lf 14295408773) (lf 8265096220299510841420) (lf 14295408773) (lf 14295408773)) (node (lf 8707854109071898132676) (lf 855785096081817648) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195149) (lf 11543085080)) (node (node (lf 15369347237) (lf 693629114103578632) (lf 15369347237) (lf 15369347237)) (lf 16711950551) (lf 3490121) (lf 918820091930968092)) (node (node (lf 11879694508) (lf 7453160222693544607756) (lf 11879694508) (lf 11879694508)) (lf 1876069) (lf 3539325) (lf 136352864600136)))) (node (node (node (node (lf 1138821) (lf 14362214486) (lf 1138821) (lf 1138821)) (node (lf 4094124061) (lf 8560081960708442816524) (lf 4094124061) (lf 4094124061)) (lf 131407277777063) (lf 123154362794008)) (node (node (lf 1302673) (lf 1117010363385823286) (lf 1302673) (lf 1302673)) (node (lf 57729259987013) (lf 1071971070590451734) (lf 57729259987013) (lf 57729259987013)) (lf 974935) (lf 7114063883)) (node (node (lf 86871888846986) (lf 9150593984532266614870) (lf 86871888846986) (lf 86871888846986)) (node (lf 62127843418185) (lf 114361557975110) (lf 62127843418185) (lf 62127843418185)) (lf 3408153) (lf 117653784674328)) (node (node (lf 1417261) (lf 855785093397463048) (lf 1417261) (lf 1417261)) (lf 6510321749) (lf 3490139) (lf 524342))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (node (lf 1441187619047702576) (lf 855785094202769428) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 136904835916005) (lf 1138746)) (node (node (lf 5435957261) (lf 918844280247222330) (lf 5435957261) (lf 5435957261)) (node (lf 14027399305) (lf 101166076182564) (lf 14027399305) (lf 14027399305)) (lf 2105581) (lf 112159246647372)) (node (node (lf 4228112411) (lf 936853183950094398) (lf 4228112411) (lf 4228112411)) (node (lf 6107619411) (lf 8560226103384309628990) (lf 6107619411) (lf 6107619411)) (lf 3195179) (lf 123155772080156)) (node (node (lf 130303739076749) (lf 1071964472581062664) (lf 130303739076749) (lf 130303739076749)) (lf 52232909938767) (lf 3391851) (lf 14362001466))) (node (node (node (lf 40133852209157) (lf 1026915279751872556) (lf 40133852209157) (lf 40133852209157)) (node (lf 97926681079912863791333380) (lf 693636810684973078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742765) (lf 16644104312)) (node (node (lf 5570224147) (lf 125351439925312) (lf 5570224147) (lf 5570224147)) (node (lf 100344827939109294114897932) (lf 7674728331454972461094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3350935) (lf 7114276875)) (node (node (lf 123155906789520) (lf 666607516339306504) (lf 123155906789520) (lf 123155906789520)) (lf 52232641470535) (lf 3408193) (lf 85769020981276)) (node (node (lf 11745452199) (lf 7231790286609372577804) (lf 11745452199) (lf 11745452199)) (lf 15101305041) (lf 3449251) (lf 868416))) (node (node (node (lf 1400971) (lf 116553870164022) (lf 1400971) (lf 1400971)) (node (lf 7822338331541218279556) (lf 130854232965142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129454063665) (lf 116557292929078)) (node (node (lf 30238650343447) (lf 1035940071327088716) (lf 30238650343447) (lf 30238650343447)) (node (lf 1695823) (lf 8191210149419573297200) (lf 1695823) (lf 1695823)) (lf 3162383) (lf 13422362648)) (node (node (lf 10846928735012479320070) (lf 6272640657369000624136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 16711852233) (lf 3211601) (lf 9150548916650155622428)) (node (node (lf 11879678096) (lf 7231817308207136849932) (lf 11879678096) (lf 11879678096)) (lf 107598678076773038304034852) (lf 3441023) (lf 125358016593996)))) (node (node (node (node (lf 872488965) (lf 15435874394) (lf 872488965) (lf 872488965)) (node (lf 1564735) (lf 8560145011103226118156) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 136348502523928)) (node (node (lf 1433739) (lf 1117018059967332406) (lf 1433739) (lf 1433739)) (node (lf 57729259986953) (lf 7453250302382673575962) (lf 57729259986953) (lf 57729259986953)) (lf 2039929) (lf 918844280247222283)) (node (node (lf 15944730714125) (lf 1117015860944044122) (lf 15944730714125) (lf 15944730714125)) (node (lf 101553310987325458780586000) (lf 936859785516154954) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277083) (lf 136347495645208)) (node (node (lf 33538124898341) (lf 999900281473581064) (lf 33538124898341) (lf 33538124898341)) (lf 6241820701) (lf 3408225) (lf 14362001462))) (node (node (node (lf 13221601413) (lf 94561892745260) (lf 13221601413) (lf 13221601413)) (node (lf 1597507) (lf 7674701299961603538964) (lf 1597507) (lf 1597507)) (lf 1117020816129425608) (lf 1138752)) (node (node (lf 9731940489) (lf 116555749425210) (lf 9731940489) (lf 9731940489)) (node (lf 58829979623499) (lf 882795691616272420) (lf 58829979623499) (lf 58829979623499)) (lf 25636552798) (lf 1026937272601968724)) (node (node (lf 6375858207) (lf 6272523563778688778248) (lf 6375858207) (lf 6375858207)) (node (lf 1744981) (lf 1044942872669372484) (lf 1744981) (lf 1744981)) (lf 3211569) (lf 136349911810076)) (node (node (lf 1062944631225090188) (lf 8560199052099731406856) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123160269340878) (lf 3285391) (lf 15435874362))) (node (node (node (lf 9740205138888510980100) (lf 900814490588217388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 117111747289283) (lf 7674584207470803320854) (lf 117111747289283) (lf 117111747289283)) (lf 7315693645) (lf 94561892663307)) (node (node (lf 46731190542357) (lf 918844282260521032) (lf 46731190542357) (lf 46731190542357)) (node (lf 130305886871749) (lf 1044926379994955814) (lf 130305886871749) (lf 130305886871749)) (lf 3383707) (lf 123152416636939)) (node (node (lf 2617548835) (lf 8559955857719852957704) (lf 2617548835) (lf 2617548835)) (lf 65426780905495) (lf 3547567) (lf 918820090991345692)) (node (node (lf 16040452263) (lf 8191020978444014092300) (lf 16040452263) (lf 16040452263)) (lf 1843409) (lf 3187075) (lf 116561655005256))) (node (node (node (lf 81000833945388945089052676) (lf 109955995140150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8412670172896167501956) (lf 8560145016600784257046) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 974947) (lf 4295442443)) (node (node (lf 84023517438318590189256710) (lf 1026932872340865100) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5302214727) (lf 936845484885590064) (lf 5302214727) (lf 5302214727)) (lf 3293455) (lf 737304)) (node (node (lf 11678310534) (lf 747672309632122888) (lf 11678310534) (lf 11678310534)) (lf 136354475966664) (lf 3375445) (lf 9150611967044938924060)) (node (node (lf 12349374612) (lf 747674508655378444) (lf 12349374612) (lf 12349374612)) (lf 130307497435301) (lf 9059893259) (lf 117661971955796))))) (node (node (node (node (node (lf 155659) (lf 14227947604) (lf 155659) (lf 155659)) (node (lf 2031801) (lf 7453250294686092181516) (lf 2031801) (lf 2031801)) (lf 1062977070777794724) (lf 9060139032)) (node (node (lf 6346382602072256233604) (lf 123151745286198) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 98530627489893313900199942) (lf 936831191234428950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 958565) (lf 7114014731)) (node (node (lf 13745439023113) (lf 112157703094348) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040730831) (lf 999903583229689918) (lf 16040730831) (lf 16040730831)) (lf 3277077) (lf 917528)) (node (node (lf 58827831861283) (lf 7231889363602151653384) (lf 58827831861283) (lf 58827831861283)) (lf 12765561280206010400794) (lf 3359063) (lf 116559775957036))) (node (node (node (lf 2483134469) (lf 15033303136) (lf 2483134469) (lf 2483134469)) (node (lf 4228341815) (lf 738671707447132180) (lf 4228341815) (lf 4228341815)) (lf 62129454243913) (lf 85769020735499)) (node (node (lf 1433759) (lf 116553870213178) (lf 1433759) (lf 1433759)) (node (lf 12101532530700077023300) (lf 8191210137324945391642) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 17249018041) (lf 109960223391816)) (node (node (lf 86322065875085) (lf 1117018059967430756) (lf 86322065875085) (lf 86322065875085)) (node (lf 1008921229322191048) (lf 7674728344649111994430) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162407) (lf 10469425180)) (node (node (lf 90673421238059478307651596) (lf 8560145008904202862600) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14832804045) (lf 3391845) (lf 868406))) (node (node (node (lf 73735) (lf 963864884029112364) (lf 73735) (lf 73735)) (node (lf 13624713411) (lf 999880487445512212) (lf 13624713411) (lf 13624713411)) (lf 1630362445917470762) (lf 14362402902)) (node (node (lf 11879456905) (lf 112156226453568) (lf 11879456905) (lf 11879456905)) (node (lf 113263322349706) (lf 101166210400294) (lf 113263322349706) (lf 113263322349706)) (lf 3162371) (lf 1008923970718318603)) (node (node (lf 10671579287) (lf 8559919828922833928200) (lf 10671579287) (lf 10671579287)) (node (lf 12544308434414017740820) (lf 999913472794427462) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3359035) (lf 9150359765465805717532)) (node (node (lf 3154468903) (lf 5534689831825006821388) (lf 3154468903) (lf 3154468903)) (lf 1585320401457348688) (lf 3482023) (lf 13690830912))) (node (node (node (lf 109960827576454) (lf 1026915280154820652) (lf 109960827576454) (lf 109960827576454)) (node (lf 125908377215173) (lf 792716002487304214) (lf 125908377215173) (lf 125908377215173)) (lf 15906480301) (lf 94567329038380)) (node (node (lf 10182981046450943836164) (lf 109958679838792) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 114912724033677) (lf 936849888971980842) (lf 114912724033677) (lf 114912724033677)) (lf 3293449) (lf 85765799510040)) (node (node (lf 1315075282931302404) (lf 675614715594063880) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 14430150857) (lf 3293511) (lf 7527172387765978988572)) (node (node (lf 11215908654132681342992) (lf 828744804203675660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7181492323) (lf 3441021) (lf 126457259802696)))) (node (node (node (node (lf 548899) (lf 123159664394326) (lf 548899) (lf 548899)) (node (lf 11584834534455803985946) (lf 1071950179198124044) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 65427854647335) (lf 116557292929048)) (node (node (lf 81605370723245044590002182) (lf 918844280247222326) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 98531217821735768159698950) (lf 8191264178321450680342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147479) (lf 117656804573248)) (node (node (lf 50031738724379) (lf 9150611997831264501844) (lf 50031738724379) (lf 50031738724379)) (node (lf 1712209) (lf 936856486981271620) (lf 1712209) (lf 1712209)) (lf 3277079) (lf 4295409688)) (node (node (lf 95669055742090) (lf 7453277314084833198088) (lf 95669055742090) (lf 95669055742090)) (lf 6241869909) (lf 3391835) (lf 11543642156))) (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (node (lf 1564830) (lf 8191102047635353419796) (lf 1564830) (lf 1564830)) (lf 66527500738633) (lf 1105974)) (node (node (lf 1187857) (lf 7114063930) (lf 1187857) (lf 1187857)) (node (lf 15638012101) (lf 8560054952304818077732) (lf 15638012101) (lf 15638012101)) (lf 892989) (lf 112159514902604)) (node (node (lf 990878240020267148) (lf 855780694075883568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1008921229187940496) (lf 1044939574134489150) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3309863) (lf 112160655638556)) (node (node (lf 130303739125901) (lf 7674728314962298044424) (lf 130303739125901) (lf 130303739125901)) (lf 53332690034775) (lf 3457383) (lf 13422362682))) (node (node (node (lf 1122439) (lf 900814488306450476) (lf 1122439) (lf 1122439)) (node (lf 55530505183301) (lf 8560226080294565445652) (lf 55530505183301) (lf 55530505183301)) (lf 7584194667) (lf 15436144742)) (node (node (lf 1543675923) (lf 7114276928) (lf 1543675923) (lf 1543675923)) (node (lf 42336231399437) (lf 8560145025396877279270) (lf 42336231399437) (lf 42336231399437)) (lf 3252619) (lf 1117010364392734806)) (node (node (lf 14966841503) (lf 6493920521460625080328) (lf 14966841503) (lf 14966841503)) (node (lf 14295802005) (lf 130857453813830) (lf 14295802005) (lf 14295802005)) (lf 3522875) (lf 85766202408988)) (node (node (lf 11879702695) (lf 6272559594774731063308) (lf 11879702695) (lf 11879702695)) (lf 15101321425) (lf 3375481) (lf 15033172032))) (node (node (node (lf 614411) (lf 94565517049900) (lf 614411) (lf 614411)) (node (lf 125907840311429) (lf 101165136658454) (lf 125907840311429) (lf 125907840311429)) (lf 16040706222) (lf 9328656438)) (node (node (lf 116558702747780) (lf 954875278302806092) (lf 116558702747780) (lf 116558702747780)) (node (lf 8707854109071898132620) (lf 101166881488944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3244301) (lf 442392)) (node (node (lf 15369281669) (lf 6272631650169745866760) (lf 15369281669) (lf 15369281669)) (lf 16711868617) (lf 3342667) (lf 918820093407363100)) (node (node (lf 97318457409680) (lf 7674521151578461880332) (lf 97318457409680) (lf 97318457409680)) (lf 57731139018789) (lf 3359103) (lf 116561923440716)))) (node (node (node (node (lf 1597573) (lf 136353804124246) (lf 1597573) (lf 1597573)) (node (lf 4362575917) (lf 855785093665898508) (lf 4362575917) (lf 4362575917)) (lf 15973810407) (lf 125353386082328)) (node (node (lf 1433745) (lf 1117015860944044086) (lf 1433745) (lf 1433745)) (node (lf 40136939708425) (lf 747682205236772890) (lf 40136939708425) (lf 40136939708425)) (lf 974903) (lf 9329000512)) (node (node (lf 10470252682) (lf 1026938370301657174) (lf 10470252682) (lf 10470252682)) (node (lf 62128917192781) (lf 122058139484230) (lf 62128917192781) (lf 62128917192781)) (lf 3424537) (lf 1008923970718318616)) (node (node (lf 26941055131685) (lf 882806691161735176) (lf 26941055131685) (lf 26941055131685)) (lf 6510321741) (lf 3318163) (lf 13422362678))) (node (node (node (lf 13221568645) (lf 917610) (lf 13221568645) (lf 13221568645)) (node (lf 175926223028284) (lf 101165002440724) (lf 175926223028284) (lf 175926223028284)) (lf 128108608659657) (lf 524295)) (node (node (lf 3288473609) (lf 112157300195386) (lf 3288473609) (lf 3288473609)) (node (lf 15638012041) (lf 7674701308757696561188) (lf 15638012041) (lf 15638012041)) (lf 2105565) (lf 963886877550231636)) (node (node (lf 6375596059) (lf 936856482484977732) (lf 6375596059) (lf 6375596059)) (node (lf 5839151171) (lf 1071984267414536254) (lf 5839151171) (lf 5839151171)) (lf 3244331) (lf 126454307012636)) (node (node (lf 792728653582860428) (lf 936823494653034504) (lf 792728653582860428) (lf 792728653582860428)) (lf 6376087639) (lf 3441003) (lf 737338))) (node (node (node (lf 40133852274697) (lf 94565114052652) (lf 40133852274697) (lf 40133852274697)) (node (lf 112713432342723) (lf 7453178242589612261398) (lf 112713432342723) (lf 112713432342723)) (lf 7584194661) (lf 16643981323)) (node (node (lf 5570256915) (lf 7517061184) (lf 5570256915) (lf 5570256915)) (node (lf 114912724082885) (lf 909818389160575014) (lf 114912724082885) (lf 114912724082885)) (lf 3449251) (lf 9329000538)) (node (node (lf 15033680028) (lf 7453151213295266594824) (lf 15033680028) (lf 15033680028)) (lf 52232641470487) (lf 3440961) (lf 85769423634460)) (node (node (lf 12819226795) (lf 666609715362562060) (lf 12819226795) (lf 12819226795)) (lf 1843421) (lf 3473785) (lf 917568))) (node (node (node (lf 1663115) (lf 117653516009526) (lf 1663115) (lf 1663115)) (node (lf 8412634141899923931268) (lf 855766397270605846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1657386792527921232) (lf 117656804573238)) (node (node (lf 47830836387863) (lf 112157300310092) (lf 47830836387863) (lf 47830836387863)) (node (lf 5436465227) (lf 1071961176730484784) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 13690830872)) (node (node (lf 10847144907794593103878) (lf 6494001586253917896712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16711950537) (lf 3244369) (lf 1116978477548650524)) (node (node (lf 1515685) (lf 1071941383104970764) (lf 1515685) (lf 1515685)) (lf 130307766132933) (lf 3473791) (lf 13691076684)))) (node (node (node (node (lf 1409359877) (lf 868442) (lf 1409359877) (lf 1409359877)) (node (lf 35738356244535) (lf 882782497476739084) (lf 35738356244535) (lf 35738356244535)) (lf 62129454243941) (lf 954848888546885643)) (node (node (lf 1695883) (lf 7517061174) (lf 1695883) (lf 1695883)) (node (lf 57729796874309) (lf 7674611231267590848538) (lf 57729796874309) (lf 57729796874309)) (lf 1693419988264583272) (lf 954873077803057163)) (node (node (lf 51129237069845) (lf 1026943867859796064) (lf 51129237069845) (lf 51129237069845)) (node (lf 101553901283135817486237712) (lf 1044949475108126800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293467) (lf 125351439925272)) (node (node (lf 24741897609229) (lf 1044936277747367944) (lf 24741897609229) (lf 24741897609229)) (lf 6241755165) (lf 3440993) (lf 737334))) (node (node (node (lf 11074183301) (lf 94562295398444) (lf 11074183301) (lf 11074183301)) (node (lf 4765294659) (lf 882786895523250196) (lf 4765294659) (lf 4765294659)) (lf 128108541542600) (lf 13422878792)) (node (node (lf 1187981) (lf 1117010363385823290) (lf 1187981) (lf 1187981)) (node (lf 99739700883462732043010058) (lf 7674728330355460833316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 25636552766) (lf 1035944471588290644)) (node (node (lf 1302683) (lf 828739306377019400) (lf 1302683) (lf 1302683)) (node (lf 51132995625029) (lf 8191291225207982391364) (lf 51132995625029) (lf 51132995625029)) (lf 3309873) (lf 774704901707366428)) (node (node (lf 1062946280693858444) (lf 8191291192222633558024) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1008928926440472734) (lf 3375473) (lf 868410))) (node (node (node (lf 9740205143287027277830) (lf 900814490990870572) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125907840311491) (lf 747680006213517334) (lf 125907840311491) (lf 125907840311491)) (lf 7315693613) (lf 94562295316491)) (node (node (lf 46730922074117) (lf 9150503904843137646664) (lf 46730922074117) (lf 46730922074117)) (node (lf 112713566560397) (lf 8191264187117543702566) (lf 112713566560397) (lf 112713566560397)) (lf 3178761) (lf 123154631311456)) (node (node (lf 2885984291) (lf 1071938084301602824) (lf 2885984291) (lf 2885984291)) (lf 12618104422856248672278) (lf 3195205) (lf 954848888547180572)) (node (node (lf 16040583343) (lf 8559955859918876213260) (lf 16040583343) (lf 16040583343)) (lf 2105569) (lf 3219847) (lf 117661166649416))) (node (node (node (lf 81000834017446539126980612) (lf 112155286831158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56629748359235) (lf 882787995034877974) (lf 56629748359235) (lf 56629748359235)) (lf 974931) (lf 116557561364538)) (node (node (lf 84023517546408279781031942) (lf 1026932872743518284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6375989323) (lf 1044931877553094704) (lf 6375989323) (lf 6375989323)) (lf 3326223) (lf 15033171992)) (node (node (lf 15436406918) (lf 7674593206973476683784) (lf 15436406918) (lf 15436406918)) (lf 51133398278171) (lf 3391829) (lf 11543167020)) (node (node (lf 34638307581975) (lf 8191102043237306908684) (lf 34638307581975) (lf 34638307581975)) (lf 129757943210180) (lf 1105931) (lf 14227816532))))))
set_option maxRecDepth 524288 in
private def p16008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a403f418b80da062a089c06b02250a2e026828a85130134144407b80d201ea143c04d050d0a3e026828e851b01341464179809605e20bbc04b02ed05ee025817a81ff012407f40fd809203f207dc04901f50afe03782be80fb01a403e434789120d1a1a4c48906910d162448344868712241a143f5890e0fd21f8c48707e10fce24383f28b1317542c445178baa145a2d4c5d50b51168e2f285e0899b173426645258b9a1492282c5cd0a0915762ee8b90898f1774263455b8aba156a2a7c55d0a9d16862d185a08b2b168c2ca45838b46160a2b6c5a30ad9148e2d185228b63171c2dc45af8b8e16ba2b9c5c70ae515ae2e3856a8b57171c2d544838be2120a2a8c5f10b650cee2a8833a8b3315442cc45798aa215e22cbc5970b61132e2ef84ca8abf177c2af44b38bda12ca2f1c5eb096517862f184b28b931784259457b8bd212ca269c5e70965120e2e48482867715ec19d401189a60042266c4cd0021132e2658010898f131c0084b8f80962e3a5cfc0d300922e7a0ebc07503ad022e038808a858301dc16042c580ee0b120bfc05302fd06060298180831b01d40c6419180ea0642080c0510201019e0278066811301c4044408780e2021a082c0510209040e028810280cb013c032411580e6045208bc073022d0ac601b82b097cf118c25d4b67816e2d9a5f2c0bf02a514f60288141020114d629e853497c7025c2384bc1826a012c0ff8bc0877f0f4c1df4be187ba055a5efc3d717bb0f7c25d456f828a0f440aa42318aa215ba0e8c1d1046202540f9451b8bba146a0e7c1cf03dd2f6e0a080ac831f01d40c7447383b211ca27dc3d102b1023e27d808e80c300c4027806096df00d45b74b79806a2de226ac4d500fd2f663a482230e9d16f60e981f28a0f16f42834bd7857a1f825eac56109bd2e960e983d8971f071c5c742c380ee0b0a2b2c09902b113e60478ba501f913d604784f509f217742e684df0aca0a1c002805c858f01dc1634bd3826a01ac5e945b58b6a17942f984bc8a2307fc2884bd381a607fc5dc44cf816e0bf42674bd185ee011c122829b05112f3e05b83010816133a5e6cbcd011d064e03a81d903252f3627c84e300b92f2e1ee832c89ff13fc04744cf853a011c2674b9189ea023a2e5cb9102ed14be2f285cb090506c60d8852e8f2708843c94ba9844621da5cbc047172d017e023805e972f008402c4511808e14442cb852f02ea00340018b968a23011c273851117512f26113867c973300440478b9909950d8603a8192829b01440a68361020515a62a8856889ab135404744f789ee023a5e3c4e309dd2f0606980fa831308240c4417d80a605f25d5c06d031115262428bc089e717942a441b18b2e13ca060c071018206c45d54bc58ba6155a268c4d10af112862508bc3896617442f285e282fb073c0be4bc1891612822c7c5e50b1d174e2ea85d289fb13f4047458b8b16168c2fc44a3890a122c2518333071e17441a2857f8bca15fa5dfc495076613025dec2270419171605f85c4977703140a945338bba14ca295c5cd0a55138e2e684e296cf012c5b34061817a01825dcc049011e2e9407f45478be2151a5dbc0cd07ba05625dac03300c52d9e00f805889db177c27645ef89662d9c2f74bb396ba16925d5c03b010d2e8e036804b02c22eac0c585290bbe14d2293c04b1755135627a85dd09d5134604784d509fd1326293852f0992134426f856717452ec627c808e899f023c27a84f90992133c26f856517472e8c02e4baf8b9a15925d6c52f0b2e159a5d5c16102ed2ea602c800101f514f62ef853c974f01dc18180ac8a1b17342864ba58a1a173427c453f89a214fa5d1c0050511171603881290b8914262ee85089743014c0be451d8b7a14725cfc13301f52e762ee85269737025404b82308ac317742b04b998bbe13da5cbc0fb00b214242ee84de8a07177c2814b9589a214ba5c9c5e50b692e46297808f09a213f25c7c16102e914ee0f3808f0a76177427a45c58072021a0edc05303b605f226cc4d90b892e36245822f897e2d7c24f411980e60462116c22f014e08b25c5c399079110a62468429093d15162a2854689b7168426d8559046d2e26258823689bb154c26e85ef170f125c2604b858aa615062f8854097070f1c2bf85e50b392e0624284a2840703e410145818baa160228cc4db0a3115362ca85a30a9916362f8858c8a8b17c42e744d789ae1514101457d8afa161e2f8858696ff126c5bec0f906bd075e0eb818c865f0f1c2e985d50b3d0c9e1938099065d2dee244833106852de602780c700c1018e02780c500c5143e2de850e96ef12cc2d485d50bcd2dd6254837c96e70c340564b7187460bba1dfc305028a0efa5b7c0c5009e0182158c0c5009e0ac4031415b87460bca0abc15b012a055a1f0c46709750f6606581f287830f841ec84ba877b0f0405483bc96db05141e9830507852dae25982350bc617942aa416f82de006a5b4c3ab09752d9e2f885e0831f07640c74b65890a12841f98b638ba2169e2f285a696c3119c1d184ba96bf173c5aec5f10bdd2d6e242848f094522c624287638922128a3abc763042208643ab47638ec608544584b5796ae2d6622a883696af05b43c74b55843e08441054b53871a0ebc19a8382854f0c4c153449f890a127a47dc315063223ea153c283054d) (ReplayFast.packedGroup 6 0x261c03681c70aba13ac22180a50126013c00c801308c611941fc808b058225cc4a089ad033e0b3403f4c9b81460634232844299330d3c64a4345871e0d1264bcb3b009e31ac1e889b8967731ac64b8b3a958307ec5604c97852e0a841ee83d1168d2cee4ad8c6b07a22cea64ac019002609e4231827496770a4400c801316760a6c1ef8b3f069e324613c8c9104e92cfe1ee8b3e967700640098b3b19270d3c13c827507be32462318c82991f0cac2318442983b0064009827917ce09d2526c49f183a173a523c2910885256e635895b07a2291a4adcc870c96256c14d83d107ba2932646c36d18d5256e027895b19170f44635494f809e014c4a680a30126070c0f9894e82c7058c2414c8985222f8a643c3c518d5321614a89ae8c330f9422883f28853187421485490c32107462d4c8380262da407744fd8ada1762207c471138507be202844281e3028c049844308ca07ba06ac1c3008a13dc27e84e309962e54207840d01aa05d424180f10b9e127c30e451183961442640c32d149d31fe58a8c7d852e2c3a2f6c019002617b235ac4bb08c61ad263dc3f7097531e62ff855c980b0e9c6024c77891612f263ac467010a0bca639c0a116d20452638cc67133131be02789990532267a636c04f12ba0a644aa43c98afe16741ca83c897ab003c0018bd498d70284049815892d70144027896b0532259a634c2a114fd2e66027899681eb03d414d82a1147d03d602789550526254a078c0f501e22e62633c29b05422c32632c4df0ac20a1a4e2c29b05322712312cb690c49318e0838a7098c308d45bfc55b0bf5166e2cd8b7e98bf028c04981f28c17186430582830c213176232816d0809316e02984188b37161c2cd4be3814a024c1964b85856e019a271c1c30b9513262648176863b2e1411b40bd863a138c2bb4031806202f22b2c0a90ac9026604c8be298b30b7c12382c098af04e407f40bd817a01922c0cbc50a91155e2c0855698ab0944629c3e507e116d622783b118a6120423f85b50889314e1d8844f0bf2314a60ac251181115ce1ca8c1485ab15ec2b982d49823115c1f28c110889314e1c683b1070531462338085037530a61118c28989f03640fe45c38b52170a626c39d01ba306a36fc43707fd1b5e36f83b10dad27a618a8476859f0b3c4f782cb13d10b3e16682cf1505312e2f183c89893084c3b1c4850ec5311e5ae84be988b160c1a14c438b4617442a44bf980e201d42328bf8956301c403983a901d604ba53dca7b09a528460cf8197142127e64fc819b156131061f283f29787134c2e98bfa8ec72f0c3b1434586660d12101c49b0405005600a80ee987f136423b4c3d8b62152a61dc57b0b560fc261cc1bb186b027404881f297f305b40de46e397f2111a2f7c5ef097d199e1098c348ccb199c371845b0cc9199e22784550ccd135e26b85f4898f05842634bfd97fa134a606cc0d0685128624284a0807b00f4045480390061fbc12787dc986f168c2f98c2e986b11540c285c90a8e082a2c7c58f0b3a0f22619c06d038213f2618c1cb027a2ec20b3c15d02cd30be24984be985b07340d4818c98572d8c24f4c29842e08da610cc21040d309e24288b1042e2f0a5fbcbf7088d309623c8c2389b2175a610c14306da05625e3cbc700f5178e2d085e289f3012427c45358382079c29a8baa8bf316542fc85930b62111423e84bc83eb0d941b5827483db07d404b81ec983f06145744c1d96ba12f23a9c7530432229a60dc331068930561988c1498330f2460bc5a10bf130565df83450b0217d2603c211180d304e25d8465087d30461f885b78b5216da13ecc0d069109ce139801704f9303e2bd84d908f530362c185e29817130c25d4a5988a22962604c57f0b4e0fc4240834287130edc1c44449889e1122603c221041d30161358350980715442b84c0187620e125ffc5830bb22e025fec58106892fee2458b808aeb157c2ba42d3862e11641694aa787322a9a5fcc5510b910e1e1c78386978b2f1411b41a783ca069a52cc06f00da29625fbc5d30b6d2a9e03580690432048253dc5d3170129661f2844a870f0ccc1c340098096159c5d78b95176200240bb4a5394a604cc53d4a5394b2294c09d8aa694b304e409a813d14b129ee09b813514f5284e05c80b1016e284a5eac28917aa01725fac023016e0a8c02e4bf3860e11b2178c46705e103ee09c81ff01f52fc609f812302292fbe1ed84ba96a3050c0ac4b45856a019a5a1cb4505f60c045a14b4596a20be45a24bed80e204ba146c3a9097505e6146817897d7137c17d855c829701440a580ac97b701445ed45378a6e14345e04b73814e054a104c209026a04420a7c14f16e52fa611f8286975b0d4c0814b91861a2e425b9c1df16e50a365d6828c81c7140c0714ba3974603825f2c2d100f92f4e25482068bbf177c2774bcf87f612a422141b5836a12ea220c40908812e8e28485009723077c23844e389c601722f8c3e316c917b61fd82788bd712cc2f4c55b046d179e01d81b505d6022a2f2c1370ab917860ef82328bbf14940b345dd819a0ca22eac12917c917360bd8bad0511135603484d48b97012c2e544cf80de133a2e3c1c3179d132602684c8831301b40c445b983962f4a2d9c1c717450176023805c80b3011c02c405b808e016a088c06b022105d6025817480ff)) (q (ReplayFast.packedGroup 6 0x3c660e81f481ab183c148804f0032004c3068275049a26aa014c431093e13f4154400d852202940498029065a003406a804f01e226644cb8293133503c606a800d01e207d602780f5135626dc14f89ba81eb0a044d98293138103c600680d501ea0284014809302aa0a440758b748053003406a895b01460284028804f008a03c417381f51356259c4aa83dd027626dc2ea82fb128600a405a82d107b226340e184d5032a066c16dc18d131107d616d82910142014402782ff12a6259409d835907ba2f7414089af0baa07d44d98941016a261c013897307f2110a17fc3dd047e0a4c18080a501460284027804501ea0a5409d83590baa25141ec899105fe15a41478409081d0bfe03481c3016613fa173c00d01aa013c4cc899705260f744cd41ef838607ba16dc01307aa0e841d280ef01e90a56028804f12ca0a4c4b442818532321207ac04f01ea256213fc2e70a9107d6027801309520db4261837312ba26cc35b80ef04a209341d286c917ce1aaa0f7c1c7130903c600680d50522014c027897d12f225ec149829512fe260c1ea83db095207ba006c29100a600340fa82a1054603c45638a2b15b22b742548be304fe0f6c0f7c281097503c607881ef078232240f7c0f103ea0a8c150800d01aa0a4458a8a45169207ec0f7427f80260d3407783a506f907be25481ee81e307d415182a1001a0a4413f82ff01e2057418d82db15810c6e0fd8ac285ff291452482db89520a0213fc1f505420354148895118fd03c60fa82a30542003414880f112a22d22078c1f5054200344ad83ad052202940288019095203c41408a8715fa04ec05b827f0bfe110c20484e308c60bfc1608b42850302940498c8e80ff068c03f427f814a028c049843d08c60cac2368b4a83eb003406a895b052201445868a3f14fe04ec0b98b3901720bec1528b3d095231ac1eb83df097609fc0298ad301e22be40e181f5088205da13fc05315a605740fd8abc83eb014c56981c3008a14ac5ca8bb1186601a45758a1f035e17120b9c29112a10036635829d05360a5c4ad80d500a205a45418a4116820d64006864682d30f74635400d85360a5c06a805315aa2c3c1a9801306ca03bc0fd8abf02ba256c14d829701aa0144541813b161e12a40298ad5126e0c04051812302520f645548a1315f601ac006827f09c503564ad8291014a024c00c801302d2035413a834f02e607d414d829d149e0f7419441f5809e0a4400c801304ea0d3c052809300a22524636895d06b2256419481f506e626c20b9c2db0952107414880190026035413a834f12b605a4052809300a205cc140829b065628941ac86ab0d9e1b342a4845905cf30fc2eb4281852205cc009801901aa013c13a834f02d2256c028894906b21aac14880a50126013c19586cd062a25620b9c95b075a2fba06ac29105b603541a7801303f6006413c8c99096e100206ac16905220c6c06a83a302e60a0414e8a37149d0a06027828082e70c6c06a804f02e60a061ee895882e70b6c254895b02d20c6c06a817306b204ec180805318be0a0419082e705be28b44968a33149601bc122800c86430f744ed428186020b240b9813b18be0f741408a3282e70e8c1488051146e289206ac31b02d20a444ad805101aa0d645f18a2481ab0c6c4ad816906020b6c148805300a20c8414e84d109522f8c5128a2d125a04ec35a89db05be292c1228c5f146601bc006c1c3016e0a7402284f9176201545d780d5051e00340b98bb88d6b0a445f182c90502317c5194281816200740298a2d008a004c0e1828109aa28a40ca83fb02e11346052809319010c8602780a501260cb44ac431b92b605a418082db0522013c14d829912ba1b14135831b078a2dd218dc04f12ae0fec4a5826b129e01444a4813b05920a44022831b064202d449c82e916ea0f7c35a432189a20c8218dc31b1299255e034806f12720b7c4ab494d809e014c4a6815d129e01444a4813b0b960294051804f081211c44af46c582d20a6c16d8299009e25742548a4682d30b6c4ad86c5135a29140278955054a292451884a900a2288c09d82fb0172014c5158291008a290c5d8852508860fb41fd8a27004205740b44a3180a628ac0e18c5f1461290e052806900de275c62c8a4298e706145aa49ad85b60d3c00980190522256c1d68275135a129c1bd8bef80a20d8a58ec223185d1b161488c8907aa28da16dc6c505220b6c0528093065a28de3318bee92a30f745f146c5809e1b141a78951146e0a6c51c46c5809e0a443628b1d1472266c14e84b7163d2c763628291009e0a6c63784b712a11b160278291146e266458a82a5163212de00c801304ea26b41ef84a506f90b6e14884b706961b1416d8c83146d1b16027834b096e320c4a842db89720a4400c8013069609d425b8c7305b60b8c4ad83ad00a20a6c5388b1d15460d641c083630d8913e605b81c30aba13e426f800100b132461ac864699170d644d8c6cd08621b3a293c1c70a4d198e05280931361181626a860501ee198a641c0190026324259dc3a304e90a060e1815d0346135403f828109de14ac0bb497580a6013c0e181c112e925be0cd81a312dd26c6172832a92b731ac1ee895a935b0d3c4d6495b967631ac4ad8291009e00640098c97191626fc1498c93136126b664c8c82930f0be402780451936) (ReplayFast.packedGroup 6 0xf7c52e815d18be29a405b81c309760fdc13b843d05920bac20489ef02ee06c403f408f80a20a5414b829b1505015e01480f701ca0a5c14d808f07a22cfc09d8056811f00ac01480e5052e0a6c14e80f702e62d04254800d020e007c14884290bb2168404740d1874e0d4202bc3c5001a03940838029053a0a5c067830106b2015c30880d10a260db430785990c3a0eec071854881cb03dc006802b005203d41ee8155005203dc02780e482ab0294051846e826b049404440f581b20a44050809301ea0df41a883a902a903d6148804f09522f8c07a40f7801a0bfc01581350952107407b8249055615ac2eb85490ca9071e1c783330685023e067861506fa0f2c19e83cd011e015a09ac0f7005600a40068135020e0a440f881c703de013c12181f50cc631ac1b283d1191626fa121c3df18d507d6083829103e20d2c25d41f18032004c13a8c9503ea316c0f841f5894e0f7c1be41f180a6013c0f781f1081625444bf41f18d7e037431241ef809e25444e041c786e631aa09ac135052200a462d8c8d0c1504d6148813506f60df40b3c05107a20d8a09ac61d01ee04d430a84290bb216841e6838d0c25038e2e8838f0666038a09ac13500520344135835906ba185c2178a4c826b00a41488019002609d41b980d10c3a0d641ae84bd16be2e0207bcc6b01ee00a414c829b052200ac02780d507be04d40b3894705d6090a0b3c4a909760fdc221413587be0a4406a802905320a6c0278019002609dc0b38135128d059e0498013011611941214135852200640098c7b04ed03de014800d019e00ac012813502ce31ac1b2834b0522006400983df07a203dc13b8c7b05320a6c02789bd138a0b341ac86aa81ef0f4405a807900d20a6417c829b061e0a440518053009e01141648b7108ce063407b8983137a262c4e28245038e07d409d84f681ef01a40518053009e01145e783d903e225dc4c9898f130a07bc09d824501ed07c6027804512ea25bc30241678032029416341358032029403c82c70522325400c801304ea0c3c0508093026a2dc41d58154826b00640098275192a0bba07ec5e3079903de0fa84f681cb270c14989b481c715fc1a1408f8732038c285402d88c62da2015c00d0c06013c014829100a200ac4b1829b12a2318a015c00d0c0600a40508093009e041c016802b06b213ec4ce402d809e00a41488b99052625444cd402b809e180c0068107052225444cd8c4f009e180c0068107005a24fc034802b00a625e401482910142024c022801900260be414c8c6f016a0fec2f68277059231ac0a983d106ca0dcc08d899d0d1e1b3c03e813b0a9213ac2ed855d0ab6070c0e58238805b0a440508093011d00ae0278603001a041c14880a101260094016802b127e265c4b8808f811e179c25d83df02b103461b28610811f006400982e901ed015e09d835901f900a614880a5012600a402b808f18ce0342047c02900ae0a440528093011e2c6415280d197962c52047c00d00a2015c53780cf0052041c00f829112a22c5405c80d109be14045cb808f1569034602b802900a229bc1488951162a02e463583d1162e04ec17d83df07ae034457781f1097503460298ac7008a070c63c408f8bda0cf4072405785220b6c006802918be01444a8831b179e180c0838057150e299c52d832114ee04d44f580f1011e04940688a54826b0144029810714be007c049804500d2068c09a811b0ade059c544852505f630c209ac1a3069a13bc2928166811f01440298a5f03860a444a88a870126011400980f1024a0d5c52a851f0a3a01ac09a853f011e0c4417b81e9150a065416f808a86af0144051811b024a29541048a65031a06bc121434d834601ea190c0a3014208aa18dcc5f00a6011418d8107019e17f463583d106420a9456c8afd168e070c05b8b670276137c284855d01fa0ed43094321820e014c0228add16922bfc5a681c301722d9c09d8bea8637014454382a515150b6e014800d02e60b6c17fc1070c050b9e0f2821704750b6e0288c69150d0aa615482a105462d22154cb39054a2cf20f8c0a30126006400981f108ce119413b424397be31aa07bc34b04e900a6027800d133200a407b41f580da058426540f798d6013c0288967019e028c1ee83d1136e26e407b860103ea013c028896702760bec029897d014602840e180bb177207fc11989a281ef013c1ee805112ce0f444dc813b136e0bec1ef80f1074a014c4be80a301260d9407b896d07b2263405d85b91842268a0fac3d9131903de02789b70236014c4be8291014601140928943097601a401280b5192a26ac5f283d909d626340e1855c81e30284049815281ab006400983a1167500a60278169136e31ac028896713320a4400c8013005203e407b83d707be0f444dc80d5097603c4233846504ee110c0fa40f185f6014c027897d0146024c12182a9038603c2154c2a900a6013c4be80a3008a2ec42958b8f05b50aa6051804f00da0b6a121c0a30126013c05d80f183d6263206ac3df07ae0a44254837301e100a60278169136e31ac1a9805112ce26641e889b902760d6c1ab82fb00520dcc06a40298c3a17f412180290c35090e02789b7001a01444b380cf00a625f449580a3008a00b414f849f07b2173c4c68163038602ec5d884cd0486120a06ac29106f6035425484c30746))) (q (q (ReplayFast.packedGroup 6 0x18b419d865292870e6407e46d780e201d416f433b844201d40f28c1f0dae2bd213cc34f04f10cae23183fe86070bcc17782490576304216cc44f0b21030e16c80c306060caa008c33b0021182e228860a90c312444304941897e2ecc30c45b7959629cc0ff8b08846b0f9c21285b68373084410f8b55046a060c0dc493f84222daa49bcc0905fd24b6232816d080104b62328400807b04b417584650079101e231840692570ea41a849259606102c562417b839605ea2e6c40b0396173248ec24f005121a6244839d0b451086210882f1076107c41a447b90d211ea210c421105a10944144421884210ac419485b81a6044a2f8ca4f0536292202dc01d00b5179e22d845710b514d6036806b13e5057e0af81970a6914ee03681c1032e14ea064c0c91689172e21a840083ab07545d0400b8016003c2e540498092012c1024445873a164218fc48d0be10bde17b831e881f0864207422998ee179c44b413d827a08a4222490d842a168a222c0bb05f614ea1bdc37b0889242e22c87f6920f113c22987f889af125c26b8b8691ff011c5e648fd80ea01c40db862c811f0b2c04748f385fa091414348ed816e0172469c49509ae2efa446cb7f0e2d21ce1cb85a286bf033c19c835e90df0a5c5a048699846127a100c21f040113f602984fc85e30214178461b88a2186a433c45118a501fe059807e8927121c24944c1878e305c26048638722134a032c04101dd00ce019806487eb05941fa4861978a127a406c3b1170d1c3610f82348d5f0e3c1cd86ae8dbf0884386427184e21b7a3c9c09706991afe09f811889ef13dc35f891c8ef709841a842df85be2b8c50081a315591db6048809b02b1091e03b82468ebf032c0ac4753806e018a39ac2170a4916362c681c8848f091c00d471b890a310a38bc211044208da362c2111779198e33186c48e2b088443946cd8d9a1e4c3ca46df84c2006a366c223044e1eb2364c00d0c7d15ae0a2856a8d8b22cc113888c8d7f0ecc4894343843e08441a146b781d607f235ac20703f91aae0b681be8d4708845d4460f8c1e1c6c1db87168d3f0ecc1d8880c825b04b425d468f914e089c44046638446088443d4625874a302a27ec43508310bc61d582f089370c5422c8c0e8707126c19a82bd07220edc30a84fd0705112e0c182bb0895186e1f284448c2f10bc21587ea8c2b0edc30a4389890e0e2230ac33516f90d762d3835c8c2712c411183db075918361118c3684bb09741a8458b892a03e413a858b06bd0f561ca87fe833b1144309419988be121c0cc85a30b920f542e0855108f2065c3064199833217042d38b93188206743064613893e2d8c62045bf988e16fa2d6c1e50a2515b62b685ac8b1f3064260431b871a163c5a941a1862e03f20ccc3e508f206640d0831b0c1913ee27d844f08aa114443444bd892a306425e460f87620ecc38a434b869618361f284468c172ddc6294605872a0e34486460181f229aa2fec48707a917e62ab834889bb122426e459b8b360f1a2fac1e50f990b0e18182c2838f09341898b83038d17b612684288bd3079423c45e7892e12f22e2c1dd174111ae23585c4865f0cbc5c045e3825e02fc04545c58b8a0e5c1c688ea8b8b23b41c8890a8b6f2fdc24f459987ce111a2c8c48514f5160e0398bec8adf124424788828ad704bc05f815888c311842298455089e218a292cc61097d147e61285488743118c1d04513875a088c63044ff888a11f425f446189fe241c230886e858b091c16244ff88b2116c43044fd8b12164227dc4fb08b6115c43344fb924a117c43744f984462efa27bc3b707622452271c4e3123a0e4c3bd44e3871a0e643bb44dd842e03f226ac8d307321d92268c4851785133626e823689930e7c39a44b788a230ac629449388be168a239cc450b5911b61298c0888d70e3c1cd839511e5021e05f808688d30d644ee44418b2e159a1f9c3f30b5910f61d984bc83d7032c5b981ea8853122460643c9891a0f22207c223046d06e60f081b887e7160c1a443c98842127a12ac3b3079209521efc3b318950f6e2f485fa87ab0f942288b7707e50f2e60b83c68777088c1a143b5814e0d821c4c45707110a561878294875b125c11184be864310941ad83210be90e8613286de865b033419643898856310a1bec43507fd0dee5c9835d8b8211da1adc49309790d5e5ff8348869b029c0ac434b8b6217dc25f4343978a22c2190c5d30a910c6e2db83f28623122c5b24309839a07ca17fc5d1093d0b6e21682da817b02e405e42e9818a019a16fca1113f103d618780f480ff009c03f4281853a0a0216dc45118a90b1e22785f885570cd41c441c9871a30020c4c1c903110a561d58c7484eb088c5c34255872a306a0fac1d5031907c61bb83730d46094c34f41ef861611ca0d8cbd5099105ce3a98211042a1d7a07bc38f01ed05560aa817308b2115c47e417382aa249422e890682ab113c229845111fd03de1ce839b0ed9038e21680e281eb0a6c15440c7818e07ca072c7e501c710c441740d584a609443ed4059803a02c45e38058815703145c2408f805e0a7c1f7825480af0c241e1402b88d202ac235402988ba0fc2006cc6b07ba00ac02b800d00a2013c4b48bd312d50036148802900ae023c028802b001a007c14d829d152612a4028805314c2035400c8013179e) (ReplayFast.packedGroup 6 0x122447041d382da1ad20e2c45706ba219a0d8c04104f1017e1c8805e834708b4576419f81f229b20c4c4a5097505ee5fd862d0bb505e61108bbe82b70994203414f829e1d04108873e829f085c109874e8297086c10a884c8287122413e4139859e2a0206ac0d502721fd20a0c09716e504e640180d5049a1f9206ac0d5100502ae05582f918c900fe01f803b025d04de0b08537031101360c2804c8263111c61e820a811302fc01c808882271a8c44141018202107c21387e482031f9c216882881a3108c4164035806a018a066c81f07ca206a062c21f10c102d61298028815f09b406840ad88b217b2047c39d01ba2ff2046c3af0635000e0018a1513f6065c5064073864a056a033ca711472041c4cd405f857a0b1c1c2405588ae107c1f184770b860fc2026c44f0b31003e12482bb05e1002e12483f480130f0411182270e21001617d80b5059a0e0408985210a3a08c427882bf000a01f2001c00315ca067c55940038346066c55740018002032c4e88003038a274c0e181db1399000e001800b13ad000e0018b9b0001000e0008433000202bc0478939008e000c4e389d3027200245d8852b0aba137c00789cd03fe14440a1814100aa02ac4eb400f8002025c5d040098006271c4e98469139a07fc3184003801e0402000c9d7001e000c04680008007000c4ed808f12720a1c2b38179139a070c02f8131051100060008bad0002014400482fd0602276402689dc8013000c4ed828702f227340e185670012017e2058288809b000c4ed8305011e24e40078ba7009a0a4414b82cb09460ca2026c00313b60a1c0bc89cd011e24e44f080cd03b2102c4e785270a622e742b484df0516001447640018006276c1438179139a070c04789390ace271c026840913c2033403b829d02620c044ee83d300be00044e98c6b029d00060ff817b0a5a2e7428784df18ae0004476405f8006276c1a983be809b278400189db050e05e44e681c3011e24e406683070816194426785c713b227741e981ef139e149c5ce84df17ea275415682d70651000e1438179139a070c04789390ace003c026829b05f227840d8840900ce273c03a81d9015a01444e380730bfe011c2ae8bb111fe13d426f852b0006017c07c817480e704e412289d280cf05e44e6808f12720a1c0e182f90ace0a6c0d8840913c201340e989d303be031412289c7029601cc4e4813700cd091609d82b4818b05e44e6816100da0be4047893905360a1c0e18567008e003c2ae8bb109ea137c295835300be05d407c80c483a705e44e6816100da0be4047893905360a1c0e18567008e003c0e98bb109ea14ac1a9824502e9074e09c81d282f30f3c0a08053001e05e44ef8077015a06044ef89d708120bd40478939054a0a1c00789e1061627645e88baf0aee18f41e2815882f305e40c04287850e2742144c0cd13c10a1e2de89e0848b07fc0624131853a06c2033c14d13b901364eb89cd0386013403382f5001e2784185830d13b2277403782450c6a0a245d88baf02620a1a066c9df019a0c1c2af414193b6003c5db400b86020be40a040098012002c14742b5972227720bcc41513c1050e476800302e905064ed8b6d13b902a60ff817480cf02e42b1400f93ae02a400789db05f215144e6808f027e05140a18939139227744e980b906b216e2007c00f12720ad40078939012a019a054c141138d003e00789df015202542af400f8a8a27342ba8141138e05144ee814313a6275c0ff840b053a0d642e6800f02f115d60a289dd0602275a2b3c0b70ac7023c49c455f85662f2a2a2c0a717410fbe1f7881088d3075403689ce888302e447f443381962742055c29b00b9023e05589df01922dbc4ed89cb13ae023c2c143cf83ba2782165c29b079e276a144c13b03a714f44e3413186b204044e340c58206271a047c23f0c6a0be403b89e103a60fbc4e880bb08ea0a2420589cd03ba04c414380c5061627641658575011d0316062804f17b602b44e3814508d104c61f7802f047e158c2af808f13b215a427485670b2e18d402e893913c2074c18589d108ea04c4219405d81720172098c9e1081627340ee80530ad213a45d7807705f2013405d8bf50a8a24e406280ad0262050c5d881c513a50a26220828883a727840e980c68c7b02ec23a83228c6b0a6c14989390b070ac44ea4545881201bc4ec806d139e07bc4f04441888210ca251c2d713a90bde443822711550b2e16582f688df08644a143c18dbe1c3a19dc221044621e2199c2230e29068610b82190e85027614d82931365026e1cb81a0812322c42a28b5480ef026c048815902a60e942c180d901d6027403b833308561b6c25186c086671b4c25186bc80ef026c048815302b20e942c180eb00ee11bc5fc866501b20cec04e84850c6a1a4c34686610666084c5fe407780ee01c423183c116e118d604d809102b2054c1d2858301b203ac19d8bf9013a199410884850c6712cc316c55b0e2d0cee19d809c88df1abc35d83910d510cee33f84a30d090aa62338b6883e7041c51a409f883a0a74154409d8cb2027c04e809b0122054a04ec6330c7a027404d8091037607ec1158635043e07cc36b88fc8377026c0488159074a160a04fc09b013a107411984ab013e027404d809100e201d425a84c308de0f0c0f981bb012202740f9863d0c6a)) (q (ReplayFast.packedGroup 6 0xf6051864e800f028c32781d70c7212345c085db0ab6176428c85d709b203c408d800d0142024c028804500260424085801f000e05645db83d1078a2a1c54480b905f6017405e84df09c213a416484ed0af20c8c21282e708b201ec0f189eb00ce02fc52a400783ae18e42468b810bb21464084810b003e176c2ad80f102361b2400680a10126014402780190026102c0e78159176e090c1e2800715260ae405c82f900ba02f427084e9059213b42bc827b064600f4173807b13e1001e050809303ae12345c085d90a32042c084801f081a05641e88bb70ba21214364800d00a20abc0038a9115062a541808ba514d223b426f856117d20d5429740078142024c0eb8639091a2e042ec85190216042400f840b081a073c0ac83c507a22edc2e785870bae13640068051002602e417c805d017a137c27084e9059215842818579064611640f181db022e02fc073844103ba23cc00380da83bb01440228a8f00ce295a073c06f00d6295a06dc01f03ae18e45c085d10afe173c24280f102360144529821d0b0212c4073848306822dea003c01f000e0d7c06d844107721ae20edc0a500320b020ebc6550d920ddc63541d188ca0a32051c053001a028c0e884188147028c24e820683a3195421c863e83532cdc568840b166100461bf8010833f1234227827882f7021423381be82cf1194312415f88ba0a3a051c0a30352187405186c90c72321c0af82230c0d057e325836b0c222d6c2ed855b046e0844304415396b617442ed857f0ab62e2460d40a38d9206a4050809302b2028c0a9836b0d9d054e0d481cf01461b0c050809302a6067c09480d902be03e433d415f8142024c0ac83c50d920a44028804f14de258c08489e7176e145400e8a710afe0be460d839b0179028e0b3815f014218e4051823303a203e40bd868082cf0284049816702b1057e050809302b21b241b580a10126054c0cf812901b205640e786c90c72057c33b867517020cc42e885db0afe156c60d83470736092433981150cb60b9c33c419f8142024c0ac86c9035218e4051836b0456067c0eb817b0cd1075e31c80a1014608ac02781d10446021a0e8c051044629b20cfc0510d9e1a2c33d8221033d073e36480a101260dc40ac41c181d624aa0d4c6c90c5e18e40d484390146028411980a508e2088c58541a98142024c0d4837702b106a605180a1046618e400681c100a619c4350822309fa073c0d441c18382003435341cf924a1a920e0cc5b001a19c4352841f035106ae187847a8353014c02885b68337113c23b418b872624320b0c3e3083e0fc20afc48f092219da09cc213042a1d1a04ec09d138221bc5a440f58832171420b409d81ea02744dd413784ca0caa072c45913d1038e071861701ca20b2071c83b01c61fb208fc4870912243a08ec06d00d201bc5034117859e04e44f682d115190456233807281f7088c10c85ea81c320ec3c881e50fb1033e24683c901820c7c13c85d702be136405d84768183123411a40b7872e1322059c91f0766245a043c1f3132901f617e876f073223e2033c06b0bc9016e4588b5f0759011e1cf839b0ed1009629e8047147229c4067802500fa2bc40fe805b032a06ac08b8ae7154601844cd8067010e04dc5648ba103ba2c82043c0b7003e07044998b0503b62b240b08b6709be138427385330a0614fc5d5818b01c207a40f38215089e047c2f5407d804a011c06081fc804b07f451c8a19004a29c40678047010e065408b8aa3023a03ec57880b300f903ee0238087022e2a8c0ca8a71035205f408a8ae71592074409b8b04810f28e450c802514e2033c023808715e2032c0e78ac9022a074458280fb0a16140c10480e0822b2de40334087947228640128a71008e021c0fa818d03ae2b240538b0503fe0454551811d0336033c5d18b9e822b011c08a4087943228e40238ae7010e082608e81171545066e5dd8066810f066c0598a39004a29c4067807d80f613bc28280e116de019a02dc0470076021a023c3bf0a7a28e44cd801f023629c403380cf008e038455185010a0e142428d84e500b62b245e08b67160a0744578405b83b60754582820915cd011e51c801f0236033c070850709ca14142778501008e07f40928a1900d202c402d807b00fa06541c283af15e22c3c616817d04962b9c2638ac8877f2dbc0fe43af808605c458a83fb053a2c7a1c2c0cf0166009407085010a0a1424277807b03362b9c0fa81d7159203ec582438180da01a450240b58736094c1f980b486bb0f6c617434b88460f8c48e41c78762071a194c48708ae2432192c4870c150836279820c839315340e4431b9222114c478430b863211ba183c22309990c165ec8221044e1d2a17ec397073e1de217ac8ef089e23c216bc89b08a2227a169c2d30e42114439142d388ae113c38f42cb88b617a213ac45d04e9034621380d08153072c05442c7892a10f204ec299013909761d3825c80b702c402d40898252022215fc0690a69051e0a38118857b11441a542b5889e13fa156c4950c29071e1ca81c6826b0e5c16940bf817e04d2153cc7116290a3e1cb8253126d078e0f18478851715b4153428987661302143c21f040509f62448bfc84f3309424f4275873611b2047c489011d09b610d845b09a5091610c84d2846309d45bf840e83df113c28f41df890e) (ReplayFast.packedGroup 6 0x26c1b883a10f361e641cd836b0495026e09b805300fa109407980b3090a1e843d283a101361e6209bc0b300fa10ac3d140f98a8203e4101820502ba072c0bb852909960fac19b8482816702cc03e842b016f016c3e840b382b6014c09b836704ce0e8403e842501e602cc0e080b70495056e0298137074202cc235805300fa10940798762826f01f4212805301e602cc4128491026e16441338399038207d2079c44f10620e8412340b382b6014c1b8807d00a61d8c05983a106d6067c3fe86f9100e1fbc1c187fe816710940f9838f103901f602980b306ce08bc0ff807d01660ea402980eb01e60554131835081e703cc4138591071a20820ffc07d0166014c0f1c267038103ce07980b38166076e24e8421083a03d2059c48b00a602cc1d0815b0b22073e3fc839b101102ce05981f2826f078c2c840b38f521244029841d02b616441cd81370ff101f605981db00a6099c1b8807d06ce08bc0ad859080fb01f423181ce83b702cc0ad80530916076c0fa83a1045616420edc48b0166056c0ed844503e5076e059815b00a60e8411584d082b7014c20e825903fe076c0b6815a84b30e84496846081671cec12c80b301e70dc402940b38f5212440298827073222c42c885d901e616841b380b317150966245873b10120e742c880f31059092e24284d30ba62d6c2c884910f3908ee3c382e70f9108ae11d822a848f113c485422f891e1244449422b91e20e7c3b941c38456070a106c1c104d2096400d41e9873621fa022c04503f9050e0a18217042220f20a1c871042620fa05bc0b70fe60e6439740b981ee07a2052c24d0285014e24e841d014a014c496815280a70294029849d00ee054c05c83a901d608343bd80da841b01dc20e80cb080502e620e8053014a12740a9820d0172029405e822f0922090c2c8422f8f2e0296117843100a610740528365041a091a073c8c901ce2342123c7a9106e1fe4383881507062082117c41d014a24b4218841d014a014c10684610f52209c3fc878f0f820e5c62441dd84c203b2052c431085e20b204fc09f050226ac14f89b680a71074117892d00a61f7402984311011014e117824700a61f1412180a50f0a1e5c3ed839b184d029603b841d03ba036a029c247048608bc20e8403080209242318053014a0e6c462885911ba223c10f88b4848f08bc20e8431048e1f5c3c787a9184e0e3c4104247889a2d5c20042438486239c22a885e8487113c22d885c84770e741cd876e846b084c0c2842909021b8a117c49d01c508ae10882171091087e0c2809083bb097c19541db83b610940ee421d85ea116418d4209842e08443c041db8412076a0ffc1ff084a241c41b41ff83fe24a42298904841b09ac1954209889e116c43541ff889e116448141f58e76109439b41f3900a109440441e98fde0e7c39841e788ca1aaa0f1c1e3084a20941ca880483c7181441341dd96b21e3a0edc92908aa21b20ebc2130f05073e20e83fe829305242f041c390aa084c456417588ba21ca0a7c14f02ea085410d88408343005c0b8419f871e0e6c3f840ed81da006a0bac219029d05be245838d07620cba0b4c3b1104103ce2288836811f0cc404740f1843221a205cc0f301e21daa023c0b9008e2362040c08104ed043e10a8227101a043c10685f282c7084c249415f81f2234a0acc0f9076e135a0a9c7ed01c61e5c3d78227092208ba09dc22d01c6110c1038b088127024c2f388e4822f0ccc43e8333044e228a085c487187503ce1c9839f11b503c61c8876681d31afc09740e78722164206fc21f063a080a029c0531146085c4214005800a091a06dc00502dd032e00282708037001400d40bf97ae1fa205ec1a10eb6086c42740b9873a0e6c3b340a9843e08da052c42908fe1642014c39b04a6057c23e847f08e600a2051c27505fd028612482950799024e22f845110b9019e23380850379017624884a080a7084c108884e80a307943c2404f89b60f32022c00501d2006a01ec0cb0611007e198827c803b0cc4297400d892e089c2c74007842a21a2002c6030d9231ac1b88643000e00f407980f903ae123c05186390d9231ac1b5801d0bb6156c2ec85190ba215fc2e78005090a0034198801f01be193c0288163008a013c05440518146001c3648c6b06d6193c31c800d03ae001400e85cf0ba215fc2ec85190bb6156c01e80f9003e037c19880f3091e121402282390386058c0ba804f8a5214bc1f485ff0995007e247801f021900f63648c6b06d6191a00fc48502a6306c19881cb0962058c1a381750476008c5ce84df11d900765c08b5b091a1b2a00cc39509b90016050809302b202845db8004802710940cf4005800e004c078800d000a007c01e8107078a0294029801907a22b84517812913fe007405e82c9059a0b0456f403d80a6013c1e88980803f001c364836b192100161e2811b014a014c027801915b225f408383d114562b6c091812902762a5c4fe80d3003a001405e8ad705920b02009c05302d2004c17c82fb07a22b6a009c05315b20c041e88ae0800f075c31c803d091a2e042ed855b0bb214642eb84d900a60144027800712c2297c078811b001a02840498045002604240ac8bb707a2007c1e28a6114c6017405c82f909be138427480bd09da15e41648323084a0b9c22c807b03c6278c03380bf14a1)))) (q (q (q (ReplayFast.packedGroup 6 0x4c465839d01ba0d241248c5d11aa0e2446b40138d2e1274009803d11a9004e0298491093e17443b0848511ae115c0c588ce8017001c017800b03ae014c248849f0bb6156c3c688370f7e0794386400b805e014c248849f0bb6156c2e8857f09e6001c24e8207001611945fc801102da074c62e80db03720364124825f117622dc1cd83488017001c014800b100e004c4158457106d004e248805309420e3c40f400b800e014c248849f0ba2169c24e82071562004c0aa800a8053001c01780530922127c2e885a7093a081c257800b009220ac0038807010a119c10884b1095e17642d085d100a6302460a824903ea01cc0144049893a081c00380530922127c2e885a7095e002c4158053000e124424f80490ba1002e029800b1055012640382750fed00be00387d4802703ac057400b80161ada003c013000e014c01780070f2900be3d4877f03ca07ba009c49d002601240e98c5d17f200ba024c0530092004c003820502e61c6c39383930f3d0126009800700a612143a5888b0a92113c2e8887103162212009c007093a081c02980130a9217442bf804900222fe40e98c5d01b60364124825f009612b41a4821c8097317412485490ba21e64025839b171a088443a404b8afe12141a4819f0b45012602980070a9217445c985a7093a081c3d1845107ca0c44433816504921ad435b814301b21e6c05a87988027001c24e820700a619bc2a480130ba222242bf801103a6317406d888101b2092412f81e90691004e1f28451093a081c2a483110ba205942d38b930d6a1adc43380d91102092405a8090800f016c024801300a6001c248849f0ba61214395878304da0e4c3e640498fae001c0298491093e176c2ad8c290f1d001e0098007093a012c24e80488097074c0328c5c80932fe401ec1d303ba3172017c04100360984077401380b6004c01784910fae1f243c187ad0f9a084c1c782d8805f001c0298491093e175c26c849d040e00bc5fc8c5d01b6097c12d8b8d044e045c07288a4805f127400380130922081c466869b02da317406d807d04be0124073401d82f600f40334013800e1274103801183822ac413080da800f02dc02580530922127c2e885a708a218640b28013000e1bcc050805d07160044051802f0181004638980f10dd5001e00980530922127c2e885a70c320594228804b003a001c008808305b20e2c248849f0bb6156c2e880b9005e02a4078823a81531ca410f8724802311443ab801100b9001e00980530922127c2e884510096001a017c49d005e1ad2041c49d029e056c35a83a3005f020c07740078e561eb400387c88027014c02580130de60284248849f0bb6156c05486f08027007402980bb00b60d94248849f0ba2169c4338619005e2e4c52c83e50b9e121431b87cb002602ca05dc0530fae07cc3e040a389221be405186f68097016c02540118922127c2e885a710ce12141f2852f048218640178b9314b2173c2a080f3117a0a1c008404b8fa2014c248849f0ba2169c30c8165093a081c35b849f0ba2169c43382490c3205941f284511726173c05d87c90f5a050c07980c4803b055c0298491093e17442d3849d040e033c00e82d300961bfc37c81db01370844378404b8d6e059430c8700803b1274029801d040e1adc07580ed006a14f4221899f14e6041c51d401d819e12740298491093e17445c985a70b9e081c02584fb013608241f2861910ce296402e8165005e1db4022801d01e608f41a980110f65012e248804b06861eea025c49f0ba22e4c228804b08d6164410887b301461ec2067c49d00a61244103849f0ba22e4c2d387d10f9e18640b286b70f9202ec3d68395009603160b1878281831bc410f86ec8137014c0e180c50f75007645885cf0a821744279849108a2007402e80f3013631cc3d940bb8f92028c3e34091828621fa014c0291185012622784531191004645885cf0a8217442798491090a1b1404881870a5e012406b801080971144025407d83fa317406c824900f9012e0ce83e5096e059412481428027127c2eb85af07ce104c02584d90336004c05d80c1089e07fc2e78541033a033c29d82250405081610c82110e9107fe1f38285082107d624e815281bf084406f40c1889e03020b0c45702c1047e242811e83e7084406241db872a12820d5c44f06f502ae14d80aa81b7036c022417385ae115c22788988287019c22582f08143050c10c82110dcd00a610884b1095e014c46081ab0052302405088b682871ba410a8710803b05cc24f85cf0a8217440a1814f090a12dc1f28249038207cc00e8213114e076c454401d890a026c00e885283e7053c0b984b7049207041f2849f0b9e15040a18485042e084404d884703b70cc424141d7842e084442541cb8396215c10d87608397085c10c874482e7123c248856f042221da0adc15b014605ca0d5c8bb0422232a0adc15b114a08543ae417782ee22bc10a8760833f084402d887482ef0864108875482b7086410887508107119c0418041037e0bcc0f081aa826f07e405740f9820e0022005c00b038103ce24283e5096e0cfc24140ed95620832057c25d015d02ce297833901f102be07680af0035026e428884510ca0a1c385405383b6107449680530412075c3d6407d89620d5a029c0b300fa10943d2805300fa02cc09b842501e6) (ReplayFast.packedGroup 6 0x743764011817e00441b486fa80231bfc00886e50732019c05f837500321bfc18c80c6802302fc1ba8010817f1c2437f80bf02b205bc37e40bf8e121bfc03380fb00320e8405f870281f710c418c81170e0902fe19083b10df9019e3eb80670f51002e231800a810f085c04340af8266216a043c45b034d019e3838067010e209a033c067102a0db441d83430f81021e0b48223092e0c1c258858e80cf208419a83b70b15007e1bb836d00050066096801900060db4096801900060da43cb84970f8a0ccc03340198f8a0ccc028801f025a1bd401a80190fba03ac1b4822d010e041453640198f2e125c3e28333067a0064033c7e302c6163c1d887e0803304b4028816500321f943e283330f2e125c26184ab083a25043f440518fd601443ed80190fca1e5c3e287e9075a17cc5c980bf0c35014602887850032007c3cb84970f8a0ccc3f2806703060af43f440518f2e1f1410b85ac80331f14096879700321f9c057878500a203ce10b8112815f04b400f81430f2e1fac00887dd0f8a02bc00e84650fb60e6c22c80f30f5d02be00f812d090e12243f287dd00230554008401f8f2e04b400f87dd015e0da43ef40af8e5a056c3e280af0461007e3e2872d02b61f8c1cc848901f61f14111872d043204b43f5801f08ae00643f2415b8dea04b40ad83730fb9056e39687c5025a0db43ef8c4d0b0a156c38b87ae82ab0da4001412d800e1fb200cc4350286172c096824308c61fac3c287db02aa0db41b487e30fba0c5c00c87c482ab10d40a185cb096a02d20a1c797092e05b43e280510f0a088c39a40d7844e035a028c7eb00a21f1209ec43512590096193802480ab05842d385c10b4a2d7422b8c2f00aa0d6c58e813d08f104de2f982c68263001c1ba8708801f0eac233800e82030ecc25e40d7830a0404333408381ae020c596829d1349045e227827e81eb061407a40ab881200aa011c023047e02aa007c3e5010a0c0c187800e822712641118524820312b4258820b0262153c23e85fb097d03d61f284ad096204c200ec16d003903460758350819f24bc49f4073964601cc53a40c787660f2c16340bd911a05e205ac003095502ce25c81bd037e073406340ad88a2121c19285fd0af609240b285b10285028e19880ac8133159404c834d08e1011e0d981ec8007000c004cbd301e9000e1038047001206ec0fd84a9186a000a041c2a50532268a023c009019e011c1038187020a020a04ec175025d020e21f875303f2034405184a70976020c1bc813701660c9c4e08a930226041c0ad87008107028c1b980b504e501961ee819a808f0024067806505d2070402340658382081c0328117045a0de404e802b01aa2caa032c6f503da04143c2843f0fd61e5c3e287df02020794300401f8f8a0d743f34009819e020c068801f0ea610fc032818b001102762618b608013055c11683dd0226002406b40838e5a1e5c3e287e70432088c1ae401f85d2033c0c58207094e007c023c43f01060de200fc1df06f2007c5b0804702a9007e37a809d003d024e372839d0df1007e05e80930e5a1f7400f87de81a30344080883283170314103415582aa1cb43cb87c50fce086430640cf83161d4c10384a9125a07dc015822d0322033c0cb419b8aca0cb20cbc22d03da00ac08b878515762ba40cb8af6818b0dcc0ab4009860a002406e80c4819f1b34067418b840e12a40fb8402830f1bd43cb87c50f5e037c3ef417b886a12aa0bbc7070dda079437940ad873602b20bac13f0ebd007e1ce801e82e715f41a24005800a0bba0b5c48702e9058e0b18801071e20620b1c38d07a9003e0e2800f0355056e37f86fb0e061bd40ad86f681530884054415b849e0a2c1a540a98b7e0b2a01ec45700790176054892300ba23a2087c6e507261bf2074c36502ad022e244823480ef1254144407596062c1414d8994809b1c1437687030e0e013437840718eea22fc0878894807f00fc074803b0115000e03a807700e2000c47e41598e0e0c5c37b403f807e178a0a7c437125900a60148393073a1ffa01ec42d007904e609c8765042a22ca0a5c77d07322482012c315004904e610c82110eb1045619d82f6822717c44ae40f38422168c25985550a9e06e204ac08504ae0452045c0e90116025408c40cf966e2cc414e89a881830304067892681cf287459a82d11651036e08982270d4622a206bc9a7166a0a6c59740cf88ae117448440c58d1e08841118874815323ec05440c188b2115c48040bb86c206da022c04502d6006a05cc08714d902de09c814b0eb102d617580e880cb0d3c032404b8542012a059c0b306260c643fc40b3904e0c543f940af87661f8a054c8e911be0c5c47140a387520eac13940a1844e0562041c3dd0105027e38c83b70e39027639680dd0fb9024600b80ee8107027c04e407d8ea60d42024c04900fa0a9414f899680fb267c1508b1080b70a9c02d8c7d133501ce1ac8b1a80bb0c4c484405b98ce0a4c4cb405396362b342058b2480970a5c5554049963e266c1518b0e807b12242bd85ab04a20fc42408428805f0c9c01240298e660e3c398401380ea01c461c400b880a097c137801a800f001c3d380070e0a001c005801303960eec0174013800e002c00980530922127c2ed855b081e1ce2009c00b00a6124424f85d10afe001c3b08177115e)) (q (ReplayFast.packedGroup 6 0x183a000c06b0016000426182a90fe100961c5800100d6058c26183e10fe10006035800b059200041cb839b006e1ffc1b482c901d60dd400c800306e6009201bc06b039e0dcc48d4001859201ac111849700ce000401f8037085a00641bb881900760c5c260403f801609240e0803e806f11741f687b70422033408540018c92019c22e82c90016065424b8017007e014400087b7090e08442d185c9064a150c2a3803680a301ac033842d06de0062014c4270031002e035800b06ee055a005c0071046031400c800b0e66206c3e687ff00521e7c007825101ba17e4207403b8d3e206201ac03b104100c60188035176a02cc03e400b80ae2fe4005801181963172005c06700ae05b45fc800b00ae016402f801900a201a400887fe80a310744964011891201442d185f300ae01ac09e801111ea224458e88c68023122418a824d00220b540f0807903cd01ae003882280bf001c02f836f1045017e034805f0ffd01a6227845911ed017e02b814f00b2001c02884890b4617cc496843b0eee20d4489835b011e027a02cc0f711d60e7c3b8405780a20156033879f0f9a00ec28940518e6608643e6404d989a155c207404b8106006201fc7f104a61ffa01dc5f50f1500ce00787a51026057c412402d83c60dc40ab400180aa001c31d80010432195c035806900662a9c090864d073a00b2019c5230ab218c42078000805b0dcc3224001800201bc036802d0b2616c431384490c5100b632b80010c4601ac03783870556187c1b486208003195c000802d00d601b4019865f0cba301c27985550e2d00ce019806f00d201b401d867d0d12021c29c8b5d0aa20ad4343403b806601ac0368213041e13cc2aa854b0b6201bc03682370d32112434a40338066088c5e440338cda0884335402d809a00cc016804b057e01a40368149140201b403482bf028e2794505803b07020d6401f404b8066012a016c193005a00cc035806913ed01360a2803300ae0f0c034806f061a2882025c06900da283a01fc69104421a0a019c051010a01ac037806d00661b4436e804b08920edc01f85ba806701bc026803280a31b84035806f00da1a6434486d90392301a026c06b00de01a409a804d0ae2163436a404b80d61ac436e86e100be1b4201fc5950d8e0e1c1b488008077051c1b140338d6616d4356400180d601bc03684c3074a00043128033036a06bc01d8a9d024e0ddc1b6800303f900ee31281af09860aa40b3806b00da0b140928a9b00da01ac54c837700d601b40618a9f052600ea019c4c30552059c019811d070201a403682c50586280c504829306ee00ee0f8869c806718940d6802d06e60e940a8812f09860aa40b3806b00d20ddc01983dd04e624ec028804b13e900b61da81188003130c02c8377007e00b4116806900da0db41748003020a07f40b88191007624f44f28a0101f2000201fc059074a0db4001803f03f901661bb805901d61894037806900da020413982dd05d60644503408189860fdc1b680b480b303ac06c8625089a0ddc02c80190c561904322863b042e0e6c0524063852e006202cc37705d21894035806f06da000c091805905c22a8202cc06b00d227d449d83dd00960062026c06f00d201b409a8c03089100de5aa85b30401005e1d4801701d60d9429e856b06c5005e075853d06ce005c00383a906d20d94331804d006e021404e879306c23142026c36906ca13140e84037845a0da4103892b02360d9c0ca8277010200dc50b80b900b2265200bc369000e081c1b2892b002e097413085650f26177409f8063046601340a94081810224aa024c049003101d61728326809b198c03a403d887624b2008c39b0935003e04986ef001e022c033803d00221c0422b804d090e1bcc38283e5015a12cc376854f18e61bc2007c00f0dfe0e3437e408b801e019c0088701085a10ac00c870901160dd40b1408b80ce0044380842b0e121bcc2168019001e1bfc22b804d090e168c2f9836f0df613e4377400f80ce0044380808b0152019c379803d00221c0404986f10e0a003c11086ed01ea066201ec0670dee028c382803d0dfe026c1b9804d00221c0422b848709a616a437c82db01f500f602680110e02019c37b8397014602fc37d83690df20dbc01e40bf809a004438086f702d604da04dc09b01470044380806708ae01342438709085615242e988630df9026e1cd83730df1024e0ab80110e02019c04d80930df20134051870906ee00f601e8018815310b407d40a380221c0422b804d08561c6a04dc6e500221c04243813100321bcc04d842f0a92174c0338457021e091204dc70902621bcc37280110e02019c22b8019090e0c2c1b986fe80230044026c09b0de5004604580a30dee004402686fb092a130c05f841d0022019c5b086ed0de602a437840bf80220ddc26180bf003e05ea05fc6fb0032019c3818283084e00ac5a740a38022019c02686fb017e1be405180fb86ee006205fc37300210136026808b800e1c22026c36d00231c140898117003a1bb403380fb08c6004437c848902c602fc37882130af616c4026837d0492022a08bc067022e113c38241178dca019c00886f90912058c05f86ff0de60c2c10c801907be0dbc37d41138dfe056400881630226031c37d41138dee004437c80bf06de006437f81c70df903ee22c845b0dee) (ReplayFast.packedGroup 5 0xdb409480bb0002106c0c782df003900b6003801b05d208b400a8373001e0db404b80a7020602e40a080d90252106c00085bd03b206dc016401b800e0ba41168373001e0db40ea817d1742029c08180b901b217540db82df003a000200ac00706e61b3400382e9045a0db4261801b01b200541d284ab001e04a40008c13005b08b400e819103da0b7a00ec7890f0e00743bf401b820a02e40074015800e0ba4116836d012200545f0804b003600e4020802518ba10fa012c141001e08b40f5818d05be1e2439287830f0e01343bf401381aa2c02008c36f000f004c003802517f20042012c05903da081c02b81a2800f004c00380ed00ae04ea003c0250076010c034805f000e121c01a8632804b00b4009802501c500b60168013004a110a016c013004a005c02b822d00062c2200ec1730559004e018801300aa00ec01680f10aaa015c10c82368027010c01d80370026007401f839b00610076108822d00ae00b410389310bd5004e1168057005a004c00e805903da033a00ec211005a007408f84970bdd004e116805702c600bc233801d0026081c02280950886038c584402f80b20844289402d80ce113c016401786d200bc0038367002e0144033401786ca017400b815680bb00bc1b38369088601640f6820715e500be1b4820706ce0da403c8365180a0174017407981d603a2038c22302bd01be3d28067083e1e8a014c02900cd006614d801880db0a7400c405b86320062028c42d003100f61118555046d00d601a800f008600f401d80df006d00d602883650069014602a839d006100d602d861300a20e6401a406b9026031c412400d87620032003c007105d01a6003813880bb001c02e405f800e030202dc00709a9016600380e080af001c3314055800e1cf2028c007112d010e00387c2807f001c3fd403d800e205a01dc0070fb100de00387aa806b001c3a64031800e202a016c0071071001613980430746119c002402586ea001c1b880370002098c1d3836709c6003c01684f7006a01c401d844d08ce02dc0188487004900ee19a808d05760bb418783c70b361674450889d0e9a0ca443d4037874e098c06840358f72225c05089148063134c2d185890b3a17cc1148b8b0e9a0ab43ba4025924224640a58100800300043e6400b80b60062000c001103601ac005813d0f16085c02a400b8f3e009440e8067163a17dc26c800b006a03cc3c5400b80d6002c00e892d007a1fc420e80e50031009640d80018f3e0004243878b0f6e035c40f400180ce000422b8223092e121c2f782110f6d0006005806b044600941b48001077a03ac1ba8031000604141168b070172))) (q (q (ReplayFast.packedGroup 4 0xac45b78007164e00142548b3506de2adc20183ee801700643668a3d134a003c0838a79029a002c5994019878a005e5cd8b508007001c007800306de0ddc40788010f421f3c198858b076e0002001c007000a08b41748003022a26942548b3500da2cb2001c00706da000a00ac007002e0dd4001c0030009004e02d804e80170ec40004005800e00541b780050016004c36680328017001c00a843900162e8420c4015845a1b3400a8b01000e1b341748995000a0064193807516060b8c03681891611006636682e9132a2c1400c8b02802b08b436682e9132a018c5814013802608b400586cd16161b34174899508122c0c00c8bf31609004e003836f002600140558105077a01ca009c0ab001610240c08053056e0abc15989a116362c4c0118b2080171e4c002c6cd045a001c00a800509860f5c02384ba800b001c00a84c3000a0ddc17483dd07ae12ec1fc83fd00910016003801506da003c002810500350016003800b002a130c1b9837707ba2d8404480050025002e003801506da0414005801b02ee2bb200dcb6f0171002e003801503420ddc0d8800706ee0ba41ee800a802b001c1bb86cd000e0db40828007005a0ba41168373001e0db405c83d9002a03bc01c80bb0049005600382e9045a00541b9800f0172036401683d90036) (ReplayFast.packedGroup 3 0x14009822d0d9a00ac59b4013802a058c01486cd0f7a1f4c41282110025001e002801500321f243e786cd0ae6001a00cc0190f72004400a82111002058c3d0880f183615fc01e40198032004400a801b10ea01c445c401b802a02f43fe40198022095406d87b504220d740048812800f00443e54005800e0012005cbd3000900260048004800f007c00340038006002c0078007000a07ec06c8019078a058c1e6859f0a2e042408686cd126a01dc55b84a70042055c5f8811b025604a455284bb143604cc069844d016203f40d2807b09de13ac286851b01fe044400680ae8017000c00582e900320f140b186cd00ee)) (q (ReplayFast.packedGroup 2 0x1b34064800308ea28745678ab901ce057400940078a7a019c00d81e50012001c00b8475045a0044111877f125a01ba008c0150006006400483dd00ca058c04c8011035201aa00bc005002e1b344d3810714f9006e00486cd0472154c5ae8c2f075a1e9200cc00902fd004e01385df00fd001e0048067000e) (ReplayFast.packedGroup 1 0x5800f00061eb40018795000a00540b187cf001a0002001c01500ce006400d81e5000e01845b782b1045a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16008 : (runProg 6 (evenMask 217) (s16008,get4 s16008 0) p16008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h76 h80 h84 h89 h90 h94 h96 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16008 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5150 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1363 u25 25) u28 28),Z6973,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R (R Z2608 u113 113) u122 122),Z3939⟩,⟨⟨Z290,(R (R Z5433 u91 91) u96 96),Z290,Z290⟩,⟨Z1771,Z7266,Z1771,Z1771⟩,(R u57 Z2945 57),(R Z4386 u93 93)⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),Z5741,(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨(R u7 Z1995 7),(R Z7733 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3412,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6815,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2310,Z3710,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 Z1557 63),(R Z7026 u55 55),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2668,Z4087⟩,⟨⟨(R u71 Z327 71),(R (R Z5506 u91 91) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1831,(R Z7356 u28 28),Z1831,Z1831⟩,(R (R Z3093 u28 28) u64 64),Z4490⟩,⟨⟨(R Z676 u16 16),Z5841,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z2054,(R (R Z7762 u28 28) u55 55),Z2054,Z2054⟩,Z3449,(R (R Z4891 u76 76) u120 120)⟩,⟨⟨Z1087,(R (R Z6847 u28 28) u55 55),Z1087,Z1087⟩,(R u126 Z2386 126),Z3762,(R (R (R Z5095 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5222 u93 93) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1668 1),Z7147,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u71 Z363 71),(R (R Z5568 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1920 u117 117),(R Z7547 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4580 u120 120)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6723,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z2145,Z7810,Z2145,Z2145⟩,Z3572,(R Z4924 u96 96)⟩,⟨⟨(R u7 Z1132 7),Z6876,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2450 u109 109) u127 127),Z3827,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5264 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1746,Z7222,Z1746,Z1746⟩,(R u62 Z2792 62),(R Z4204 u96 96)⟩,⟨⟨(R Z461 u26 26),Z5666,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1960,Z7624,Z1960,Z1960⟩,Z3352,(R Z4663 u120 120)⟩,⟨⟨(R u1 Z823 1),Z6751,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u108 Z2222 108),Z3642,(R (R Z4987 u96 96) u117 117)⟩,⟨⟨Z1182,(R Z6900 u55 55),Z1182,Z1182⟩,(R u80 Z2500 80),Z3873,(R (R (R Z5130 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1461,Z6977,Z1461,Z1461⟩,Z2613,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z295,(R (R Z5437 u91 91) u96 96),Z295,Z295⟩,⟨Z1788,(R Z7275 u99 99),Z1788,Z1788⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5750 u120 120),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u71 Z2018 71),(R Z7739 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1044,(R Z6822 u99 99),Z1044,Z1044⟩,(R Z2321 u61 61),Z3719,(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5178 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u63 Z1571 63),Z7090,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2674,(R Z4111 u120 120)⟩,⟨⟨(R u71 Z331 71),(R (R Z5512 u93 93) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1842 u44 44),Z7372,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u108 Z3117 108),Z4516⟩,⟨⟨(R u80 Z689 80),(R (R Z5863 u117 117) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z2078,Z7774,Z2078,Z2078⟩,Z3500,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨Z1103,(R Z6855 u55 55),Z1103,Z1103⟩,(R u126 Z2393 126),Z3778,(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5229 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1712,(R Z7156 u99 99),Z1712,Z1712⟩,(R (R Z2743 u55 55) u61 61),(R (R (R Z4157 u20 20) u84 84) u109 109)⟩,⟨⟨(R u71 Z367 71),(R (R Z5605 u96 96) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1924,(R Z7592 u28 28),Z1924,Z1924⟩,Z3318,Z4598⟩,⟨⟨(R u71 Z745 71),Z6731,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2162 u44 44),(R Z7825 u99 99),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3591,(R (R Z4952 u91 91) u93 93)⟩,⟨⟨(R u7 Z1143 7),Z6885,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3833,(R (R (R Z5117 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5300 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1753,Z7243,Z1753,Z1753⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R u90 Z483 90),(R Z5705 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1968,(R Z7659 u55 55),Z1968,Z1968⟩,Z3359,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6759,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u108 Z2271 108),Z3651,Z4992⟩,⟨⟨(R Z1205 u20 20),Z6909,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2521 57),Z3877,(R (R (R Z5134 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5159 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u62 Z1504 62),Z6983,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2634 u55 55),(R Z4014 u76 76)⟩,⟨⟨(R u71 Z318 71),(R (R Z5456 u91 91) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1818,Z7284,Z1818,Z1818⟩,(R u57 Z3022 57),(R Z4435 u96 96)⟩,⟨⟨Z620,(R (R Z5783 u117 117) u120 120),Z620,Z620⟩,⟨Z2036,(R Z7746 u28 28),Z2036,Z2036⟩,Z3428,(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z6834,(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,(R u62 Z2356 62),Z3737,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z7121 u99 99),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2683,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5518 u93 93) u96 96) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u108 Z1859 108),Z7513,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u62 Z3193 62),Z4527⟩,⟨⟨Z705,(R Z6533 u28 28),Z705,Z705⟩,⟨(R u57 Z2086 57),(R (R Z7781 u55 55) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3506,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z1114,Z6860,Z1114,Z1114⟩,(R u63 Z2404 63),Z3799,(R (R (R Z5104 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5237 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1726,Z7175,Z1726,Z1726⟩,(R u62 Z2777 62),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5629 u96 96) u109 109) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1937,(R Z7604 u55 55),Z1937,Z1937⟩,Z3326,(R Z4623 u109 109)⟩,⟨⟨(R u80 Z799 80),(R Z6738 u28 28),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7834,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3613,(R Z4968 u93 93)⟩,⟨⟨(R u71 Z1163 71),Z6890,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u108 (R u80 Z2487 80) 108),Z3859,(R (R (R Z5121 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1758,(R Z7252 u28 28),Z1758,Z1758⟩,(R (R Z2876 u120 120) u127 127),(R Z4322 u91 91)⟩,⟨⟨Z496,(R Z5714 u120 120),Z496,Z496⟩,⟨Z1975,(R Z7692 u28 28),Z1975,Z1975⟩,Z3376,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R Z6796 u28 28),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,(R u108 Z2279 108),Z3671,(R Z5013 u109 109)⟩,⟨⟨(R (R Z1232 u96 96) u120 120),Z6915,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2581,Z3881,(R (R (R Z5140 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u62 Z1516 62),(R Z6996 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R (R Z2663 u99 99) u113 113) u123 123),(R Z4030 u76 76)⟩,⟨⟨(R u71 Z322 71),(R (R Z5495 u91 91) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1824,Z7335,Z1824,Z1824⟩,(R u57 Z3033 57),(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R (R (R Z651 u73 73) u93 93) u109 109),Z5805,(R (R (R Z651 u73 73) u93 93) u109 109),(R (R (R Z651 u73 73) u93 93) u109 109)⟩,⟨Z2047,(R (R Z7752 u28 28) u99 99),Z2047,Z2047⟩,Z3437,(R Z4874 u76 76)⟩,⟨⟨Z1078,(R (R Z6841 u28 28) u99 99),Z1078,Z1078⟩,(R u62 Z2364 62),Z3757,(R (R (R Z5091 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7132 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2700,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩,⟨⟨(R u7 Z341 7),(R Z5542 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1867 u99 99),Z7537,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u126 Z3207 126),(R Z4558 u109 109)⟩,⟨⟨(R u7 Z722 7),Z6713,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2099 57),(R Z7798 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3527,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z1124 u94 94),(R Z6866 u99 99),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2414,Z3806,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5247,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1740,Z7185,Z1740,Z1740⟩,(R u62 Z2786 62),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z440,Z5653,Z440,Z440⟩,⟨Z1954,(R Z7613 u99 99),Z1954,Z1954⟩,Z3335,(R (R Z4639 u109 109) u120 120)⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),Z6743,(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,Z2207,Z3618,(R Z4977 u93 93)⟩,⟨⟨(R u71 Z1171 71),Z6895,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u80 Z2495 80),Z3863,(R (R (R Z5125 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5424 u91 91) u93 93),Z247,Z247⟩,⟨Z1762,Z7260,Z1762,Z1762⟩,(R (R Z2900 u55 55) u64 64),(R (R Z4358 u91 91) u120 120)⟩,⟨⟨Z503,(R Z5735 u120 120),Z503,Z503⟩,⟨(R u7 Z1984 7),(R Z7705 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z941 u20 20),(R Z6808 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u108 (R Z2290 u76 76) 108),Z3696,(R Z5039 u120 120)⟩,⟨⟨(R u90 (R u89 Z1317 89) 90),Z6950,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,Z2599,Z3885,(R (R (R Z5145 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5151 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6974,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R (R Z2610 u113 113) u122 122),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z292,(R (R Z5434 u91 91) u96 96),Z292,Z292⟩,⟨Z1773,Z7267,Z1773,Z1773⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R Z4387 u93 93)⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z5743 u117 117),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨(R u71 Z2007 71),(R (R Z7734 u28 28) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3413,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z1023,Z6816,Z1023,Z1023⟩,(R Z2316 u61 61),Z3713,(R (R (R Z5060 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u63 Z1560 63),(R Z7046 u99 99),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2669,(R Z4091 u109 109)⟩,⟨⟨(R u71 Z328 71),(R (R Z5509 u93 93) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1834,(R Z7357 u28 28),Z1834,Z1834⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4491⟩,⟨⟨(R u80 Z679 80),(R Z5850 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z2055,(R (R Z7767 u28 28) u55 55),Z2055,Z2055⟩,Z3456,(R (R (R Z4898 u76 76) u117 117) u120 120)⟩,⟨⟨Z1088,(R Z6849 u99 99),Z1088,Z1088⟩,(R u126 Z2388 126),Z3763,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5223 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1669 1),(R Z7152 u99 99),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u71 Z364 71),(R (R Z5573 u93 93) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7550 u99 99),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 Z3302 126),Z4582⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6724 u99 99),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z2157 u44 44),(R Z7818 u99 99),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3574,Z4925⟩,⟨⟨(R u7 Z1135 7),(R Z6877 u55 55),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2451 u109 109) u127 127),Z3828,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5265 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1749,Z7224,Z1749,Z1749⟩,(R u126 Z2815 126),Z4218⟩,⟨⟨Z462,Z5691,Z462,Z462⟩,⟨Z1961,Z7634,Z1961,Z1961⟩,Z3353,(R (R Z4712 u117 117) u120 120)⟩,⟨⟨(R u1 Z827 1),(R Z6754 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R (R Z2241 u99 99) u105 105) u123 123),Z3644,(R (R Z4988 u96 96) u120 120)⟩,⟨⟨Z1191,Z6904,Z1191,Z1191⟩,(R u57 Z2509 57),Z3874,(R (R Z5131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5155 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6979,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,Z2623,(R Z4002 u76 76)⟩,⟨⟨Z296,(R (R (R Z5440 u91 91) u96 96) u120 120),Z296,Z296⟩,⟨Z1789,(R Z7276 u99 99),Z1789,Z1789⟩,(R u63 (R u57 Z3019 57) 63),(R Z4414 u93 93)⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5761 u109 109),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u71 Z2019 71),(R (R Z7740 u28 28) u55 55),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424,(R Z4774 u76 76)⟩,⟨⟨Z1046,Z6827,Z1046,Z1046⟩,Z2348,Z3722,(R (R (R Z5065 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z7100 u99 99),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,Z2677,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u71 Z332 71),(R (R Z5514 u93 93) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1844 u44 44),(R Z7378 u99 99),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R Z3119 u122 122) u123 123),Z4518⟩,⟨⟨(R u80 Z691 80),(R Z6001 u99 99),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z2079 u120 120),(R Z7775 u55 55),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3501,(R (R (R Z4908 u20 20) u84 84) u96 96)⟩,⟨⟨Z1108,(R Z6856 u99 99),Z1108,Z1108⟩,(R u126 Z2394 126),Z3780,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5231 u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1713,Z7158,Z1713,Z1713⟩,(R Z2744 u61 61),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5613 u96 96) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1925,(R Z7595 u28 28),Z1925,Z1925⟩,Z3319,Z4602⟩,⟨⟨(R u71 Z748 71),Z6734,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 Z2173 108),(R (R Z7826 u55 55) u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3594,(R (R Z4953 u91 91) u96 96)⟩,⟨⟨(R u7 Z1146 7),Z6887,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2479 u16 16) u44 44) u64 64),Z3835,(R (R (R Z5118 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5303 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1755,Z7246,Z1755,Z1755⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4315 u91 91) u93 93)⟩,⟨⟨(R u90 Z485 90),(R Z5709 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1969,(R Z7660 u99 99),Z1969,Z1969⟩,Z3372,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u90 Z907 90),Z6762,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u108 Z2273 108),Z3656,(R Z4994 u109 109)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R Z6910 u99 99),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u57 Z2524 57),Z3878,(R (R (R Z5135 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5160 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u62 Z1509 62),Z6987,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2635 u55 55),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u71 Z319 71),(R (R Z5478 u91 91) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1819,Z7285,Z1819,Z1819⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4440 u96 96) u109 109)⟩,⟨⟨Z621,(R Z5794 u109 109),Z621,Z621⟩,⟨Z2041,(R (R Z7747 u28 28) u55 55),Z2041,Z2041⟩,Z3430,(R (R Z4865 u76 76) u120 120)⟩,⟨⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z6836,(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,(R u62 Z2358 62),Z3738,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z7123,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R Z2689 u20 20),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R u7 Z337 7),(R (R Z5519 u93 93) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u108 Z1861 108),Z7520,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4539 u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z6549 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2089 57),Z7788,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3517,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨Z1115,Z6861,Z1115,Z1115⟩,(R u63 Z2407 63),Z3801,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5238 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1729,Z7179,Z1729,Z1729⟩,(R u62 Z2780 62),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z5636 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1948,(R Z7605 u99 99),Z1948,Z1948⟩,Z3327,(R Z4628 u109 109)⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),Z6740,(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,Z2189,Z3614,(R Z4969 u93 93)⟩,⟨⟨(R u71 Z1165 71),Z6892,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u80 Z2489 80),Z3860,(R (R (R Z5122 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5419 u91 91) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1759,(R Z7255 u28 28),Z1759,Z1759⟩,(R (R Z2877 u117 117) u127 127),(R Z4326 u91 91)⟩,⟨⟨Z497,(R Z5725 u109 109),Z497,Z497⟩,⟨Z1976,(R Z7695 u28 28),Z1976,Z1976⟩,Z3378,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96)⟩,⟨⟨Z932,Z6798,Z932,Z932⟩,(R u108 Z2280 108),Z3675,(R Z5018 u120 120)⟩,⟨⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6920,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2582,Z3882,(R (R Z5141 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u62 Z1520 62),Z7004,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R (R Z2665 u99 99) u113 113) u123 123),(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u71 Z324 71),(R (R Z5496 u91 91) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1825,(R Z7336 u99 99),Z1825,Z1825⟩,(R u57 Z3034 57),(R (R Z4460 u96 96) u120 120)⟩,⟨⟨Z652,(R (R Z5820 u109 109) u120 120),Z652,Z652⟩,⟨Z2049,(R (R (R Z7753 u28 28) u55 55) u99 99),Z2049,Z2049⟩,Z3441,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z1079,(R Z6843 u28 28),Z1079,Z1079⟩,(R u62 Z2365 62),Z3758,(R (R (R Z5092 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7135 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2706,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩,⟨⟨(R u7 Z344 7),(R (R Z5547 u93 93) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1871,(R Z7538 u55 55),Z1871,Z1871⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4560 u109 109)⟩,⟨⟨(R u7 Z723 7),Z6715,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2105,(R Z7800 u99 99),Z2105,Z2105⟩,Z3545,(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z1126 u94 94),(R Z6867 u99 99),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2423,Z3808,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z163,Z5252,Z163,Z163⟩,⟨Z1741,(R Z7208 u99 99),Z1741,Z1741⟩,(R u62 Z2787 62),(R Z4194 u91 91)⟩,⟨⟨Z444,(R Z5655 u109 109),Z444,Z444⟩,⟨Z1955,(R Z7615 u99 99),Z1955,Z1955⟩,Z3337,(R (R Z4640 u109 109) u120 120)⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),Z6745,(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,Z2208,Z3619,(R Z4979 u96 96)⟩,⟨⟨(R u71 Z1172 71),Z6896,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2497 108),Z3864,(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5429 u91 91) u93 93),Z268,Z268⟩,⟨Z1763,Z7262,Z1763,Z1763⟩,(R Z2904 u64 64),(R Z4362 u91 91)⟩,⟨⟨Z514,Z5736,Z514,Z514⟩,⟨(R u7 Z1986 7),Z7707,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z942 u20 20),Z6810,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 (R Z2292 u76 76) 108),Z3706,Z5040⟩,⟨⟨(R u90 Z1328 90),Z6957,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2602,Z3886,(R (R Z5146 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5152 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z6975 u99 99),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R (R Z2611 u113 113) u122 122),(R Z3982 u76 76)⟩,⟨⟨Z293,(R (R (R Z5435 u91 91) u96 96) u109 109),Z293,Z293⟩,⟨Z1782,(R Z7272 u99 99),Z1782,Z1782⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R Z5744 u120 120),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨(R u71 Z2012 71),(R Z7736 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3415,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨Z1032,Z6818,Z1032,Z1032⟩,(R Z2319 u61 61),Z3715,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5173 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1565,Z7048,Z1565,Z1565⟩,Z2671,Z4102⟩,⟨⟨(R u71 Z329 71),(R (R Z5510 u93 93) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1837,Z7365,Z1837,Z1837⟩,(R u108 Z3114 108),Z4494⟩,⟨⟨(R u80 Z680 80),(R (R Z5857 u117 117) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z2067,(R (R Z7768 u28 28) u55 55),Z2067,Z2067⟩,Z3491,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1093,Z6851,Z1093,Z1093⟩,(R u126 Z2390 126),Z3775,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z88,(R Z5225 u93 93),Z88,Z88⟩,⟨(R u1 Z1672 1),(R Z7153 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2740 u55 55) u61 61),(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5587 u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z7588 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4590 u109 109)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6726,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z2159 u44 44),(R Z7820 u99 99),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3575,(R Z4933 u117 117)⟩,⟨⟨(R u7 Z1137 7),Z6881,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2454,Z3829,(R (R (R Z5115 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5268,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1750,(R Z7231 u99 99),Z1750,Z1750⟩,(R u126 Z2816 126),(R Z4240 u117 117)⟩,⟨⟨(R Z464 u26 26),(R Z5695 u120 120),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1962,Z7641,Z1962,Z1962⟩,Z3355,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨Z864,Z6756,Z864,Z864⟩,(R u108 Z2269 108),Z3645,(R Z4989 u96 96)⟩,⟨⟨Z1197,Z6905,Z1197,Z1197⟩,(R u57 Z2512 57),Z3875,(R (R Z5132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1470 u25 25) u61 61),Z6980,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,Z2629,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z315 7),(R (R Z5441 u91 91) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1790,Z7278,Z1790,Z1790⟩,(R u57 Z3020 57),(R Z4432 u96 96)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5765 u109 109) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u71 Z2023 71),(R (R Z7741 u28 28) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3425,(R (R (R Z4799 u76 76) u91 91) u93 93)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z6832 u99 99),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,(R u62 Z2351 62),Z3733,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z7102,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,Z2678,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u71 Z333 71),(R (R Z5515 u93 93) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u108 Z1855 108),Z7503,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u62 Z3191 62),(R Z4523 u109 109)⟩,⟨⟨(R u80 Z693 80),Z6149,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z2081 u120 120),(R Z7777 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3503,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z1109,Z6857,Z1109,Z1109⟩,Z2401,Z3782,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1723,Z7164,Z1723,Z1723⟩,Z2772,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5614 u96 96) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1928,(R (R Z7596 u28 28) u55 55),Z1928,Z1928⟩,Z3321,(R Z4610 u120 120)⟩,⟨⟨(R u71 Z749 71),Z6735,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 Z2175 108),(R Z7830 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3595,(R Z4964 u91 91)⟩,⟨⟨(R u71 Z1158 71),Z6888,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3854,(R (R (R (R Z5119 u20 20) u84 84) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5304 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1756,(R Z7248 u28 28),Z1756,Z1756⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4319 u91 91) u96 96)⟩,⟨⟨(R u90 Z486 90),Z5710,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1971,(R Z7688 u28 28),Z1971,Z1971⟩,Z3373,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z6772 u99 99),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u108 Z2274 108),Z3658,(R Z5004 u109 109)⟩,⟨⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6911,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2560,Z3879,(R (R Z5136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u62 Z1510 62),Z6990,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2646,(R Z4022 u76 76)⟩,⟨⟨(R u71 Z320 71),(R Z5479 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1821,(R Z7286 u55 55),Z1821,Z1821⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4455 u96 96) u117 117)⟩,⟨⟨(R (R Z646 u73 73) u93 93),Z5800,(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z2042,(R (R Z7749 u28 28) u99 99),Z2042,Z2042⟩,Z3433,(R (R Z4868 u76 76) u109 109)⟩,⟨⟨Z1076,(R Z6839 u28 28),Z1076,Z1076⟩,(R u62 Z2360 62),Z3739,(R (R (R (R Z5089 u20 20) u84 84) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5185 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7128 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2694,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u7 Z338 7),(R Z5521 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u108 Z1862 108),(R (R Z7524 u28 28) u99 99),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 Z3201 126),(R Z4542 u120 120)⟩,⟨⟨(R u7 Z719 7),Z6581,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2095 57),Z7789,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3519,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z1121,(R Z6862 u55 55),Z1121,Z1121⟩,Z2412,Z3803,(R (R (R Z5106 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z156,(R Z5241 u96 96),Z156,Z156⟩,⟨Z1735,(R Z7181 u99 99),Z1735,Z1735⟩,(R u62 Z2781 62),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u1 Z402 1),(R (R Z5639 u96 96) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1950,Z7607,Z1950,Z1950⟩,Z3328,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z6741 u99 99),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,Z2200,Z3615,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u71 Z1167 71),Z6893,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 Z2491 108),Z3861,(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5421 u91 91) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1760,(R (R Z7256 u28 28) u55 55),Z1760,Z1760⟩,Z2897,(R Z4330 u91 91)⟩,⟨⟨Z499,(R Z5727 u109 109),Z499,Z499⟩,⟨Z1977,Z7702,Z1977,Z1977⟩,Z3382,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z938 u20 20),Z6806,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 Z2282 108),Z3690,Z5027⟩,⟨⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6924,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,Z2586,Z3883,(R (R Z5142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1553,Z7007,Z1553,Z1553⟩,Z2666,(R Z4042 u76 76)⟩,⟨⟨(R u71 Z325 71),(R Z5497 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1828,Z7337,Z1828,Z1828⟩,Z3071,Z4471⟩,⟨⟨Z657,(R Z5821 u109 109),Z657,Z657⟩,⟨Z2052,(R Z7754 u28 28),Z2052,Z2052⟩,Z3446,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨Z1081,(R Z6845 u28 28),Z1081,Z1081⟩,(R u62 Z2367 62),Z3759,(R (R (R Z5093 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5208 u91 91) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1659,Z7140,Z1659,Z1659⟩,(R Z2713 u120 120),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z361 71),(R (R Z5548 u93 93) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1879,(R Z7539 u99 99),Z1879,Z1879⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z4568⟩,⟨⟨(R u7 Z725 7),Z6719,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2136,(R Z7801 u99 99),Z2136,Z2136⟩,Z3546,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R Z1127 u94 94),Z6872,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2448 u109 109) u127 127),Z3823,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5254 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1743,Z7210,Z1743,Z1743⟩,(R u62 Z2789 62),(R Z4199 u93 93)⟩,⟨⟨Z453,(R Z5659 u117 117),Z453,Z453⟩,⟨Z1956,(R Z7616 u99 99),Z1956,Z1956⟩,Z3341,(R Z4659 u117 117)⟩,⟨⟨(R u1 Z814 1),Z6746,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2209,Z3620,(R Z4980 u96 96)⟩,⟨⟨(R u71 Z1174 71),Z6898,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 (R u80 Z2498 80) 108),Z3866,(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z5431 u91 91) u96 96),Z269,Z269⟩,⟨Z1764,Z7263,Z1764,Z1764⟩,(R u57 Z2939 57),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨Z515,(R Z5739 u117 117),Z515,Z515⟩,⟨(R u7 Z1990 7),(R Z7713 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z6811 u99 99),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,(R u108 (R Z2294 u76 76) 108),Z3707,Z5045⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6964 u99 99),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2605,(R Z3895 u76 76),(R (R Z5148 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z6976,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,(R Z2612 u122 122),(R (R Z3990 u76 76) u91 91)⟩,⟨⟨Z294,(R (R Z5436 u91 91) u96 96),Z294,Z294⟩,⟨Z1787,(R Z7273 u99 99),Z1787,Z1787⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z548,(R (R Z5747 u117 117) u120 120),Z548,Z548⟩,⟨(R u71 Z2013 71),(R Z7738 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3417,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨Z1041,Z6821,Z1041,Z1041⟩,(R Z2320 u61 61),Z3716,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u63 Z1566 63),(R Z7088 u99 99),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2672,(R Z4107 u117 117)⟩,⟨⟨(R u71 Z330 71),(R (R Z5511 u93 93) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1839 u44 44),Z7367,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u108 Z3116 108),(R Z4502 u120 120)⟩,⟨⟨Z683,(R Z5860 u120 120),Z683,Z683⟩,⟨(R Z2077 u120 120),Z7771,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3498,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨Z1100,Z6854,Z1100,Z1100⟩,(R u126 Z2391 126),Z3776,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5226 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1692 65),(R Z7155 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2741 u55 55) u61 61),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u71 Z366 71),(R (R Z5600 u96 96) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z7590 u28 28) u99 99),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3317,Z4595⟩,⟨⟨(R u71 Z742 71),Z6729,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z2160 u44 44),(R Z7824 u99 99),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3589,Z4935⟩,⟨⟨(R u7 Z1141 7),Z6884,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2475 u44 44) u64 64),Z3830,(R (R (R Z5116 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5299 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1752,(R Z7241 u99 99),Z1752,Z1752⟩,(R u126 Z2818 126),(R Z4244 u120 120)⟩,⟨⟨(R Z465 u26 26),(R (R Z5702 u117 117) u120 120),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1963,(R Z7647 u28 28),Z1963,Z1963⟩,Z3357,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z6757 u99 99),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R u108 Z2270 108),Z3649,Z4991⟩,⟨⟨(R Z1203 u20 20),(R Z6907 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2518 57),Z3876,(R (R Z5133 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5158 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1471 u61 61),(R Z6981 u55 55),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2633,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z317 7),(R Z5443 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1791,Z7280,Z1791,Z1791⟩,(R u57 Z3021 57),(R Z4434 u96 96)⟩,⟨⟨Z609,Z5777,Z609,Z609⟩,⟨Z2030,(R Z7743 u28 28),Z2030,Z2030⟩,Z3427,(R (R (R Z4800 u76 76) u91 91) u96 96)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6833,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u62 Z2354 62),Z3735,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5181 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),Z7104,(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,Z2680,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨Z334,(R (R (R Z5517 u93 93) u96 96) u117 117),Z334,Z334⟩,⟨(R u108 Z1858 108),Z7510,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u62 Z3192 62),(R Z4524 u109 109)⟩,⟨⟨(R Z703 u94 94),Z6497,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z2082 u120 120),(R Z7780 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3505,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z1112,Z6858,Z1112,Z1112⟩,Z2402,Z3789,(R (R (R Z5103 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5235 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1724,Z7165,Z1724,Z1724⟩,(R u62 Z2774 62),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1931,Z7603,Z1931,Z1931⟩,Z3322,Z4614⟩,⟨⟨(R u71 Z751 71),Z6737,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z2177 108),(R (R Z7832 u55 55) u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3596,(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R u71 Z1161 71),Z6889,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 Z2485 108),Z3858,(R (R (R Z5120 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5307 u117 117) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1757,(R (R Z7250 u28 28) u99 99),Z1757,Z1757⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4320 u91 91) u96 96)⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z5713 u117 117),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1974,(R (R Z7690 u28 28) u99 99),Z1974,Z1974⟩,Z3375,(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩,⟨⟨(R u90 Z910 90),Z6794,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u108 Z2276 108),Z3670,(R Z5009 u120 120)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),Z6912,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2576,Z3880,(R (R Z5138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5163 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u62 Z1515 62),(R Z6992 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R (R Z2660 u99 99) u113 113) u123 123),(R Z4026 u76 76)⟩,⟨⟨(R u71 Z321 71),(R Z5492 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1822,(R Z7325 u99 99),Z1822,Z1822⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4456 u96 96) u117 117)⟩,⟨⟨(R (R (R Z650 u73 73) u93 93) u109 109),(R Z5804 u120 120),(R (R (R Z650 u73 73) u93 93) u109 109),(R (R (R Z650 u73 73) u93 93) u109 109)⟩,⟨Z2044,(R (R Z7751 u28 28) u99 99),Z2044,Z2044⟩,Z3434,(R Z4869 u76 76)⟩,⟨⟨Z1077,(R Z6840 u28 28),Z1077,Z1077⟩,(R u62 Z2362 62),Z3756,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z7130 u28 28) u99 99),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2695,(R (R (R Z4137 u20 20) u84 84) u96 96)⟩,⟨⟨(R u7 Z340 7),(R (R Z5538 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u108 Z1864 108),Z7534,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u126 Z3202 126),Z4554⟩,⟨⟨(R u7 Z720 7),Z6609,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2097 57),(R Z7796 u55 55),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3521,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R Z1123 u94 94),(R Z6864 u99 99),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u63 Z2413 63),Z3805,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨Z159,(R (R Z5243 u96 96) u117 117),Z159,Z159⟩,⟨Z1739,Z7182,Z1739,Z1739⟩,(R u62 Z2783 62),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5647 u96 96) u117 117) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1951,(R Z7612 u99 99),Z1951,Z1951⟩,Z3333,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),Z6742,(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,Z2202,Z3616,(R (R Z4976 u93 93) u120 120)⟩,⟨⟨(R u71 Z1169 71),(R Z6894 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 (R u80 Z2493 80) 108),Z3862,(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5422 u91 91) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1761,(R Z7258 u99 99),Z1761,Z1761⟩,(R (R Z2899 u55 55) u64 64),(R Z4334 u91 91)⟩,⟨⟨Z500,(R (R Z5728 u109 109) u117 117),Z500,Z500⟩,⟨(R u7 Z1981 7),(R Z7704 u55 55),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z940 u20 20),Z6807,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 Z2285 108),Z3691,(R Z5034 u109 109)⟩,⟨⟨(R u90 (R u89 Z1316 89) 90),(R Z6931 u55 55),(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,Z2598,Z3884,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1554,(R Z7009 u99 99),Z1554,Z1554⟩,Z2667,Z4083⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5503 u91 91) u117 117) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1830,Z7338,Z1830,Z1830⟩,(R (R Z3092 u44 44) u64 64),Z4475⟩,⟨⟨Z659,(R Z5840 u120 120),Z659,Z659⟩,⟨Z2053,(R Z7761 u28 28),Z2053,Z2053⟩,Z3447,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z1082,(R Z6846 u28 28),Z1082,Z1082⟩,(R u62 Z2368 62),Z3760,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5209 u91 91) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z1663 1),(R Z7145 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5557 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1893,Z7541,Z1893,Z1893⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z4570⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6721 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z2141,Z7809,Z2141,Z2141⟩,Z3550,(R Z4923 u93 93)⟩,⟨⟨(R Z1128 u94 94),Z6875,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2449 u109 109),Z3826,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5255 u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1744,(R Z7220 u99 99),Z1744,Z1744⟩,(R u62 Z2790 62),(R Z4203 u96 96)⟩,⟨⟨Z455,Z5661,Z455,Z455⟩,⟨Z1957,Z7620,Z1957,Z1957⟩,Z3351,(R Z4660 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z6747 u55 55),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2212 u44 44),Z3633,(R Z4981 u96 96)⟩,⟨⟨(R u71 Z1175 71),Z6899,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 (R u80 Z2499 80) 108),Z3868,(R (R Z5129 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5432 u91 91) u96 96),Z270,Z270⟩,⟨Z1768,(R Z7265 u99 99),Z1768,Z1768⟩,(R u57 Z2940 57),(R Z4384 u93 93)⟩,⟨⟨Z519,(R Z5740 u120 120),Z519,Z519⟩,⟨(R u7 Z1992 7),(R Z7716 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),Z6813,(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,Z2302,Z3708,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩,⟨⟨Z1358,Z6968,Z1358,Z1358⟩,(R (R Z2607 u113 113) u122 122),(R (R Z3903 u20 20) u84 84),(R (R (R Z5149 u20 20) u84 84) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16008 ok16008)
