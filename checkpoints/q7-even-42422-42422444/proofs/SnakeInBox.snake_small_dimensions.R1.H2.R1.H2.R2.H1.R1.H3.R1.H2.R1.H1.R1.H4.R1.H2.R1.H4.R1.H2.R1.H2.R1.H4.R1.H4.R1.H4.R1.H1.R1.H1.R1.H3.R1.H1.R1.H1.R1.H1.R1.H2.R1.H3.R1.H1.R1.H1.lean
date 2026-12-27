import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353386082328) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 1117002666804428872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 999900282681540634) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1108016365720617126)) (node (node (lf 13490004101) (lf 1117002667811340360) (lf 13490004101) (lf 13490004101)) (node (lf 4228243499) (lf 9150639022727563657306) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 118760410644548) (lf 936861435992506508) (lf 936861435992506508)) (lf 9372026984762365821102)) (node (node (lf 11879456905) (lf 1117012562409111576) (lf 11879456905) (lf 11879456905)) (node (lf 12416606375) (lf 999900281473581064) (lf 12416606375) (lf 12416606375)) (lf 46734747664404) (lf 140204310388927)) (node (node (lf 4228112407) (lf 139654620758136) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 720657311219318804) (lf 35738356162593) (lf 35738356162593)) (lf 1008928926708908190) (lf 3195179))) (node (node (node (lf 1335429) (lf 15033524320) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 9150593979034708475980) (lf 12416589961) (lf 12416589961)) (node (lf 119310502125765) (lf 101165808025632) (lf 119310502125765) (lf 119310502125765)) (lf 1925227)) (node (node (lf 95117487743109) (lf 131950724382806) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 9372026978707803340900) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 7674737351848366751806) (lf 13893198023) (lf 13893198023)) (lf 132507124760752)) (node (node (lf 14161207443) (lf 128654940913716) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 1071975467697684488) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1117015867454554312) (lf 3326211)) (node (node (lf 10625612834976808763408) (lf 837768492509249588) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033730115) (lf 999900282278887444) (lf 5033730115) (lf 5033730115)) (lf 123710025113761) (lf 3178821))) (node (node (node (lf 1409392645) (lf 900818890849321012) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 8634085149367948017748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 101166076461092) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929895)) (node (node (lf 81605370723245044590002182) (lf 1144039659006836836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 7231790284410349322248) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595533) (lf 972891882009526342) (lf 132505178595533) (lf 132505178595533)) (lf 2023543)) (node (node (lf 47830836387863) (lf 136352864600136) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276715) (lf 972858892767887372) (lf 105015911276715) (lf 105015911276715)) (lf 122610245066955) (lf 3260687)) (node (node (lf 6644080675) (lf 9371972909123995729972) (lf 6644080675) (lf 6644080675)) (node (lf 55531042054213) (lf 999917874464931860) (lf 55531042054213) (lf 55531042054213)) (lf 15504007363) (lf 3211601))) (node (node (node (lf 1105927) (lf 954868683179196480) (lf 1105927) (lf 1105927)) (node (lf 24741830492172) (lf 1117015860944044118) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388921925) (lf 972874287944171562) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090831)) (node (node (lf 1187857) (lf 17046683672) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 828750301493461000) (lf 1466531) (lf 1466531)) (lf 8855446076609906966672) (lf 991350)) (node (node (lf 85232590957989897410068490) (lf 136354072559706) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070832476190) (lf 118759604977676) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 53332690001999) (lf 3326235)) (node (node (lf 12148056227) (lf 9150666026733141884986) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 999900282413105174) (lf 125908377182341) (lf 125908377182341)) (lf 15369535652) (lf 3260783)))) (node (node (node (node (lf 548869) (lf 136348502523928) (lf 548869) (lf 548869)) (node (lf 1892519) (lf 8855464086054305038408) (lf 1892519) (lf 1892519)) (node (lf 1646665) (lf 118757591416858) (lf 1646665) (lf 1646665)) (lf 57731273498697)) (node (node (lf 221195) (lf 1117004867103031372) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9150612004428334268512) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 108864000032838) (lf 6376005711) (lf 6376005711)) (lf 62129856913489)) (node (node (lf 14027202705) (lf 1053967664244621336) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 972885280778911752) (lf 12416508055) (lf 12416508055)) (lf 119311307415701) (lf 140204243271870)) (node (node (lf 10805829783) (lf 9150449846254446313516) (lf 10805829783) (lf 10805829783)) (node (lf 4362469408) (lf 828753600833699860) (lf 4362469408) (lf 4362469408)) (lf 1144036915530023070) (lf 3178801))) (node (node (node (lf 1204363) (lf 15436177510) (lf 1204363) (lf 1204363)) (node (lf 101166211170440) (lf 8855473095452583051340) (lf 101166211170440) (lf 101166211170440)) (node (lf 119310502125705) (lf 972886381901168672) (lf 119310502125705) (lf 119310502125705)) (lf 60480320782378)) (node (node (lf 7527046280383705464964) (lf 139647037456470) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 9372026979807314968678) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 7674737355146901635140) (lf 16040714439) (lf 16040714439)) (lf 974899)) (node (node (lf 1220629) (lf 128655343566906) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 5682263784414951669772) (lf 1515701) (lf 1515701)) (lf 136354476007624) (lf 3260681)) (node (node (lf 123708011454623) (lf 9150485879449511854132) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 972885281584218132) (lf 14161584323) (lf 14161584323)) (lf 123709622460577) (lf 3162439))) (node (node (node (lf 4630683653) (lf 1035926879670681652) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 8855464092651374805076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385855918090) (lf 882806693175001126) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856897071)) (node (node (lf 1433745) (lf 1144040758250029158) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 972858892499451912) (lf 16174817457) (lf 16174817457)) (node (lf 123709085556937) (lf 118760544206918) (lf 123709085556937) (lf 123709085556937)) (lf 8523800679)) (node (node (lf 10256777031044682629126) (lf 126458065109076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155454634) (lf 7305586270103599759372) (lf 104466155454634) (lf 104466155454634)) (lf 999919527894007962) (lf 3227925)) (node (node (lf 12013838499) (lf 9150639001836842729524) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 6125039690877872898070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8634112179769926238370) (lf 3342673))) (node (node (node (lf 581639) (lf 1035933476472012864) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1144039658134208598) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985633099844) (lf 101166479114282) (lf 43985633099844) (lf 43985633099844)) (lf 140203907735759)) (node (node (lf 5435957261) (lf 918844280247222296) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 8191075019440519381000) (lf 1482805) (lf 1482805)) (lf 5839167571) (lf 16712122552)) (node (node (lf 837756402512576650) (lf 136354475212896) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575599) (lf 891789699013197836) (lf 12953575599) (lf 12953575599)) (lf 52232909938767) (lf 3277089)) (node (node (lf 11611185285) (lf 1116998268757917760) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 882787997316579350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 57731273252903) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 12483387450) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 9150620998433449492552) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 7674593220167616217120) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642341)) (node (node (lf 1269899) (lf 1117009264881107028) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 9371999954911015813216) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 118761215950928) (lf 7449731147) (lf 7449731147)) (lf 62129789796432)) (node (node (lf 1812111379) (lf 1080992560946429976) (lf 1812111379) (lf 1812111379)) (node (lf 12819259543) (lf 7674737322161552801800) (lf 12819259543) (lf 12819259543)) (lf 65427317907527) (lf 3162371)) (node (node (lf 12819095707) (lf 1116987273641639980) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 828759098391920660) (lf 106115288670369) (lf 106115288670369)) (lf 6510329888) (lf 3309873))) (node (node (node (lf 1597587) (lf 16643981323) (lf 1597587) (lf 1597587)) (node (lf 25841543503907) (lf 9372062994310682837068) (lf 25841543503907) (lf 25841543503907)) (node (lf 119311039013001) (lf 972891879459389472) (lf 119311039013001) (lf 119311039013001)) (lf 131407411765419)) (node (node (lf 385041) (lf 1026943869671735392) (lf 385041) (lf 385041)) (node (lf 11216124835161333678096) (lf 9372063014101892137072) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 972891881875308612) (lf 62127843418185) (lf 62127843418185)) (lf 64877763379250)) (node (node (lf 117110136283283) (lf 126456722931776) (lf 117110136283283) (lf 117110136283283)) (node (lf 2039993) (lf 6272559594774731063308) (lf 2039993) (lf 2039993)) (lf 51683154083914) (lf 3195149)) (node (node (lf 123158188531870) (lf 1008905279020646452) (lf 123158188531870) (lf 123158188531870)) (node (lf 15235342531) (lf 8191246162823429537812) (lf 15235342531) (lf 15235342531)) (lf 7181475939) (lf 3293511))) (node (node (node (lf 11074084997) (lf 918836587893719098) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 9150621005030519259220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 118759605190694) (lf 129207314800843) (lf 129207314800843)) (lf 69826438324271)) (node (node (lf 1695883) (lf 1144050653854679160) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 828744803935240200) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 118761215295568) (lf 132505178579089) (lf 132505178579089)) (lf 16712130791)) (node (node (lf 13745439023113) (lf 139652204838996) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 972867688861040652) (lf 855786745484361882) (lf 855786745484361882)) (lf 1843413) (lf 3277079)) (node (node (lf 15235113123) (lf 9150503897146556252218) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 8191075027137100775446) (lf 125907840311491) (lf 125907840311491)) (lf 57181383442468) (lf 3277151))) (node (node (node (lf 1630343) (lf 954873081494143048) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 1144042956669141078) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724082829) (lf 7674737344151785357360) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994799)) (node (node (lf 3288604689) (lf 1026932871938015256) (lf 3288604689) (lf 3288604689)) (node (lf 3557064724) (lf 7674593206973476683784) (lf 3557064724) (lf 3557064724)) (lf 14295916691) (lf 2089087)) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 972859992816402452) (lf 12819325103) (lf 12819325103)) (lf 69825364418591) (lf 3309861)) (node (node (lf 15369281669) (lf 9150620994035402981440) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 891795196571336726) (lf 56630687899719) (lf 56630687899719)) (lf 127008828350631) (lf 98965106622475)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228217940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 9150666034429723279432) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 972874287273082912) (lf 44535120437257) (lf 44535120437257)) (lf 13282196226605860044900)) (node (node (lf 9887652990688889487364) (lf 125353386082390) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 9150621013826612281444) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 130856380727406) (lf 14027448523) (lf 14027448523)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 136350985551916) (lf 12013707411) (lf 12013707411)) (node (lf 16577257623) (lf 972891877848776712) (lf 16577257623) (lf 16577257623)) (lf 123709622493385) (lf 3252619)) (node (node (lf 14966841503) (lf 9150611975841031946284) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 891813891221798932) (lf 869299194036617376) (lf 869299194036617376)) (lf 15101321425) (lf 3244351))) (node (node (node (lf 872488965) (lf 1116987274648551468) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 1144030862041071700) (lf 58827831894059) (lf 58827831894059)) (node (lf 972891882211819656) (lf 972870989006585892) (lf 972891882211819656) (lf 972891882211819656)) (lf 130857655943338)) (node (node (lf 385031) (lf 1117015862219309152) (lf 385031) (lf 385031)) (node (lf 16174686383) (lf 6051198663690790535176) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 118760409989188) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1859795)) (node (node (lf 116560313360530) (lf 119860189937736) (lf 116560313360530) (lf 116560313360530)) (node (lf 1531963) (lf 7231790286609372577804) (lf 1531963) (lf 1531963)) (lf 14967070923) (lf 3326221)) (node (node (lf 1335331) (lf 8634058110177997701172) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 909808495569223700) (lf 1613893) (lf 1613893)) (lf 15772459235) (lf 3244363))) (node (node (node (lf 13221601413) (lf 1053944576715079738) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9150666041026793046100) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 7674737338654227218470) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 110621361578709332299202606)) (node (node (lf 1433759) (lf 15435874328) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 972859992011096072) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353681) (lf 1071978764487688286) (lf 132506252353681) (lf 132506252353681)) (lf 2023655)) (node (node (lf 50031738740763) (lf 16107044950) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 972874285930905612) (lf 69823350956091) (lf 69823350956091)) (lf 1826911) (lf 3195163)) (node (node (lf 29140078338053) (lf 9150566947541339553850) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377215173) (lf 882806692101259286) (lf 125908377215173) (lf 125908377215173)) (lf 15369781444) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 1026930675532202056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 8855464095949909688410) (lf 3288719399) (lf 3288719399)) (node (lf 14027432133) (lf 118760007991358) (lf 14027432133) (lf 14027432133)) (lf 140203773452463)) (node (node (lf 10805715085) (lf 119852807929880) (lf 10805715085) (lf 10805715085)) (node (lf 101167217918100) (lf 882806691161735176) (lf 101167217918100) (lf 101167217918100)) (lf 1744981) (lf 69826908110910)) (node (node (lf 6375612447) (lf 131957099724906) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 828750302298767380) (lf 17114325167) (lf 17114325167)) (lf 140202833862815) (lf 3260711)) (node (node (lf 1324083581831888902) (lf 8634031099575349706824) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 98531217821735768159698950) (lf 720660609754202138) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108016365720846534) (lf 112159246352408))))) (node (node (node (node (node (lf 90117) (lf 125353654517784) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 9150566955237920948296) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 101165405372442) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9076870067985174806694)) (node (node (lf 13490069641) (lf 1117002668079775816) (lf 13490069641) (lf 13490069641)) (node (lf 7449468971) (lf 9371999951612480929882) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 107764488405060) (lf 1695823) (lf 1695823)) (lf 9372026984762097385646)) (node (node (lf 14026940553) (lf 1144034160575987736) (lf 14026940553) (lf 14026940553)) (node (lf 12819308711) (lf 101164197412872) (lf 12819308711) (lf 12819308711)) (lf 5704810516) (lf 140204310257855)) (node (node (lf 6375596055) (lf 810742496698466348) (lf 6375596055) (lf 6375596055)) (node (lf 4362584112) (lf 8781370836397368541204) (lf 4362584112) (lf 4362584112)) (lf 1144037465621479582) (lf 3244331))) (node (node (node (lf 1597573) (lf 15301959780) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 8486529206778466173004) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 7305793446681575456800) (lf 110514274869385) (lf 110514274869385)) (lf 61030076604459)) (node (node (lf 112711552835717) (lf 136347495612423) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 9372063007504822370404) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972619) (lf 972886383914434622) (lf 14966972619) (lf 14966972619)) (lf 16174940336)) (node (node (lf 12013756563) (lf 131953475846196) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287171734) (lf 999873891047030792) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 123159866671304) (lf 3178761)) (node (node (lf 10625756950164884619280) (lf 9150422829054728552500) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 101165002719252) (lf 5033746499) (lf 5033746499)) (lf 15101272273) (lf 3195205))) (node (node (node (lf 2483134469) (lf 954862086377865268) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 9150593983432754987092) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 828755801064947750) (lf 58829979639883) (lf 58829979639883)) (lf 69826572574827)) (node (node (lf 1187979) (lf 1080990363466727526) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 7305577260705321746440) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573321) (lf 8191291226307494019142) (lf 123709085573321) (lf 123709085573321)) (lf 8523817079)) (node (node (lf 10256524826167014998022) (lf 139651399532616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 8191020978444014092300) (lf 105015911276699) (lf 105015911276699)) (lf 122610245066907) (lf 3293455)) (node (node (lf 2886000675) (lf 8634112153373526245428) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 118757188763668) (lf 55531042086981) (lf 55531042086981)) (lf 15504007331) (lf 3244369))) (node (node (node (lf 73735) (lf 105562176667712) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1035953265466703958) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 909828291207708714) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090799)) (node (node (lf 1140957193) (lf 1116987273641295896) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 7231844327605877866504) (lf 1466515) (lf 1466515)) (lf 8855446076609906933904) (lf 991336)) (node (node (lf 102815008776339) (lf 125359358771296) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575611) (lf 999900281742016524) (lf 12953575611) (lf 12953575611)) (lf 69825498701911) (lf 3178785)) (node (node (lf 15369281699) (lf 9372062984415078187066) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 101165136936982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 139647037456408) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 9150611991234194735176) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 7305649331493499338784) (lf 44535120453701) (lf 44535120453701)) (lf 66528037642343)) (node (node (lf 352267) (lf 116557292945492) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 9371972933313251541088) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 1071965575314260038) (lf 7449747535) (lf 7449747535)) (lf 62129856913457)) (node (node (lf 7674638256168252833928) (lf 1117018059967332376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577405095) (lf 8191237149027105013768) (lf 16577405095) (lf 16577405095)) (lf 14295802005) (lf 140204243140798)) (node (node (lf 12819112095) (lf 918828887755554860) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 747678908983590932) (lf 106115691389105) (lf 106115691389105)) (lf 1843297) (lf 3211569))) (node (node (node (lf 1335435) (lf 15704612970) (lf 1335435) (lf 1335435)) (node (lf 101166882275464) (lf 9150621000632472748108) (lf 101166882275464) (lf 101166882275464)) (node (lf 119311039013061) (lf 8191246169420499304480) (lf 119311039013061) (lf 119311039013061)) (lf 58830449360938)) (node (node (lf 918828891648401546) (lf 139646433148939) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62126769446929) (lf 9372063008604333998182) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 972886384317087812) (lf 16040845519) (lf 16040845519)) (lf 811091)) (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 5903624713299868942348) (lf 16711622837) (lf 16711622837)) (lf 1117015867454554312) (lf 3293449)) (node (node (lf 123708011454609) (lf 9150503893848021368884) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 882786897804951572) (lf 15235326147) (lf 15235326147)) (lf 1013431976446263456) (lf 3211591))) (node (node (node (lf 4630814725) (lf 1080962875944468532) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 9150611997831264501844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 891813892429758502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826572574767)) (node (node (lf 1695889) (lf 1144040758518464614) (lf 1695889) (lf 1695889)) (node (lf 16174686353) (lf 8191020976244990836744) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 999907975907491910) (lf 132505178579145) (lf 132505178579145)) (lf 8523800663)) (node (node (lf 10671546515) (lf 128657088397396) (lf 10671546515) (lf 10671546515)) (node (lf 104466155454618) (lf 972859992279531532) (lf 104466155454618) (lf 104466155454618)) (lf 1843419) (lf 3162391)) (node (node (lf 15235063971) (lf 9371999930721760002100) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 828750302432985110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876069) (lf 3162463))) (node (node (node (lf 1122439) (lf 1035933476740448320) (lf 1122439) (lf 1122439)) (node (lf 96768634470564) (lf 1117019159478976598) (lf 96768634470564) (lf 96768634470564)) (node (lf 43985633050636) (lf 891806191687614506) (lf 43985633050636) (lf 43985633050636)) (lf 140203907735727)) (node (node (lf 2214731785) (lf 109956934729752) (lf 2214731785) (lf 2214731785)) (node (lf 3557179428) (lf 720650714149552136) (lf 3557179428) (lf 3557179428)) (lf 6107603027) (lf 136905708208312)) (node (node (lf 981871590588432522) (lf 126459138850916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575583) (lf 999917873928060940) (lf 12953575583) (lf 12953575583)) (lf 69825364451415) (lf 3326241)) (node (node (lf 15369347237) (lf 9150566950839874437184) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 7674737329858134196246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61029808136231) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 9371981927318366765128) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 972868789714862112) (lf 44535120453641) (lf 44535120453641)) (lf 62129454227529)) (node (node (lf 1400971) (lf 1117009265149542484) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 9150666047623862812768) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 114361558171728) (lf 6375989319) (lf 6375989319)) (lf 62129789796400)) (node (node (lf 1812127763) (lf 1117021358502264856) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 972886380290555912) (lf 12819161239) (lf 12819161239)) (lf 52232641372183) (lf 3187075)) (node (node (lf 14966579355) (lf 9150566939844758159404) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272048) (lf 972874286467776532) (lf 106115624272048) (lf 106115624272048)) (lf 53332622835744) (lf 3326257))) (node (node (node (lf 1597603) (lf 16644137080) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 1008922871206690900) (lf 32438613270563) (lf 32438613270563)) (node (lf 972891882211819716) (lf 999917875270238240) (lf 972891882211819716) (lf 972891882211819716)) (lf 129207851638955)) (node (node (lf 647185) (lf 1035951068658057312) (lf 647185) (lf 647185)) (node (lf 11216124835161333661712) (lf 5460866824533992112136) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192781) (lf 8191291225207982391364) (lf 62128917192781) (lf 62128917192781)) (lf 2023651)) (node (node (lf 117110136283269) (lf 136352327729216) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 6493920523659648335884) (lf 12953526453) (lf 12953526453)) (lf 51683154083866) (lf 3244301)) (node (node (lf 1008911880453079184) (lf 1053941275965440052) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 891794097059708948) (lf 14161633475) (lf 14161633475)) (lf 6778806307) (lf 3342663))) (node (node (node (lf 13221568645) (lf 981886982677020730) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9371981933915436531796) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 999900283486847014) (lf 129207314768067) (lf 129207314768067)) (lf 110621361578709332567834670)) (node (node (lf 1302663) (lf 13422362648) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 7231799291609604079624) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353737) (lf 8781650092559614853200) (lf 132506252353737) (lf 132506252353737)) (lf 2040055)) (node (node (lf 18143619768329) (lf 15301640278) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 828753600296828940) (lf 1564735) (lf 1564735)) (lf 1843405) (lf 3293463)) (node (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 828753600967917590) (lf 125908377182403) (lf 125908377182403)) (lf 55531914428452) (lf 3318163))) (node (node (node (lf 1122313) (lf 109960223178824) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 1117024657037197398) (lf 96768634421388) (lf 96768634421388)) (node (lf 13758980293) (lf 972886382974910512) (lf 13758980293) (lf 13758980293)) (lf 140203773485263)) (node (node (lf 5436088337) (lf 1035940071326973976) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 972868788104249352) (lf 99517816152213) (lf 99517816152213)) (lf 14698569923) (lf 69826975227999)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 8191029990041315360788) (lf 12819325087) (lf 12819325087)) (lf 105784551419033653416149022) (lf 3162407)) (node (node (lf 125906229502117) (lf 9150639008433912496192) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 936831192845123606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135805726941383) (lf 1138712)))) (node (node (node (node (lf 1106053) (lf 1106006) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 9372062992111659581512) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 891813892027105312) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960349040712)) (node (node (lf 9887797105876965343236) (lf 126452897726550) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 9371981942711529554020) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 122058139566174) (lf 14027448519) (lf 14027448519)) (lf 16175186128)) (node (node (lf 14161191059) (lf 109963242962996) (lf 14161191059) (lf 14161191059)) (node (lf 855785096216887446) (lf 936823496263729160) (lf 855785096216887446) (lf 855785096216887446)) (lf 136904298930389) (lf 3260675)) (node (node (lf 1318945) (lf 9150620983040286703660) (lf 1318945) (lf 1318945)) (node (lf 106115221553312) (lf 909828289731313684) (lf 106115221553312) (lf 106115221553312)) (lf 15101321377) (lf 3277119))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 8634058127770183745620) (lf 58827831861283) (lf 58827831861283)) (node (lf 972891882211803272) (lf 972874287541518372) (lf 972891882211803272) (lf 972891882211803272)) (lf 129207784521898)) (node (node (lf 385055) (lf 1035953267681312868) (lf 385055) (lf 385055)) (node (lf 12953460909) (lf 6124985639985762959368) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298454544) (lf 999906876395864132) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1859763)) (node (node (lf 954862087049461892) (lf 123158724870216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576050203) (lf 7305577262904345001996) (lf 34638576050203) (lf 34638576050203)) (lf 14967070875) (lf 3162383)) (node (node (lf 2617548835) (lf 9371927873127721943092) (lf 2617548835) (lf 2617548835)) (node (lf 42336097181763) (lf 972891878654083092) (lf 42336097181763) (lf 42336097181763)) (lf 15369789635) (lf 3260747))) (node (node (node (lf 11074183301) (lf 1116994971229945914) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 9372026969911710318676) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 972886382303821862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 110621361574202983892762670)) (node (node (lf 1695903) (lf 15704342552) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 8191029983444245594120) (lf 12148170915) (lf 12148170915)) (lf 8855446076609906966728) (lf 2039929)) (node (node (lf 10404224882845061103626) (lf 16643981398) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956063) (lf 882806691430170636) (lf 69823350956063) (lf 69823350956063)) (lf 53332690034775) (lf 3244315)) (node (node (lf 55528894341157) (lf 9150593969139103825978) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 891813891356016662) (lf 125907571875973) (lf 125907571875973)) (lf 15369781412) (lf 3342697))) (node (node (node (lf 9740205143286557491204) (lf 1035937874518523976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 9150612001129799385178) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 891820490707484740) (lf 114912724033677) (lf 114912724033677)) (lf 9372026984762366017742)) (node (node (lf 11879456909) (lf 123151745466392) (lf 11879456909) (lf 11879456909)) (node (lf 828761849185206420) (lf 891813890416492552) (lf 828761849185206420) (lf 828761849185206420)) (lf 46734814781461) (lf 69826907979838)) (node (node (lf 2080595991) (lf 136355146301546) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 7305631310497920057364) (lf 17114325151) (lf 17114325151)) (lf 140202699612367) (lf 3309863)) (node (node (lf 10847144907794593103878) (lf 9150539933640156676168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 828753601236353050) (lf 127007083520195) (lf 127007083520195)) (lf 1108016365720846502) (lf 116557292929048))))) (node (node (node (node (node (lf 155653) (lf 126452897726488) (lf 155653) (lf 155653)) (node (lf 1433767) (lf 9150593976835685220424) (lf 1433767) (lf 1433767)) (node (lf 1035941177416278150) (lf 7305793443383040573466) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129454243941)) (node (node (lf 900799099506311300) (lf 1144024265575612488) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 9372063002007264231514) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 936857586492899398) (lf 5436465227) (lf 5436465227)) (lf 9372022478413690945710)) (node (node (lf 11879587985) (lf 1117015860944044056) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 7305793433487435923464) (lf 12819308695) (lf 12819308695)) (lf 14564368581) (lf 140203773386943)) (node (node (lf 6375858207) (lf 9150395803058917769260) (lf 6375858207) (lf 6375858207)) (node (lf 4362584096) (lf 828752501322055700) (lf 4362584096) (lf 4362584096)) (lf 9371954918371161129118) (lf 3260715))) (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (node (lf 101166882275492) (lf 8855464088253328293964) (lf 101166882275492) (lf 101166882275492)) (node (lf 119311039013063) (lf 882793494874718240) (lf 119311039013063) (lf 119311039013063)) (lf 60480320979018)) (node (node (lf 774698310208405636) (lf 136348502523990) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 9150639029324633423974) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 891817186803892286) (lf 16040714443) (lf 16040714443)) (lf 974947)) (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (node (lf 1107989973884518550) (lf 1071931485487693832) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 136354476007636) (lf 3211529)) (node (node (lf 10625756967207516225552) (lf 9150449850652492824628) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 1071957876316946452) (lf 13356277955) (lf 13356277955)) (lf 15101272225) (lf 3227973))) (node (node (node (lf 4630618117) (lf 98965106901044) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 9371954912317672259668) (lf 129205167038635) (lf 129205167038635)) (node (lf 99739700883462732043010058) (lf 828759099599880230) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856929871)) (node (node (lf 1187975) (lf 1117019160485757030) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 7453151213295266594824) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 936857581124190278) (lf 132505178595529) (lf 132505178595529)) (lf 8121147495)) (node (node (lf 84023517438318590189256710) (lf 136353133035596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 666609717644263436) (lf 105015911211163) (lf 105015911211163)) (lf 122610245001371) (lf 3326223)) (node (node (lf 11208532131) (lf 9150620987438333214772) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128261) (lf 999880488116797460) (lf 46734412128261) (lf 46734412128261)) (lf 15772442819) (lf 3260753))) (node (node (node (lf 188423) (lf 981890280943468608) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1080989262411497558) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 118759605223466) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735783)) (node (node (lf 2214731789) (lf 1116991671687872536) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7305631303900850290696) (lf 12550824099) (lf 12550824099)) (lf 8855446076609772716176) (lf 136905775325369)) (node (node (lf 120407194820755) (lf 126458870415456) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405471) (lf 101164465848332) (lf 106115691405471) (lf 106115691405471)) (lf 53332690001951) (lf 3211553)) (node (node (lf 125905692565667) (lf 9150503900445091135552) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 7305793441184017317910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029942616135) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 11543863340) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 8634112164368642523208) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 828753601639006240) (lf 57729259987013) (lf 57729259987013)) (lf 62129454243913)) (node (node (lf 614411) (lf 1026937272601968724) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 9150621011627589025888) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 936859785516154954) (lf 5302214727) (lf 5302214727)) (lf 62129856716849)) (node (node (lf 1204243) (lf 1053968763756265496) (lf 1204243) (lf 1204243)) (node (lf 16577405079) (lf 882780300735184904) (lf 16577405079) (lf 16577405079)) (lf 972894631594852500) (lf 140203706269886)) (node (node (lf 14966595743) (lf 9150503889449974857772) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 828755799856988180) (lf 106115691389089) (lf 106115691389089)) (lf 53332689952801) (lf 3244337))) (node (node (node (lf 1597579) (lf 16107266160) (lf 1597579) (lf 1597579)) (node (lf 101166882259080) (lf 9150639015030982262860) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455598217) (lf 891800694129475616) (lf 114912455598217) (lf 114912455598217)) (lf 131407411962059)) (node (node (lf 918828891447050372) (lf 1117012563684425818) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 9150666053121420951658) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 8191246189211708604484) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 10182836929063844724740) (lf 109964048269376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581241) (lf 6051198665889813790732) (lf 1581241) (lf 1581241)) (lf 1794139) (lf 3326217)) (node (node (lf 105563922088080) (lf 9150539922645040398388) (lf 105563922088080) (lf 105563922088080)) (node (lf 13624729795) (lf 7674737328758622568468) (lf 13624729795) (lf 13624729795)) (lf 1859683) (lf 3227975))) (node (node (node (lf 9463472261) (lf 1116991672695062580) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 9371972926716181774420) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 909828290939273254) (lf 129206375243971) (lf 129206375243971)) (lf 69826438324327)) (node (node (lf 1302667) (lf 1117021359777448042) (lf 1302667) (lf 1302667)) (node (lf 8855301943827497320592) (lf 666607518621007880) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912724066449) (lf 1071965570348154950) (lf 114912724066449) (lf 114912724066449)) (lf 7986798679)) (node (node (lf 86871553228934) (lf 131955623329876) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155389082) (lf 7305631306099873546252) (lf 104466155389082) (lf 104466155389082)) (lf 1794261) (lf 3211543)) (node (node (lf 11476983971) (lf 9150666023434607001652) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 7305631311597431685142) (lf 117111478853827) (lf 117111478853827)) (lf 57731139018789) (lf 3211615))) (node (node (node (lf 1237127) (lf 1116998269764829248) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1144040757645852758) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 118758665158698) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485287)) (node (node (lf 3288473609) (lf 981894675969933336) (lf 3288473609) (lf 3288473609)) (node (lf 3557179412) (lf 828753600028393480) (lf 3557179412) (lf 3557179412)) (lf 6107619411) (lf 136905708208312)) (node (node (lf 981886983952621706) (lf 128658162139236) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114341567) (lf 118756651892748) (lf 17114341567) (lf 17114341567)) (lf 69825364451359) (lf 3178789)) (node (node (lf 12148056197) (lf 9150593972437638709312) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167501956) (lf 972886381230080022) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 4353927054535982596166) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 13422911560) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 8855491107652069310536) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 8191102054232423186464) (lf 57729259986953) (lf 57729259986953)) (lf 66527500738633)) (node (node (lf 1663115) (lf 1144030862645379156) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 9372063005305799114848) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 122060287705182) (lf 7449731143) (lf 7449731143)) (lf 62129789599792)) (node (node (lf 10134659219) (lf 1117024657037197336) (lf 10134659219) (lf 10134659219)) (node (lf 16577454247) (lf 8191246156226359771144) (lf 16577454247) (lf 16577454247)) (lf 65426780905495) (lf 3195139)) (node (node (lf 12819095703) (lf 9371927868729675431980) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272032) (lf 855785094202769428) (lf 106115624272032) (lf 106115624272032)) (lf 6510215200) (lf 3162431))) (node (node (node (lf 7158066364012550996100) (lf 981879286095626284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1053958868151484500) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 118757994070048) (lf 936859236700815496) (lf 936859236700815496)) (lf 130857656139978)) (node (node (lf 253963) (lf 1117015860944044039) (lf 253963) (lf 253963)) (node (lf 132503030849709) (lf 972854494452875272) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 936856481612562500) (lf 62128917192777) (lf 62128917192777)) (lf 2023635)) (node (node (lf 98966046916740) (lf 116561655005256) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622837) (lf 828743704692031500) (lf 16711622837) (lf 16711622837)) (lf 51683154018330) (lf 3260685)) (node (node (lf 1008911880453079184) (lf 1080962874132316212) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 7674755343157132083220) (lf 15235375299) (lf 15235375299)) (lf 7181492323) (lf 3162443))) (node (node (node (lf 10000375941) (lf 1026922978950807610) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 9150639019429028773972) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 101166210678822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110620845065368920025317422)) (node (node (lf 1433735) (lf 14227767320) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 7305586267904576503816) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 122060287049822) (lf 123709085524113) (lf 123709085524113)) (lf 17114783975)) (node (node (lf 18143619751945) (lf 15435874390) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 972868788372684812) (lf 35738356244527) (lf 35738356244527)) (lf 1745101) (lf 3326231)) (node (node (lf 29140078338083) (lf 1008908577555529786) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747322053) (lf 972868789043773462) (lf 117111747322053) (lf 117111747322053)) (lf 57181383196708) (lf 3342687))) (node (node (node (lf 9739988966106397196292) (lf 981894679258415176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 1144050653250650198) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 891809490222497840) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231)) (node (node (lf 5436219409) (lf 1117004865827602456) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 7231916385199915925512) (lf 101716973625493) (lf 101716973625493)) (lf 14698569875) (lf 69826438225983)) (node (node (lf 2214846487) (lf 136354877866086) (lf 2214846487) (lf 2214846487)) (node (lf 17114325179) (lf 675621314945531924) (lf 17114325179) (lf 17114325179)) (lf 105785658228184424664121374) (lf 3211559)) (node (node (lf 125905692565637) (lf 9150666030031676768320) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 999917874599149590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407143297191) (lf 102263909990424)))) (node (node (node (node (lf 1138821) (lf 1138774) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 9150539935839179931724) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874249) (lf 118759605141536) (lf 57729796874249) (lf 57729796874249)) (lf 13282196226605860044872)) (node (node (lf 81000834017446539126980612) (lf 126453166162006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 9150639028225121796196) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 1071978769453793374) (lf 14966989007) (lf 14966989007)) (lf 16175186096)) (node (node (lf 10403111059) (lf 125356405981236) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270054) (lf 999917873659625480) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 136903762026697) (lf 3293443)) (node (node (lf 53330676293663) (lf 9150666019036560490540) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 936849887495585812) (lf 1597507) (lf 1597507)) (lf 123710025179345) (lf 3309887))) (node (node (node (lf 2483101701) (lf 837768495797583924) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 9150566961834990714964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 118759605174308) (lf 1663051) (lf 1663051)) (lf 1071985919098699946)) (node (node (lf 647199) (lf 1080989263955099748) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 6272559592575707807752) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461164236816) (lf 972888583474593862) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1728691)) (node (node (lf 954862087049461892) (lf 125357748158536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34088820293674) (lf 7453151215494289850380) (lf 34088820293674) (lf 34088820293674)) (lf 14698569931) (lf 3211535)) (node (node (lf 2885984291) (lf 8634085131775761973300) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 936830093333495828) (lf 46734412161093) (lf 46734412161093)) (lf 15369789603) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1116994971498381370) (lf 13221666949) (lf 13221666949)) (node (lf 26391299309604) (lf 9372062998708729348180) (lf 26391299309604) (lf 26391299309604)) (node (lf 8634058124478159274122) (lf 891803992664358950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192090855)) (node (node (lf 1695919) (lf 16107044888) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 675614717875765256) (lf 12148170899) (lf 12148170899)) (lf 8265082710607389065360) (lf 8121139304)) (node (node (lf 10404368998033136959498) (lf 17046683734) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893935505438) (lf 909828289194442764) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 69825498701915) (lf 3277083)) (node (node (lf 10773348923200854310916) (lf 9150611983537613340730) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 936849887629803542) (lf 125908377247941) (lf 125908377247941)) (lf 125909249589412) (lf 3162479))) (node (node (node (lf 9740205143287027277830) (lf 1035937874786959432) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 9371972930014716657754) (lf 7449485359) (lf 7449485359)) (node (lf 14027432077) (lf 909834889216999492) (lf 14027432077) (lf 14027432077)) (lf 9372026984762366017710)) (node (node (lf 14026940557) (lf 139646433148952) (lf 14026940557) (lf 14026940557)) (node (lf 101167217803412) (lf 936849886690279432) (lf 101167217803412) (lf 101167217803412)) (lf 5704925252) (lf 69826371108926)) (node (node (lf 4228112411) (lf 139653681234026) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 972865490374623252) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 140202699612319) (lf 3326247)) (node (node (lf 1324114368157466630) (lf 9371900862525073948744) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 127007486189767) (lf 792718203792261146) (lf 127007486189767) (lf 127007486189767)) (lf 1071983720075411622) (lf 9060401176))))) (node (node (node (node (node (lf 286725) (lf 131950455947288) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 8486529204579442917448) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177349128326) (lf 999917874867585050) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 66527500755045)) (node (node (lf 106507) (lf 1117004865827602439) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 8855464099248444571744) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 118760544862278) (lf 5436465223) (lf 5436465223)) (lf 1974385)) (node (node (lf 14027071633) (lf 1144037459110920216) (lf 14027071633) (lf 14027071633)) (node (lf 16577454265) (lf 7674728314962298044424) (lf 16577454265) (lf 16577454265)) (lf 14564368533) (lf 140204243271902)) (node (node (lf 10805829787) (lf 9150422824656682041388) (lf 10805829787) (lf 10805829787)) (node (lf 35738289045536) (lf 738671709728833556) (lf 35738289045536) (lf 35738289045536)) (lf 1144037465621381278) (lf 3309867))) (node (node (node (lf 1597575) (lf 15435874315) (lf 1597575) (lf 1597575)) (node (lf 96768164659336) (lf 9150611993433217990732) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614601) (lf 7674737335355692335136) (lf 114912455614601) (lf 114912455614601)) (lf 60480320978986)) (node (node (lf 918813498284261508) (lf 136348770959446) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605713) (lf 9150666050922397696102) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972615) (lf 118760007335998) (lf 14966972615) (lf 14966972615)) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 5534689831825006821388) (lf 12953526453) (lf 12953526453)) (lf 136354006204616) (lf 3227913)) (node (node (lf 87046201075363972919787536) (lf 8633977045384704884788) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 7305793440084505690132) (lf 13624713411) (lf 13624713411)) (lf 15101206689) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1026919680415924276) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 8634103163766457532500) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 855785095410728998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826572574823)) (node (node (lf 1302673) (lf 1117019160754192486) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 7674512142180183867400) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353743) (lf 999917877820375110) (lf 132506252353743) (lf 132506252353743)) (lf 8121147479)) (node (node (lf 10256777027746147745798) (lf 125358553464916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 102816351084699) (lf 8781316788803793485836) (lf 102816351084699) (lf 102816351084699)) (lf 120410684874907) (lf 3195157)) (node (node (lf 11476967587) (lf 8855491096656953032756) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 8781650059574266019860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15772442787) (lf 3293521))) (node (node (node (lf 319495) (lf 1026926277485690944) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1117018059967332438) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 999900283755282474) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058031)) (node (node (lf 3288473613) (lf 1116994970222805016) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 972865489569316872) (lf 12550824083) (lf 12550824083)) (lf 1728595) (lf 16712122584)) (node (node (lf 120409073868947) (lf 128657893703776) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117051) (lf 7305793435686459179020) (lf 140200686117051) (lf 140200686117051)) (lf 69825498701855) (lf 3244321)) (node (node (lf 12148121765) (lf 9150539929242110165056) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 7674728322658879438870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61029942616103) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 12080734260) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 8855473093253559795784) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 7305658338692754096160) (lf 40136939708425) (lf 40136939708425)) (lf 66527500755017)) (node (node (lf 1155211) (lf 1035944471588290644) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 9150639026026098540640) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 118760813297738) (lf 6375989323) (lf 6375989323)) (lf 62129454063665)) (node (node (lf 1543675923) (lf 1117019159478976536) (lf 1543675923) (lf 1543675923)) (node (lf 12819259559) (lf 8781532959386884407304) (lf 12819259559) (lf 12819259559)) (lf 47834326425623) (lf 1148553160883421374)) (node (node (lf 10671579287) (lf 9150539918246993887276) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 972870987932844052) (lf 106115691323553) (lf 106115691323553)) (lf 6510329936) (lf 3260721))) (node (node (node (lf 1335443) (lf 16644104312) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9150666036628746534988) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 972888580924456992) (lf 119310502109321) (lf 119310502109321)) (lf 131407411962027)) (node (node (lf 253969) (lf 1026943869403299936) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 9372063010803357253738) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 891820485338775620) (lf 53331750395977) (lf 53331750395977)) (lf 679987)) (node (node (lf 10182981044251920580612) (lf 125357211287616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 6124985642184786214924) (lf 16711688377) (lf 16711688377)) (lf 52232909840411) (lf 3178765)) (node (node (lf 123156108132496) (lf 9371900851529957670964) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161600707) (lf 972886381095862292) (lf 14161600707) (lf 14161600707)) (lf 6913040483) (lf 3260743))) (node (node (node (lf 10000343173) (lf 1116991672963498036) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 8634112170965712289876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 936849888703545382) (lf 129207314784459) (lf 129207314784459)) (lf 61030076833839)) (node (node (lf 1433739) (lf 1117024658043895920) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 5903633718300100444168) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 999917878491463760) (lf 132506252353741) (lf 132506252353741)) (lf 17114800375)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 972865489837752332) (lf 102816283967642) (lf 102816283967642)) (lf 1794253) (lf 3227927)) (node (node (lf 12013887651) (lf 9150449853951027707962) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 972865490508840982) (lf 125907571876035) (lf 125907571876035)) (lf 57181383442500) (lf 3244383))) (node (node (node (lf 1368199) (lf 1116998270033264704) (lf 1368199) (lf 1368199)) (node (lf 96768634470540) (lf 1117021358502264918) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027432139) (lf 118759605272624) (lf 14027432139) (lf 14027432139)) (lf 131407411994831)) (node (node (lf 5435957257) (lf 1117002666804314136) (lf 5435957257) (lf 5435957257)) (node (lf 29140413874196) (lf 7231871349203642138632) (lf 29140413874196) (lf 29140413874196)) (lf 14295916739) (lf 16711876792)) (node (node (lf 8043618172539877081226) (lf 131956697071716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117039) (lf 828744804740546580) (lf 140200686117039) (lf 140200686117039)) (lf 69825364418639) (lf 3195173)) (node (node (lf 15369412773) (lf 9150611986836148224064) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 8191246163922941165590) (lf 47834058006599) (lf 47834058006599)) (lf 131407143526599) (lf 9059893259)))) (node (node (node (node (lf 548899) (lf 13691347020) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 9150639012831959007304) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 7305703374689027883040) (lf 57729796874309) (lf 57729796874309)) (lf 66528037642313)) (node (node (lf 1155085) (lf 123154362794070) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 8855473108646722584676) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 14497022056) (lf 7449862223) (lf 7449862223)) (lf 62129386946608)) (node (node (lf 10403094675) (lf 1144050653250650136) (lf 10403094675) (lf 10403094675)) (node (lf 16577454231) (lf 891787499989942280) (lf 16577454231) (lf 16577454231)) (lf 531476438915366934) (lf 3227907)) (node (node (lf 14966579351) (lf 9150593961442522431532) (lf 14966579351) (lf 14966579351)) (node (lf 106115624206496) (lf 882806691967041556) (lf 106115624206496) (lf 106115624206496)) (lf 15101321433) (lf 3211583))) (node (node (node (lf 1089541) (lf 1053936880133685292) (lf 1089541) (lf 1089541)) (node (lf 32438747488291) (lf 1117009263874195540) (lf 32438747488291) (lf 32438747488291)) (node (lf 972888033719779464) (lf 828753601907441700) (lf 972888033719779464) (lf 972888033719779464)) (lf 130857656139946)) (node (node (lf 385035) (lf 1117015861950873696) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 5534689829625983565832) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 999917877686157380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603)) (node (node (lf 116558232961156) (lf 13422477384) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711688377) (lf 7010429357724455305228) (lf 16711688377) (lf 16711688377)) (lf 50033282596890) (lf 3293453)) (node (node (lf 123158188531856) (lf 1116991671688151092) (lf 123158188531856) (lf 123158188531856)) (node (lf 8338874188302428700867) (lf 972888580119150612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504023779) (lf 3195211))) (node (node (node (lf 11074117765) (lf 1035930178205564986) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 9371999948313946046548) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 1071957877524906022) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110621361578709332567638062)) (node (node (lf 1695879) (lf 15301640216) (lf 1695879) (lf 1695879)) (node (lf 1482931) (lf 7674521149379438624776) (lf 1482931) (lf 1482931)) (node (lf 132505178546321) (lf 1071978771601277022) (lf 132505178546321) (lf 132505178546321)) (lf 2089207)) (node (node (lf 1269787) (lf 15704342614) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 972870987395973132) (lf 35738356244511) (lf 35738356244511)) (lf 123159933780172) (lf 3162395)) (node (node (lf 55528894275619) (lf 1116994970223034426) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 972874286601994262) (lf 125907840344261) (lf 125907840344261)) (lf 125909316706469) (lf 3228009))) (node (node (node (lf 79791760533807327459983364) (lf 1026930675263766600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 9150593986731289870426) (lf 3288719403) (lf 3288719403)) (node (lf 13758980237) (lf 118759067811888) (lf 13758980237) (lf 13758980237)) (lf 140203773452495)) (node (node (lf 9731940489) (lf 1117009263874179096) (lf 9731940489) (lf 9731940489)) (node (lf 101167217918116) (lf 972874285662470152) (lf 101167217918116) (lf 101167217918116)) (lf 981901281160872082) (lf 69826908110942)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 828747003763834900) (lf 140200551866527) (lf 140200551866527)) (lf 140202833862863) (lf 3227943)) (node (node (lf 8412526040113556504708) (lf 9150503904843137646664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 118757322981398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 135805189808295) (lf 109960223064088)))) (node (node (node (node (lf 1204357) (lf 14630871130) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 1117004865827684428) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 999900283084193824) (lf 114912455614661) (lf 114912455614661)) (lf 13282196226605860028488)) (node (node (lf 9887797121270329483274) (lf 131950455947350) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8781505959783715651750) (lf 9150666049822886068324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 130854232637544) (lf 16040730831) (lf 16040730831)) (lf 132507124760752)) (node (node (lf 12013723795) (lf 126455917625396) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 118756383457288) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 136904298930377) (lf 3318163)) (node (node (lf 53330676293657) (lf 9372062976718496792620) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 118759605043220) (lf 4765294659) (lf 4765294659)) (lf 123710025179297) (lf 3350935))) (node (node (node (lf 4630585349) (lf 864790093561856052) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 9371927890719907987540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829040083011) (lf 999900283352629284) (lf 58829040083011) (lf 58829040083011)) (lf 1957999)) (node (node (lf 647215) (lf 1117018060974129252) (lf 647215) (lf 647215)) (node (lf 16174686381) (lf 828743704423596040) (lf 16174686381) (lf 16174686381)) (node (lf 114912858317001) (lf 909835983359918150) (lf 114912858317001) (lf 114912858317001)) (lf 135255098540210)) (node (node (lf 116560313360516) (lf 128656283091016) (lf 116560313360516) (lf 116560313360516)) (node (lf 32438948806682) (lf 7674512144379207122956) (lf 32438948806682) (lf 32438948806682)) (lf 14698504347) (lf 3244303)) (node (node (lf 3422855203) (lf 9150593965840568942644) (lf 3422855203) (lf 3422855203)) (node (lf 55530505183301) (lf 8781587009179482718228) (lf 55530505183301) (lf 55530505183301)) (lf 15772475619) (lf 3178833))) (node (node (node (lf 13221798021) (lf 900825487650652224) (lf 13221798021) (lf 13221798021)) (node (lf 26391299309580) (lf 1117012562409111638) (lf 26391299309580) (lf 26391299309580)) (node (lf 1679437) (lf 118758396723238) (lf 1679437) (lf 1679437)) (lf 140203907735787)) (node (node (lf 7600842271574581133446) (lf 16643981336) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1532083) (lf 6125039683181291503624) (lf 1532083) (lf 1532083)) (lf 8855378520966094717072) (lf 8121139304)) (node (node (lf 10404369013426501148682) (lf 128657491050586) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11732696719620923834398) (lf 936849886958714892) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 53332690034719) (lf 3293467)) (node (node (lf 11611185315) (lf 9150639005135377612858) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 118759605059606) (lf 125907840311429) (lf 125907840311429)) (lf 125909249589412) (lf 3244399))) (node (node (node (lf 9731907717) (lf 1080973870792310856) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 9150621008329054142554) (lf 3154468903) (lf 3154468903)) (node (lf 13758931085) (lf 936856486981271620) (lf 13758931085) (lf 13758931085)) (lf 8855513644349823500462)) (node (node (lf 10805715081) (lf 1008926169741606936) (lf 10805715081) (lf 10805715081)) (node (lf 12819308723) (lf 118759604944904) (lf 12819308723) (lf 12819308723)) (lf 5704925204) (lf 140204310388959)) (node (node (lf 6375596059) (lf 136355548954736) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 8191075026037589147668) (lf 1581121) (lf 1581121)) (lf 1144037465621479630) (lf 3162411)) (node (node (lf 1324114368627269638) (lf 1080973869248593992) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 927851487757353094) (lf 118759605092378) (lf 927851487757353094) (lf 927851487757353094)) (lf 1108012517094375590) (lf 123154362794008))))))
set_option maxRecDepth 524288 in
private def p28963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x373e69185868ebb373c3ae4d659b321e763e9879c8eef0a14033817d1bf61ddc6b2477b9bbe1dea3bbc7770fd21e62720c1811ae91ef63cf87bc8eaf1fac3ab4d879aca08d46c34e3f821e053c0a14e3d80620faa71dc18901bd35f66be824099d3024c6744cf180a633c271cc2970d0938de2b986cb0df11d06253860283f7019c0fd40c18e82030238cc0670e3138d6084849b01bd38ce2768cea9c630424717c49d01bd38b615b80de9c570ae406f4e298d1a12e2713c381034138963d487229ba337440d34e078746381a711c27f1ac938860848e1e8f6f1fb43db4e1f81260a2c06f4459812a116239dc06301821cec3f5872300f2001c6b442c5858a037a6c8c105035d1eb60608d9102891cfe060873b0e7e1fac3f487230f5a01dc00483f288bb025422e4e1d80de0a3406f4e1b883212da70bc17d0112385a496c3811259386624e85889c2f044c6d94e1580720272709c0ed091a368a708c48500c60e8c20983f49c1f03b424985e91b4538363df84b88e8b1d140604e0b81821cec3f5872300f1382603181530289381e311844a9c0b163467b4e038e4e1f0a6d1c4150f37018c6d1436181821d043f1879b06c1380639d80c09bff0cec1b04d699ad207ea6fbc0631bed37f61428d749bf70cec1ae4df981d601f6031807c9bef00f403a4df582a603ac13c8d749be7018c6c54df180c600fc20d80769bdf0e041584ded8b1a12ea6bac0631b321f4c3bd81f90026001c6ba4d9980c61cac3a98d989bd71bd41af4de98fc61e6a6bbc0c11aee069a3c3c7d30f0d379e08a8de29bcb0a443424de380da065c0a647a58fd21e923d9c79f0f6537863ce8ddf8fa61d7a3b9c77301811cf639e80c09aff0cec0608d7f02b533de06084bb19ee1cea6eec2910d35376e6db81a09bb3018c071809900ee375e39387329bab044c0a1423d867608f26e9c08b047937463a787669b9f1f8c3c24dcd8f921e7c39c47378f0e1f4c39b4da9811e03ec1348da891b7236c095894a9b971b0c36f47438e860302695c2d105d91dfe3bf8d2b0559372619683929b8f083c18e4dc5842a0c926e1c6cb0ac61bea6e0c2110649356e1cd80f91abd264e6ad89929b7f127c06f471f81ee1c7a6dec2d105d535f60608d7d0f0136ee3f5877e8403070c2f582009b731fa43bb4db78ece1c9e3f487269b57019c6d54db582a606826d9c065018236440a44db1820e16a40da4daf8f02365c1574dad809e34826d5c03b00e91cc63f687309ac7358c1574da980ae029238cc0c10e7e1c643bb81fe9b4f1fb43c04d9d80ce36726c6c1730182026c3b9c73b0fd61cba38fc08f009a0292389c7730ef61c4c38f87230f6236326d2c73f0181368e060873b0e7e1c4c38c87230f5a36366c680789b431fa43d64d9f8ef61f4c3d84d9d838607ea6cdc3a30a260fe26ccc075000a050a6cbc7ed0f15365604a8d938932037a6c7cd8f01811d3e3f4874e9b231d3c3f4873e9b1f1d0468e81428f231c7c3c84d8d80120fd26afc08f1abd1d2e3f5874a9b1701d46b0c0c11ac21c8a6c4c7e30eb9361e69682ac9adf019c6b780c09ae335c43b94d8582f6050a6c1c7eb0ee53606196839a8eb31fb43ac47a98fd61ea26bfc7591afb1fb439e4d7b871e0df26bcc763034535be6b787429aef35843b1416d812205b23a8c7510fc61de26bac14300ea35ce3a58d718fd61c8a3a3c7ed0e8d359e0498d669a2b025468a4d6f83f235b638f877a9ad716c43124d698ef6030438f87429acf0a54126416f812205ba6b2c1c303f105be08e816e9ac703043c48d618fd61cea6afc0550149357636186f89ab715ac4c84d598d921be26abc09102dd355633287089aa7185c36e4d518d8a183c36e4d4f8d861bea6a6c4e909fd0cbe369832f0dd1352e16b82f88dd71b4c37541cb839600d26a4c19f0709351e27685328dd70cdc3754d458d7e350e01780310b9135060e88297049534fe14a824889cb0a4c12544db89b6032c2724d3d89d213f269dc01f00620f9269cc34b069e024c0e38295049534de2538d069a6b0d9c1a54d338aa206c40d7818b072533ce1798119026928a61d68cf2944b025425083ad08b9288e5118a250c0a18445154a25945e181c5144a23944e28943058a229a632c642088b129a5f0abc696c7731a571fac3c44d29818e032c2c04d27832e16023cac7eb0f29349603886bf0be2101a691c0cb01b606ba1ffc07107fd348603580ff0109347e3d78d1d8fc61d4268dc2d905ed346606880d70069072e0e481cb0d7d345e03884a107fd3456251845c9a2701c437386d1080d3446035810708620212687c0ff031206b2686c69b0d460a44685c4ab01bd13de08d84f69a131274683c18d0b011bb636886ec9a0b03fc0c481ae9a0703fc035842f01091f2e3f587ca836f045409b41b1836e031c0d84d018a3e1bba67fc6cf0dd533f62d08cfb893a138a67cc4b70f5233de3f587be99eb0a443414cf3812a128422a4cef812a0e9c6774583893601c420f83a5080115fe2c180db0afd109e035849b084e1002678c06b020610b40424cef88da126422a4ced8936109c1ff4ceb888214c2674c2970499339e0e6824889ab110431444c38986135406f4ce58d8e1b82671c12502d513be27784f10069338637086a905d5337e2ad8cdd89da14c266dc2a904b912c625884b51441) (q (ReplayFast.packedGroup 6 0x3d7e35985da9ebb0b641a74f5b85921a721d4c6b90bb6176402f83a907c90bee16b82fa9eb309141a74f578c8618a27aac5b90c693d4e1ec85d88a6b157429a4f518d861b827a7c2c907353d3614a837c8d4f13fc35386e09e9716f42dd8034858b0ad41624f498cd6037a7a3c6d70e15097e154825e9e8b07bc17b4f4386a60e127a0c2450c6d3cfe2dc85da9e7b09141a4433f85a20cfa79dc1c704953ce6046808b1e653cde36086e09e6b0aec1c94f338b6218aa798c4eb0a6d3cbe03387b11b4235b46d2800f03f53cb604684910fb93cae04780f901bd3ca61d2842107fd3c9e02c80a69e4b154c22c4ecb820e3b2a791c7310f553c861d184151e3f0fd478ece2500f13c6e0c38f069e3306340838e2e9b3701942898d9b1a3e05223f5c04100ca039404c87eb0e961cba78bc27b07020d7278ac03f01da106c03c4f138b7e18d2788c27b07021d0c3ce835c9e1f00fc20783f51e1b389403b4f0b809a029a784c18f023a05a2783c54319c53a1e06580c91d0e16fc3404f058d12179432a4f038302050a780c0e9008a119c04e4daf84aa06f46d74eff832a053277ec5070a453aae3418eab0d0137562e38dd49df714b42c04ef9893a161a77bc5ef0be61afa77ac6d70e0d0ebe1d883af0d7d35fe04582811afd35f60458281067635f2779cd7103f53426684875103f13bc624d84009ddf37a47274eed8cd21c1a775c4eb0a613ba601e8e1a9b3f367c0fe4ee785ae0bda772c42901093b8e3918ee189121f7276fc06d032a037a76ec0390832119c03b8edb9bae026a76cc6730e0d35e63a58d789daf16e42ec4ed58cbe18e26b7c27f0386022c6b74ed385761c7a71dc06d1c753b4606c81ac9d9f0a0c6d24ecd8b4e1372765c5a103653b261bf8e4e9d8f0cec0be815a9d8b0b7c1a74ec3851e06647184d0b8332342a760c6830d0216fc31d4ebf873e0fca75ec66101bd392e0ca806d1c953aee0a6803107fd3ae60d1809b0e621d926edc0391bb53a8e2558ea29d6f0c5c18886be9d6b129c2034eb384f2179c34586549a170a746854eb1894e1012757c5b90c75367e6cf83f69d5b1d243994eab8b7e17fa754c1951c293a9e6db81a29d4b0e9425383fe9d471c147434ea185a20cf2748c49b1d213a7e233809a9d3b00e470d4e9b89360ffa74ccd831c453a5e0a28d1d0e353a5624d84dc9d2711f40534e91874a0ffa747c3a507c93a3600483f29a5f09e42f3868b1a5e07ea745c51302913a263ee8d789c1b1f747064e87853a1a0a742c02f03ed3a0e38285891d03152c2c34e7f874a101a73ec5e3080d39ee19c815a9cf31c9c03c4e7789520e942004e758e4639ce6c181f89ce317a4737c39f07e939b624d84069cd7134c3514e69853a399e25480de9ccb132c3514daf84ee36bc11f4e638f7e12da730c2530e3d397e017811f05f207da72ec11302e61ccc3a781429cb71c9c03e4e598e4e01d272bc1730076376a72ac08b04aa06f43bf4e53820e06ba728c553036538fe1d583a90d7d38d60bf87dc9c3701d46b98d849c2f041c26e4e15822a05323c1c7831b72388a709c1531b090c8e204852886370c6c35b83229c1f07fc6cf83f49b0f019c6c3477f84ee1dfa6b4c0671ad136360728d8c9c1302347094e0784f2383a389c0690e251d76140875c847b022c11e4e0181de386a6f6c4891bd937be13d8dee9beb02347034dd9850a385a100c0690401366e2478d9a8fdb021c6ec47eb82ea38fa3f4c0711c691f9e0ba8e088fcb05d46fa47e3810e385203cc06300f101d6031807480f7018c03d407780c601da0adc08902b507e603381f8813b021c04e423f811608fa0aec08902b90586044816087eb01a41fa4099810e0262223c08d088d0fce03483f287f301a41fc43f780d20fda0afc08902bd07f603381fc83ff019c0ff414980ca05220a2c0650289051e0328146828701940a14445811a1112224c08d0891026e043809a813f021c04f424181160902225c08d08951c5e3f487168faf1fa43eb47498fd21d223eec7eb1c011c463f587108fb71fac3ee47b58fd61ed23cfc79f0fcd1f663cf87da8fab1e7c3ea47c98f3e1f223d3c79f0f4d1f4e3e987e48fa31f4c3ec47718fa61dc23d1c7e30fa11da63f187688e2b1fb438a476f8fda1e8a390c7ed0edd006639080188e3b1c7400c471b8e36006238bc71700311c5638a80188e231c4400c4ddb81d6018c6ed4e4f867605f4140835c9c47019c7114d85822601946c24e4982e639226a0c0931a81139604984e49a7f024c69f4d378b3e34da679c05b19e533b60388cec99fb041c67e4455812a1152056c08f015902a604780a888af025422b445b812a116a128c09304a1092604982488497024c125424d81260932673c09319cd093e049824e880301c4200408580d60212053c08f014d029604780a48157023c055414d80da0532671c09119c505ae048816a82d302440b4440380e2100a202c0710809393636886e69a2f0eb468b4d0380a6340a725c29d1b7d1dfe3bf823e9bb7376c03a4e49811204440ad4dd58b8a00d26d5c0ed1b55365e13d80f107020ab23aec08b02fa0cec3ae815a8f03365c3c04d0982fa019c6ea45698b4234221b0c56b0ad20d82723c5a909c539160c6859f035d390e2cf81b0880f01c42034dfb884a138a3aec75d0481377e2cf818d0b0d) (ReplayFast.packedGroup 6 0x2eac5618bb1175a2f0e20e8bb297632eac29580711762102406b80d3018a2ecc5d7859d20b222dc271860f212222ca5d5c40901ae03148298413081e10545e18bbd17562f142ce9092a0a701ac565840920a641642948ac8a0a701ac564859d20e62b1a295c40901ae0314035858b064614ac82c9053158e2b2426e85550a41414e2c590590a561024038806b20fa14a458948698c7e01c403785e50bfa20140cf8f5b10d12c962068b06961f2c942068b0e9aa320243708d510dc61b04402861520a541f6295907ca13716dc2ed507d881241f484cc0d7018a13742aa9097804a006c09b507d864601ac58c806b0646102482c907d160e103458d4d8d8112363284ac7b70ee9223e20480d7018a334466a888f09c53bf60ba8d748c03035c06980c500e2331c660909109c514ae30083230812035c0628071212a14ac20d8efd1956424c660452b881201c482c8cc90a0e14aa84ac40920b2103c20a90950a5232e284ac4150c020c8c204905901ae031483e909319a11806191840901ae0314300840f082a2ef45d5909388f21372447c0d701a64242300c3230812416406b80d3018a01c45d68bb11766138c26e841b175e2e9c44786012123415c2c3488f8812182430788bf07ba14aa300c8c50c2a22ec1ee86a7111d17f630086b30bf9423e06980c5036942266438415192d320e641841b081e3222641cc7b082a320a191d089083a0c8c204905900e214a4664508d80e201b45e6815116f5422e36186f6a11301c4191806b210f2c4c842c4092107416429450818376410a83fc40920b21482191d059064541f6284852a864701ac208841306462c7a82bc6d520ad41ee2048520a0f30e8c2224fcb82f63f2a83bc0d3018a06d48304ead81363ab4097507580e201ac57d8411160541ce038806b159a10445614f1f802e001c78f507180e201b40358add08222b52837c07100d62bac2088ae4a0db00fc03b83c90ede1c92835c5af0b9d41a6161839a958301c4560841308322e9a560c07100d62b0c2058ac0a0c301b40359060a0cf01c4036841317da054c6144f0f873e3c3a5eac06f00da01ac5798bd502a6304a832c06b1639418682f9061157e01b40359063829e2b42830c06d20be01ac570505fa0be054c0aa8b6ea0bf2de40a88bcaa0bb07ec3a8814897bb05445ee4ae982a6307a56dc06d00d62b6c574814f1595416e19a813aa0b30cc47b4505780e201bc3328600a0ab41341f45053a09a2002828c06f00da0dd416f832497b701c4036806b17b62bec0a98c1a8fef20143fb83f10ff9413e037806d05ae0c82826c07100de412e2db85fea09301bc036836d0635411e0958d4ca08b1ca43d7841307e6002403b4f1782ee3c5a821c2791ad11c4e38981faa0830b7c1a5503f831e053281ec1bb20770a1c0fd5039896e40de73c87c2a06b013407b80848a1b008c013802d006613bc28650338f4a1ee2818c4a9080140be06d80cb036940b623a902b874e11527cfc6d70e11150e2a18d568ebf0cec12b875f02b600140098f9e8ebf1d7c6c487870e6a08f40038098a05314bc0b04f9f84ee3e7a813c17b02260522812c06503061d0a811c3b50d7d40862a28a28a03f129431683b508ad40760d5832d0729251e48e88d70256251a80dc6cf0dcd406633290178daa1c1a736c4371cda10ea80ac3c1202716c42e750118dae0db4385500f83163e5227dc6ab09f6174a806c5b70bb13d8e2ed85d900be3d8a805c55d0a61402632085b50c49401e1e783db006938f600f8e3ca00b2bb4624840f1895400e2d885d083e7023c04981f304e13bce77980789aab1b546aa500186a61c227ffc5af0d613ff636786e89bb705cc6ed4ffb8da21ba27fcc4b30b1d3fde1e185ce9feb076c6de4ff38c7e1be27f8c65d0d393fbe0f785da9fdb07ac1364feb811e024c161826e9fd3110431247f38fe6203c09588189fcf16c411a84410c553f9609584fe9fc700e4790c48d1e413f8604a80931da93f7e0f382709fbb15742994fdb89d613fa7ecc65f0d3d3f5e6f88fd59ae6050a7e9c64d1ab10cf611a833c9fa3073c0e886be9f9f022c13b87429f9b019c0dd87109f97044c3d64fc9811a123c3ee4fc7850a06146d24fc581f609940544fc383220d140b44fc1820a3efe0c580de9f7b04147ddc18d01bd3ee625484049f6f0a2c1318fb5838e09227d9c0510109283e30a8611141d2826305860f0c0e28227d8c4eb0a653ebe2d885d29f5b3e5406f8091069d3eae231846116713ea615483829e1b3c341f94fa7820e03e459f4f1d890e104c78e83f69f4b188c6d74fa38072118c04d4fa18a5e11127cfc25701321cdc6e94f9d9b121cd404d4f9b82f6044c0ad4f999c0612e27cbce590e65195e31186569f2b024c14a80de9f2718dc5124f9181da01d27c7c10f02262ca27c6c1231aad3e2e38a87248f5b01943d64f8984ae070c6e94f8780be00d27c2c5c11f071b6435f4f818196032438286808f0309dc15687811ba53dfe13b81bd04aa08fa7bec4950bca0fd27bdc68d05610fb625083ec9ef30d1469f4f778c4e3dd61a9822f06913dce07d80a89ee30d8c16f83489edf16bc2e84f6d85760e6a7b5c1e705ed3da636986e8827f045c0b44139827e007c09c4f678c861be27b2c6d30dcd0fb61d6840087c70f8c01183ec9ec70e9c1f24f618dce))) (q (q (ReplayFast.packedGroup 6 0x2be420c841b19891c56038840901ae031456087151d9a2ec257ac21b0bb51c561c8871495830e4406980c51ca11c562d2908e87771fe428580711582306c57a8c1707761c5461680710812035c062841d1852309c577c5a309b91c560388b0d18590eee038806d179a043c0378c0f0252423401d840900c2009c00d8b4d010e038c57787330136117c10d8c0b1bee06ec39287150e8e0eec0978c2309f20f92577c071169a038c094908d15dd2bd62858ac115ea1fe2586c41d0836309c23d8c2295eb01c40368bcd021e04a4846806f181e36ac39287470e6203b401d8409025e13e457a8c27161a308c20d8c2c961b01c4013801b07ca117c23d809b16992bd6038841d18592b4e5f5841d17e12b065608b050ff2107428580eb00762b4c57a4b058b160c8a57ac07100da2fc2560cac10ff2142c036807117d605d4087815501d600ec204852b00ea2e04392858b0e8e04bc56ac4f90a452b4e0ba8b8095832b040ba806d00e205e45f787f90a161664036807102aa03ac01d840901ae031426e845f17e2106c5f2807508f61c945a48731115d2b063fc850b02aa00ec20480d701a6031403880251582137422f8ad30a9e11e40b58ad508362bd439988af16d12bd60aa80eb15df00ec72c4ad580e201b45b38be5180a39744574ad381ae0314204847d09b92b063fc850b02aa03ac01d8ac1159b39643b34ac18b161fe4285815501d6068a459c54b02d522be072809a8ff301ac03887f91625226e020812e90d31d243ad47fb804e006c2a890648ff301ac03888690a1601b456a87f9029e169457247f990d215442a987fb081201c4035802700361fe41f283bd1609223e02080e51d5921a60358071210d142e038806b0a16223c44d88af15822c444348ba7158521a620480d7018a138c038806f00da01ac2498acd15de2b4c586907d0306144c2f48ae3164a2bd434c85fd161e21a44594b258bd209e40788f2f07f2004400b9042959b01ac2068ba715991806038806b0c012c4644d88af00e201ac58b8b1116092c5e5638b0d08162c6a588cb11082e2c5a300c60115f52b06457889b111e009400d85a30aa204dc5604add80da01ac569840b15ad2b1e2088b24958301ac5608ac695772b4c2068adc915f2aec20d88af111e01c45d98ba78a0e425a5c0c1531d4e01d25bac25b01392aee457889b00e22aec57ccaf919512aee038889b115e31ec0368be515762dd40a9907d18452dd60388caf16ea0cc44044abb80e2226c4578c7b111e2e9c0368be5004a006c2d48c2302a62aec5ba88090a36416a5bac60f0c2a201480688009577226c4578071195d22be20a8413081e226c65a888f16ea16a455d8415081e226c457815318492dd655d8415081e226c0368b7502a62fa25bad07d18492aee285889b081e10544578ab78a261ff2457c06d17d1226e447850b0812035c062806d004e006c5d688af07ca142444d8413082a2dd45de851309ba16a43fe81531701226e0358409004e006c1f2850907ce01bc0368ab715762b3428985e911361b6482648af911e22bc5dd8bad1786105423c8bbc978701ac23c8ac697772eb4035841308222b325d6c07100d62eec6608bad17862b0a660c8af111d2eee44785a308122ebe06b80c52125223e2048027004a006c44785530aa20f9409b8bae911f223c20480d7018a137423c8bbb175f01c40358ac9175e103c5d44bbb88124264447c50b00e22eec83d907d196e223c6608c2920ce16343ff507d81a603140d7507b804a006c829c551026d1eb607682790fba1eb4391800500e92eee0389053175e104c5dd505380d62b2265bc07100d6427483d4bab881e105465c488f80e201ac589452ba0fa427483f450b88122eac295888f20a64214209840f0a1632dc2cc8cb0a13f070c6b44c5f98be2fdc3f28c76a13b10542098cd0a10b223c8298071176214ac44785992109367613f8d9ca123233c154886ca10b01c4663507f80e22ec2829c88f20a641f6038806b20f734c458f450b804e006c28590658aa60f92829c52b111e1664832478b8e421e2a656cb13162b2c242068b1e960f19b4384488f8a562eac038806b111e2c1c2ce8b15164610344578b0a960f223c5d5806b195a2c1c59185970a552c1e0358411081a22bc5834cad911e2eac038806b162232b420b88af1609414636b9050995b223c0358071162d223e2958bab00e201b444784190836103c84b851b195a330c5f5859f184e054c40487fd19931b1c36e4cad80e21674665488f975614ac2cb888e95f3107465748af8a12425a447c071004a006c457888f195922be20a90970a1232ea447c509026d14ae842852a8c032c0c2068af88a5718042958cc908261054457888f116533262959059116e01ac66488b30c1e2c7a664c40901ae034c062807100d641942c38b1f20ae138c69848af87e2225a300c07100d61804457907f16262f16655841b199122be842807100d62c4c300840901ae03140388cab083233042aa84dc8c0314ac82c88b7175601c48298601115e12b482c807100d641ec5e246018a564164204907d0a42102482c88b700e23324300860f116541f62958bab20b222dc8298071115f14241ee88af0c2a3322839c6a905d9414e20480d7018a1374013801b07ca1424038806b178b2c4c5d8ccc1083a33225d5c07100d6) (ReplayFast.packedGroup 6 0x334a367c6cf0e0e129422e83b3076a33da698c4f70d7d2aee15f86a0940f2aec5034d0989d6402a67bc6cf0d7e0d043854ce781ea3832662c2bf1989332e798895e998b11bc3514cc3894a1a7a529cf570c52190452945ed87e217b2569cf3315422a6c3208628942b2b4c50a49299d4224a2534c1c70bb5291e65b8a4694cb29946728f3315463d5c54f4a659e6629947ab8a6899832e545d286f5174132f635682ec9977191c6ac4a8b830e037a543cf33150e3d5c5454cb78c22372a65ac1eb0bc129267998a4d1eae2922657c1eb0bb532a60f5827290270c8c4094ca3852e1a72650c1cd05260942641c70d0e161b545754c7b8d9e1c2a63ac187036531ce14b868098e303bc81c475f84f61d7a62ec17d1afd316e0be8d7c98b3045472f477f81161dfa592c0e5164930b60779044984f03d47bd4c2580ce3f1a60dc0ef1e39305e0c18d9a98170a046ff4c05892a3c125e2c2851a11226e088889a96eb010c5ba4ac7882a2b1a5d5cbab17892fde0bf9028941f181c5074bf381d23a7a5f8c28f1f812fbe020809897db03a476e4beb82aa395a11ec28104792fa60798dec97cf03c46f74be5891a37d2100c28304011fb601c87ec8c031214300452b832614aa568c19315a122be02088ae97bb06240a64bd9823a40fa5e1c6051edd2eee0c68eca8fc7038c3f145438326150a5d8c1931e0d2ebe3178d40975b0a4c6734ba78bd61c4a5c0c6ab0a6d2da6255829701bd2d9e2da862a969b129c794426183b609825a4c2df06392c8e36586f696430db47cf473f8e7e000c0088f0c96373c7c0fe4b178d7617fa58ac1531bf92c360768712961735cc03b4b0581fa02aa578c2551b2d2bae25282970c6219fa389cf1f0e252b8e1e18fae95bf1b3436386cb15552b7608481050b552b5e309860d0c2e2a62569c6470c86283255dc8011a6128261a782631a71281e58f8801a13a2ec23ffca51078628aa3fdc6050c26184450847f7941628245034543824a150a372c431206919f60dd828503f119ee07b8f0a8c030e84230844489cb073427245858096105c2e683c88a57128c2a285848a2b00ec7c8450b8cf6037433e440f848a09aa1f7cb91157e08745c243e784f603d43478cf6877717ac81d432380da0eec1f3832307de10545fb43ef80da01ac56c43238a160f9c1dd8323081e104c20a83ef00da145423c8be88a2b01b45f943ef88121054209806d01ae031426e8bf28647142c1f383bb0812035c062802700360c8c26e8b2107dd0c8e1f3806d00d6142c1dd832315ae11e455d450b8b4601b403583e70a1641c456b450b87760f9c0368413082a2fca1f7c06d15ba103c2098be687cf0eec28a840f082610541f38cb507de2c341f784092106142c28a81510776105420783e707de162c2ce8c2501d614aa28ac3e707de142c1dd8601029e01ac58b84ad161a14542068ae28c030fbc204908307ce0fbc1dd806b162e1ff42ce85131616103459143e989d613f21f3c7fb08120fbc30083bb0a160f9c56981510a0a009c00d83e90fee413437285268fef01bc0358515104a17a45788b0d15bd14560358b1b161a2baa1f3c3ef08120f9c2c5908287cf142c0a783ef0c020eec204802700361ffc1f386e50a3641543fb43e78a16053c20483ef1012149c1f383bb0ffa0f7428a88010c2a1b721f3c3bb081201c4037802700360f9c3fe87f70a2614542fe904d0c7e1b5437b880a8ff710242858b15029e2c143fd87fe964b010475c4b218a0a0f9258ac3ef077614142098409004e006c1f280d3018a154c0d7906e96230e8c7e64af98b3a3bea579c65d0bf92b462a2816a956f374c3c38fce8a5705d40878d790ff232ea1f7c52b07de142c0a887efa0b22022295c3bb07de105437143ef87762b4429583ef0ff914ae568806b0a162adc573860107761fbc0ba806b021e1024030852b1b1e03cc0728b1915f22ad2295c06f00d62bcc13c828715ee2c842958699163e201c198861710112ade1dd8cb715a20eec55b907c95f32c4458a4ab780d6168455b8b1c95a301ac1dd850b029e2b9c5688b0908162c642d3907c95a30eec2048cb70ff62eba300c50b00d62b4c3008ad102a22bfa568c60100da2f7a300c50b02522b4c830806b07761024036860115a2103c2098bd915f22f72300c50b15a60544300806b15a6142c0a8812920c210245928af981ae031457c4b25a0ea2bf2588c0d7018a11ec3fd84dc95a741646a847f983061c562898144877701c43fc871519062b4c3fc80710e2a0eec20480d7018a322420e8c8515f316a48494ad38ff201c4844871587761fe4038871515a631cc5698b110776142c3fc8b25081201c45d88b4d02a203b4069807100de018462d8af9197a09e46d5838d0e463b2c5a48cc6969b009c00d846d19de15341f24b4983063f22592c07100da2fb2569c50b0ff20eec5868ad29627060c0a14ad38e2a01c40378ad302a21fbc589838d211e167c592841d18b231c4661827901da060c6ba4b2582a201c4037806118ba331463a8ccb04f203bc6d581831dc52c4e569807100de2c4c62e8cc518ea329413c80ef1c812c4e038806f083a31646388ca104f203b47204ad380e201b45694b1187761fe40388bc5161a2b02587c2a907112c3606980c50b5206ba57cc0ed00e201bc0368bed18b6328c13c8e409583)) (q (ReplayFast.packedGroup 6 0x15645414e398122024c1a64ded85ca0b9c01a4a83950637b241cd091107137fe1a9870a9beb0a2c1254def83e217726f6c3670e1537961d384569bbb158c2c74d598b6a19347bb8d589647158c5914d538ac6422a684c6d9041216dc2fd4cc5888232a2639c56b16452b0e2ff85fb158312a41ff4abb8ad61bda4fec4ed13f929f616f83750695296e16f83750691295e1d3845a949b157437d4a4789322b02522c2b9044528fe10b85fc94731b642e186be937703ec34f49958ad61574530497d89ca0d22494ca47022e0d3a2dec34f06960a54125413d8b7a04f422c84a509322aec494413d8aaa04f2494c45b0066116406e824b0062036c52d45bd8a9a04f229ec5bd03c6176a29ad0730dc107962de81e50bb5133e16f8371069104f629e8535027a133c52a8f511502295a267c4cf0a7a14d6561853508b90cde19b82c9044914d61d983b505be1b4c35f44cf950214f46ee85350a7a133c494843d198914d609e853d125210f429a8a3d1486337c51b496785be0d4229ac967087a16c4315822f0a6a3d44522453592fa157429a8d4f02ae0d4c1a6497d99be28e24b3cf51147d24a609e892892bf13b451b4929949a3d4452546d189d611be2748a5e827b2a0429e8dff0a7a04f421e897d12ce34244af413d827a14f46f6846f144a1a6c3518d53094a1a1422e86d1076a1ba410a85fe899f1264267413d827a154c6f7413d8a7a377409e491d8d8a1b82379c20918e504f609e853d087a247449484eb1ea237d42d88d6b1e6608bc2988f310de6055c6f286b09253289421e8f511bea35ac31f864d0d9e29fa48ec43d1376265453e891d125129f637086a51e6218ac0ab822f1d8926565428a7d132a27060ed8ce0937727044dd8f33123b08bc16f891c9c5704ac35344cf899e11626ffcac31e4904f629e813d1bd932f665e86249beb2a246848a7a948f0b7c5234def8a7a37b65618458923b24741a74de5859e0d3a6eec96d158611726d5c4d30d41366e3e887b09aff086c3514cc5998a35aa29ec54f0a7917b62da864d0bd935f616483929aa737743514d518d3637943514d41833e165269cc6d9064134d62a386be99ef04ac4694cd3a0b22722665c2cb1c55331631f869a9987147c3734cb38766408a654c5b50c9a189229ec53d0a7e3b12651c4d30d35320e16f8363069531ce36c8b488a7b14f4561845700662486490824a978f015c0534b8397060bba5dfc2bf04d514f62a7853d17012ef601180a697071abc2804b81857e2b4e135826f0d4607a4563c0fd014d2b0e24c84a50d352b064b68456952312646614a8786c63722541c6b71a6914f629e8a8186ea3d1a53cc3c31a7914f62a7853d057e1a8c24c84570d3a38e416f8f8494e3158c2c84a69875a128422b4a3b83d609aa09ec13d08ee28ea52dc16b1d89294e16f8a4f86e60d22523c34f14830d240c8816a94770afc13749fd8ad614c24b9c6cb0ad61bea4b7c32d063525ae191888090bf0c8c42f49578d9a1ac2266c4cd01bd252e150838892533ccc551491d82ae3cc246dc6af05d51b3e10485fc827b153c09e822f087a1b3c46d8929123a3ccc4b9896e925327f46508a25045e10f448e8f3312de18a431586410b5a25e44b548db8a9e04f446d86cf087a28ec494894b12fa13ac4ab8530925308bc4948353190528ee2a7895e8d9f27f434e869b0516126436749fd894a0a5c36749f9970218aa46dc54f027a247446d49798daa180a48ec91d04a2037422e896d876a25b2490c28b194524760e88a6891b708bc21e89211e662472367c2510066117209eccc50a9e04f43678979045e10f45238a5b14e2236c7ab8a530c5629243528d5313f9236e52b8a3b11b6154c52048db8d8615746a989f91492236c5274a7194aa3d5c52e4a5b94b63d4452c4a47998a153c09e86cf12f208bc21e8a7114f218ac2d68a4694f33d444be49578ad6255a538c22f087a25fc4bd8f57130129961a986f894930f5c8064a478d5613f41dc85d8946b191c6ae4a15863e270e0c7811d02d525e64bc822f087a270c31586a50dc113fe35784fe938725e4512822f087a25fc314862b0c7e19042d689750daa17e24bcc553087a270c21e837512f21adc1a581571995272e2ad859092f31c3c2528aeb08ba16dc4b6c3a70bb11b3e09e8cc50a9e08bc21e86cf14ca25e44e58a1512da18446e5897c92e73ccc7ab8972942b2abc54084eb0a6215ac53749cb94ae291c52a49c78c221b724e1ca411476337c51a49a78c221b8a367c375190512d61eb8cb486cb16bc30285ce827b04f424c854f0d9e3314512843d0aa611dc2398cb5045e0d945248a871e6612d44b943659296269c560896706ca25e24d3ca831522337c538493f857632a246dc6c90c8e1bda25acf571e66342453c436592be25b449f855d096a0f04659413d8a9e11740188023027a0e9c1da86cf198a31cc512822f087a154c23b846f06ca17645608ac3138e269c4b388db0a461bba4dec22b04c608a246dc9cb0362236c4be89bd12f228544e184b517792b0e36885f8958310d47b489cb843e088413949c795a63ccc7ab896e86cb0aec1b249bd937a2e0a4e1cac715822b0a4decbc70b1a2efa1b2c45d074e009c512833707260e6c37783651f2a03fc21a8522937304ac47049a7938e272c4e189b9137a269c323855d096a) (ReplayFast.packedGroup 6 0xd4c7038c7b0dba2132030c19f0fe215842b2832300e201ac03080250036144c572815116f60e141c4813b0a120d540768c231b4a00fc73c4bc980e201bc0368bc90a26303a5b9c1b5033e2dca5bfd011112e156c06980c500da01ac012801b036a2b2409d8b73033e15344324b7380e201b45e7851318512b6e82c8ada916f416445b8adb99ca202245bd0590fde22dc672901120a2440442d81291a5522de82c8ce510991fbe3f78ce50fde22a67a888a88fdf443488190ff0fde035c0698587182a225c0369059116e440456d8b73065a2f825b9c06b02a20cb45804adb95b601bc0368dc3071a423c1924adb80da2b6c5e88b7f02a62dca5e8c15102aa2f42880c89701a6031403681b510da2b6c0cf8b7f02a22f4287fc025003604d2847c2df1a56216a6e1c8d100de01b418d83531b853a760718e9c9857054c6194c158dae305487f8f372216035c069858720b2442444b8071211e30ac0cf8808a11f43fc8474c15a1fe3cdc88580d701a6161c82c9109112e03140379101101206d40cf8c14a2033cdc885905922022342886d0591149442e79b88970da61b5c45b5109a0b221b2574cbe115d22c02883c63108ad44160ed8bc2a1ff3cdc87f5103a0b221326dbc0eb034236dc03b51018d821bdc2f586d9118943fe82c832d112e035c06a80d321fe233c36b858711a222dc36c88c50d06191c64e50ff80de01ac164822a916f23442b188a4912f22dc44b50fd8db20ca482750fb9896144c62950f98d761acc19048b7a0b2339445b50f78a9a16027c5cf8b00f143d628987e6a1e708bc13550f185861a72877c0a704e543b635d8324a1d71b6482750e980e201bc2fe50e787b24032613c27d184d302e0be8c0a9e1b053c7864b7581ce2dd25f7c0e517dd3c4608a8bdc9a4b0ebc6924d8f80ca363a6c3c1771e2108e611c8d869e1b05d48594c2d883200fc03b47e782a630b42098d1d0fce00540028f0ca1cb017469d8136a1c717041ff50e183d6426a86fc04f010943762ec853d200d436e0838dbe9e9319a47a450d985223ef286bc5b71fdd37be17182e10db241342db9039200e37bc84950d5973e2bfc0a88bdea1a703240658680995b036406d868097572eac65650d199aa331c20a8b1c9b83370418f50cf8d6a1adc09343df87be397a866c5b721971b641048ac2a19303dc05443d38b760f4c2ec475f81ce1d7a863c5e10bb616ec1f24fe381c63f8a1f0c3e11cbd431618d820f0bb6430e35d86b3063d43063ac8724a0fb1b0c83e4e8fa13616dc104906303e23a3a831c6d90bfd2b7e02e813a94db2b7c536505f895e3772186c30d0d7d318611a825c987731045b2825918d12b8682f8ae120c62afa61cc65d0c6d2df66328c6f04ae2d825abc09516f92d465a88c6116b2096461d4b5196a2095412d8b5696a32d4412b8c38a17f0a2c1488636a16f42dc79f50bd851609227bbc0c71eed42ee84c909697e701145f950b985b20be285bc5b91ec642b285ac1911aad2df61d3803496e30e9c548845495b3116c2dd83a70bbd2b2656c8b7d1592054c5b850b3821e0512858c2c304e52b668588ad902aa2f3a858c14f02a22b9a77fc29504a127264e4898487670ecc22a4a7786423bfc18e4a5f932a297c2b18a76a0b7031c82d507d95be41f2857c29d0d093b1e7e98a6a9bc304447638de11815317e61a8c5f163d278e4f1899e9f97144c7e550ad8b723d5431d81c705b911be275846f147942ae5488458a12f1a8c84b869ca1531b6484986bea14f093c16e8f54a14b0b4419e50a38642428609086bea13b31bc61e825518c927264d182351391278e557823513c52bee208841d15f50b7631d866304910b6e16d82dd0069424e1709092a13303240658684a12f127c26e509385c600d2481c49d09b91eb603387ac91ff1af418e48fb98f231bc1c08c1c91f323e447f856b11f523f6481855b11f91cfe034873ea123065c18d508d8232046c35f508b85c60c72844c5b9195d316e0e18c5aa10f0d6465d4a6d8d8a29b2842c01b004e01ac03883eb086d41fe2538438a0fb1b24535507b874a100a7d6c4c709b23eb283ac22b1f660892839c609154d41c62698438a0df0ccc7a7495f8786257a833c6d3198541963db87c0a0b7032c2c4495f878227da275c4eb12bd415630286410d2541162da8626a07f0cb46be4edd8ab23b7281dc1e103da00d281cc6d9041217041fd85fea053373425b50238f6a1cba349d0030d2609547e34ab784ee2ada5a4c2cb09ae1a824bec35312e51ba616f897d16910cae369832b0dd1402e259859489ff04ac27f82ec9fbb0d4c7d448f98aba158c47c48db91b614ca7e6c3c107d13f1e2d88626899b128c2c044bf897e1332733c0711ccd3f060ed82ea9f230cd47fe4f838d46087421a4f7b875e101a6bfc5d90bb610ac6bf4f7781b613727abc4ab0b013c9636a87089e3f0ca417c4f1d85521a52785c19f0b213c1e80385d88bbb0f6c2ee42a7854e0a8c0604f0582560bb277dc0cb0b0d3b8e25184569dbb18fc3834ecd8cd2131434d4df5838e37d2765c5590e152a0e0cf83888a6f14c454185369d73156429849f9888227e2234c44108d13ab62db8f829d3f13ac7ee4e5f83e2178272ecded06912a0e0ab8a829cb316d432086269caf11044fe4e51872a086c1cb4e4186960d340498dec9507)))) (q (q (q (ReplayFast.packedGroup 6 0xf76239853922310f562da8fe8869b0b2411642e9841208aa00ec53505d200748c9882d0c160f52174d19d003b0ba4407801d232e07ce1948d4a803b00741ee81f30a6a0d347ae8617103e2044411881710563f9c4064617811e024c7ef434d9eba464c04a80931daa30e431c834d0c7e1b0c83786f92326185c303885506b2219a30bc85706b221aa29ac2e9101d07ce8bc82e9101e07cc40f82e907ba203c7ae80950126204440b882b101a110411a832918c50f761ee82e92326155442187f30d4d0f761ee881f012a023c240855507720fa440c43dd899620548c9860f0c2a208c1ead0d710510ba68c982e919c224740e9909b10510ba61749193011e024c41189c119c220340e99180869b464c465860711810ba68c9834d05d21fcc29a434da32620b430b860b233a153440f9179102a20ac4148a490aa2205c410844119be207200ed0cd003a464c67288a0803b414c866801d069a46640cd9193012a023c30886170c160f744018879106a22341ea8481095a13242ca88b0906b38ac8c943dd906a21f443a85b70bb20ee41ee83e910e120d606680c3231e13240d7434da326212c30886170c16211c4208a491091007606680c3035a466c8cf801d20a615443f9401d803a00a48298135233245e404a809301220cb45bb8b8d173620d41c7834d172a0cec42988510882216241ac08f166a02545cd8093171a45e45c88fed04ae20dc41a8441211d467e866919d905a464c3088822a337033406181aea19b033406190cd035d00ae00e802b2321433606680c3035a0b2400e9053219a00ac7f581f7018639ac042832d045943368cd919d059245e406880cf005a39ac34e90cd0d0946762cd9010a337033406181aca0a7033406181ad1b2603340618029003a414c0d75199819a030c2a581aea32f1534014801d026d46562ac9010a32741644195191857e07da2c7c55b0b1d463e04a808f07ae12027a2c32905ae3d12712c0391c4a44ca8c6c5b50c82462e11a8626a31300e430f91330fb21cb28c3c08f012609ba8c2cec10c713fb604780931fd92c5e35b8b16a3072cb42e68b38a3030afc136514d8996453434d517f812602441ba8966a2fb0254049863a9ebb024c0488f5c8bf31b542df85f89c8300d40b38e40a2f716e4018824505ce3d04757834f094a059c22a5179812602547575177848a103c13880fb014d45d61a386bea2e7099438f517181fe3eca8b7c5451a0d051e0878146a2db06ec0fe46ad8d5a0baa8b5ce25159d45a615f8e64a2cf389403d48fd886e10e447e916588f63c9a8b1c181216545860778c2ca2bf071c63d515d88c631c28adc8e503b6242a8acc94f02562492335c66b0d39455e0e98dbca2ab436434d490789ae1a8a47ec0fd01ee10e247cc8f911fa241a8a9c6d9064945460c38d90a29f0ccc6be4e8b8c823a2c804514d8c7e3f1a8a5cbd9064945261bd814ca28f15042c05143841219b42df9142a28b0c741908195214605328a1c6d50bf545061b68f34a00318fc80045f98cda17e2056c0550159436625590d8834b16340d250338742111c81983c8a1930134864513f8c86189a69acd35069d44f62559124987316fc61c4ee786523b9a89dc65d1e2544e6049829721b5245e65d8916a26f0a140ff48ff8d6a23fa89ac5e92205383e2f482851c1d2e9e24a8ba6a267038c03c51318a1619fc255870aa25f0a5c128512d89361012895c32d225308241125127877e173a892c29d0d01448e3b4878e97af2bfc0a98bde95ef2bdc0a98bd6a24300e404c41458226051288fc11302b944767e88248a237128c2a2902aa233128c815511782ea054c6db51158a5a05aa889c25704ee0ab2888cfd11a7d35de13d8d76959b2b340d3510f883e3a42886c3a3091a0fd272ac03900ed379606380db09bd374624c8de48f0306f412a878092cb2ccc5968e551661250e0ba89431ba2050a4a1c14f166924ee13b82b092731e9c39c493192ca23640cf89308abb250c49d855d1271442e25083ad080d44262f3903d0efa1f6430d51039e5e0fd4880c01121ff005c6b450b7874e3b8a32dc4970cb5423e82c898b931a33944c54f0b890a12e2765c4a308a91f362b9815d0eb21f32752c0ff035d3a2e23086909cf3176416e846d216d38be2df85fa8adf15bc0604e299522198431a4e0b8cc218da6ffc36b0731370e164909b0d461a742ed85e1093e16e434290990536089c029842d010907660ec8dbc9b270c9c6a54d7b864e3b9a1cbc2c3072d31ee02f8b56984714bc5fd4b0d84f22c32607c1870122041c6c94be181ea38a25e8c3a100961c6a5e7c18b1af52f360318e0a979303d415784b90f921e4a5bfc03b022203ac0ae90c100ed2dee230858495cb040c03581991c5d2b6e049829301bd2b3e24683a307e522de20f8ea490db04440b9815c83a3093412481d10c6921960c18e8a90c310c4081859d1205217e33690e8907f16e431b483d8cbe1a723f8c65f0c6d0186030881a8dbb0d4c765451181da01e2030cadb00c2156482c88970a223c2c2b0cce510d914463f7832d209101863f79011112e1fbc45b8adb16fe031406981b500c2144442f85610a3a411c4304561912e156c432854d0a49144644b8adb1a921fbc60a8dfe80c31594038806d00d61fc441f9051033e20f45e48061179a2b3c28883850712) (ReplayFast.packedGroup 6 0x3ca459c465380e2007406f8f9504ea0a641478b31165e2ccc04581c31cd207ec07690430efa194c3cf841d1d662cfc311886b1679159e1438483094e126c250865916862cfc59e841d01de19e42b384baa0a703bc5e6503d8bea366e25484069ad300f48294d1184f60a245998b470212127c70e4b1b882a17a458d4ac1820a38ea524c4850742111a30dcb39073e186a3ecc217124e2cca3c5c01300a3086459a401380a2004c5608b3a80272d046b48b431a062ce40288b2f168a007407f806b0bd210341cf849307ea1ec46d08d6d0f863674598829700262c9c0c48e3b21b6129459f8b3d13722ccc07a81fd8d1e2072009cb2f168a17a45a08d03167210341cf8d691686124c1fa87b11ada1ebc68e81fd0026219230cc1c304fe2ce4596918300960954157878b03b901460288d03168101465a08b4722122ce45a28b2f0bce014459691831b3640f420484170efa2cfc3ec85a90c321b6c2944051968a03fc0288fb31a2210a459f8a49167544265a2868b1381366e5969183221118766cd861ca303102420d8401074a2ce288cc3a116f52b065a084291a42008c5604e69803a17a42f38b3b1cd22d1a86fc33b02c141760c0806520ba36946d98db9002607ea82ec00d001e4172813c1fb0ea2409a673c68d19cd435e0ba90d6a19b433459350a1823e428286bcb2702ee43361898b369ae335c403c50bf967a442c59d509f882a2d12702c4891c09423e59f8e83884a2d02692c1991d05150e1a28543094e0c3c18a8d24a0a72cd41088b2ca06f18841284fed90ae2cb27efc06b0202037a7c3c33902d13de60bb827b0fb93ce604582811b493c2e05980bd090e1214244848b16762cf45a18b47012a442c86c84bd16653bce6b881fe9c4309e413f8b331c422cc2743c49f0e0a16742c34ced875a33b2717ce3f1f0d37460378df700ea2cb401b81c5007e00d471f8b389b6b2cd41848b269ad303fc7224d4f823a0532696c4111689318e1fa8c278bd22d1260dc0ff1f4e2acc48f8c05807a2b9242ac49310aa2d0a572c0ef00f129265a08d0316720e7c5a380090d122ccc10e861a93832ccc4dcc2211669252607a868f0975249e0048b44923f104c2058ab31682340c59c42af84aa0aba46cc3091669186e2f28b39230610347be8d9b0c35232e7bd8b3a9183061c59548b186062cd2450cd171675223603387451ad21ef400b844a90fb022c84f48799a5a07fa43ac0f5050e104c5d3487188da374242cc01d168921562468487167a2cfc04a8ae48ca702bc2f38d9d0efa1e7c32986210c462cf442a8a248ca70d4c34585e704f23acc329849703fe1df43ec8d4f0c39093634585e704f221640458089001e2cc45948d2f03f60d1414a82530efa09343cf86210ca9216613c80671ad21d0c6b181b903861f4c1298b310caa3de469f8621068216f240cc5e70bde206242ac171017a2154256886b1f4e2cac0b9817910b121ae25080710d16179c13c8f951662070c6ce8d2f0efa360c12a879f0e462cb432a862114d211b459c8f151566215e10f8b3490ab02f459f80091676215c4338855166d219e0c2817d10b32d0c2a28b2890af0eb4250868b1452117422f862109723acc3e987c690ab2154594817f0a722d0a42ac5451686060c5938853860a2cd21fdcb3f0bc609e42f7801d00e60a8439d84870916122459d8b47168601c425e8b2b0216342c59b87e5164e065c1fd8d168bdf000c0078ef2897b178c0c684a700e217d45978b4504f2007425e8f1901be2cfc07f8ab3083a19e459e85ef1a2d19e604684850e7517be5a280ff156617d459785e30cf22cdc1ee8b39226e35c478a43fb87f600742f785e300e244dc6c1872300f200dc0a68121215119e607f84a70e0a377c1ee843a897b2d142fa8b2f04f2178c14b86790ce2199c598808b038636746b4877d0f9212f467e8b3f10a312143e8cd17167912f60c684a70812161c2c585a1167e1a3c24284bd167a117c534456583022f64593419d8de2161a004c851184e1794208827d0d1a03d4243806900120fd43d88da10fa21f4c3e1861b0c3a301432c84bb1e7206746d240098d1a09f407a85e50822121c034801100120fdc3d88da10fa21f4c3e18da50c3a196425d819d86b6159c6a7400980221a3413e80f50bca1044243806900121f0c3ef8da5097619642b286cb06b61bea004c01700120044346827d01ea214415782530bca104424380690e4e36e403c81fb15662cbc1098b2d04aa2cc42728621180a1e7c3ed87450f7e12ec0ce85650b2121462f2841104fa1a3407a84870f1a1e243c98da10fb61f247be83f7180a19645f084bb073a0e8c2b1862108be2cf47718b4290932ccc13e80f508262e9c59788491097084459a484996662d142f284130d1a03d4596803d00f2306c39587d119ca1872423c487092a2cfc5a38d0b0e0a407c2688e8687770eec59d484385961a8c081822c90831b5c1ba87090cbe1ba241bc2f71a96016c09b48359ea2237a416c0eb1b6920ae0779037103920a61cf8f7c8fff1ffc54c4823821e363a410c5771dd9207e02f83ea903b11847854819850e1cea015c02b04e1205e7018076902b373425c46578506195a408c65d1c5d203e00a83f2901b23644a4812b123d200e4dc89268d4f048c0b446178206437a29ad0bf0cc61a72239cf6307c5)) (q (ReplayFast.packedGroup 6 0x4c5958017167e1e8c213808900060034594818f03222c9c59b815316163c0a213c0131656005c59f87a3084e1cfc5978171162a1cec5a1828504f2163459b91a700fa1ca43b48383034d004e00b8b3f0f46109c39f8b2f02e2004c0c3818b15662ca459b8089050a1cea3d1c0ef01e6410a33ec78b1655109e2f183f71676109c559867d0e4310a45a0467d87ee2cec06d8404884f178c1fb8b3b02e2036c390867d08020fb41d28b3d1672023421347218e7e2cbc1428b37234e46846b2467d8bc62d041fb8b3b02e2108459c803f179a02348cf4427807e2f321fbc73f165e0fdc5938195166e0a1400b8b3f03122cac07984271566104c24387130bd62d1c00b8b3f07ee2c9c0c48b2b01e6121c0c78b29011205c439f8b2f00ce065459b82850fba1efc0cb8b430b1a109c5598413096e117c702868701821e8c06d80d90bc61a0c37885750a5a14bc59e8bcd205600fc59c44278e7e2cbc0338017167e0fdc5938189165603cc243818f165202240b88195166e0a146d28db9084e19f238ac40b1d7d109e00b8b3f090e0fdc593818f165202240b8873f165e019c0c48b2b01e6065459b82851b4a368438a8b4087ef005c59f84870e7e2cbc03381711682109c59580f307ee144c5a1819903262cdc5948f8f050a02246d28d8f1b4236e40a98ab30cfa1c56204842f168a39c459c467d8e7e2cbc0638fb30cf90fde00b8b3f084e2cac07984870e7e2cbc03381710e422cdc0c88b290112230438a8da51b4234b41fb47158e7e2cbc13c8b33002e2cfc2138b2b090e03cc3f3871491831cfc6138b2e8e43005c59f84271656121c079873f165e0a14613905c884f005c59f84870e7e2cbc0098187031a062c5598b2916862cdc07785131bb1005e2138b33002e1c564dc8ab2884f005c559842708622d02213c0db018e109c27185531bc9109e00b8ab3168a215c2138cf12306178449e4619880a2cea213c687002e2acc6788b4523061cfc5978b2d0376005c559878b165603c413c8b45018e2ce430c804b081a2cc459d80850042008c21385e303f61dd46dc87210f1a07745f38253166e0dcc69f467d8cfa2cb200bcb450e7e2cbc38a80eb165606240c3818b164e2ca459b801711822f143a98d1d000e35b43948d850bc644da00bc73f165e468c38a80eb16560624593818d1686062c59b8017167603b459980db018e35a45a08b47084a16a4435c69909c5005e2f484150a26383c00b8d9e8e2b468c39f8b2f02e221ac59d85e9082a440c1428b37234e1c548d0cd7300f921ae39f8b2f234605c48d08b3d011a3a0c4358d69168e469c59b82850e32178c7dc51a7831606545958153164d21ae8d08b3d162a2d0c8d180db1682469c6f8886aa34f023439f8b2f0e461c9c3a58c251aca2cda40cc28710313f467e88250a34b16fc31885faa34702cc58a8b4309262cec2478b3d2343466c5a04b158e7e2cbc0b88197033206345938b37162a2caa8cfd10b16791cfe0b8873f233e2cac3c58187031a062c5598b4116522d0c59b8d6901122d1c59a821504222d145998b2d01da09ec01e91a11bf710746fd519fa33e3aca8d0cb3f23422cec20a8493179946862fa84252259467e39f919782a636d2884c0f101da410e595878b15651c560b88195032206645938f8f0e2a2d0a7e5c27d2085386e7948b3a8e7f212c39f4d8580ea01ec077841b082a2cfc59c858316751cfe596873f232d23060c48187164e3614594473f80a22acc01e80ed00ea1c8c3a58d65166a0c245a28b271c361cfc4608b289acb062c0ca8191165635945934ee991622cda748c41d01de37ee2448bcc9ad337ec6b48b449bf746745a04d6982e2036c0638d69165e0a1c2f38e91164e2d040a98b2b030e06340c58b291f1e2d0c59b80890dea07fc38c87790efa03bc68e879f167e219432c85a916761a1c6fd4e91850e05c40c48b2b01d63a4440c4d6980c601cc0b88d691dd23f2c5938b37031e06245948b2b011203ac3ee8b350f1244228cec4950916124459d8b3f167a466e2128d169d23102420a841b083a2cec59c8e91167d365e28983f69ad335a40c58b2b1b2e46660a98eb380a22aca6b4c051156635a40448b29030e2cac0a98eb29ad32acc59b828902e235a40a98b3516560854108818d16662d145968b4301da1a2c01e84970dea40945e687d3082a106c20e865916762ce459f85e30b0535a65598b3705123acc5958187031a2ca45a18497233200f4596820f1ad203b45995199831a2d0c24b828900ca05c46c580ed232f463c5994eb38e7e2d126cbc05103322d0c24b8191165202240b880db156603ac7748eb28e7f463c39f4d659c262ca239fd197168e2acc0758b3702e2036c06c8b3304f60e046b28d990de21e743c88f171b2e0ac419c82530d0e2eb43418681166217d4310833b16762594594873f03262d0a8cbcab301d62cdc8c78b330d162f9c3c6884b0e4e464e6fb8b2ca31f085459a4d6581d60e046b2835e8e7f03ac0b884150a26124c39f827b041e2cca884c21516660e04821c68b056135a604481711ad237ca7e5c17101b6062c0ca819103322cac5938b29168603ac0a980891d673f2c7598b3a9dd3036c06380d3156602c4141828904fa2cc459b8b33201e06540c88b2b164e2ca40a9820f1dd22cb2759c0891be600fc734cb4110d7) (ReplayFast.packedGroup 6 0x2cbc3ea8b3b213e2e9a3eac0130f37194c5a2478f967a178c885467f9c462cc232dc65b10a62cda33ec483021a00bc25484ab094a2cec5a18b3d0a5e2fdc1d1867c8cb723645978067023a2ca4044811f016e0434017835302fa196c3c2878f1b1219fc24184a9095612943a28b3b16862cf43de852f17ee0e8c19d8c63089519fe3c78d890cb61e1408e8b2902fa0d4c46c8b2f0112048408f80b7005e004c33f85e31dee2cec3f08b310f361f54310863116862cf4249852f11191f860be80b7021a00c40e1833b10fa36740b0848d0eea14b459e8da708ba188412047d58f3618bc33686bf1d02359233fc029004a004c06f878f1b12196c3c2811d165205f41a988d9165e048408f810d006200bc33f8d1f0faa2cf43f0879b1a2a2cc429690de8fab00c432d8d1f1b362cec3c2811d1652022405b817d11b22cbc033811f024200a4012801301be19fc3a287bd0f1e37a41a9802f07461f543cd868516621bc460547d580ce004c310844b0a5a359435f862f0fa9359637f85889a3f196c3c2811d1652022405b817d11b22cbc0338031023e048401480250026037c33f87450f7a1e3c6c48353021a00bc5a18d1f167a14bc5fb833b16621e6c310844b07461eea68fcb290fc2316e22e854f08ad1f8603386210c621f5662d8b308cff19fc5a184930f77366c59d467f8026366c59d8487167e19fc2468b3c8cff19fc26884d91dc6197c2c3478f8cb61e1408e8b2902fa236459780670112048408f80b701821e3c243848516762cf477b910a8f1f00c408f81210cb60474594817d011202dc46c8b2f00ce1e140608029004a004c24180df0faa2d0c3c7877906a600bc59f8fa71c622cac599838105621a1c3dd8b3b091a2cf433f85e31b3a2cc4318879a8cff19fc341862d0dfe1afa3eac48909262cec3ddcef7211e40c23c2c0250052004c07087a301be127c59f465b823a2ca40be835311b22cbc08f80b7021a0094014802f00262d1c3c280e10f46037c59f849b093a126459d8b43167a17ac37a852f0faa1f843dd865b17ca318e310879b16611f563d18b3f093a2d0c24c8b3d0a5e36240ae4785968e1f543c24a09a1fe0fe23c2c11d1652022405b817d11b22cbc03389430e861f4c5048b430f0a2f3e2f38b448f0b1bd405b865b0c421e12504c94300623ad459d88d9165e17ac08e8b29011202dc0be87189287125424890be8fab1b643ea4785823a2ca40be835311b22cbc033811f016e00bc3c247d58bc62d1c08e8b2902fa0d4c46c8b2f00ce048408f80b7005e1afc2df87858f362cc40e1833b0f0a09043118b3d10fa00c401280290026120c245849508ae2cfc59d84bf1d351e1604480b7021a1e146d38d890e7a058424a84910a5a2cec5128b3c8f370d2c1284701892a1f6455984130f3617de2f28b448be317c42fb86be8cfb112c19c90368717004c43281431686161c5a0859f23322caa162cb3f1f4e040c5958ab302a6105403e40b7816e463c599827b1dd10b06018903c8293052468f8ace816f02c413a810d0062007c0128029005e004c5978287050a09e413f8b47166e2ccc5988d65167e02dc5f880df1fbe2cac55982c1067237b41a28b290716092c50482c5165a3e04340867f007a2d0c380858d0cfa048427a8b2708ba054c59e8df721822fda33ec5e3017e02c435f8ef716762d142098f2118e22cf422f901e87172cbc1428b37016e0a1c5a3838b1a4a2d0a1c5cb2f04fe2cc41438b470c622cf43108285166e0b041a28b29067202dc0128d65167e02fc086852f17ee1d843de844b08920e8c7d58b3b1e522d02160cb2f04f22ccc009802904ea02dc7ef8ab3050a2cdc0128bf11656037c6b28b3f04fe2cc41438b47017e02c4018802f04a234fc1608f4d05c61c14688866d168604846cd8b2721ea2cea05bc025165e359459f827f166209e45998285166e0a1c5a380b104ea0434017801309562d0c05b867d179e0df412882e316560dfc1c5862f0b1a428c18b8943164d19f61438b47094a2cf42548b3b074612ac5a180251aca2cfc13f8b31050a2cdc05f810d06720d145948bf70eb636846968c62816f0a1c5a384a5167a12a459d83a309562d0c0128d65167e09fc598827916660a1459b80bf017602e405b8275021a00bc3788673049609441318339068a2cb459481bb0a5e2fdc3ad87610e2e1f5401e85751566163433e4d65850e2d1c009849f1c413446380862f0d7d2f160c1817f164e2ca408e8b7b8026053258ac1791c09159e2f3828703f61df43e4879f0acd2c2e14385130bd6409a4dcc48b092a124459f8b3b167a02543f447d18de22cac0ba80e101862ccc009807302a6042c59a8303166e34441c0835f0f321c9c10891928e7f04340b48f8e861b0b8c090830c87ef09e43c58b2b01e212a40ba806708520fdc2f1840107da3ac41ce83a5167a2d0c59c8fc91f561e842c28b4487ef09e407881bb03f61dd46b6876f07ee2d0c2449025011a1f421fbc4a91a2e2d341ff8b3d16720e745bd8b44802f0a446df4013802e2acc009840907ee1cfc59d40178026005c59f83f71676036c20c8e688027005c59f87a3002612245a189b9162a2aca4dcc017167e004c2428b3d07ee2cec5a088c18852345a009cb4100262acc1fb8b3b08521cfe06d80c70e7d1f9e214873f87fe109e01180848027))) (q (q (ReplayFast.packedGroup 6 0x196c06f8fdf020a04245598b2b167e054c2438d8e8cb708045a383bb164e05ec044819d1676019405b8483094a12ac24f8745167a2d0c59f87b30746144c69683f282c32ccc0b087d3165e067459d83bb164e0094014801306ba2cdc33e8483090e215432d80de8cfb2ccc1ae8b37221208045a383bb164e05ec044819d167602dc08680131b66144c5a18b411d463a1c351435d82c244241008b470fa62cbc1dd8b2702f602240ce8b3b00ca02dc0128029005e004c46c873d0e8637643bd835d0eb21edc3ce851316620ce45a18b410cfa094406f86210c622cf41d1844b0a5a416c2c086f10b3e0d7c1c08b2a91b3067459d83bb164e009401480130906121c06f8b3f0206196e7d38ab30fca2caa0b0d10904022d1c3e98b2f07762c9c0bd819d167602dc08680310026037414e8297166e2cc419d865b0ef60584249848d0a5a2d0c59e845d0cea1622100c2011666442446c420197ee03740ce8b3b0fa62cbc1dd8b2702f60434009828b051e2cc459b81c306762c2c10088d916862d043ba87a30eb22cfc57c816091b3067459d849507762c9c0bd80b701121f4c46c8b2e97ef067459d84950fa62cbc2f583bb164e05ec04480b70e32250e0ce8b3b07762c9c08680250052004c07087a301be2cfc24e84991686305c59e47d3833a2cec1dd8b27021a009401480130fa603843d19109167e2ccc1468e1d002e38c424c8b4716862cf45a285e5182d1f4e0ab87d307762c9c0bd8089033a2cec05b8943168e2cd410c8b45156617946d149b9893a16742c0494381120eec593817b016e01940ab87d3018234743a1879d219e067459d810d00260b8c4328127168613d45a084ab0716160437887050b3e2cdc18f8b2b06be08541c08b328fa7067459d83bb164e00940148013090612542498487168e2d0c59f829b21b638c406f82e30206049c55984f50fa2416a39dc70520b50d760ce8b3b07762c9c044817b021a02dc6d98b410a262d0c03287430f3a361c39d835c8ef7067459d83bb164e02240bd810d016e36cc5a08513168601943a1879d0676393c6c3873b86fe390c595405180a22cba390c03f0f4620ac25c8b3d08be4082160c345166106761dd8b2700ca02dc018819d0906129c250849b09522d0c59e8b3f168e060c04687a30e8a1f245a082c1080610242108b39168a1a2440e42c1833a129c5a183bb164e120c0c1849b167e1e8c08680b709422cf40468db300ca1d143e487430fa612a45a380cb003e178c1fe808515662d1420e86890976158c32c419d80620ffc0ce8d1d0e521c845598943165e0b045998b4108421cec59c42c180261dec14689b90581250e3908ab3033a347439487531ada102405b88b712862ccc059877a9287102405b85f100f122de28885f1800e07e20cec40907762c9c0188013116e2cdc4a180af017a060c0ba817b16862cac594878b0246049455985f1165e101c0ce8ef71f4e1e6e3cd8b46833b1dec59980b70062004c20385e31dee07fc5a3877d0d1a1f243cf84bb0cb2162c0ce4943916e2cdc20483bb164e02dc0868031004a050c39084071566178c5a08153084a2cac59a8b3f0f463c2c4468303165d22de20483bb164e02dc0868031004a06040a184070bc61c845598b4102a610945958b3f1e161e8c4468209165d22362f787188ef70eec5938065016e00c4446828d051e0a2c5978b3716620604045877b1b4a1e8c59f8e8307fd1d463a88d9c911b0eec59380b7021a0094014801301be1fa47ef80e1020a2cfc5598b2b02a605d40a18d8f1a3a000c394807710a710745a245f187762c9c018818302ea05ec5a18b2b16523c6c09185f08fc3463c59742c185822d1a3ddc1051656054c6ba45f18be2101a3bdcdb91cfa367239dcf151689196e3ad8db9038607e21ddc03107762d1c39d87bb0cb60eec5a3829b165e0a5c59881c3016e1dec61381fa8ef7196c1dd8b4705362cbc033811d16520a7459b829716620cec0e182911666442442980dd011202dc08680310eea36e46d387591b4a09040b0848d0c42223239dc65b07762d1c14d8b2f052e2cc40e182911666442414e8b3701ba04745948121023e02dc2f18ef716761f843bd81fa8777196c39d8b3305160a345988b2f116e1dd41dd85e31b390eee45b87750cb61cec599828d165e0a2c59881c30776196c06e8031080d22de08e8b290cb61cec599828f166e0a2c598833b051a2cbc0e1885301ba02dc08680311b4e1d6412081610c42188c446c52d08ba2cf239dc88d16761cec597865b01ba00c41038406911b1cec597888d1566018c08e8b290cb60a6459b910910a6032404480b7002612543a18791116e0dfc1c081ad165522de8848fcb1689223608e8b290cb61cec5978299166e0a4c598833b166e1e2c595838122121e041098b2c8e774424429811d165202244468b43092e1cec5598bcf221242047f6481990322d12446c0b7111a122c24a849112862cfc59d8b3d0bc622dc6768b3915662d147798f14911b019c8848853023a2ca404480b70e861e444468b370e762acc3c58b2b17ce1a2c5a2473b90a604745948089016e196c06e80310e762cec46cc5eb0e311cee20383ff0bc6102439d488da21209345a248538cb60374064811d165202dc0128029015e02f40bf817302fa2d0c5958b371a161e2c14c8b471566) (ReplayFast.packedGroup 6 0x33c430d43f782062d1400e806b002617a42f28b2f168e0a6c6df424d80a20044009836f04f244245a2878b165605d41268b3b090e104489a424d8f162cac0ba827900ce2d1434791090bbe2d0421488510e861e445f38b37166a093410f8b4707ee2cb22efcb41011a230459e452b890e102c737445d96661a3c88484a909422d1c59e845d038a07345968fa5166111762508b3d094e2d0c2548b47221200442488eb3083a1172248c183030a433222ec063011a09f42418ce7179a3eac01b83a51a310fee1fd8b40883f1a3c5a243fb969a214c59c910b007e2cf45a2918f16661a3c415431986723c5a184d19721ae2ccc8848011002622c459b83fb06322cd4184830b06022c9c6e8873f1fa90fee59b8b3101222ca44b3833b0fe90c668cb90d72212004419c82df1e2e1e643ce87271b32374418c8b26877709e43938db9116d0e4625682792212178c33c8b3d07f62d121c5c5b90bbd0dbe0a68b2686bf0b14559435d80222dea162c0eb1656442459987a3167e004c59a83911b622d02145cd571651086620a8f7c83ff004c0378adb16621cac3c887230fb6018c00e80df1c3a0a6c14c8b33168e2cdc884868b09223cb47e5835b0cad06760bc8fc881672acc059841f167200fc20480790e46360c5a2801d0026125c2478b47167a06744258b2f058a004c5a2801d00e2125c5a3848f167a02cc20f8b39007e102403c8723097e29a43188e99166106761d68071002e40f411340178212005a05bcb2b1566054c05980bd017e02dc0378d75165d02de42c8013016e0a4471840b796562acc59981610906004c06f87e5165e1f4405b84830026161a0b0c29b0fca2cba008c031033a2cec0b08b29024604940088483092a124c2468487168e2d0c59e8b3f0a8a117431686bf0dfe14ac05bc59d1681004610c8b2f00222d0c0ce8b3b00262d0405b87a3221217dc59f8b3301ba1674148828b0b022d1c59885eb1b3a42541c540b7833a2cec1dd8b27168208645978011168605845948025005202dc0ba818116562cdc3c5859f0ea22acc5a381ff1e322cfc43a8b331f7a0e3c81741ff8b3e032406e8ddf06de31d205bc19d1676086459781ff06be2d1c1ae8c27016e086438c8b2e86bf07fc10c8b2f033a2cec05b85eb0e32067459d8219165e17ac31f8011168605845948031004a00a4009808b011a209c5988b3d0946151422e80df20b618cc4bc41ff84322cbc0088b4302c22ca40ce8b3b0062004c06e81ff011602345988b3d052e151422e8b470b1218cc2f58979104d07fe10c8b2f07762c9c03280b71b4a36e40ff8b47058b0a5c33f41ff833a2cec05b85eb03fd08660088b4304320a4c598829b168e022c05b828d166644241dd8b2700ca0a6459b81810e8a1ef41c587430f3a037400982c516560e040c085890de20d7a1c5c1611652067459d852d0a8a2f9459e42c5843203240088b431c8a2d0210cc0111686058459483bb164e02dc08680250052004c2fb8219058a2d1c1ae84ab01be36cc0ba818116562cdc382905b0b0e059c0d5837c858b0b143bd8ab3033a2cec8c7884884330b140088b430bee0584594819d16760eec59380b7168217fc0a08219168e1dec55981531656167c32d8b3d011a1c0210cc3bb164e17fc0a082c5095a00445a185f702c22ca4091819d1676019405b810d004a00a4009835d09561f7406080df0e4634741c587050dae370418f8b2d042a086460d810a8bff0b140088b430bee0eec59380b7021a17fc559878b165605d43bd8b4706ba363a3bdc19d0fb22cea2ffc3bb164e0b140088b430bee02dc08685ff1b1e0604774475189561c146ef465b894645ba2ffc19d1676104c0088b4302c22ca40188013011a000c59e80770946151422a872d0b02117c3e4858b096d0b160088b430bee0584594819d16760eec5938065016e00940148013167e3c6424e8b2b01be05d45a0859d0b02151459e808d0fba1c8c1628b448bef0094014801301c21e8c06f849d167d00462ff8b2f00220a641dd8b270306067459d851302c22ca40928123016e04342fb8db3011602345988b3d068a328431983150d7d17de0ce8b3b0f0a17da008c5ff165e067459d80250052004c00880e10f46442459f8b33002e0a342fbcb470bee250a008cb370022067459d810d07762c9c432874f0bfe2cbc0c1851302c22ca40918065016e36cc79c8b3105260d745a3831f0dae1bd44554011833a2cec08683bb164e21943aa87b30bfe2cbc0c18513016e085432d8b3307e644240088db28cb708645a28415156517fe32d8b33033a2cec3bd8b470bd617fc0ce8b3b07762c9c086828b16621d4443245ff928617fa3bdc65b16660eec5938183033a2cec28980b7021a0a443c28db306bb05845948031005e022c0468b3106ba2cf233ec631225d08062f582008cb744242ffc3bb164e060c0ce8b3b0a2602dc613820086bb1294318825102ce1172100cf2f22020fe20b0c19d16760eec5938065016e02240bd87d3165e080459981612212178c1ae8b430a26124c3a287b314110d761ae8b370052080401281610fa60eec0ab90cf033a2cec32d848d167a211c2ff465b81121f4c59783bb164e05ec1008b33221205842f180b70e310d76100835d166508061008b4707762c9c0bd8089033a2cec05b810d004a00a400982910f0a)) (q (ReplayFast.packedGroup 6 0x140a484a7178a2d0a0a4c03716760144559800506ba2c9c0c08b370292004c0bd8b29012201c40c18b431a161e6a002c159167e052401b8b3b058a0014597827900a22acc88481c3167200fc20c8bcd0bde02343c741c383fe2cc40498149006e2cec03882c5000a2cbc13c8051156644240318013074a070c6d2808d167a128406f8297168e08042f185ef0812345a100c005165e2f3c41341c3806e2cec0e183ff038600dc59d84a1167a023420185e3040d07fe0a482c5000a2cbc8848d6e8387014455982c5000a2cbc20483ba82c300fc20c8ae482b3052401b8b3b00e20b140028b2f04f20144559910900c6004c24d8159168a007406f82971662022c0b08da510fa1c9c2f18f150b062ce20b0c159006e2cec038849b00262d1400e80df053a2cdc0be8565165105660ff8037167608340b08b3d168e00dc59d849b002601c40ff825504023e545988623000a2cbc0e18149058a09e40088d9d0eea1df46d387b70f3e090432a83390d0e137c22f84490a5a0564145425582c22cf40468207006e2cec0ff820d8bc644b2103c149058a0014597827922121c62100cb370936004c0c2817716862cac7588cfd0b4235542c341ff968e00dc59d849b02920b140028b2f04f201445599109002610241dd8819168a1e343ef868b0bce194c7e5865906b62cda0b0c0371676442c0028013006e2cec0388d95058a0a845a38161053e2cdc0a48b2f00a22acc88481ff0812206436c8867234a28920ffc0371141058601b8b3b0936052402887d5156505265a0835d164e120c01b8b3b00e20b140288ab3002646745a38149168612242478b3f167a10946ca83ed02c2199c7238b2a829346745a3835d164e02f401b8b3b058a44240288b4d1672052459f8425016e12f47dc414980a22acc05e803716760b140028b2f090a106459e8391221500de0088013029202f40a680368293014455982c5221200145978279184e17fc5a241418022004c0a0836e806f00dc59f82c5000a2cbc13c80511566442459381490bc607fc5a38b450bfe38242498b3d168602dc01b8b3f0a7215a20ffc1490bc6014455982c5000a2cbc5938037167e09e48848013174e12541008409064621f42898b4116622d0c2ce849d19f6161c7ca8d5482930b140028b2f04f244240a48b470bd61254413871882932c9c01b8b3f058a0014597827900a22acc1508013168a127c2f48415104e2c347048e07167a2d0c05b85a102922cc46ce8d830e463c545a08b39085611b426e4149a2722bac318802710f639947714037858a0014597827900a22acc8848413090e309c389400980c636945e68db90be1001616282a100a22acc002829b168e052459f800910922cea004c037000a0a6c5a382c502922cfc14c8b3705262cc413a910900a22acc5a2841d03fe081c59683ed001100de002829b168e0b140a48b3f0d1a122c1498b3101160a6459b8275019e01bc8848051156610240ff8b2d038a249c59d8b45006e2d0c10683fa806f01445598063002206146fd87dd006e1efc1fb41ff8116018c01e8255037a01e4391872b1b761e447bf8dd3055e0ab41ab86450fb90526002829316620a6c5a382c5221201445598b450d16212c5968daf055e1884311878d167a1c9c4388f15167100260e282c500a22acc002829316620a6c5a3827501ba033c0378011167a188c0ff8f151672017c01a83a507562cec31e84150bca081c506400580de004c0028b3f1b2a2cf40a48009167505260028b3f00de004c24d81488013001459f806f002600245a1849d0293216406f4009800a2cfc0378b45058a01445598013003a037c24f8b470bca09f45e28e08800b01bc16282a100a22acc0098b45003a107406f845d167600245a384ab094a2d0c59e84911b6a144c0a48acf000a1ecc3968566855f09dc15745df807e106441542c5858a2cca2b3c41315c90b165a287e1058a007400985e70bd22d1c59d835f8522399a162c35f00a22acc0388b3b082a01bc59782c50ace2cb410d8b348acf45b401e8d7086bf177c5a3801d00a22acc00985f70c362cbc2fe82870ace387c06f8b3106be0a3c0458d9d166e36e4316835d164e2d040c0919d111918b60288ab308362ce45a08b4d233a30945a1461b841217de3f085df168e01445598013050e159c70f8b3106be36746c187230bee2cec24a85fe8bef0144559918100a22acc03c803f16722d041d284210801159e143801d00a22acc00980dd090617dc2ff8b3b0fd2129c2508b3f16862cf4344841d0cf2159c0bf818503862ca459b8b31068a3edc0dd8b2c8bff105438945f780a20d7a2efc01d00a22acc009801705222cfc06f87a3090612a42528b3b167a38443d88d6d1e4200f4596820f165e014458d8ab287ef00d41d283ad16722cf420b881c849b09f46d240519382215c5a285df168e0074035824d167e040c00983f70936037c5968051168a1a2c13a91090f162cac2f381bb03f634bc6dc82550f1a2cc45f38295166d177e5a2801d00d6093459f810300260fdc24d80df22120a843c58b2b05360a5c14e8b2f16622cdc1c08857165a259411c878086330c640b443f7849a2cfc0818b45003a1e2c595806b00262cec1fb85df168e127c06f829b052e0a745978b31166e36746dc878d15e23fb22efcb3b049a2cfc5a2868b10ae) (ReplayFast.packedGroup 6 0xdd450a466399ca26ca32dc20912dd195e24f80b48cab18242d791268ca73a3c8064645857628ea319c633154e193455646338c86191c552462d95562ac43208aae8c37127c43546198cda3c4a30ac6d7063a452419045ff80463a6a2e1c5bf0b8609422fbc52509a6149a0fcc64703f117d68aa86a28be316a470b42ef85a20bba2f7cc0d17a6054c57645eb98860cec62345dd8b5e3fda2c1c36d0515113e227870a8acf12cc34b4565890e12e22a1d0591321144602283c71272026a05ec0bd0bf5137e163839a899b1b6475544bd82ea068a24bc15516fd124635d82e305c23c1a22ec3d70bc1113e1ca839321b21c22224c3af07fd107e010802f026d0fee0648ed087ef197c59043bb8daa1c2a1d5c49908a90e462478fa0871b030c06681b286df045c0b5435d80aa2b1a1adc117030e05aa1abc3af080509c631d8271094a40b218cca5f152900360068ad7063218543078a9686332b5c54f85cb15ae41ca185c04501ca3e740ae43098afe0c060cc8d5485ff091413842c59e7e017c76b42c18cbe1c2215cc2b90cd50af686e853d1e96401c72f42af85861a8a14fc6631d790a6e2db85dc853335ec02d8d92852f0af4113429383ce3b9a145c2d71af60c9c6e3839284ab15e41bd870a849b1afc8a98121029909060188023026908364a6812b1245081e4ce899709662632100c09509463eea0ffc193099907ee161839283f3181434841cd84fe21f20e1cbd7183905660cc85868293091431d4141889e18ea05fca5f0ded02f635d86b3063902de24481850fb902d614e8fbe816704e4570405181e2093201bc04f1dc9004e1488699059900460798ee0801f153c512400d8fee283c3fd8a18801301645ab40078a161a0c252863a800b00243f08b35000e2d141ae8b2700a22acc0068b2b02a60014070800f165a37dc3918d83050a2cdc05f80cb060e0bfc8b68b1b0bc6232a007c00704f2086c599400d800a0414004cb33000e09ec59b827911622cba003c007017a0d74593800501c201445598009165e1eec0038009165e00342568005018a0144785810a801b0d74593800500a22acc59f8fa702122cac3f28b328013002459d80bd06ba2c9c00280e100a22acc4258b2d001a2cfc7d381091656054c0ac8d9906123e3c3c88b45001e2d1c2fa80b71f7202cc5a1400f800a003459f810916663e9c595800916761a2c24b8be71686150c59b400d80122cec0288ab30912122c5a18b470bea0fea004c35d164e00140288487092a124c59f8fa7168e02dc5a14007800e2cbc4588008800f001c59681bb1cea001c5968051156600f41ae8b27000a038406580751682054c5958fa702c2159c70d8b38800f0d745938005018a01445598011001a054c5958fa7001e1c8c0b08b39000e1df46dc8d6d0f66004c045808d1662457c59e401380a22acc002835d164e054c5958fa702c22ce45a080e100c63694812814116862d3459d84131d1a159a003c00506ba2c9c0288ab3001a054c5958fa7001e1c8c0b08b3900be07e40288ab302c22ce400280c5018600440dc8007006a159c1d28b3a801f00240288ab306ba2c9c00280e100c600446c1800f0fba05ec7118b291f862cc2007c00f03f10036004835d164e0144559800d06fe00dc39480130ed22cac0ba882c806f00140708051156601d40e180030169004e1c68b34801b0034599800906ba2c9c00280c900a22acc0098037016a05ec0c1817516522d0c5958fa703861c8c3968d830f92052459d8875168e1c141be8e2305810526002835d164e05d45958fa703062d0c0bd8b29019603140618051156600440a481cd1672107c39041cd80be0e9401a81b903f6178c73f4149800a0d74593817516563e9c0c18b4300a22acc20c81491671070e002835d164e05d45958fa703062d0c0708051156630b403e8b39123e2cec0a4cb4d168102d60068b3306ba2c9c00280e10196014455980630fba36946c587ad0e4636e4003807d03f610241f885e30c3100de1ae8b27000a03840288ab3016a35d2006c35d164e001407080511566041477e8b2a80130d745938b370302001407080c500a22acc0088009165e00dc045808d001a2cc459e81cd02922ce463d8b2d03863e9c595815302b1070e0468b3d000a0224594800d00060d7459380cb00a212b48c7810b1682070c391874b1e522cec4328b43038b167c32d41c380a22acc00280e110a601e20acc1431ae637da0a4c037001a000c1ae8b27030200140708051156605245998109020a2cfc595841902a63f5403b4149806e0224594800d06ba2c9c0c0800500a22acc008801302923e9c595815302861d4c3ce831882930a8400280e100a22acc256841902160524395872d0f221f245a2868f12920ac42c5837f036105260288161156500de1ae8b270302001407080511566018c3ee8da50e461d3c0a4803702c22ce20a4c35d164e001407080511566018c0088013167e3e9c0848b2b1666384c6c38f87165100de1ae8b2703020144559800501c203140618011166a0c041858037165a00f44298bcc806f0714717400986ba2c9c59b8181000a03840288ab31bfa0d745938b370302001407080cb00a22acc5a0815316563e9c0828b33006e2ce47948b3b08260024001800f1cea144201bc03f02c210645e68723001e39ca002c0371676))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd60f7802705920e2419a88130713181c30888c2866b009c16481ef11790cc6037806b036a08aa0fcc32d045506d6196802682572024403880b146a2012069c027064e4122030c11300c101c6296845480c314b40ae402780c2009c09580d300e220ba069cce5103501860308323117621ea030c0d300c22252038c3351471018609581b500c20cd4030889700de01c406985fd0c7e15840358809114a067c591838911a20a8482b822703ce20e20dac0d3004e147c28c88a5112213a487e889110123f9442640d399ca034c82b88a881a70cc436a904d1132269c44f4027804e0c8c038806b03f20cc436a904d01a606d421c887f10e621dc36389c6836b034c038806f03f2009c19886d50bfa18fc25681b519ca1c0c34841b599ca227a069c07100da01bc0fc802706621b5442f904d203617f458b88a50992034c3cf915281a7406c40480d3018a01b40358bf507ae2c740da8c2a8993406c404856101a603141eb8b73112d0f5e80d806b00e20c8c440843909921544842433180de01c42fe80d701aa1332166c1ef1e7d07e60fc8824804f07e4191856100e201ac013905710f6201421c8587095a350444b402783f204ac191807100d60b3401388851192202c21b84390b0e43a4422869910e20f5a013c0270b0e0cc2013c02706633d444b54027912e07e406b807100de01ac013843909960cc442285fd08ae18fc34c83d71012354c3fe43d781a603140da889703f20c8c2b0819f00e201ac5ea8ae7185230bc60c848d16190cc67a888c4859b0c8c726887b0b0e0cd403041f983f20cc409541f987ae2474191856101aa0314036806b1102202445f81f90dce067c44b8587059a20e457b41f980d601c41918881087212b42f1806f0d2e089c0e981e7109a07e4467858700c107e60fc8dbd11a2414442d469785420afc46787ef0d2d1b9e45f85af00d6158403786e71296089a373c8bf00d601c41918881086e0ee40e985d287af2474038806b117610dc1ec83d7114a22441dc8d3c87af22ec373806b00e210e421b83d7018a035c83384e08dcf22ec48e85870dce034c06281b5112e1584038806f1012067c44546e7982a1b9a45dc91d112b41644b5488b982630a42f48c34908b01c40378af29027182c45d47ef8c22181446247038c22413444c40af815e01da2c3c07100d641c2095c12b1ed20bb64048ce50ff90b3e0bc81a282573da4038806d00d6009400d8587059e13e409d90d515c241dc2cf82ed109a22940958b6f1732144c5d042ed9c560bb2167c7ef059e339444542cf8fde1c0c2c38813112a01b403590d502520b3c176cce510890b3e037802505da0b3c30a47ef8b0e204c7b488910fde225628c80608fdf1584037806d00d62f5c51d47038b0e204c7b480d3018a01b4035870311221fbc0d681c28e07161c409806d00d61c0c44a81c30fdf14643f7489581a603142a881b48e073d4444a45879ed229244528f690b0e29244488d4b025235322c3c0d3018a06b44098f690ac2035c069806f00da01ac0e18bdb0a32225c0cf8bcb149222942898ae90636413c381858694933cdc8274a3b9e860c6a51cc51f00c12856320869090c70f6476b456190c641642b04a0f848e0d3a1a3c6bf068e4472506c2950fe9282623187e29383154c33d49b381222a2a4bcc3a50846032c1ff49678a82128c1d948a18b1a2282346c98112c215ac4ad437d819a3d741be4659891609f4346865892cb121423184b71b9a02723cbc17d18160cec3cb875902bd13ce35f84f509e600d24a8cc990d1a31ba4a6c7090b11250e245868d097524e68988f9e88ff11fc7934927829212947a0492389b21a7a48fc0790f1e00ec00248dd848a09ba46ccbad1ace0c72465c4a5220d07f607a841703f922de38a8f231e0122c60498b689157022471a48a1890a03cc0ce8e62911b06441a186a690fb038c5d34875818e036c271486b8d6618da433c005171e095c5c94865933a267c65d899a8eff095c3bf420d841a237242ccaab1562181455148578e1243643854855807603ac0aa80748c5b022c13b8da483eb18cc31641e583ea079480348538d6e1aec2fd48518196036c0d6484b894a40aa424c6c91499211e0c9816c8edb1c443b681dc84e707ac15f85e10d461e1413941f583ea1762401c80312a107d67a581f50bc120b60f28f069057003464b482983be07a401a482781e20ab489181a6903334ec56f47fba2b2237a3fbc2d11e090a1635d82e31e0d0a06142828118851fd635b86bd1fa11f8652f8a848e8705cc3a14657820e195a389c1850e251f7e13c8f88892f05cc24b47d983323a1a3eac4931b2d1f4e07391128fa303b403e47bb89162f823afc17d0ebd1ec624690788ea310943a847ad88c229223d1c41d1809186e084861a8e2b121c38a40138212004a3cfc70522791e6e19691408f33038c72a478f807244ca3c5c6f120f91b0e36d86c28c2f10c430b416f831e05ba3c2c0fd22c91e0617190a28efb05f46f0477b803e3162361c6c314d91dd61708a388ea3126c2f8474581f2029a0ffc54503fd072e02d81ca8e8703940d1473f8a9a04e20a2c17b02891c8624784610b1a18048328e008e33095c8904713851237aa380c40d10511a2e196844e8cff15ec7764679887639fc21c466b831a373a331c66319a5199e36b8a7d05be) (ReplayFast.packedGroup 6 0x173c35584fc8bfb1b5c10490190cca17f2235c3b908d500ae049808f005609ba51ac6b7225e271c384413d9a2a04f244cc899026d284e2858c98923733dc48d4a0d87f61a2a505c1ef08b927fe26b86a2851b0fc463540bd851a02f244ac3731129250e07a89428e33038c38c41a581e60692037c19100dd0abe2dd82ae938f0d04506427184e218da4d7c0631f1520de16b8836934312ac69247cd82fe1f324b1c0f11ef100460bc8010905f38e441741a582f20692497c08d17a1204e71c881291af24bc46b819f12c5260e02e83ea92df149c64b47a78a52325a1bec0cf06f91b8e2928c9689eb082c37143cb83d60aec116429b9542181c554426984d23dca0f8c1f10535006600c87a7079513462ac8e3286ef0f6465a4351893e1a02173c6b90d761acc0938197032a1c2a0efc02103be43ba0b1c2e706ee058c1a8416589ea15f40b2854884d71344135495595f62bf420a8c848cc703f45e345ff8bfe0212142c3d90bc1082e10582852286198a410c6a30b0e0e62142c2850cc71b8436386c512a9170615c8821135e037a186cd9b1d6a1c1a142c5c10b6e3fbc10585c11a1218fc36b820921c200742db898303a6078c4b789b5050a0af48a2830d1b820dd43314983a1361702352d08d026d198e67086630dc21a943638627134208d44c149bb81b200924dac5b720960e9456142ed803a1a6c176869c860708b4181822693670b2c48349af90be25de26c86a292df40342e0496b874a1762126c209003a37bc126495985be356248ec53d03e200d2126c5b70db2412c2fd83fd0db232b4892824c8caf3d6c81f89590d45139e26c84c71dbd082e273820b0b82439c36e44e789ce1b72307c1c311f22dac58e8bf51d3a301a273c20b0b820074248900d21360ee40e981ef1d5a139c27e8f5119c226ba105c20b1ea2183c48e8a128c1f183c4bb46539dc604f2268cbc704dd0f4657f8b9f02aa3072157c3d10bb107ee87882af0cae07ea260c4d10982037a105c5c1003a1b64806909b0b6e017c32983d31586082c49b46538b82194c2e0900d0b6e0f4486548999a86423212ac6d704a917064b5891d0b8222624b5c5c10c0e33944aa495f893a1a6a36ec6c30dc10e1e2c886dd070d25761b1903e92b3195c1cd49539e220c6a0e8c1d10c712346468832092a3031c77d494b86f60de426b4937899a20e226bc4c509ae037a2e1c2950b8523ae1bc80de86e30dc41b980de91a30b5c182814d022a0be2467c5990d3522ee09988ba8bfb17f42fd84a721c5227e15f8e6a8b83227c46782090db2007433290191aaa0dec1bc85fb0bfa170425383ff1692037a467cf5119ca2572464c49b0891231680884ab1641230e255829101bd227e44f861119ca256245fcce5136922f61d78436917704c401a48b786c60e52458c2090db20b5c194831d064206540a681151a9502f636c828f052202f2454c2df22960d2a14bc083052d1bce1b1832d0de502de13d80b681a71b5c1ba80d30ccd19de1fe86770d9d229608a8320913f33944a947ef8fde35ea44ccce514c5137e0d584de912f045c09b467192a23242229c453029119be337867101bd1ba682c86e8912b0b7c0c9834a850f197c14382c09123076c2e8488b8882337a143c28701891ba63748940910b221450c46e999ca24da1ddc3530775034e06986e8910b33944ff488191022214231846116b5221663e846716b922065af8c8d08ca31fa43fc277188521f62ad8ff890f708a41128101010921de1b38e390669206e163881a90e703ec055401b803622c2438c01b136513ce00d84f28397006c0e548578036215a414c01b1051079600d81e4905b006c416428580360a1232bc01b0cad113e00d844e8beb006c2fa485f8036332a248c01b0921080600d8200853f006c14f485b80363652004c01b0011213600d8e2e908b006c63d40178036005a05ac01b016920e600d90a8905f006c720482580363d2a40dc01b1c59204e00d8e5c9017006c607480980363d22403c01b21b10af600d82bc85b7006c16d480580363eb23fec01b212512fe00d84be8fdf006c81d47df803637b23c1c01b201d1cde00d8e1e8e07006c7de46e780363e5234bc01b17e11a2e00d8f2a8b0f006c78c45838036342a2b0c01b1d8513be00d8d0c81bf006c06f44c38036130a01ac01b0069133600d84ee8997197c7a082450d761acc76a834f03fe1c1a264c8ef19ca23aa1ebc24514b50f1e58289bb01550cd636b833484a3094489782950e110d9632f8ef4866b006c1b6868a86631b5c2c14287852a07441439110818b3b5406287f0864718fc6b542ed80361b5c7cf8ec30e0d0a1e35a83b312ce3b6211ec6d5160d06d61e18364825727ec4af8a0a81af1afc06ac01b1ba9034e00d81e12076171427940c58b8a3b2a052c66d202d01be1a2816c80db010c12c81bd01321cdc11e406b8f061f7a013c513116d0096850814c80374164198802700de01b4012801b00d604d40da82ed20c20e3c18d406b804e0ccc19882c901ae0354037806d12de35ec06990eb06a61a0c052833500d6327a052c331004e0b2446788d119762312035c02700de01b44b78333066235ec1c7835321d6034c19a801b018a0cc401382bb014a0b24095806b078e0c8c5ed8b65050e2c0a1e3c06f00da01ac2f74287850e21f21c4c39f078d)) (q (ReplayFast.packedGroup 6 0x15fc30747f18dae158632f8fe105821c1c34d856110790a1e32f8837050e1a7c35990bd0fe10d967f08364906f0a1c1d5883686fb03341be917d029a430a50ec6d706f2081418e457b8dae035435f914504061332069cd1b1eba0b5c069436586ca15f42bd8a1c850f197c1438706943b217c41e4a119266067e0cf896893bb2a745138a991546331453d4953a132248a326ca170c9a28421b7c5bd12a60dba27dc4fb07d229ea4a9c0d90496293a48bce5914a9244e4f9905513110fb6051803486630fb4198803310b124467c1910b1b3612a401983b105ba3542484cfb3043a25da31dc5c70c7524064ee8235133118ee06a863b0126244245ec91311ea242c57188f6875f0ebc68c8f7a89fb287c6a68a1c895f295425789d289f7140c27d84fc8c77142c06a862f019e18ea2eac5d5109921662e282dc849f18c412748018c7e1a72368c6d10a010f0640083c11495197632e8ca2909b277454f89ef1546421c54c48378d660b7241aca75146229e452e43c1877a0f045134801877e0f0450e479f907608d442e44b1896220d236ec21d08751b0648a8917121d0a6e14d885888031ae48be84cc8663100481883ed01ba074216ec2dd0c69001e19880068d4b244c48088e7121623d47f388e28c1718144cd44338f1602fa199c1f519390a6e14d860b0c222a6a0f3c2491491001e17e800703ce0a661648e6a851728f47f48a1c83cf364c00385530666242441b802905fa001c6bd82f3036e1bac1b4836b0986137c06f8353065e07bc14c88bd03da38f40f3843307fa350c35286c10dba07d437c898083cf001c19981e70b4a0e6a0f3cd7b03a607bc4848333000e0bcc0db86eb06a60bf41458299117a20dc71e802906d20dac26184df01be079c400832f054208741c78435094221343cf86dd10ca318447342998aa20a6245ec0070aa635ec17981ef03ce078419984df05fa22f44848837036e00a471e86eb06d60da469f80df098610cc25484a10c7124262a88006917b35ec00382fd065e0bcc1998519036e0a2c37583530dba2604561897e8c7b128431e484d82a6220451147ef8a06253a003cd9305fa0ccc00382c91e9e35f41b58907035d1f8629286938afe2b6a31dc5c512223464341400785fa0cbc6bd82f3025207bc0f381e1066618ec14c81b7051614943f0835306d60da469f884d06421acc3608a49000e1a4c2a7857f151a1fba349c6930416216454481f514762c8c76346938dbe2aa40fa886514761a4c550484d841e084c1cd8d23121219e23f7c6df10991f861998d7b0dd70c6c10783928c7718ec1b186ea8c77155431d46eb9af60ccc1c98e51041e254a31dc1310a0e35ec0f3863b0d8207bc375833305161fbc10588590a9a1f8418c83530df51fbe09885071af6079c31d86c10d661bac199828b03de07843f783691a7e153452480070dbe15fc426c31903ea335a3f7c6eb0fc118ee199828b1af60bcc17e8a4d06d6053419082130c76030c06884e10cf118ee0f082fd0fde213445e444d889a18ea361c6c30dbd1f8636086b315ce0c6c1078bad040a0e6452480070a9a19ac3f0820b10b20c640fa86f695cf3c441ca47e18dbe1f82526ca4d1e220c7a546c20b12fe2b0c42c4a899526290c5108a89036a2a32572c42f04552b6e18c8c94958732ec4ba4aa9945e2a7c55385dd14b129fe1e18a5894bf29fc7ed8a5082a72c0c610815317c51f860fa8cd90633297c18c87e10ab629d2550ca991fa62a8a526c31d041e0e623afcc77181231b4653875f16d9238655088e1082e106458f48e19632106c6684835943227dc2598a0485fb0ccc17e4327906a238217ec2fd064e293416380ff07352a5e641836314c72f6418d41fb83f641a24c9ce0b08a924365548aec864f0bf42a8832691a3264c4cf48019b52356a193cd7b05fa0c9c2aa906f0592348c70b86a2864f0bf4468890d065e07bc531800d064e2c7c374907b10012346174820f11a124361978528864f2a5c37442fd86660c9c48682f705fa1adc35d804f0d4924361938333043a45c41cd432795860c9c837914f03162424351432795860ccc116832f064e07bc199890d10550d362918baa864f0d342df832695872b0c6bd4ad7a0a62f340718b5e958f2b1c2f385e919152b1e62585e518ad2b0e10781ef05920ccc19788d10a4e20aa559cb63187e09646334aa99896104c6274a49800e18da488c6370c72025406a434d949224441a6906f066636b417e434d92222924199834c954332e4658841d161124465248911043e45c47a74911866629248a782c903de07b41158d93106e0ba418a8d430d49243619785269213169c72941fb9fd607ea3cfc91112122432193c3270f3d28ee51d8a6e9493292436d852704160ccc64b4a9799722c7c5d58419225a334214ccd930532225c6414a8b8062008c09b4a85819203640d7402796fa2f7c64a8b61190e32440138c8084c7098c6fa48d185ae1b6418e836b05ae1b644684a6d807600e40024623999a32fc3118c6a949b3ecc042813305f925564aa8a4c94c7155426d4a4d9606324c2098c8894930ccc198832f0a4e0a2c509479f9b2620dc36c908c85170b5c36c828b06d6082446843518f3e0d442d544af846a263a17cc4af145d06de17b82f900b606da484cbc31211284e0fa8a129477353452a4a398782) (ReplayFast.packedGroup 6 0xca61b18f71048e20ba190c36d0dae113a18fc65f107d09c6122827085f709ec1c0882685ef45dc02c82fe85db02ac84c83c681bb20fc7aa824901ba40aa149c6d705250b364e8844113b10ad61bd88ea85270dec0a5832484d3442c6cd8638840f27944f9844113d507ce33a867301bd07be11a833d2002189a02bc05704d107b626d8c9083c308bc21e8eae8387032415a829504d609bc23e869e836f290c1e18a20836b184c51c4137822a29da003c8b10656001a099c54f0d25034e26086a2817f09144944007817e034c194800709ea154c2a787e082630fc447740d3800e153c19480d30dae07cc0038131017e0b5c0998a8b083e10da099c32901a607cc05f81ef000e210c1ef86d705ae04dc4888029022a0bb418f837b101104c616b8a1d0dae0b041bd865f1fc2130434d411b8596248a069c4f51dce074c0f7897112fe266c7b78974817f155400340ad94d6275c8c68a6e802741fc33c4007865202fc82c8007015a004c2a58d1b03de034c27a82d9217204a40f681d3036e225c29289810362237c499834b0f16067c0e183530266084c37c87ff192e179c60940d38a9a004a05fc3291ffa0ca405682d91ed62104009854b017e001c27a8329015a346c0f782f705b23dac46f897f1512067c1034013a0b213d408d81310aae034c05682d9065242e4494822f1a3607847b5836f03da07bc0e98007112e0d2c1a981b5002639aa0dac98310ca336c4bf411b8262155c06980ad0652346c0f082d91ed642e41b781ed03de13d40038929112e04dc1a5811b06a634446518983141625fa069c0ad0652346c85c812903de074c27a813101a504ce1b28970826313d419480ad000e42e42a885070362237c333857f06321402069c12b09f60d9452540bf815a0b641948d1b03da3dac85c813101a502b682c80bf065206d414984f503e604a4056854d0a963d1477381d3075e0d941dc813305f610f427a8f45000e0ebc77381d3117a24cc0cf83eb095a1652099c4f5065206d41498f45017e15340f98129000e0ebc77381d306ca0ee4166837d03c20c8409988370426288a190c4f5065206d41498f45017e152c2a681f30252001c1d78ee703a60d941dc88350f160b341be81e10d6614d47da886b106e06c429289330c7e299447d42fb85f620d41db8ca912f50b3682c84f5059a149c7a283e3025607cc0948a8b080632ac2818a3714a20fc44fd42fb953a2a6417d8b66859b153405f413385ae06dc19040bfa0b2001c19481b505260f0477381ef09ea04cc4ee81f303a604a41c38331059a1ffc2d785d106fa02b4545898108b61e2c1f584d30bee131405f83190afe101c2f28cc687d7220427e4387870e1fba1e0c4f502660a4c0038ee703de1a942a8857a870f27741c3878b07820efc5158a2d143e18242f643c18f16193427b43879462286c32a8aaa82570f04095433187720b3647b89dc82674164198800709ea06d41948293059a04cc0f981291dce074c1be81ed03c20fac16b8a8b106e06dc511821308010df642683650ffe2f0c1c3433186523da40f98ee703a604cc19481b505260b3400384f506fa0cc427a829303c20f8c16b8a8b036e149c4c08401175a084c16e8bab218628044be8a0288030c8418d86b31a7e0b764c982dc86fb00342ea87ff1ede2132099c4f5065206d416b81f3026604c4003837d01aa1004369855111be15ee4f889328a0324cc0cf8c328803451435f8203080113de50d8a011576280a1dbca6b14a229e451543af94ce3534525438794fe28ba1b2c5d30d5616bc2808a5085f7240454e42f793de27944f48a7913cd06d67c881f3036a0bdc16b86d70a9a001c2a581b1065213d446f85251e8a18d444c801f009e0e1c18981c285ef0ca47fe82fb0dae06d416b82f7083e2a2c27b86bf1e8a172217bc4f5036a0a4c41982fb015a001c36b832905ae236417b81b1026204cc30a8203075e22ec2668cb31c7e0edc2dd86a506ca0e1c189857b0a5227c40e189890426085c5a8457b929610d41098ee6870f1b5c18f8de30e150d9635289f112250bee19482d7143a1b5c149800705ee06c40da84f505f607bc31a82131ffa1a9457083131f3e1c2c49c86691a4d0bde2a88f45036a0ca416b86d70c6a080c0f98a8b086d0a1e1f88622836b0b5c1948ffd05ee0a1c1668365000e13d44c183291ed625fc36b81b5131a0aa42a58a89033e0e1a17bc54d050f0ca47b58f1f025215ec20f8a8b050e0b347fe832909ea25c44bf8a5f1786074c17b457b9e3e0ca427a8131026615ec7fe88328c4b1a2431245958b2a28845308a79148523de2e98faf0b5e2a920dac91511ea243c47b81b5121527c60cf895b12d2272c4b04983930627d24cdc9750c0a25c2489c9f513de244c4f8499999d2359c384498d931a266c4c781b51331081e2ca8b0f040d282e7d489188e1b42d46ab81930e19260e4f789f113ca06d44f3496f82da06440c9870a92230ca42aa8a0b12dd1f965a78b59156a2d543f28b4a90231b6410488108c6b1b5c30a8d43228910de2e48d308763298c1a5401380262a2c4c14013843a001c4888437087639b488583b1002618d2488c5250bee328c7c18a8b1b3520de10e8911086e20dc73649118a4a17dc4888ca2944739ac2928a8b1cd9216614f8636906f442c42c43eb9c7a0fac42288588c1f))) (q (q (ReplayFast.packedGroup 6 0xcb4190832d072a0dac0068209004e00841638085003e008c0a690f92195008619680210735009e1ca832d001a1b642e48363065600847b68d3f00fe08241b58369065e009c163881b0c7a019c87c81ab09e60d442d587e90c0506ae255874080cf0cb400680211eda08241ca836b029a007c3bd887a804f0cb41744021801a08241ca832b065a06ac1c79074801b0e541b1836b06560cbc19680271eda019c81a8d8105920b1c10e800d010a30845b28021003e013c69f814d174630ec3f58be280cf0bb41b1836b065a08ac164881b001a120c62a8229160630840338fb701d631a40458e2304fe36e46d2817502e62f8c5ec8c0285db0cb4176821707350bb619683130b160e6c1bf82c9041e00346108b0317c6054c62080eb007a05d45664027872a0cac19681ab071e41d4197832d086620ac0fd832b072a0dac1b481ab01be0cb4197838f086620ac263836306260c541878bad0d7215442a9859b06ae0f8c1768026886716941954395865a0e54195832d035210cc36c82090cb6422c0a64393842e0e4a219c50d065a0cbc219422384460534017801f03ed1436195832f09e7154429344af9896124c629444f8ef6053212cc25911a110ce6be882a86570cbc294832d06fe0cac81a8b6108660da41b583631d4a3074072844f0bc61b6410485c918a212bc12982bb18de09e42ea44af865a0dfc1248c651b3a36e43c687d318de087461e8c9704b2082c48c444f8a523a947a7882a88670cb4294903516c210cc4158687059231bc1cc80e71a0a12bc0328bde86570cbc294832d15fe018c227882b0d0e0b2463780ed095e0dac7a785291a4606bc20281070656153409c8b9f09bf1fec7a88802895f31bc1bf8c79073209ec5428d230cd60ac42028c950f121e4464381850f2a3f242498713191e3f3c64c8c650c621a12227c32d0db2082437985c90866113c63289bd1a7d113e219836b065a082462886f315fe0dfc7118db91b061e34391844f183a21545cf86131c2a04fc09a873f00aa183a227cd91035e03e463787d316c110ce196820918a21b642e486f30bc60dfc63c865b0bca44dc5ec82bb217a1de45ff8eef18c9101e10688030c8e2032146c57f15c223e45808c1f18022fac5d0402d81a200b4203801d0126231c453888307b60a32143c0d1005a101c00e80950126233446388a7050e220a1edc79f11990f3e120850c867b0aec322893f1e6a137c0ef8f271dae0cf21b7c583212213ba12ac6d704aa1702177c55103ce07c619782ef06de07c45398915139a0ca68238a5883e307c449288df208e256a0f8c1f114a10bbe1978ed71e7e0ee40e982ef19060d8c5ec86ea85df1fec1778b831249093e126824e863f26fc48282dd151e2a54549864314c21b2c37b90470632153452142dd9dae0f640f1424d9afa07d6164836906d627fa0f8c4af122d079e36c8def041216dc8a240ad863e14940f180ad0db207c46f7824d0b6e17242798666815b0dbc0fa82dd0c662c8c056899083c73b5c79f85b907b60f3c0f182bd0652079c36c82090f010ca629283290afe1b120f3c1e706d20adc1c9431f87b23b5c1b790e703ea0b742a6843285bb2abc4f190451555093e2e28681049d0b0636b865f05820c7c3838f5506f60dd488884a3228d093e29e82c912ba3d6c351849f049e1b4c3429099040a41d2127c95d0a9a0f4c7ad853d049e155434185b905b901fe10486d90592113c17490750b9201fc0fb46818db21a0480646c58ff604e436246d38b7239e2340c209136918be3fd813910cd093e674862f049e429a319caa7133a2ab41b786330b6a462c4f045c585720b241b6882120211316462901106da17143554453898a114a2e2cd07032e43146ff44538db216dc684820920c612a422982b70d0226d476b4453841216dc36c878120c644a44b5891c817f171422980be826f1b6409b463d8b7e19bc06f863d0c05182e305899c85df26b417789d28d8b404418c8bc08d070b2485d8f5a83a30dac79a80db01b21a0c0e88455006617140f346b981be0a7c54881d08ceb19d435583190d4a0d4c4c0878b0df51aae462858120211a9635283928ceb1b6440885bf004a196c1b686750962020c16382e88d4b0e54691881a8ceb15fc18c84db05f214a4667467383ee0892333c57f0632335232ac6b90d7a4512326c6092029184e17181150c2518d64e686051389188e345826e8c2b0b7c79e45ed94620f0c52e44b18b7e17b217cc4b115260be450c4613841234e22fbc05b03ed17b636c82090cde17ea09bc1371a71179e1bd84c089f706a46ff44e789b213ec27345e584121b641cc865b21162f722eac8790559174606c80db0d09172601782e1040629da2cacfb7045115ee6eb878e8abb016c74281348a070dec42f45018b7e20e227ec52d145113ee06c829510b113161b690110daa131227bc5af1121131619682090cb6422c6f1444f859244aa226c947134e083221bc1cf14690a4e1718292883f1714226440181e62c521f5c37f12610c2e0b9830a878f09148bb801f004615341e386bb14823d621e3c149124e11521e0c2451e82293c3378a48876f0d0440243b19a52006a1c3c0e912c90df636386c511390dbe16f83631ee213941d8436583120c6a19ec3631dfd0cc68458de306350cae2bf8c95190e324457f84130ab9) (ReplayFast.packedGroup 6 0x420c05686ed0d261cfc37680aa815b420c00680b3015a420c7b240ed848204d43fe88a481673d94055407f8db614a403f407d816601f464340b39d623ee438340ad8a5201f41208403190d02ae349854d027d01f629481b1183a24cc4ad819f02620faa010c2e31a8900360068021015a01f405984f5015502ce19684b5067902ae19680aa80fb0cb403e80b3049a0cb419786e3041614940f38a132112078a059c3d9196a03b2056c32d004201f400680ad041602cc08384530d85041e6e182c9121208aa059c0ad04160cb419787a6815b0cb4006802100fa02b419785510a4e04e409f40ad865e0cb429480ad03f6093a056c32f065a04cc033407d8dae0db41989010807b17a47f14021801a0cb4104803d042e084c79f80210106117427a807d015a0a6419e81f0815b0824197832d0a4a02b419081fb142502b605980ac80fb0cb403e402184263cfc10b832f065a40d449f84e50042149c64b909d041601ae4c2899111c6411c4c7403d801a00f40358139065a0f2c2a880ed816613d405640b3865a0932056c32f065a0c84056831e80d700f4010813880cf0be40f6403d84120034196803d0796019c27a832d00d602ae14c82ee80d70cbc1968525066a093c16e8a1280cf003401e84f507b2153476b855104120cbc196806b05920c84033406b8a9a0824197832d0cae1314033403d865e0cb40108527173e00f4196807e807b0cbc3fd40218aa20cbc19685290a9a0cd4083400d81da04e4059800d00420cb419080ed015600f41b4836b0986020c06f806b05762a5c1978ed309ea0a8404180df0906130c03984090ff62e241f78b9d1746001401381bb01d2054c2f186d909620ff488e8a3f17322e342c18d9f039a278c2b88ba082a72e245cf842f08522e5c5cc85cd0bd22a62035c48306a60cb454b858b065e1024035820b1746200c6ae863f1b5605b41fe86ce80d70cb41bf87fb17122e445ce827901ea01ac12982ad0f261f244a48ba280d70cb45c88b9d01ea2e241b4837f0e3e001411281ab1f6a06e45c6806b04721dfa059c03d065a02ac54b80ed00420c84006832f06fe3cd405982c909be0c6c5ec88ff174607d485e802f0eea05346f1829b01b633d466040b381020cb479a831b09f605340178672807b003401080ed015606a41b581d110360e3c16482bb06d2130c1968a9706420cbc01e820b1746251c4018cb7041900f624184090ff62e2455f8b9d16f2009c01e80b302a500f65ec8317029a1dec5bb911d170a02240b98b8d007a09fc82941d1815607e20d4c32d06420cbc1bf831b17b206a40e884df03eb2e245ca8b770eee2e320e8c32d152e16520d4c32d1e6a0c6c27d8222815703b4010800d02720814101832d0b160cbc204837f0156020c10b84fb0986037c24181a906c606ac27a87fa83572e445ce8ba301ea1a3c4a487c70f220acc49d82531a7e2e320d4c32d072602aa0a9c7fb11ce34ac47240ab840a02ac1b5832d06420824197815304160a641a98ba302db200c2038d5c82a70c4c1a9815305920e3c57086c082a7130c3fd8b9d05321fec5c8835317461a3c36089cd065229ca09fc7fb173d02ae27a832d1e6a4074104820506420cbc3fd8abf1b920b241078ba3170a0a6c0a980ab01b606a467a80b3032e3302055c03d0b161024261881b173a120c07787a318e21cb422f87c9015612ec002868908c62e942528b9a81db1544010c021027203b2083c07f0d2503b6196832f004214945cf832d065e14940b68c9680ff082c64b4021865a0c84006802101060204197832d00fe1b6481c82090de617243fe8937063a170c2a6807d1da60aec10e81aa80ff00340108083065e0cb42aa854d00fa0b2410b8a9709ea041c33a806680fb34cc1cd4021865a0c84006832f065a008436c82090de60ba42e482bb05920adc11482490bee07dc03f801f0a9a29dc2aa8b1710a60ff45148ec080430cbc1968021059201f409c807f8a4a2e7c22687fa80fb0cb403e8a9700420aec03f855d045101fe15d832d06fe03b41b5838f0452113c03f40ed85920cbc196831b0a9a1a940c4813e80fb008416482bb065e0cb4107807d025203b42928c97187a082c1d7860b03b618d2076c02103a20cb407641d180fa008410782bb175a0b1c15d8d5f065e0cb42a681ab89ea15fc18c8ab3123101f6197832d00fa149464b8b9f02db082c3fd4153a2b6238a03ec021065a01f4076cc8322a222da03ec021065a0dfc03e836b071e0c4c03f407d80420aec5d682c9065e01f4076854d027f0cb42bf8107041630845818c9b1746055447c4107865a019c2aa81d081db0cb4352407d856e0b24197832d1a462b042a68cf5218618dc27a806680430cb4010822a804f1ad432a40219b9200341978409065a0dfc18980270a4a04e457f8c6f01da2f7c01090d50176060c03e8c950e56056424e84ab0f2219c41584027865a009c0838dc9001a07d41b18313062a080c1b5836906a60cbc1bf8241027e153411685f7105242346a1816d04ce06ac1058c211606300c0a98ddb16c906ae2bf831915d21b020b6c26f04d223f42848435097e0d72083cdc9004e0d8c189836b065a0dfc03fc54d02da0a32033c50b0afe0c6419940279b920c54187836b001a348c0d78f7b020e19e4282843480432f7c57f90d5173e14540878fd4801b)) (q (ReplayFast.packedGroup 6 0x2bb408580830b3e341c2ef848b189a315c88585411ded02ee758844903ce17cc3504083854e042462780e118aa1e3c3478f988007000c0848c4f18a6163460680ff020a08aa03cc2a70af61f8a001cc530006312c0078b5300f2303407f80bb0106313205dc0ff15da00e405d8109189e12241538c71020a311407f8aed010e01a40848c4f09120a9c07080cb018e117c23381fb1892310c1d3827708ae18840738da70f0e1cf4812817f17a6353c5fd40e784ae09dc034823f1efe06e461b884505ba039c0bf818317f604745e94079810e01a40848c4f09120a9c070817900f210046d2816115da04040378c4480f302ec0848c4f09120a9c0b68aed0202311413d8277188e310c03c87c30f8236843db8731049e31341d18463159e0e44222851317f614b45e9834502dd093e0848c4f01c2032431881fb16ea30dc79d8253013d07ee22f846711960e9c624416d82f202ec31f8109189e122415380e1019605843e187cf096e117c2318467189a31241d3902b119614b41408e370ae90586039819b054e031c13440bb80d204246278489054e038462b80bb188a04140808c0d15da058462683a308c612dc45087c30f82093c3db81fa82c3315c05d8c4502022bb40828c0d00d20a9c0848c4f018e05840b68be90f8609a6393826882db02ec6228105181a05e40808aed0212313c24482a701c2032c324864b02da312412787c30f9e12dc2ba845f0a5a40aa127c2a7018e368439387d50f32093c5e94161981a021c0848c4f054e031c008872304dd02ee04380690212313c24482a701c209f44a187bf0fba22ac0c1829a80df1a3c62a400f81f603dc11540038212313c6298489000601bc62683ad001e2d4c07b80fb15da311413e827700f2315c62187c311961c9c23a8160801f314c001806f189a0eb405d8aed0202311413e827718ae310c4658631001d02ee05d8109189e122415380e105c631140828c0d05662e240aa8ea70f310b8e15380790f860b76393878e856704246278489054e038406582510e5a1f24159425180e60a9c06382e30f3101be0848c4f09120a9c06382dd0f861f0439387b70e6201bc62280fb020a04045a98c0d15da118c45782510f310b8e70a85ee80df0a9c0848c4f04f609dc6238c4305c62d4c0378c490f1e25e4576406f8c0214b4297806f17f50b8e15380f701f22bb460687d110aa17bc7548b8882c3058462442dd854e042462780e1096e118c5a980fb058e3112001c109189e314c24482a700162d4c07b80fb01f231141638aed00c630340848c4f09120a9c07087bf000622ac2f782b797b22fea001c0630f861efc3938011000601da03cc2a702120b1c627400b8212313c6298489054e0384065808700162f4c03281830fba0ada005c109189e314c24482a701c2032c06480c30016303407f8ac115da311401c80790e5a1f24163c94918a9020e57680390212313c24482a722b9002e0438109189e314c24482a701920b1c3da801100c600040058aed020231140418c4d08c60e1c223825304b6095c3108c371e76310a041c06315da020c68b42c7854e042462780e101960ade3df82b3896e119c62482b19e523142153cc510212313c06582a718aa105c7948c48855b35e478642a78212313c625841118a90a6e5fd829997b22f4a146caed18960a2e20a8c5484ff106c62a410982060424115427982f205dc62987d9188d09c62f781551bce2e22137caed181a09a63cc85ef049f055412742518bde093e70a8b88849b22bc5c4412790a20fec4388e3b024d08e6373801b129908c61a9870b0e12156431f859307021a52116cdbd03a60e0c75082a121e5071e65082b9086e2314808825113320c940cb81c7072e1a2c858420381d63a2209fc007025500ce252901f08aa17640198023232104ae27a812b040604fa111c91b1269080e351821b0ddd04fe492855102561fec0e982f0825704fc2a585510aa618fc0958f611e7e178486385db213639dc101412b9eca154c09f855107c604ac09c87fb1751080e02985ad140e27dc5018fe9142d04fe2d5813f1cd60b2c164843b035a343c10b822103160c6a09fc5ab027e0a64428413f8aa204e427a8e6b040610e41108d01027d080e73582c90aa6152c1dc8551044613d431f83a50846344c3fd82030cba426c4bd89710b621b4414542238aa2154c2d58e6b15ba088c10e8439074a207c14c821b035a06240c590c484471b7473541d58a8a3b2a060c735091e02340728bef018206840ea8231054e0972106c3a108ca0e44811809a840b142456f42038cf2004c42885aa8117022c76741fb8c9e111a0fcc689097107de29787cc801b001c00681f5a0b207c627a883283db001c00641e7a0b222120f1c5b9048a0e2c138814105ed074619685c4839b416427a8a00836b104c0da41bb821e2c4a0daca6d00ed06ae35986bb1b8a430a0d4c75f041618bc48c419f80d202342468da482db119c67c852a81cf039c3164153890a1184700413388161592098c0f51ac63834129845f2191041e1a18f8c81671d2c3d485130926203c3fc40ad807e01dc8b080eb182102ae47088c9175501fe694890280fb101420180cb084d019e03f800d01561ba403e85fd20b214a403381b1183a155446b897f036a253a03ec0ab0dae00340568cff00f902b67fe85288157) (ReplayFast.packedGroup 6 0x9460681790212313c2c68489001e1aec35b86bd01c203240e78249068e0d045fd8c4701120e046bb40018012314c0128c0d0212313c2c68489054e03840438003096e1f043df87c50e621da40d2809b0002010c01c8011186e2bb410e8c450546027a012c00918a6003c06580c701921a2c0828b53188a00945c480450eb6018412982570232310c5fd817f039e09240888e7a80c3011439980c70192032c3458b5301fe2bb401c800b0212313c0708f01141202746248c4d08be40aa022c0251712031c06480cb0d162d4c07f8aed001e0a9c393879902a201845e9402580160024629835b17f605fc00780250392031c06480cb0d162d4c04380ff15da00e40828c450212313c0048c5309120a9c3c78ad70e4a09ec13e82770e62311c62b8c43138e0d04124863104a628246264025818e0324065868b16a6021c07f8aed007204146228109189e00246298489054e038461b878f15ae096c392827d04ee1cc462b8c43141202740fd8c4c801714b40848c4f0012314c00782a701c200945a980870016303407f810515da31140318039008a01845e980ad223e2fec08c80830132311c05b872e815b0b743ad4083911a003a030c11f17b901160048c53001e060c0c280e6801700945a98109189e00246298489001e0a9c070858d02f2002c623831117a6017c62480610ae61f3c3a78f0d1712011462840618012314c06585130562312a02fc46720522fca005c00918a605e40848c4f0b1a066c0128b53001e0384063800b034606941c08c45020217bc08f814c8017002462981790212313c2c6808709120a9c07087630ed61f2c3e4857517d212dc37886f50d0e118c62b90d3189a18c4140800b0fba01a462540258212313c0048c530912003c07080f701f603e45768c45181a018c0128311188e0e0413d81a50ec622ac15b40258212313c0048c5301f230342c680f701c22f4c2f784bd0ece1c9c0854009801e0a9c0848c4f01c2017c606816d001231240308aed004a02b401f87230e4a1ca43ab87310ed2048c5fd8bf31b6e068c5a9858b01f634a4622852d0702057462381130105048e0048c49054e042402f8061004a2bb405687230f6a003c62780c7024605ac568816080df14b43004061801231240848c4f01ee2d4c2338101188a003c02f8c0d02da0a9c5f9872f0e721d5c3e487bb18ae01bc188888d0e762f4c0308bfa80df003c35b83308013017c0048aed18a210bc080800f054e06841888bd300de234a0d0cc45181a311c1cc892c82db05dc0ba80e7988e020e1888bd2801300246284079892e2fea004c05f181a01e45e9817500e60094031800f0212313c0708b4d1896121c07380fb188a020c393862d1886073c0b6808d011231345fd8123001105b6039805f181a2d3462580e701f63114031807917a605d40848c4f090e0094041872702da311c02889a118ad05b6039805f181a2d3462580e701f631140848c4f090e009403189630e46042a03cc00f023e378a012c05f001e1aec35b80c7004a17ba02fc00f0d761adc06580c701fe2bb403c8c4900be00945e98c5102a2377c2cf8b890a123ff4292405f80f2312406180cb01921c0c62280c70d162d4c07f8aed054e0424627816d08c631341d387ed001e0324061825304b6095c61b8c430392017c3ef824882db0a9c3cc87250e6200e40b6407981960324063868b16a603fc5768109189e2fb406380c901961a2c5a980ff15da030c3818c45001e1aec35b802517a605445c4807904b633cc61b40798212313c233807882c314b40b04119801e1aec35b86bd0192094c12b811882c318046264119868e310a085caed01070a9c6fc406f801e01bc07f8083181901be0078aed02a201ba041c14f00df2e24022c00702320812001c0030212313c2318c4d08ce0f74624400f98a2042462780e1001e312c0378b5301060404622810b1892119c0228c550d1e04cc3e0873102d9042e041842f020231141538109189e315434786a303cd020e0378b530212313c0078c4b090e000c06580c901862bb40738c0d0e063114041806f15da2d4c15382dd08be000c0378b530212313c2318c4d08ce312485b80c3019603240078c4b01ce30343818c45054e1f0c08584b31bbe3f6457281e682170424627800f1896121c15382c681cf2d4c57680390212313c24382a701c2066c0b0810b01761ccc3ad87670f860a843cc872301ce31240d084b70e86117c23181f997f6446c62641a1810e0424627848700d203842c58d290a5a05b42318c4d0a8a2fec0b981a102be1f741aa838282db038404d40e78f321c943b787230f5200e42338715115e35341c4406f80060a9c07b80f915da303405d8df90212313c001800f189603e460680fb188a121c15380e101961c8c395872d0fb61e443e4806f0976162c62a8be7188e0564378870518ae2b1c32c406f81f63114084806f189d02ee606827115d9003e05d800f16a502ee065800318aa2d3462482a70212313c070846701763114082810115da05b40b78c5701ce442c7bd8c4d0dfe20743438cf482df122c0fc40e798920424627846700060a9c0708ef70be6039c6268485096e162c4a88705063905b660687c30f821c9c39882510499039e2a089670aa634a205dc003169a31240848c4f08ce025c0658c55054e0a8434780bb0852)))) (q (q (q (ReplayFast.packedGroup 6 0x1446228737051e17aa028c00b171204440b9875b02ba14b4000885b0202315c00180db188e0a54628805118960eb42128a251f2616fc778405182e60224034849500a104060018291053a311406d8c4681cf14b467740db81e2389a039c58b01b601cc60640db810e124c034800b1712000c000817901ca3a240d182750ece216c3a7818f17a6144c859407d8a260a62027c00100fa013c02980e6809f01f41d2858b189e002c5c4800315da00ec077804f07fe036c2418c55083a205c00e8001097625243448c4506be315a041c003032e06345e984bd181901f62c58c4f00063124628807d02e20404576916101de1ca43b480830912314c2cf81a31819020e62a8003189e2bb48b0872d0f92162c20c8e011292117c2338c4501062d4a080c0db00021f9a03ecc511892162c627810b0b3e314c244810115da10a42938ffb00f9040600180010832458407781070e5a31343e480952216380425d845f18aa0404534410b98a231242c58c4f00060004606810b15da041c62680950942442c06f80bd817a08aa085c00b0852345c0858bd302122f642538024821731246278c4d08c2162c0058b89000605d459289c116a504262148eba820f4584701815282031a243378c5681ff064462340fb89463b2c816845f16a603a425b40f999e22bb204dc0e300061e6404d872918a61da416740f798861c6462240e788460212070c79901c63b6a01fc49d007e312c00e8065000600040758175222e37c47878723158e1d5c3ee87d904ea311c06f835503263e6c5fd40c995da000c03d409b81e6000c01c87990e4a1ca4398876901363e8c3a1845f03f101be25381ff032631340378580815b2bb40018e5a801702b400540bb91e223d430388f2816f0e7c3d58da10ede1f0c2c28c37043a311407a868f026502b62838c50813f45ac3cc409d981a0004628809988623ecc2d481af036221d419b85288107015c11440738b523142036d03500c310c46284003800630340008061035e16946284061800630340c5836480bf0a04748405d8d2e08aa027c42118a1012e14884a51c7501166818c50808703a440a809a806f105c62a401997ba2f4a004c48b0912315c4038c52800700040018aed00122f4c0a78c51171200dc007804f0c2e312c6248c4f073e102c243800701e631540218bfb022600645a9846700be2fcc008830b0096163439c8eeb188a1f240fe401980122f4c0a78b8900062bb4027800118a2003c6248617189e00dc625839f0816001c0218bfb02260224243817500ca006402580450e3d012e0048bd3029e2e240018aed009e0004628800f1892185c627803718960e7c003804317f6044c0448c5500ca087461b804b0b0a1e843d487110e2a14ac0df81c10d9a143c358401998aa000422f80a904a6011410e8fc5003230dc62183c3078a06f43b6404598aa3114112868f0262099c43f4019843a3f1461b8c43009617340de80188087045c09a401188ce1442004cbd900062bb40008bfb00122e240888c51001e31240088029003e021420484310852313c62a8c4b01e60e7c0128c4b00d2121c00081970416010c2c1801b188e317462140439896315c5638f7d0d121872012c0010022007c0428429189601a42188c4f090e03cc62a84090242003c6248bfb171204440b9808918a6163402f8b53004a311c75b8043188a0894347813104ee09f46218c5704ce2eba021c001003e021462a8007001e31245c4821d186e173433d855508ba251a012c08900490046000800f18922fec5c4811102e602246f18c53002210242188429189e315462584af01e61634034805f16a605340ca8c47004b0f9c62e8c4522e6310a008cde318a62e24000800f189201245fd8fb3206a02145a9802301ca08346268c55186e31242e6814d1a2e036c6258c5b081a0e2c49e400f885e014c43d821d20e9002608a800315da013c00381348007066c03981550bde2e2462881150176314c0018009029a2f6409b80db17f639fc885840518923134212852f0e42313a004c0730336314405d8c5302aa2e242f7811501d6312c0048bfb001613e4284854d1892401401f839f000e04d4120805516a608342888467189a117c1d58c4e8017001c09c400980e6066c5ec85ee800701cc0cd8c510176314c0aa8b890bde045407586bd0d6e1aec0048b5300720c4416f82e105ae311c1028c49001e004462584af13760adc01c8c5302f203ac1068c4d012a055c623803918a6018c005802518860a040014025810e092433e825318ae02641448772802304540a68bd9019a2fec1068c4d075a442c0e585fb186e19f40368c42801f04541028c4900e610248028419189e090474d400b97f6311c629800b18920174284813b05e60b6416d8c37073a0e9c03683f3189a310c3d5852f0fea1edc310844a80170e7c71283f2801301cc0cd8155171217bc02a811505ae04d2001c33b01120d8419d808902be1e5c6c4856e8003030c00786b7004a30340008b5301ee2bb4001815517120b5c02a80ec800700045a980f715da018c07d8c450012314c0128c0d02f20424627858d0016122400782a701c2031c0088c430006094c6fc82fb0e461ca43968c470ed21f2408381a717d22fec15288aa8023018c0bc84890c5a1c9c6fc400380022d4c07b8aed00c603ec622800918a6) (ReplayFast.packedGroup 6 0x37462480650ab20024606800b171210f400191610e461ea43ab87150106162c0ff8bfb022205cc66e815c8107000c00c8c4f01ba31248b087290ed2121c03480650012303407980950002020c06f827501122fec2a281d50b1211640188023076a07cc3868f41015102260448173040501960048c0d0032313c079800300bb314c0bc858d034603746248c5100061d9c393916115da01744608c4a80bb1d8c025800301ba31243b3872722c22bb46d08c5300123034628800b0e2a01f40598025804a2f4a025c0dd189210242058d17189500660048c0d18a2466c028400980162e2406e8c4900923144000806516a6002424c84710b521d442f884e1189610242188c550032036402e8c5700961c0202ec4710932025414f8bbd08ad012e576800322cd00666288009093201945a984710be210243a88c4b01ba312404a800b1712000c0008201101638ec62984af17f62f4c289811101ee1fe2004c0dd189202540018001189e012c57680ef0032022c62584a12216315404c8bd30012037c0b88fd6801300040018095189e012c0458c4b0942442c04c8bd301ba312457691610e4e03646278aed01de018c000805d188e060411580090e6e3ce46214099817a38ea045c00301ba31240258aed22c21cb43e487230f521c9c077806300ca2d4c62880010a5602645e98bdd01f6062400f8bfb0112022c0bf817d18a6311c251820106f2377a045c48701ba312404a80011b4a09d406f84a518ae022c324827d188604cc622845f1f8902662438c510032000c06e8c4900962bb48b087230e961c9c077806300021fe4629859f03fe08045fd8275011205ec6d2401980162e24086810f0031012e0328b5301ba312462880950002013404284090852312c62a839f090e026405b813507ea2b1c25280b50192311c3a5804b188a1a3c13d8e611791012e04a80030002012c4038bd30ff2314a064c39f00162e2402487a10f7e16141e48c370c0a087409980f518890266000806516a6013422f80a680cb037462880010022026403284091a2e4012032c0010016314406e8b8900ca004404c8aed1892012404a800301c21fb422f82530215019606e8c4918a2002c5c4800301f62f4c08781c518a601940648c4b095e1fe428987550f663afc074c40d18a903268cd8c5080cb314407d8bd3038a314c0c1800b1712043c032808701ba312402480030002313c07481010912312c2508d1710e2102421482751ac20322080c40b090e03fe3fc851301ef1d543d98ebe81bb03745a980f7002103ee08e8bdc81ef314408c84990856045206ec059000211d4053407980162e240c4818f00f2303204dc4150087443c625401582220ada008c00b171200540088c5080831f0c3eb861e8023313c074800b17120104001804315da00446268f971f4500460218aed0022313c074800b1712010404b80030232312c48681b501c21fb439187250e5a117c129874b0eae1d1c3e4812f09f2026c606810101ee314c3fc8bd317ba2f640178e3d17f603fc0bf815b0a960ce406e8a5681ef002c00180e9012e046462581b50e5a1f2424383a7012a167c07d81ff01ed040608c8c4b096604042c8409b989e002c5c480110772044c04d8c530b1607fc1f4886d17f5010e0918011989e312401b8c4f18922fcc399874900062fb4576800b17120104628801109f204d40968043189610a4027852280872fcc39987a51b421cbc233808700d2010c1cf852b07921c440eb8bc2826b002c5c48015821e044414d401197e61ccc3a480e90082004400a812e81ef14b407b8bfa8087121c02141319d62129c18485808087119c205804282470004007410181d2121c25d800317d202cc606810117a504662108d16822b11b402885f11819037642580dc8227163404d40f780162e2408887230e4a1d5c39880f702b9042e0058b8917f62bb401d806302220224001800118922fb46278c510932466c2d484e1189640141cf87ed0f32315439187250f521d5c3888731043206e407b8c5702ba056c80f86990a5a0ce411990ab0a6a092462140f7800205fc0be8c53188e128c3c1869701ed04062c580ff831200040d740db80023a5448190fa818305d40058b89021e01940728041011a000c0008f0d055a1d343a78d1d0b161cc43a38767115e04bc096845f08ca13e46248053085a0f94481839d18a6030438d407388e2042c5a987330e6a1cc404380e50e921d3c3b480db17f633b403940db81ca002c5c481150862000c56a889a80e701cc0c98545137101ce625806900162e24001800118a612bc0bc807d0e7a42cc13a8bd3031e216a028cc4b0932000402880db15da10c443084dd18a601cc33d8b5281b7014462580eb01ce1c8c39487a90ed2126400180010226312408a84e118aa1c0462b869904f20404622885b01b603fa08ac0030b1616740d1817918a5044e24c800300020e9c21581d509ba314c2c582ce81cf002c42a8b8880a3002c5c4800317f604440b9811315da00ec07580510ece1d94393875900ee0574073900480a3312c0898aed01d6002c5c4803b17f605cc24c843d000600040d1858b09ba10242158077092e3124391872719be1ea43a58051028a3afc5e98197095d044e24c800108622bba085c00b1712117c23888af16a50146000885b0932002c5c4875b1c92)) (q (ReplayFast.packedGroup 6 0x6340048c4d091a000c8b080ef0e461cb478787b50f921eb4300881d003319042968f5718ad00560078c0d0b3e06346258009189a000424e85691df213842968c550f6200743dc88091b422b1c886401180162e245e9810f00123134625848d001e3034001800108be00546278011189211945a9808f00da401407f8c53093a16842c384e10cc6291200bc7af0f66347439680af216500465e98015189e117c625801716a6003c606801118a20024626800f181a000c21585a901b60a2c04f4017802a1e14627401588be0024626800f181a118c2308b53189201643a24011808a2bb2007c01500222d4c0078c49000211fa007c015001e313c2c68009189a123c0bc800308c200dc07984b70f8a1da40d14015801e05e40048c4d00162e2400180431892012400a8c51002e1024218842515da312c07580770e4e067a00bcc51002a010c624800f02f20024626800b1712000c00c801700462d4c0728465115e012c399872f0e62156c3a7819d009a3c340318c4b17a62bb424d818f0211008e62880430046312c01286e52009009600a800b1712010c6248049001e05e40048c4d000600fc0cf8da10e4e009200bc017002a0024626804318920e840058b890092003c24781790006013c5a98023189600fc0cf804d1b421c9c3db8445077a009603b8acf004a2bb2011c0010045013e1d08465115e408c22240239d36008c749404d802a0024626800f091e05e40468069007e1cf200cc017001231340218c490742003c0058b8917f614bc43687610f7a0e4423283bd16a6125c81a8aec802f002c5c48043189201240078009189a000c00c8bfb022214bc00b812e80971194592401998a2168c00c403f98a203940758b530dca2bb200cc04318920024626800b1712000c01f818f1eee2f4c087801908fa2d4a01fc003008623546248009189a002c5c48003000215340b58555003e0434053803e802f21a44364015802e2bb400a8061000200942ff8c4a804b003c2ac800b00fa144c0128c50802f02c40058b89008631240248009189a003c247800300ba102403b87230096312c78780b317a601340278c55188a007400b8ac680bb010c624827f0dd101465638c54809f0024626818f184601e200ac0b10086312400a8aed009e09fc0e6404f80162e240218c4900920024626800f091e000c20480770e461ea475f8c4b00971094628401580c2012c5e9800b171200540258bd3009a311410e8c37017202c40218c49001e05e40048c4d0006013c6218283037a315c497861b0ed2162c0d1404f80962f4c0268c4504ea010c6248009189a002c5c48093009e315c1448c47032a1fa46258c510dca2d4c2328c55115e3c8c380404f80123134007848f002e186c0c7858b03ee2fea026c00104f609dc13e8c471886315c0498e4a809702e413a8009189a010c62483a100162e24024800f091e05e40468003021e3c3474b874d0f6e012c57680c116a60134622827718860894133871e809b01340dc8009189a087461b81bd188609947e2824b08be1884223404b9a3a1ca40734043808633c4576809b18a9010e0258bfb0122010c0c780f900123134007848f02f2002c5c480030002018c01d80eb00ee1c8c39487a90f6a06743b482750346037c24f849b18ae312c1d18acf221a156c327844a8087003c0058b8900062f4c6788aed007603ac03b87230166010a025c00f001231340058b890a5e125c07c403f80322d4a007c00f18a10066232888e801f00fc62980191896003c0748c48801f314c000803f0032312c007828b15d900fe62986e9009600fc0058b890096312402484090012313400c8c4b07461234001858b0b3a147c62780f308c212dc3e18da10f4a315429583c90bc6172c2a980ba809710240048c4d0032312c1d1848d00d2002c5c48003000210ac2178c4f15da3154079803b00ee007405687230f521d2c1fa8ac70b06311c0bb8f391886006c0c9819717f62f4c0888142807f10240048c4d0032312c2468069011a000c0008c49009612742188aed18aa03ac7878df1003a2b1c39182790fba09d406f8197007e2f4a025c019189200246268c4f08c203cc2048c4b18aa10d40258bfb0326013c09987c30f8236843db852b0c022b1c2968f56809f0074000868f0d1231144618c56809700740048c4d189e1184079800b171201241d1848d00d202340018001022200445a9804f03fa05bc0258c4518ae30dc14885832232173462387a1206631743888621188606e4132824a809f05cc088846100920e8c034808d0f861f046d087490f4a1c5c3ac8acf0a5604b41e482d30b66057427689568097002462681fd043a311200cc009189a02340058b89000600045a68c4900920e8400c8c4f01e61214230804b081210a45768c55020e4584836858b0e461cb42e687570f6a1f2461b844700de07f43108bfb188a098c08881731c9237cc4d782371885012e000801900961544027404b9d623fec2944019894e167421284dd09c6153c098400998a200645a98011233600645a98009181a002c5c4801101ba31240248c510006014422f807315da4014070401988ee002460680030032313c079804b09460172025c0650032313c0048c0d18a2002c5c4804b0106312c5148d17204214b42148bfb092e2bb2041c0830cf62bb2041c019189e) (ReplayFast.packedGroup 6 0x3c7479f863f03a600f2041c301203101f616881ee80f70dd40008f471d9a22542c04079a0b213d44b04077907e08bc79f81d304b901d684d897480e70bd409481d309ea0bc4492406f93ee280c50b888b140900164b6800480cb13d4032406d94fa14ec5404069848a3d6479e853f06a63fcc31c4065a0b220c201fc03f0291018e1b38f2480c3024c04a80cf01a2461202fca1111bd0176503907b11c1015e34b885680a709b4650822680a31b5c53e837514b62a040c983b10e11013e04b846a809b18444ba404b8d5a174a022c8510089012682c84c8808b061c5064005800a194a021c8bf1399010614e81c2807f16fc31d403d907e08bc66d403ba2ae3cfa01ccd6b0d2211842e740379362339482c89be80672ec48ba402985762a1a013c027041633244ea4027a0b2276a00cc51d12c2147400c8519004d006600c851d0a3228444198334804f25a44e5895a804b0334355401989ea147446f40058a9e04f2000c54b20b200042a984f5003600042a98007004a1a6c351803309ea15443fd81390c7e001400c80291352009c50b403395b2295c019402997722ed420e8ac4804f1fec65e40258002154c27a801b0aa6000452384f5000e00142a887fb0272149c5db401b92f625842208944803300142a989090bb617842dd80530aa20f92002c01b0032134c012851f1cd6154465184090aa600042e58687000e14f444f8139124221cc01380050052021c6bf821b044208542dd85b7203e13d46cd8833057a0954086803701c600e448f91890e462ecc5dc8b8716222e2a01bcacb1572096455e4027800e1fcc013402997422e745d18b7917d2082c0204027800e1fec1058dcb04aa200a00dc0010052328c73584d3136612ac148801b0d0a426c107821b004e03341b7401b8052328c4d985590af21bfc661801a8053165c01485770af2406c01b81f110bd00de2cc86a28053000401386810ba2233a013c02701a21622013d05b1c3213ba00cc5a50032009c2d085f50d46007410d8c96804f169c012c13f0d35008e16689de8033416400c401b800220242a984f5119a22244568e33114d006600d80070031006e011801b2136000426984c70d3213d42ed828707f61a5c56081aa8033006434d40238592006e00d8e6b05fa169c00c869e80371a744bb909b003606b42bc818b1ebe1c2a00dc00112a617440d640018aa60b1400091790d4613642dc85d91e7e20f47358ff11c5210142a585510b46169c2cc847f16e2008c10f801b1eca009c01284e7208216e479f8caf2159009e17a8818804b2b24193401b9e7e087c10889c3107a172c343905918be1f94105868d0035008e00086a309b2168c2dc8e291cd617642d385511fe2101404290e515fe0f4464b8c87082a234a00dcb1d21a24622000c5b90002006c65185d90a96212a00dc0010b7217642a88472800345e47aa866110be44ec7aa86610b72176473f8f3f043a015c10781d30d32197c150800715ea006c68085510272000426f800517460fbc5cd803d1731006e33085b90bb239fc4aa80c722f2006c1b7812a80373cfc0e985b90bb2172c34384f30db6146c40c8223000a2e8c8c483ee803316942cd812a802f1b2c2b184e914e235346ee86f70df605dc079848b0512208c28b40158a8e338a008c1eb03c5003e15c869f0bce3e7a005c95b07e22502004d0591486082c36f86c71465000e161836d118a404436b82b907ee0e5c0c681c70c45000662880170812002c5c4801515da00ec008800f181a0024626808d000600042128421189e315462480ef22c2041c230801d074241b4391872d0b9a1ed43e48c370f5a18040fe816f0c4214b46228c5704c634dc25480b518a6311c2af805e802f1ba400b8c49002a09fc576401780220e941ff84a718a6443c627801515da00246268003002e2f640138bfb0a9214bc62a841d11d9005e008910f189e00442538c5317a6002c5c48003002e1c8c3a581ba802f005457680ef00162e2401d800300e900566288015189e00440078c0d0012000c2148d03206a31244408481006e23a200ac00f013900460078c0d0022002c0008bdd0052048408f81ed024d0046625800f181a00045e980110a26314c7228c50802300540088bd3001231346258017159e00643a687b70f6214b400d8c530a5e2fec0078c0d030e10240b5801f1a41006e6258009189a0e8c2468bd30022005c1fc80190e9a1edc22386210f6214b43a9879d0bc6003c6068001031a009400d8c43004600fc6238ec917f605ac423801f0062204a01fc4ab0e0a42ba012cc4b001231341d1848d17a6005c02883f88047003c606818d000206cc2cf8c50803300246268c4b17a6005c1d1848d07f2002c5c4810f000600043fc814522c6314c5fd8c470122160c028401780162e2400187af1a3a051a00acbd318960024626800b1712000c576803b002a0a3400b8ace802b008c576801117a6312c2898c5318a20a2c0078c0d0b3e06340058b89007600246268c4b074612340018015189e03bc03b87230e5a1ea43da87c9221a1ec4223801909710056625800f181a002462680030ad20054296847b0f622d4c3dc87270f31008e0058b8915da00ec0088bd3021e00246268c4b091a003c60680031892401407f8c5318a2167c0118c4f0ad214b43d887b90e4e01ea011c00f181a))) (q (q (ReplayFast.packedGroup 6 0x1fc404d8005025635ac00d805100061fc4011822d0241012636b8091003601a42c0402180a2004c8c386a30dae02443f8809b000a04ac0418129056a252c07e81030dd2182480181d300a5004e0029059057e004c010812b0fe2026c0038051010604a407880d1024e193453c86e9229a0062010c051025602bc7fa80da8033001c4c580bb1fea03aa009c7f1057e1b5c03480190026024402b401980a21b5c82c802b01060084003801b00d2088403385c90032020401a83cd079d004e82c808300d2012400d86d70106006433c80131dd9012602486e88037153400d402b800e04ac06480b31fea042a00dc01b000b09cc002401b800e0174015801a80bb001c02886d70ac2020c00d9059025202cc04d805d019201f4085401b810a1b5c33f82b9010601a40628f470afa130426b80890035031615c808300d20dec15a894b0982022608186e9225a0f8c1a640858dae19fc35181f5010a15f442f40858dae19fc35181f50a063d1a015c2730055014636b856100a1020e0429059054235541a9808306da0e0c07c40838bfa020c33b885e810b199434e4069a0b201a42a980e080d301a42a886d720b2152c03c809b088204540428eb90e0d021682c854b00f2026c2208001064604aa034c65f08be152c36b8089018a046c0424025826600942aa8b8080832f1c1e3402582662efc098804103a600942658136804b04c4099804106a604ec0349179004901a661c8129025616bc0e980690246174a034c12b187204a436485af03a6174c37c811f0c7e21247a080790d7601a209dc13103a604de04d8273026d04e60998ec4826f04ac0708ae300d904d61a98383016104c68b481310dd104ce15f8245013608bc139812b10023f1a098c54f00f209cc2aa812b1f9a01b2020c2bf06e601042a98ad3076e1a8a010c4f1004104be0798e3301c904b68708128825713d44b8405d89ea0172037c4f500dd021e27a8086804713d4011401989ea006202fc4f500bd002e27a800a825313d44ba412789ea2722091c4f50bd9048627a8206823f13d40db411989ea0be208ac4f508dd044e27a8542822313d4275410f89ea2652085c4f5109d042627a88b4820f13d445c410189ea229a07fc4f5114503ee27a889281f313d443740f789ea29ca07ac4f513ad03ce27a8a6081e313d44db40ef89ea273a076c4f513d903ae27a89aa81d313d44f240e789ea28ba072c4f51441038e27a888681c313d44a240df89ea25a206ec4f512fd036e27a891881b313d44d240d389ea268a068c4f51359033e27a8996819b13d44cf40c989ea20ea061c4f51561030627a8a74817b13d454a40bb89ea274205cc4f5130d02de27a89e0816b13d44e940b389ea2172058c4f5126502be27a892a815b13d44c040ab89ea2642054c4f51309027e27a8924813b13d44ad406d89ea253a028c6d706ea3d1c44a8d5505be0d2c0288bb100da00840b5409b89ea25ea046c7710119026635f892702920ecc0a482451a69025e7c28500812b417c37440938a9a01e200ece9f003902162a585790109023e82c84f513d1022e2a580788113197c383407f8c1a1ba203dc2090db222a2025c1db009501ae078808a805f171c017824705ca01ac0a08a4080eb13d446f404d8c0a0132039c359045900e62d8803880df36f40e9918d00e901ae1728a0e80cb3f7411e405d8b5e16d454e40498a520172016c26b03be44ba012c5b922f60914757882d1ec5007627a905913cd006e04880df10121a741478708800b4164000801b0a4a019403580050d020074016837d0dc1007600286d700020074063837b1e8e065c01286a3212e0abc1ef87fd1b8211e42f04025a18a08548768af4803b1b5c048806b00ca266400d8001000a0ae4003885f01be1a7435180d3148e03f41d4801d0aae1a9c0378548803b006c00282b90dae024442f80d30752037c351810301fa000470b8065148e001c03589990d7e16ec00e8d3b0156009436b86bf0d3a01ac032899900360004002800700de1c2c2a483031e1205a408b85d7159202ac024406f811214ec0d4406b8036000400282b90dae0194003917f15020dd416f88951f3e2024694854f0a7a0b2c1d4824b0d461afc2de80fd0b76059c00ec91d09ea2d440354005800a01bc76682b90dae01944cc84f5003a26cc15e829301bd01be00284f500e500164d98ecd05720194003800522fe01bc03d4073803600044d9806509ca3b3415c86d7003a124415e80df02960dec7a38dc10afa11742ab401d803a0f6c636406f857a059406f401ba0b207c436b801b00de1a742a68f53175e241c82c880921ce0f4c7a9828507b2001c1f082bd011e25bc173850700e639b410980ec80df153400d86a30aaa000484b81030dae01fc38583030002006c3518555212e040c06186d707a6416403283e10a7a13343fe86bf0bae009429480aa80371b5c00083d30122006c87383d9050a0c347c180578d321c24383819921ed00960e68ce500dd006e00086d70122009400d838d00ad006e03280250aaa416400d40918cd2257c776401b87a60004294854d08b613d402f801b185d023e4128163101101be03781cc804b00040e8854d0049019600082c0802f019400b408d80ca1c72045c0651ac50226255870502b1021e57088de810b15dc11c4051800201b4028403d8966) (ReplayFast.packedGroup 6 0x1c055898b019a003e276856b0d961bdc2988ceb0c7e10f402b40098aa20012003c00f00220054003809f001a002200ac00d0161004606d80130022002c0958005013a0384003809f03b6024c175804b13fa15ac72b82d505a6119446d875d04c1004e00780ac8023003c0568005013a25cc049400f8006002e2aa80048013004400580ac800b001c04f807509fe01b2001c00700060054075400380ea000c009800f0fee03ec19a4003801e000c08083348007038400280030012037200ac005001e000c0038043232a3fe2007c00501c2162c00e400990fa024a002c021002a003c002809b001204ac070808b088235ac31f8551002d0026070809b003604b2002c00700260054129800f013600dc0728109020e34ac6de804703a60014004812b213604a472c807f00324022004c005000e00dc0098dbd01ca003c04d85b10b9a007c04980090fee01d200fc4410c4a11a2002c007006e004c6de81d31a56011c08380e5002a003c04d8003003e404c01c811f1d16001431f81290daa024c0978559041219dc38782970569007e0e9810702120394129812b213604a43208e592012008c00cc23b087e07940ee810d01190056007809b0026001c0068015006e033c00c806f0255005606d801f0116026c0098235067e42941a9801509aa18a407180e908860d5412f8b0f03b2363200fc00701b2022c04d80eb0882004c19c8127015218a47d48353002b18fc3208014803300dc7fa80ce801f007c00c800f0256450c094804d012601f200fc013000e006401b82d1003e04a407986cd09da3ffc007812a8047046403f8690803f186427e85f88033000c2a8802a8027007c43b80130116037c009808b00be000c070900b01b9004e003809f0042004c00f80db01c20274011809b003221dc094910502561bc405882a91f52009406f8f3f0aa2074c0368cdb05e21df403c4025807a00ca00cc01900ca02c2011c4ed088238cc29b90090ab202c409483bb1f51008600180dc803f007c0598334803f004c001801f016e02e401380ef0552014a00fc00701a603d42a880b5208e01d200acf250251004e00a801301761e6c001809b003e009c05b84b3004204a472c8641142a08bc34a804d054204ac0f58cb5009e09b2010c003013603bc00f8027016e12cc36a82311a9201d200fc003016e022c220900902521b54870812b1ad618fc38384d101e90076001805f01ba402c06f40178dae1c1c0888eb8802b0f5c0574013a0b200a400886d707ae296c1ba8243004200a4008837500f5004600380110116004c05680df013e01b427f80170139004e04980118026004405640138aaa008a008c023003e055c2a9801d00da008c009802505be0d2411780110256005404d801f02ae154c7e386510b6218ac221868704a63ec474f856d0dea04241c1806b0709007600e80ec8047004c01282df069208bc00f8157002a026c4fc80e0803f04e4009401580c6004e00982df1eb2007c17f8023022e016c00a40238026007c46e82ff0436004c00f88dd048a133c17f821d05be01840118087020a0f0410790f88047004c00f82ff05be3d6408e81e90029007e00982450c2a007c05180a104d60a8409a401f8026008c00f82df1eb209142678061002a049408e8097149243e40168045010d00b610b8213081d005616f8f59048a133c529806101aa00fc5248015012d008e16f8f59048a133c0308117017e015401a80d5005e292436c8098803f004c16f8f590c2a09140308307003e045c02e805501ae00b401f401f80260b7c7ac8245099e018401d801f0062008c02080a7019601c2020c01300c200ec16f8f590046055c2aa855302220144299403b848a00ec017841f07d900ee16f8f59048a294c88a8615060a0c1c04c867b01aa016405083710082012431c8075035a127c25488b300d22b22009c0ad01ba0044095809b05be001c32185b104a60ce404f8d6b1f8e08bc00983490d521b2c1a982eb011e03fc37e8383070a06f424782ab00cd0046008809b015a2564096403380e604aa015c00f02560374070802b025201342ee806c80571864052843d0ab20204015400f801e16e401d80af150229f452d86d700650206775806c80fb047c83540799e62078412e4073855201342b3407180e24612034c4350a41019e0bc8ab680c7009430a405d949e0d3c08b911480af3d5404d4053950601d2028c10f017a156c060404988a201e2016c54700f100ae29c80788047059c03c4021800624e200dc6410a960f5403c40198cda018a009d13f1eea3d9a007c007013d002e03980ae800b0efc3744003a0b2004c3f8801b00f2014436b80830252026c002812b0006002c00780b909ee3f0430486af0dd2399400c83d51dba33aa007c069000a04ac001800b0026006c03c8ff5019e1a8c256858f0225002e00d8079000e000c02887f1024e0014015809b0256020c09485b50026189c799863f0882003c00c4003800e027c009869d0fe2014400583531e8e000c02480c70059000e028800b06a63d1c2ac80130d4612b434e863f00061fc404d80050256020c094801b00f21b5c0348e6512de2eec37486090042009c2c780f48043008419d904480432ff46a38bf90702023a005c0050256020c094801300423d1c0118e650dd23ac4304800b1949008e009869d0c7e)) (q (ReplayFast.packedGroup 2 0x136c08c805f036230c2001c00104e6001a000c015000a024c0058003013a006407080170001000e009800b0022000c154800f18e60272007c0070c7e190c03b809a8007000c00380f70186003c073400182520004662809a8003001c000800510c6025406f4019800602b200bc007000a439c34040118006) (ReplayFast.packedGroup 0 0x10590012001c002800106ee002c00685290006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28963 : (runProg 6 (evenMask 217) (s28963,get4 s28963 0) p28963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h58 h61 h64 h76 h78 h84 h91 h107 h110 h116 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4026 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z943 u27 27),(R Z5678 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1814,(R Z7359 u28 28),Z1814,Z1814⟩,(R Z2664 u116 116)⟩,⟨⟨(R u84 Z183 84),Z4506,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),Z5833,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1973 u118 118),(R (R Z7744 u28 28) u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2875⟩,⟨⟨(R u71 Z366 71),(R Z4881 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1369 91),(R Z6845 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3255⟩,⟨⟨(R u7 Z722 7),(R (R Z5056 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z7080 u116 116),Z1614,Z1614⟩,(R Z2449 u107 107),Z3519⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4096 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),Z5736,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1846,(R (R Z7451 u28 28) u116 116),Z1846,Z1846⟩,Z2719⟩,⟨⟨Z285,(R Z4612 u107 107),Z285,Z285⟩,⟨Z1182,Z5861,Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z7777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4948 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),(R Z6880 u44 44),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2289 u107 107),Z3327⟩,⟨⟨(R Z779 u14 14),(R Z5331 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1666 1),(R Z7134 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2489,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z5770,Z1049,Z1049⟩,⟨Z1879,(R (R Z7529 u28 28) u116 116),Z1879,Z1879⟩,Z2826⟩,⟨⟨(R u7 Z317 7),Z4692,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z6740,Z1222,Z1222⟩,⟨Z2059,(R Z7823 u44 44),Z2059,Z2059⟩,Z3018⟩,⟨⟨Z500,(R (R Z5000 u14 14) u78 78),Z500,Z500⟩,⟨Z1484,(R Z6897 u44 44),Z1484,Z1484⟩,Z2332,Z3386⟩,⟨⟨(R u1 Z821 1),Z5407,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1726,(R Z7167 u44 44),Z1726,Z1726⟩,(R u121 Z2547 121),Z3690⟩⟩,⟨⟨⟨Z88,Z4430,Z88,Z88⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5800 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1925,(R Z7639 u44 44),Z1925,Z1925⟩,Z2854⟩,⟨⟨Z334,(R (R (R Z4750 u14 14) u76 76) u78 78),Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6783 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2080,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z625,(R (R Z5034 u14 14) u78 78),Z625,Z625⟩,⟨(R Z1579 u27 27),(R (R Z6997 u28 28) u44 44),(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2406,Z3449⟩,⟨⟨(R u84 Z892 84),Z5584,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,(R Z7254 u28 28),Z1758,Z1758⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5695,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1818,(R (R Z7393 u44 44) u116 116),Z1818,Z1818⟩,Z2669⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4548,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5841,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2884⟩,⟨⟨(R u71 Z370 71),(R Z4890 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1375 91),(R Z6859 u44 44),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2177,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),Z5245,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7097 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2453 u107 107),Z3545⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4104 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5744,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1853,(R Z7470 u44 44),Z1853,Z1853⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z296,(R Z4618 u107 107),Z296,Z296⟩,⟨Z1197,Z5867,Z1197,Z1197⟩,⟨(R u71 Z2022 71),Z7798,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z440,(R (R Z4975 u14 14) u78 78),Z440,Z440⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6885,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R (R Z2293 u76 76) u107 107),Z3355⟩,⟨⟨Z794,Z5361,Z794,Z794⟩,⟨(R u65 Z1694 65),(R Z7148 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2498,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z5776,Z1070,Z1070⟩,⟨Z1895,(R Z7589 u28 28),Z1895,Z1895⟩,Z2832⟩,⟨⟨(R u71 Z321 71),Z4706,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),(R Z6744 u44 44),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2067,(R (R Z7828 u44 44) u116 116),Z2067,Z2067⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z519 u27 27),(R (R Z5016 u14 14) u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6910,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2347 u125 125),Z3415⟩,⟨⟨(R u65 Z845 65),Z5413,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z7189,Z1735,Z1735⟩,Z2556,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4450,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5806 u107 107),Z1114,Z1114⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7650 u28 28) u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2859⟩,⟨⟨(R u7 Z338 7),(R Z4838 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,Z6790,Z1288,Z1288⟩,(R u57 Z2086 57),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z646 u78 78),(R (R Z5040 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1584 91),(R Z7020 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2412,Z3472⟩,⟨⟨(R u84 Z902 84),(R Z5623 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1762,(R Z7270 u116 116),Z1762,Z1762⟩,Z2623,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4068 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),Z5700,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1824,Z7418,Z1824,Z1824⟩,Z2677⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4582,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5849,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R (R Z7759 u28 28) u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),(R Z4898 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1379 91),Z6864,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2206,Z3317⟩,⟨⟨(R u71 Z745 71),(R Z5283 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z7118 u28 28),Z1649,Z1649⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4115 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,Z5752,Z1024,Z1024⟩,⟨Z1862,(R Z7479 u44 44),Z1862,Z1862⟩,Z2761⟩,⟨⟨(R u7 Z305 7),Z4652,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),Z5872,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,(R Z7808 u44 44),Z2042,Z2042⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z476,(R (R Z4986 u14 14) u78 78),Z476,Z476⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6889,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3373⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5383 u107 107),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1701 65),Z7155,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2512 57),Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,Z5781,Z1075,Z1075⟩,⟨Z1911,(R (R Z7593 u28 28) u44 44),Z1911,Z1911⟩,Z2840⟩,⟨⟨(R u71 Z326 71),Z4730,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z6754 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,(R (R Z7844 u44 44) u116 116),Z2072,Z2072⟩,(R u121 Z3046 121)⟩,⟨⟨Z548,(R (R Z5020 u14 14) u78 78),Z548,Z548⟩,⟨(R Z1499 u125 125),(R Z6955 u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 (R u110 Z2386 110) 126),Z3427⟩,⟨⟨(R u65 Z856 65),Z5540,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z7199,Z1744,Z1744⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4476,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5813 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1954,Z7713,Z1954,Z1954⟩,Z2864⟩,⟨⟨(R u7 Z342 7),(R Z4853 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6813,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2119 121),Z3211⟩,⟨⟨Z705,(R (R Z5045 u14 14) u78 78),Z705,Z705⟩,⟨(R u91 Z1590 91),(R Z7049 u44 44),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2420,Z3495⟩,⟨⟨(R u84 Z906 84),Z5645,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,(R Z7276 u116 116),Z1773,Z1773⟩,Z2655,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4084 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),Z5705,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,(R Z7440 u44 44),Z1831,Z1831⟩,(R Z2688 u20 20)⟩,⟨⟨(R Z268 u14 14),(R Z4598 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1172 71),Z5855,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),(R (R Z7765 u28 28) u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2914⟩,⟨⟨(R u65 Z421 65),(R (R Z4935 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1387 91),(R Z6874 u44 44),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2279,Z3322⟩,⟨⟨(R u71 Z751 71),Z5301,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1657 u128 128),(R Z7130 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u110 Z2482 110),Z3609⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5760 u107 107),Z1038,Z1038⟩,⟨(R Z1869 u116 116),(R Z7508 u44 44),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z312 7),Z4668,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1215 84),Z6734,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2053,(R (R Z7813 u44 44) u116 116),Z2053,Z2053⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4994 u14 14) u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1447,Z6893,Z1447,Z1447⟩,(R u110 Z2323 110),Z3380⟩,⟨⟨Z811,Z5393,Z811,Z811⟩,⟨Z1712,(R Z7161 u116 116),Z1712,Z1712⟩,(R u121 Z2538 121),Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4408,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5786,Z1082,Z1082⟩,⟨Z1921,Z7613,Z1921,Z1921⟩,Z2850⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),(R Z6760 u44 44),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2076,(R Z7852 u116 116),Z2076,Z2076⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z615,(R (R (R Z5026 u14 14) u78 78) u107 107),Z615,Z615⟩,⟨Z1557,(R Z6988 u44 44),Z1557,Z1557⟩,Z2401,Z3443⟩,⟨⟨Z881,Z5564,Z881,Z881⟩,⟨Z1752,(R Z7249 u28 28),Z1752,Z1752⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3799⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4492,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z5825,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z1961 110),(R (R Z7737 u28 28) u44 44),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2869⟩,⟨⟨(R u71 Z362 71),(R (R Z4868 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6840 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2136,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z714 7),(R (R Z5051 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1597 91),(R Z7072 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2437,Z3503⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5668,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1791,(R Z7305 u116 116),Z1791,Z1791⟩,(R Z2660 u116 116),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4028 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5685,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1815 u107 107),(R (R Z7360 u28 28) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2665⟩,⟨⟨(R u84 Z186 84),Z4508,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1145 7),Z5834,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R (R Z7746 u28 28) u116 116),Z1977,Z1977⟩,Z2876⟩,⟨⟨(R u71 Z367 71),(R Z4882 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1372 91),(R (R Z6846 u28 28) u116 116),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3256⟩,⟨⟨(R u7 Z723 7),(R Z5199 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7081,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2450 u107 107),Z3521⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4100 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),Z5738,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,Z7461,Z1848,Z1848⟩,Z2735⟩,⟨⟨Z292,(R Z4613 u107 107),Z292,Z292⟩,⟨Z1184,Z5862,Z1184,Z1184⟩,⟨(R u71 Z2018 71),(R Z7778 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4949 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),(R Z6881 u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2290 u76 76) u107 107),Z3351⟩,⟨⟨(R Z780 u14 14),Z5338,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z7135 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u110 Z2491 110),Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4276,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,Z5772,Z1051,Z1051⟩,⟨Z1885,(R Z7568 u28 28),Z1885,Z1885⟩,Z2827⟩,⟨⟨(R u71 Z318 71),Z4698,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,Z6741,Z1223,Z1223⟩,⟨Z2061,Z7824,Z2061,Z2061⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z514 u27 27),(R (R Z5001 u14 14) u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,Z6898,Z1485,Z1485⟩,Z2334,Z3388⟩,⟨⟨(R u1 Z823 1),Z5408,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R (R Z7168 u44 44) u116 116),Z1729,Z1729⟩,(R u121 Z2548 121),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5802 u107 107),Z1103,Z1103⟩,⟨Z1928,(R Z7646 u28 28),Z1928,Z1928⟩,Z2855⟩,⟨⟨(R u7 Z335 7),(R Z4782 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6785,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2081,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z637,(R (R Z5036 u14 14) u78 78),Z637,Z637⟩,⟨(R u91 Z1580 91),(R Z6998 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2407,Z3469⟩,⟨⟨(R u84 Z894 84),Z5586,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1759,(R (R Z7255 u28 28) u116 116),Z1759,Z1759⟩,Z2613,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4046 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z958 91),Z5696,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1819,Z7404,Z1819,Z1819⟩,Z2671⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5842,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),(R Z7753 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2885⟩,⟨⟨Z386,(R Z4892 u76 76),Z386,Z386⟩,⟨(R u91 Z1376 91),Z6860,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u110 Z2180 110),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z5259 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R Z7105 u116 116),Z1637,Z1637⟩,Z2454,Z3546⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4108 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5745,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1855,Z7471,Z1855,Z1855⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z297 u78 78),(R Z4619 u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1202,Z5868,Z1202,Z1202⟩,⟨(R u71 Z2023 71),(R Z7799 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z456,(R (R Z4977 u14 14) u78 78),Z456,Z456⟩,⟨(R u91 Z1424 91),Z6886,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2294 u76 76),Z3357⟩,⟨⟨Z804,Z5371,Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z7150 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2505 u128 128),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4304,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,Z5777,Z1072,Z1072⟩,⟨Z1897,(R Z7590 u28 28),Z1897,Z1897⟩,Z2834⟩,⟨⟨(R u71 Z322 71),Z4708,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1227 84),Z6745,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2068,(R Z7830 u116 116),Z2068,Z2068⟩,(R u57 Z3030 57)⟩,⟨⟨(R u91 Z531 91),(R (R Z5017 u14 14) u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6913 u44 44),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 (R u110 Z2377 110) 126),Z3422⟩,⟨⟨(R u65 Z847 65),Z5414,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,(R Z7192 u28 28),Z1736,Z1736⟩,Z2560,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4452,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5809 u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7671 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2860⟩,⟨⟨(R u7 Z339 7),(R (R Z4840 u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6791 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2089 57),(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R Z647 u78 78),(R (R Z5042 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1585 91),(R Z7031 u44 44),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2413,Z3475⟩,⟨⟨(R u84 Z903 84),Z5630,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,Z7273,Z1763,Z1763⟩,Z2632,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4074 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),Z5701,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R Z7419 u44 44),Z1825,Z1825⟩,Z2678⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5850,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),(R (R Z7761 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),(R Z4899 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z6865 u44 44),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2207,Z3318⟩,⟨⟨(R u71 Z746 71),Z5290,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7124 u44 44),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3551⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4116 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1028,(R Z5754 u107 107),Z1028,Z1028⟩,⟨(R Z1865 u116 116),(R Z7483 u44 44),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2764⟩,⟨⟨(R u7 Z306 7),Z4654,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1208 u20 20),Z6713,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2044,Z7809,Z2044,Z2044⟩,(R u121 Z2955 121)⟩,⟨⟨Z486,(R (R Z4989 u14 14) u78 78),Z486,Z486⟩,⟨(R u84 Z1431 84),Z6890,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3375⟩,⟨⟨(R Z808 u78 78),(R Z5386 u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1703 65),(R Z7156 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2516 57),Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4392,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5782,Z1076,Z1076⟩,⟨Z1914,(R Z7594 u28 28),Z1914,Z1914⟩,Z2847⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4739 u14 14) u76 76) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),Z6756,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2073,Z7847,Z2073,Z2073⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z551,(R (R (R Z5023 u14 14) u78 78) u107 107),Z551,Z551⟩,⟨Z1553,(R Z6961 u28 28),Z1553,Z1553⟩,(R u126 (R u110 Z2388 110) 126),Z3428⟩,⟨⟨Z864,Z5549,Z864,Z864⟩,⟨Z1746,(R Z7217 u28 28),Z1746,Z1746⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z141,(R Z4478 u107 107),Z141,Z141⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5814 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u110 Z1955 110),(R Z7714 u44 44),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2865⟩,⟨⟨(R u7 Z343 7),(R Z4854 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1322,(R Z6814 u44 44),Z1322,Z1322⟩,(R u121 Z2126 121),Z3228⟩,⟨⟨(R u7 Z707 7),(R (R Z5046 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1591 91),Z7050,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2423,Z3498⟩,⟨⟨Z908,Z5648,Z908,Z908⟩,⟨Z1787,(R Z7285 u116 116),Z1787,Z1787⟩,Z2656,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4086 u14 14) u78 78) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),Z5707,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1834,(R Z7446 u28 28),Z1834,Z1834⟩,(R Z2689 u20 20)⟩,⟨⟨(R Z269 u14 14),(R Z4602 u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1174 71),Z5856,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),(R (R Z7766 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z4940 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1388 91),(R Z6876 u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2280,Z3323⟩,⟨⟨Z758,Z5305,Z758,Z758⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7131 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u110 Z2484 110),Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,Z5764,Z1041,Z1041⟩,⟨(R Z1870 u116 116),(R Z7518 u44 44),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z314 7),Z4674,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),Z6735,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2055,(R Z7815 u116 116),Z2055,Z2055⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z490 u76 76),(R (R Z4995 u14 14) u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1461,Z6894,Z1461,Z1461⟩,(R u110 Z2325 110),Z3382⟩,⟨⟨(R u1 Z814 1),Z5396,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1713,(R Z7163 u44 44),Z1713,Z1713⟩,(R u121 Z2541 121),Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4414,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5787,Z1088,Z1088⟩,⟨Z1922,(R Z7614 u44 44),Z1922,Z1922⟩,Z2851⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4747 u14 14) u76 76) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z6761,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2077,Z3071⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5027 u14 14) u78 78) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1563,(R Z6993 u28 28),Z1563,Z1563⟩,Z2402,Z3445⟩,⟨⟨Z882,Z5570,Z882,Z882⟩,⟨Z1754,(R Z7250 u28 28),Z1754,Z1754⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3800⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4494,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1137 7),Z5826,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z7741 u28 28),Z1963,Z1963⟩,Z2872⟩,⟨⟨(R u71 Z363 71),(R (R Z4869 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1338 u122 122),(R Z6841 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2145,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z716 7),(R (R Z5052 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1598 91),Z7075,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2441,Z3505⟩,⟨⟨(R Z940 u20 20),Z5670,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,(R Z7322 u28 28),Z1794,Z1794⟩,(R Z2661 u116 116),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4030 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5691,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1816 u107 107),Z7370,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2667⟩,⟨⟨(R Z189 u76 76),Z4510,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),Z5837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R Z7749 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2877⟩,⟨⟨(R u71 Z368 71),(R Z4887 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1373 91),Z6856,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u110 Z2173 110),Z3257⟩,⟨⟨(R u7 Z725 7),Z5206,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7085 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2451,Z3522⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4102 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5740,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1849,(R Z7466 u116 116),Z1849,Z1849⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z294 u78 78),(R Z4614 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1191,Z5864,Z1191,Z1191⟩,⟨(R u71 Z2019 71),(R Z7780 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4950 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1393 91),(R Z6883 u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2291 u76 76) u107 107),Z3352⟩,⟨⟨(R Z782 u14 14),Z5350,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1689 65),(R Z7136 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u110 Z2493 110),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4278 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,Z5773,Z1058,Z1058⟩,⟨Z1893,(R Z7578 u28 28),Z1893,Z1893⟩,Z2828⟩,⟨⟨(R u71 Z319 71),Z4702,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z6742,Z1224,Z1224⟩,⟨Z2062,(R Z7825 u116 116),Z2062,Z2062⟩,(R u57 Z3020 57)⟩,⟨⟨Z515,(R (R Z5010 u14 14) u78 78),Z515,Z515⟩,⟨Z1487,(R Z6899 u116 116),Z1487,Z1487⟩,Z2336,Z3390⟩,⟨⟨(R u65 Z840 65),Z5410,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1730,(R Z7170 u116 116),Z1730,Z1730⟩,(R u121 Z2550 121),Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4438,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5804 u107 107),Z1105,Z1105⟩,⟨Z1931,(R (R Z7648 u28 28) u44 44),Z1931,Z1931⟩,Z2856⟩,⟨⟨(R u7 Z336 7),(R Z4797 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z6786,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2082,Z3107⟩,⟨⟨Z638,(R (R Z5037 u14 14) u78 78),Z638,Z638⟩,⟨Z1582,(R (R Z6999 u28 28) u116 116),Z1582,Z1582⟩,Z2408,Z3470⟩,⟨⟨Z897,Z5606,Z897,Z897⟩,⟨Z1760,Z7265,Z1760,Z1760⟩,Z2619,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4056 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),Z5698,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1821,(R Z7413 u28 28),Z1821,Z1821⟩,Z2672⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4568,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5845,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),(R Z7754 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2888⟩,⟨⟨Z387,(R Z4894 u76 76),Z387,Z387⟩,⟨(R u91 Z1377 91),(R Z6861 u116 116),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2186 u122 122),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),Z5266,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R Z7108 u28 28),Z1638,Z1638⟩,Z2463,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4112 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5748,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1857,(R Z7472 u116 116),Z1857,Z1857⟩,Z2757⟩,⟨⟨(R Z298 u78 78),Z4644,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1203 u20 20),Z5869,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2030,Z7800,Z2030,Z2030⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4979 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6887,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,Z2295,Z3359⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5380,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),Z7153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2507,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4306,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1073,Z5778,Z1073,Z1073⟩,⟨Z1903,(R Z7591 u28 28),Z1903,Z1903⟩,Z2836⟩,⟨⟨(R u71 Z324 71),Z4716,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1232,(R Z6746 u116 116),Z1232,Z1232⟩,⟨Z2069,(R Z7832 u116 116),Z2069,Z2069⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5018 u14 14) u78 78),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6939,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 (R u110 Z2380 110) 126),Z3424⟩,⟨⟨(R u65 Z849 65),Z5415,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z7195,Z1740,Z1740⟩,Z2576,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4462,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5810 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1951,(R (R Z7683 u44 44) u116 116),Z1951,Z1951⟩,Z2862⟩,⟨⟨(R u7 Z340 7),(R Z4841 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6808 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2095 57),(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R Z649 u78 78),(R (R Z5043 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1586 91),(R (R Z7032 u44 44) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2417,Z3488⟩,⟨⟨(R u84 Z904 84),Z5636,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1764,(R Z7274 u44 44),Z1764,Z1764⟩,(R Z2634 u179 179),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4076 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z5702,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1828,Z7420,Z1828,Z1828⟩,Z2680⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4586,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5852,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),(R (R Z7763 u28 28) u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),(R Z4901 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1385 91),Z6866,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2209,Z3319⟩,⟨⟨(R u71 Z748 71),Z5291,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7128 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z3606⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4224,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z5757 u107 107),Z1032,Z1032⟩,⟨(R Z1867 u116 116),(R (R Z7484 u44 44) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z308 7),Z4665,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1212,(R Z6727 u44 44),Z1212,Z1212⟩,⟨Z2047,(R Z7810 u116 116),Z2047,Z2047⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4992 u14 14) u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u84 Z1435 84),(R Z6891 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3376⟩,⟨⟨(R Z809 u76 76),(R Z5387 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),Z7158,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2518 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4400,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5784,Z1077,Z1077⟩,⟨Z1919,(R (R Z7595 u28 28) u116 116),Z1919,Z1919⟩,Z2848⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z6757,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2074,(R (R Z7849 u44 44) u116 116),Z2074,Z2074⟩,(R u121 Z3055 121)⟩,⟨⟨Z557,(R (R (R Z5024 u14 14) u78 78) u107 107),Z557,Z557⟩,⟨Z1555,(R Z6967 u44 44),Z1555,Z1555⟩,(R u126 (R u110 Z2391 110) 126),Z3430⟩,⟨⟨Z869,(R Z5552 u107 107),Z869,Z869⟩,⟨Z1749,(R Z7223 u44 44),Z1749,Z1749⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4484,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R Z5816 u107 107),Z1129,Z1129⟩,⟨Z1957,(R Z7716 u116 116),Z1957,Z1957⟩,Z2866⟩,⟨⟨(R u7 Z344 7),(R Z4857 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1328,Z6831,Z1328,Z1328⟩,(R u121 Z2128 121),Z3231⟩,⟨⟨(R u7 Z710 7),(R (R Z5049 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1592 91),(R Z7051 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2425,Z3500⟩,⟨⟨Z909,Z5650,Z909,Z909⟩,⟨Z1788,(R Z7287 u44 44),Z1788,Z1788⟩,Z2658,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4088 u14 14) u78 78) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),Z5715,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1837,(R (R Z7449 u28 28) u44 44),Z1837,Z1837⟩,(R Z2691 u20 20)⟩,⟨⟨Z270,(R Z4604 u107 107),Z270,Z270⟩,⟨(R u71 Z1175 71),Z5858,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),(R Z7767 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4946 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1389 91),(R Z6878 u44 44),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2282,Z3325⟩,⟨⟨Z768,Z5310,Z768,Z768⟩,⟨Z1659,(R Z7132 u28 28),Z1659,Z1659⟩,Z2485,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4258,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z5766,Z1044,Z1044⟩,⟨Z1871,(R (R Z7527 u28 28) u44 44),Z1871,Z1871⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z315 7),Z4682,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),Z6736,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2056,(R Z7819 u44 44),Z2056,Z2056⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z491 u78 78),(R (R Z4996 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6895,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u110 Z2326 110),Z3384⟩,⟨⟨(R u1 Z817 1),Z5399,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,(R Z7165 u116 116),Z1723,Z1723⟩,(R u121 Z2542 121),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4416,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5788,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1923,(R Z7616 u116 116),Z1923,Z1923⟩,Z2852⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4748 u14 14) u76 76) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R Z6762 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2078,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5028 u14 14) u78 78) u107 107),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1574 u27 27),(R Z6995 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2404,Z3446⟩,⟨⟨(R Z887 u20 20),Z5575,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z7252 u28 28),Z1755,Z1755⟩,(R (R Z2610 u116 116) u122 122),Z3818⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4496,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),Z5827,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z1965 110),(R Z7742 u28 28),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2873⟩,⟨⟨(R u71 Z364 71),(R (R Z4875 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6843 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z719 7),(R (R Z5053 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,(R Z7078 u44 44),Z1603,Z1603⟩,Z2443,Z3506⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z5671,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1797,(R Z7351 u116 116),Z1797,Z1797⟩,(R Z2662 u116 116),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),Z5693,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1817 u107 107),(R Z7392 u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2668⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4545,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5840,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),(R (R Z7750 u28 28) u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2878⟩,⟨⟨(R u71 Z369 71),(R Z4888 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1374 91),Z6858,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u110 Z2175 110),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z733 71),Z5233,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7093 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R Z2452 u107 107),Z3524⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4103 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5741,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1851,Z7469,Z1851,Z1851⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z295 u78 78),(R Z4616 u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1196,Z5866,Z1196,Z1196⟩,⟨(R u71 Z2021 71),(R (R Z7792 u44 44) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z436,(R (R Z4951 u14 14) u78 78),Z436,Z436⟩,⟨(R u91 Z1421 91),Z6884,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2292 u76 76) u107 107),Z3353⟩,⟨⟨Z783,Z5359,Z783,Z783⟩,⟨(R u65 Z1692 65),Z7145,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u110 Z2495 110),Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4292,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,Z5775,Z1067,Z1067⟩,⟨Z1894,(R Z7588 u28 28),Z1894,Z1894⟩,Z2830⟩,⟨⟨(R u71 Z320 71),Z4704,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),Z6743,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2064,(R Z7827 u44 44),Z2064,Z2064⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z517 u27 27),(R (R Z5015 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1490,Z6900,Z1490,Z1490⟩,Z2339,Z3413⟩,⟨⟨(R u65 Z843 65),Z5412,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z7171,Z1734,Z1734⟩,(R u121 Z2551 121),Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4448,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5805 u107 107),Z1108,Z1108⟩,⟨Z1937,(R Z7649 u28 28),Z1937,Z1937⟩,Z2858⟩,⟨⟨(R u7 Z337 7),(R Z4824 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z6789 u44 44),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2083,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z644,(R (R Z5038 u14 14) u78 78),Z644,Z644⟩,⟨Z1583,Z7009,Z1583,Z1583⟩,Z2411,Z3471⟩,⟨⟨(R u84 Z901 84),Z5615,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1761,Z7267,Z1761,Z1761⟩,Z2620,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4060 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z5699,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z7416,Z1822,Z1822⟩,Z2674⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4570,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5848,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R (R Z7755 u28 28) u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2897⟩,⟨⟨(R u1 Z389 1),(R Z4896 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1378 91),Z6862,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2204,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z742 71),Z5275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R Z7114 u44 44),Z1640,Z1640⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4114 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5750,Z1023,Z1023⟩,⟨Z1859,(R Z7475 u44 44),Z1859,Z1859⟩,Z2758⟩,⟨⟨(R u7 Z304 7),Z4650,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z5871,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2041,(R Z7801 u116 116),Z2041,Z2041⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4985 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1427 91),Z6888,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2310,Z3372⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5381,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1700 65),(R Z7154 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2509 57),Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1074,Z5779,Z1074,Z1074⟩,⟨Z1905,(R Z7592 u28 28),Z1905,Z1905⟩,Z2838⟩,⟨⟨(R u71 Z325 71),Z4722,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z6749,Z1235,Z1235⟩,⟨Z2070,(R Z7843 u44 44),Z2070,Z2070⟩,(R u121 Z3045 121)⟩,⟨⟨Z547,(R (R Z5019 u14 14) u78 78),Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6942 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 (R u110 Z2382 110) 126),Z3425⟩,⟨⟨(R u65 Z854 65),Z5519,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,(R Z7198 u44 44),Z1741,Z1741⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4464,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5812 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u110 Z1952 110),(R (R Z7693 u28 28) u44 44),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2863⟩,⟨⟨(R u7 Z341 7),(R Z4847 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6810,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u121 Z2117 121),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z651,(R (R Z5044 u14 14) u78 78),Z651,Z651⟩,⟨Z1588,(R Z7043 u28 28),Z1588,Z1588⟩,Z2418,Z3489⟩,⟨⟨(R u84 Z905 84),Z5641,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,Z7275,Z1770,Z1770⟩,Z2651,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4080 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),Z5703,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1830,Z7437,Z1830,Z1830⟩,Z2683⟩,⟨⟨Z247,(R Z4594 u107 107),Z247,Z247⟩,⟨(R u71 Z1171 71),Z5854,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),(R Z4903 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1386 91),(R Z6867 u116 116),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R (R Z2212 u44 44) u171 171),Z3321⟩,⟨⟨(R u71 Z749 71),Z5296,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7129 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u110 Z2481 110),Z3608⟩⟩,⟨⟨⟨Z35,Z4240,Z35,Z35⟩,⟨Z1034,(R Z5759 u107 107),Z1034,Z1034⟩,⟨(R Z1868 u116 116),(R Z7491 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z309 7),Z4666,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1213 84),Z6731,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2052,(R Z7812 u44 44),Z2052,Z2052⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4993 u14 14) u78 78) u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u84 Z1438 84),Z6892,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3378⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5388 u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1706,(R Z7159 u44 44),Z1706,Z1706⟩,(R u121 Z2535 121),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5785,Z1079,Z1079⟩,⟨Z1920,(R Z7596 u28 28),Z1920,Z1920⟩,Z2849⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6759,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2075,(R Z7850 u44 44),Z2075,Z2075⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z599,(R (R (R Z5025 u14 14) u78 78) u107 107),Z599,Z599⟩,⟨Z1556,(R Z6978 u44 44),Z1556,Z1556⟩,(R u110 (R Z2396 u78 78) 110),Z3441⟩,⟨⟨Z873,(R Z5557 u107 107),Z873,Z873⟩,⟨Z1750,(R Z7244 u44 44),Z1750,Z1750⟩,Z2596,Z3795⟩⟩,⟨⟨⟨Z163,Z4490,Z163,Z163⟩,⟨(R u7 Z1132 7),Z5821,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z1959 110),(R (R Z7728 u44 44) u116 116),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2868⟩,⟨⟨(R u71 Z361 71),(R Z4866 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6835 u44 44),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R Z2131 u107 107),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z713 7),(R (R Z5050 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R Z7058 u28 28),Z1595,Z1595⟩,Z2435,Z3501⟩,⟨⟨Z915,Z5661,Z915,Z915⟩,⟨Z1790,(R (R Z7288 u44 44) u116 116),Z1790,Z1790⟩,Z2659,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4092 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),(R Z5723 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1845,(R Z7450 u28 28),Z1845,Z1845⟩,(R Z2692 u20 20)⟩,⟨⟨(R Z271 u14 14),(R Z4610 u107 107),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1177,Z5860,Z1177,Z1177⟩,⟨(R u71 Z2013 71),(R (R Z7768 u28 28) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4947 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),(R (R Z6879 u44 44) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2285,Z3326⟩,⟨⟨Z777,Z5312,Z777,Z777⟩,⟨(R u1 Z1663 1),(R (R Z7133 u28 28) u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2487,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4262,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5767,Z1046,Z1046⟩,⟨Z1877,(R Z7528 u28 28),Z1877,Z1877⟩,Z2825⟩,⟨⟨(R u7 Z316 7),Z4686,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1221 84),(R Z6738 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2057,(R Z7821 u116 116),Z2057,Z2057⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4998 u14 14) u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6896,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u110 Z2330 110),Z3385⟩,⟨⟨(R u1 Z819 1),Z5401,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1724,Z7166,Z1724,Z1724⟩,(R u121 Z2544 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4422,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5794 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1924,(R (R Z7628 u44 44) u116 116),Z1924,Z1924⟩,Z2853⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6780,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2079,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z623 u14 14),(R (R Z5032 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1578 u27 27),(R Z6996 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2405,Z3447⟩,⟨⟨(R u84 Z891 84),Z5582,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,(R (R Z7253 u28 28) u44 44),Z1757,Z1757⟩,(R (R Z2611 u118 118) u122 122),Z3821⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4502,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1141 7),Z5830,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 Z1968 110),(R Z7743 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2874⟩,⟨⟨(R u71 Z365 71),(R Z4876 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1368 91),(R (R Z6844 u28 28) u44 44),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z3254⟩,⟨⟨(R u7 Z720 7),(R (R Z5054 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z7079,Z1606,Z1606⟩,(R Z2448 u107 107),Z3517⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5677 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1813 u107 107),(R (R Z7358 u28 28) u44 44),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2663 u116 116),(R Z4022 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28963 ok28963)
