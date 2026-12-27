import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s40333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035922481624170540) (lf 855785094336987158) (lf 90117)) (node (lf 10625756950164884652048) (lf 136349911859228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747322053) (lf 1080990368634110054) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856929895) (lf 1130512371275055172) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1138699) (lf 9060433978) (lf 936849888300892192) (lf 1138699)) (node (lf 12416589989) (lf 14228553818) (lf 12416589989) (lf 12416589989)) (node (lf 972891882211803272) (lf 136355549003888) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2056381) (lf 5903651732698609958920) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 1080976068271767563) (lf 8781505956480817807402) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 8486421108292781178934) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353681) (lf 1130496974890811412) (lf 132506252353681) (lf 132506252353681)) (node (lf 3490077) (lf 8191246156226359771144) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 15301959786) (lf 972881980096708670) (lf 1269787)) (node (lf 12685058221) (lf 15301853242) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 1130525563267301412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391835) (lf 7674701295563557027852) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597573) (lf 12080332811) (lf 8781623039076013375510) (lf 1597573)) (node (lf 15101075617) (lf 864785693569187884) (lf 15101075617) (lf 15101075617)) (node (lf 47833655337027) (lf 136354475016278) (lf 47833655337027) (lf 47833655337027)) (node (lf 16108085478) (lf 1130522267685158992) (lf 16108085478) (lf 16108085478))) (node (node (lf 81000834017453136398098442) (lf 9329164346) (lf 101166076461092) (lf 81000834017453136398098442)) (node (lf 58827831861283) (lf 126455917625434) (lf 58827831861283) (lf 58827831861283)) (node (lf 13624688778) (lf 1130480481410842632) (lf 13624688778) (lf 13624688778)) (node (lf 17248952545) (lf 6272631650169745866760) (lf 17248952545) (lf 17248952545))) (node (node (lf 117110136283283) (lf 9328869462) (lf 8191210149419573297200) (lf 117110136283283)) (node (lf 12282388627) (lf 125356540411958) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573102740) (lf 138001058545686) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195179) (lf 828743704692031500) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 131950724382826) (lf 972885278631592004) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 105561572720704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9445746397716005191840) (lf 1130500274902138922) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211631) (lf 7010456383720266088468) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630585349) (lf 12080627723) (lf 7305676349792728727578) (lf 4630585349)) (node (lf 1315075282931302404) (lf 1035922480751755308) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933166964805) (lf 126450951569498) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057660081) (lf 6051162634893771505672) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723245044590002182) (lf 1035933476740448320) (lf 7305766428382346068006) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 136354878357606) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1130522262853320712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3178761) (lf 7453250292487068925960) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 123154631229530) (lf 972885284000301124) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1035933474257109050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 1130507970409906202) (lf 16711885001) (lf 16711885001)) (node (lf 3473723) (lf 7305604284502109274124) (lf 3473723) (lf 3473723))) (node (node (lf 121506840682637) (lf 7527091322972686172188) (lf 8191327257303536304202) (lf 121506840682637)) (node (lf 106115691323553) (lf 109957203279944) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 1130512369932877872) (lf 1892455) (lf 1892455)) (node (lf 3473791) (lf 7305703368091958116372) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 1035927976698888203) (lf 882790196339834906) (lf 73735)) (node (lf 30239724199971) (lf 125357211942976) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852041) (lf 136354878750822) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 7674512142180183867400) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 125357748445256) (lf 8781650069469870669862) (lf 5436088337)) (node (lf 4228259887) (lf 1080963973643714614) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1130507969470382092) (lf 1712209) (lf 1712209)) (node (lf 3293455) (lf 7231979435594699227144) (lf 3293455) (lf 3293455))) (node (node (lf 10805747849) (lf 125359358738443) (lf 999917876880851032) (lf 10805747849)) (node (lf 12953526453) (lf 16644735034) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 1130511269347491872) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293511) (lf 7305676342096147333132) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 1117004868243521564) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 125358554316876) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 16845832296) (lf 62129454243913) (lf 62129454243913)) (node (lf 136349911965724) (lf 891794097059708948) (lf 136349911965724) (lf 136349911965724))))) (node (node (node (node (lf 286727) (lf 94566456066059) (lf 101165136936982) (lf 286727)) (node (lf 106113677910173) (lf 7084369473998944649260) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571875973) (lf 14228111466) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574823) (lf 1130514570432561222) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 614411) (lf 15301959738) (lf 1071957877122252832) (lf 614411)) (node (lf 828759099600830600) (lf 14228553834) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50032947060803) (lf 16845586458) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941725) (lf 828747002958528520) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 14228185174) (lf 8781541985277836836906) (lf 10403111059)) (node (lf 16174686381) (lf 100061598629942) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653840) (lf 1130511268542185492) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3244321) (lf 7969903241739952013320) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 15301853195) (lf 1071961172301643838) (lf 50031738740763)) (node (lf 1564735) (lf 131948912394298) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 1130500274633703462) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277151) (lf 7969885229540465754124) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 123157383045216) (lf 7010483408616565243930) (lf 1597575)) (node (lf 2617548835) (lf 1026932876769853484) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 126452293746774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108085478) (lf 1130534362313244752) (lf 16108085478) (lf 16108085478))) (node (node (lf 7527046280383705464964) (lf 116561117970443) (lf 972867686445547556) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 125359359426656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1130491476527284232) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162371) (lf 6272640657369000624136) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 126452897726550) (lf 972874283515314224) (lf 14295408773)) (node (lf 846777897163571364) (lf 1080963973644107830) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232641372183) (lf 1130514567211335702) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391789) (lf 666609717644263436) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 136355549110384) (lf 8781560015069509140550) (lf 18143888187405)) (node (lf 105565935550622) (lf 1080989267780304960) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504023779) (lf 1130511270018580522) (lf 15504023779) (lf 15504023779)) (node (lf 3375473) (lf 693635713455046676) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630814725) (lf 864791188308672523) (lf 891813891624452122) (lf 4630814725)) (node (lf 125905692565667) (lf 1080958477025542188) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 8456585306) (lf 57729796874311) (lf 57729796874311)) (node (lf 1085498367919390896) (lf 7010393326728413020168) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302667) (lf 1080969471201902599) (lf 7305793449980110340134) (lf 1302667)) (node (lf 103915460059277) (lf 136355549446256) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 81373255860236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293449) (lf 7010555456314998652936) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 126450683035659) (lf 936857586492899398) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 105561572507706) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 190221820583962) (lf 1130517866014703642) (lf 190221820583962) (lf 190221820583962)) (node (lf 3244351) (lf 8781343810401557757964) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615939724) (lf 819740902544556060) (lf 972891875701358672) (lf 8117414157133615939724)) (node (lf 141300197695665) (lf 1008916274136957000) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 1130525564072607792) (lf 61029808136231) (lf 61029808136231)) (node (lf 16644136967) (lf 972878684514615316) (lf 16644136967) (lf 16644136967)))) (node (node (node (lf 1122439) (lf 100064014286859) (lf 891797395594592282) (lf 1122439)) (node (lf 10847144912193109417990) (lf 116561655791688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 15301853290) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712130743) (lf 8781316786604770230280) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 109960223506504) (lf 8781442906086034505770) (lf 11879456909)) (node (lf 7449468971) (lf 7527136373262611120182) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 111060070252556) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162391) (lf 8191210127429340741640) (lf 3162391) (lf 3162391))) (node (node (lf 14563844233) (lf 123152416636939) (lf 130854232637544) (lf 14563844233)) (node (lf 1581241) (lf 16643702842) (lf 1581241) (lf 1581241)) (node (lf 69825364451415) (lf 1130517866417356832) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244363) (lf 8781415867995595816972) (lf 3244363) (lf 3244363))) (node (node (lf 12819112095) (lf 1035913683048022044) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1117015866581188684) (lf 14161600707) (lf 14161600707)) (node (lf 199018987479082) (lf 1130512370872401982) (lf 199018987479082) (lf 199018987479082)) (node (lf 94561892663303) (lf 936830093333495828) (lf 94561892663303) (lf 94561892663303))))) (node (node (node (node (lf 286739) (lf 105565196386315) (lf 8191210135125922136086) (lf 286739)) (node (lf 123708011454623) (lf 900814488306401324) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 15301558358) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 138001997692998) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 9060565050) (lf 891800694129475616) (lf 1663115)) (node (lf 101166882275464) (lf 12080332886) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979607107) (lf 16845717546) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438225983) (lf 7453178234893030866952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 126458065379430) (lf 891813893100847152) (lf 14161240211)) (node (lf 16174817457) (lf 1008906378532306998) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530437) (lf 1130525562193559572) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309861) (lf 8191291192222633558024) (lf 3309861) (lf 3309861))) (node (node (lf 85232590957989897477251082) (lf 1080990361923141643) (lf 891820485338775620) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 900825487046672448) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025113761) (lf 1130511269750145062) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490145) (lf 8191327223218675843084) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 12080463883) (lf 6272631660065350516762) (lf 1335443)) (node (lf 11476967587) (lf 1035922479141044268) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 125359358738522) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913457) (lf 130856782774366) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139271) (lf 105559156588555) (lf 8781415882289246978086) (lf 139271)) (node (lf 1417261) (lf 136354475704416) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1130500272620437512) (lf 114912724082829) (lf 114912724082829)) (node (lf 3227907) (lf 7453232278088559411208) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 131948912230411) (lf 909831590682116158) (lf 117110136348821)) (node (lf 846777897163456660) (lf 136351656689718) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 136904298930389) (lf 1130534358420930582) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 7305586270103599759372) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397517) (lf 7379472334386467536924) (lf 8781587036667273412678) (lf 88521223397517)) (node (lf 12819284126) (lf 8855473088855513284672) (lf 12819284126) (lf 12819284126)) (node (lf 15504007331) (lf 1130522265135022122) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 7231844334202947633172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 116560447463478) (lf 101165405372442) (lf 13221568645)) (node (lf 12148056197) (lf 100067638591542) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 136354744500320) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056439) (lf 5534689829625983565832) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 136352327884864) (lf 8191246172719034187814) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 918834384642457654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 882806691161735176) (lf 3244301) (lf 3244301))) (node (node (lf 12416376981) (lf 7114276875) (lf 1071965575314260038) (lf 12416376981)) (node (lf 12416639157) (lf 109959619084346) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 137999044902938) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 7231844329804901122060) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 85769020981276) (lf 1071978764487688286) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 125357748207688) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 138001461477438) (lf 131407143297191) (lf 131407143297191)) (node (lf 85771235573788) (lf 8191210134026410508308) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1122313) (lf 105562444922938) (lf 8191327230915257237530) (lf 1122313)) (node (lf 15503646887) (lf 1035937877538422856) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125705) (lf 1080990361923174502) (lf 119310502125705) (lf 119310502125705)) (node (lf 140754200477912) (lf 7010438362724686807048) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14026940553) (lf 112156226453515) (lf 999900283755282474) (lf 14026940553)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1130525561656688652) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293463) (lf 7453367386077380771848) (lf 3293463) (lf 3293463))) (node (node (lf 14564139169) (lf 136354475335776) (lf 7674737351848366751806) (lf 14564139169)) (node (lf 34638576050203) (lf 7114276922) (lf 34638576050203) (lf 34638576050203)) (node (lf 1835231) (lf 1130494776941264932) (lf 1835231) (lf 1835231)) (node (lf 3375437) (lf 855785093665898508) (lf 3375437) (lf 3375437))) (node (node (lf 14966579355) (lf 1080989265364385820) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 16644735062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 1130517868430622782) (lf 16175177957) (lf 16175177957)) (node (lf 864785695783780396) (lf 5903651740395191353366) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1106053) (lf 14228553739) (lf 8191246163922941165590) (lf 1106053)) (node (lf 106113677893777) (lf 94565114003500) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 8456454230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110620845065368920025317422) (lf 122059347443786) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217805837) (lf 131950724382778) (lf 7010528450110397169700) (lf 42334217805837)) (node (lf 58827026571307) (lf 131953475846230) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 16845979722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1720444884026638398) (lf 828750301493461000) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12147925139) (lf 16644734987) (lf 999900284157935664) (lf 12147925139)) (node (lf 12282405043) (lf 8486511180285328752694) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217476) (lf 1130493676490096662) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3260711) (lf 8781623031379431981064) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 126452897923174) (lf 7969930296323065118788) (lf 711654513434574986)) (node (lf 69823216705591) (lf 105561572687936) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 1130522264866586662) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391851) (lf 675621314945531924) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1089541) (lf 16644472967) (lf 7305658335394219212826) (lf 1089541)) (node (lf 12013887651) (lf 136354744074284) (lf 12013887651) (lf 12013887651)) (node (lf 126457260597382) (lf 136354475016282) (lf 126457260597382) (lf 126457260597382)) (node (lf 1657386792661942320) (lf 5460866824533992112136) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647179) (lf 1008911878976176192) (lf 936849888703545382) (lf 647179)) (node (lf 26941055082509) (lf 16644866228) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 108860778528776) (lf 130306155323589) (lf 130306155323589)) (node (lf 3293443) (lf 6494019600652427411464) (lf 3293443) (lf 3293443))) (node (node (lf 47832446984211) (lf 8456421387) (lf 104465953521726) (lf 47832446984211)) (node (lf 105015777091751) (lf 105558888153146) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 93468823470106) (lf 16711885013) (lf 16711885013)) (node (lf 3359031) (lf 6493947545257412608012) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 98966516351004) (lf 999907975907491910) (lf 103914386186381)) (node (lf 175926223028256) (lf 1080969472141819968) (lf 175926223028256) (lf 175926223028256)) (node (lf 129757741858980) (lf 1130534359763107882) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359103) (lf 7305658332095684329492) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 1008906381149601846) (lf 855768598575562778) (lf 11074183301)) (node (lf 125905692565637) (lf 16644472890) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 1080987064327864416) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056419) (lf 828743704423596040) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 918844284475113544) (lf 8781559997477323096102) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 1008906378532044854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 972878683709308936) (lf 3162383) (lf 3162383))) (node (node (lf 14563942551) (lf 16644137050) (lf 972891881070067792) (lf 14563942551)) (node (lf 1515703) (lf 112157300195386) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 1130496975696117792) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 7305658327697637818380) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 864776898818342940) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1035937873914544200) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 138002669437008) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 125354795687964) (lf 7453376399873705295892) (lf 125354795687964) (lf 125354795687964)))) (node (node (node (lf 1188989885118226438) (lf 14227554315) (lf 7010528447911373914144) (lf 1188989885118226438)) (node (lf 11208532105) (lf 1008918478797406284) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819716) (lf 1080990362862747750) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140754200232120) (lf 7674521149379438624776) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1204243) (lf 125358016913484) (lf 7674701312056231444522) (lf 1204243)) (node (lf 62126769446957) (lf 1116998272918487094) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 1130488178797658132) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244315) (lf 882780300735184904) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320429716) (lf 123154631475296) (lf 8781541996272953114686) (lf 972878685320429716)) (node (lf 172627285327898) (lf 125359358738490) (lf 172627285327898) (lf 172627285327898)) (node (lf 1826974) (lf 1130507971080994852) (lf 1826974) (lf 1826974)) (node (lf 3178833) (lf 999900281742016524) (lf 3178833) (lf 3178833))) (node (node (lf 8191210140627843104918) (lf 1035913684658733084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 15302557802) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 138001460822078) (lf 15906676909) (lf 15906676909)) (node (lf 94567328858156) (lf 828750302432985110) (lf 94567328858156) (lf 94567328858156)))))) (node (node (node (node (node (lf 155653) (lf 94567328989228) (lf 891813891356016662) (lf 155653)) (node (lf 87046201075363972919820304) (lf 918833291573428268) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 126458065305702) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826572574827) (lf 1130514570298343492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 106507) (lf 6040272907) (lf 972878685319921696) (lf 106507)) (node (lf 11879620745) (lf 123159530864736) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 16845438984) (lf 1663051) (lf 1663051)) (node (lf 2105581) (lf 6125012661583527231496) (lf 2105581) (lf 2105581))) (node (node (lf 10403094675) (lf 136353133191244) (lf 7453376411968333201450) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 918834386655871030) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080987069898653896) (lf 1130500273425743892) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3522845) (lf 891787499989942280) (lf 3522845) (lf 3522845))) (node (node (lf 32437539397651) (lf 131956697071627) (lf 8781623061066245931070) (lf 32437539397651)) (node (lf 12685058205) (lf 126450951569466) (lf 12685058205) (lf 12685058205)) (node (lf 53332287299617) (lf 137999715991588) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473755) (lf 8191210129628363997196) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138823) (lf 12080734298) (lf 6125039693076896153626) (lf 1138823)) (node (lf 123708011454609) (lf 864785694911365164) (lf 123708011454609) (lf 123708011454609)) (node (lf 47834058006599) (lf 123153758814294) (lf 47834058006599) (lf 47834058006599)) (node (lf 16108085478) (lf 122059750096976) (lf 16108085478) (lf 16108085478))) (node (node (lf 112711552966797) (lf 900825487650652224) (lf 7674701308757696561188) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 131953475846234) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1130484879457419272) (lf 1679437) (lf 1679437)) (node (lf 17248952513) (lf 6493992579054663139336) (lf 17248952513) (lf 17248952513))) (node (node (lf 12147990677) (lf 123154362794070) (lf 7969885249331675054128) (lf 12147990677)) (node (lf 819754100241744018) (lf 1035927976967716918) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775721031) (lf 1130507970141470742) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244331) (lf 7010429357724455305228) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236565) (lf 16644137066) (lf 999906876395864132) (lf 18143888236565)) (node (lf 96114251527134608856825886) (lf 8486511185782886891584) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9445746397716005126304) (lf 138001058709546) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244399) (lf 7231817312605183361044) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409392645) (lf 12080734334) (lf 8781415875692177211418) (lf 1409392645)) (node (lf 11611185315) (lf 1080958476085968940) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1080990361923141722) (lf 57729259987013) (lf 57729259987013)) (node (lf 141303419117745) (lf 6272523563778688778248) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187979) (lf 105560230330375) (lf 8191210143922015158310) (lf 1187979)) (node (lf 103915728511147) (lf 131953475846250) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 1130525561388253192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3211529) (lf 8191120055436793167880) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 15301927002) (lf 999906881764573252) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 105560230330426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554312) (lf 1130511268944838682) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3506491) (lf 7453178237092054122508) (lf 3506491) (lf 3506491))) (node (node (lf 6936696433977169445004) (lf 819740900128636956) (lf 972888577166475338) (lf 6936696433977169445004)) (node (lf 106115557171377) (lf 1008916274136924232) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 1130514568956166192) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506559) (lf 792714905257377812) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 1035927979182309430) (lf 7453376403172240179226) (lf 188423)) (node (lf 10846928735012479320070) (lf 105565196730432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 126459139047526) (lf 57729796874249) (lf 57729796874249)) (node (lf 1728691) (lf 7969660047360073564168) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1035937874518523976) (lf 828759099868315690) (lf 5436219409)) (node (lf 7449485359) (lf 136351656132662) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1130511268005314572) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326223) (lf 7305766411889671651336) (lf 3326223) (lf 3326223))) (node (node (lf 12416458901) (lf 125359359090784) (lf 118759604682840) (lf 12416458901)) (node (lf 1515701) (lf 14228111418) (lf 1515701) (lf 1515701)) (node (lf 69825498701911) (lf 108862389141536) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342663) (lf 7453250294686092181516) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 1080980469271363612) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 136353670594636) (lf 14161584323) (lf 14161584323)) (node (lf 197919610052680) (lf 15973417070) (lf 197919610052680) (lf 197919610052680)) (node (lf 85770362912779) (lf 8781541973183208931348) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 548871) (lf 94567329153068) (lf 1071957876451164182) (lf 548871)) (node (lf 123705863954589) (lf 819749697295401004) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 136355549708400) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574799) (lf 1130517868967493702) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155211) (lf 126450682773515) (lf 8191210140623480274976) (lf 1155211)) (node (lf 101166882275492) (lf 131955623886960) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 16845635616) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941693) (lf 7010456377123196321800) (lf 1941693) (lf 1941693))) (node (node (lf 12013723795) (lf 14228217942) (lf 8781559999676346351658) (lf 12013723795)) (node (lf 132504104607917) (lf 1008906378532274230) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898621072) (lf 1130512368053829652) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3277089) (lf 8191264170624869285896) (lf 3277089) (lf 3277089))) (node (node (lf 50031738707987) (lf 15301959806) (lf 7453376426261984362564) (lf 50031738707987)) (node (lf 35738356244535) (lf 8456585274) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 12349390886) (lf 123710025179345) (lf 123710025179345)) (node (lf 3318163) (lf 891789699013197836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 15302295563) (lf 7231844337501482516506) (lf 1204363)) (node (lf 2885984291) (lf 1117004869317263404) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 16643866710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958118) (lf 1130534362850115672) (lf 1958118) (lf 1958118))) (node (node (lf 7527046286980976582794) (lf 105562176667712) (lf 828755801064947750) (lf 7527046286980976582794)) (node (lf 11544125578) (lf 1035951071677956192) (lf 11544125578) (lf 11544125578)) (node (lf 1495239061920104460) (lf 1130493675550572552) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3187075) (lf 828753600028393480) (lf 3187075) (lf 3187075))) (node (node (lf 14295670933) (lf 126450683002891) (lf 8781650074967428808752) (lf 14295670933)) (node (lf 846777897163571348) (lf 136351656525878) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1777753) (lf 1130517865746268182) (lf 1777753) (lf 1777753)) (node (lf 3457325) (lf 5682272791614206427148) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305635340) (lf 131949851967499) (lf 7969930297422576746566) (lf 1279039888305635340)) (node (lf 12886466742) (lf 136354744238144) (lf 12886466742) (lf 12886466742)) (node (lf 15369789635) (lf 1130512369530224682) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 6272613642368306118676) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9463472261) (lf 864791193341919286) (lf 909828290133966874) (lf 9463472261)) (node (lf 125906229436579) (lf 116560447832118) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 131949851967578) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107209818288) (lf 7453115184498247565320) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1302663) (lf 1080969471201902603) (lf 7453376409769309945894) (lf 1302663)) (node (lf 97318390243469) (lf 16644472958) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3326217) (lf 7453277314084833198088) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 126453166162010) (lf 972886383511928902) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 109956934729786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 1130522264061280282) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277119) (lf 6272613637970259607564) (lf 3277119) (lf 3277119))) (node (node (lf 8117414155484147122316) (lf 864776894657544220) (lf 999913473465630800) (lf 8117414155484147122316)) (node (lf 7121298999747529801888) (lf 109958277054536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 138000521297968) (lf 131407143526567) (lf 131407143526567)) (node (lf 774704907143184412) (lf 101165002719252) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1237127) (lf 100064887291958) (lf 8781541976481743814682) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 109963243077704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 136355549839472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781943) (lf 5682272789415183171592) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 109959619084299) (lf 855785095679164458) (lf 14026940557)) (node (lf 4228243495) (lf 954868686333149238) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1130514566540247052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211543) (lf 855758702970912776) (lf 3211543) (lf 3211543))) (node (node (lf 14564139157) (lf 123154631311456) (lf 7305793463174249873470) (lf 14564139157)) (node (lf 16711688377) (lf 8456421434) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 1130525562998865952) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260747) (lf 828759097855049740) (lf 3260747) (lf 3260747))) (node (node (lf 14966595743) (lf 136349911564316) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 136354744336460) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 111063425695806) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94561892663307) (lf 972858890352525332) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 548883) (lf 109963243479112) (lf 7305793441184017317910) (lf 548883)) (node (lf 10805813393) (lf 918828887084318764) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167502018) (lf 126450683035734) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324271) (lf 1130534361642156102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 7114014731) (lf 972865487422292000) (lf 1155085)) (node (lf 101166882259080) (lf 123157382692950) (lf 101166882259080) (lf 101166882259080)) (node (lf 99739700883462732043010058) (lf 16845766704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 210015244632158) (lf 7674539163777948139528) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 7748434236364146507923) (lf 126458065109003) (lf 909828291610361904) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 1035927976699183158) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237829) (lf 1130534358286712852) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162407) (lf 936823496263729160) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 1080990363735162982) (lf 8781541999571487998020) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 8265060184905422045248) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890961617) (lf 1130512369261789222) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 972854492306014220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 12080734314) (lf 6493992588950267789338) (lf 1597587)) (node (lf 12013838499) (lf 94565114265644) (lf 12013838499) (lf 12013838499)) (node (lf 109964519030918) (lf 1035951066443415642) (lf 109964519030918) (lf 109964519030918)) (node (lf 62129856716849) (lf 1130534363252768862) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 105562445135936) (lf 7305703377987562766374) (lf 253969)) (node (lf 26941055131685) (lf 123157382938720) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 138001058430984) (lf 121509793849541) (lf 121509793849541)) (node (lf 3252619) (lf 7969741112153366380552) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283269) (lf 16644104278) (lf 936853188446388286) (lf 117110136283269)) (node (lf 1499191) (lf 900825483422728250) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1130491477735243802) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 6051225687487578062860) (lf 3211569) (lf 3211569))) (node (node (lf 103914654638235) (lf 8486276978811053899804) (lf 8191327255104513048646) (lf 103914654638235)) (node (lf 1581121) (lf 1035933475868033088) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 1130525563669954602) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 116560447496246) (lf 7305766421785276301338) (lf 10000375941)) (node (lf 15369412773) (lf 14228553786) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 125359358984288) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 5682263782215928414216) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 105562176995392) (lf 891803992664358950) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 116560446832694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 87970325725196) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 891813890416492552) (lf 3260685) (lf 3260685))) (node (node (lf 14563860629) (lf 9329000538) (lf 936859785516154954) (lf 14563860629)) (node (lf 136901614297269) (lf 112156226453562) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 1130534358689366042) (lf 15101305037) (lf 15101305037)) (node (lf 3440961) (lf 7305631306099873546252) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 136349911302172) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 136354744303688) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805189808295) (lf 13289062470) (lf 135805189808295) (lf 135805189808295)) (node (lf 85771235803164) (lf 7305793440084505690132) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1188959098322862084) (lf 112155286781959) (lf 972862188887408666) (lf 1188959098322862084)) (node (lf 1035927981061849222) (lf 109963243241544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 136354877751398) (lf 119311039013061) (lf 119311039013061)) (node (lf 140754200477880) (lf 7231799291609604079624) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11879587985) (lf 112159514902604) (lf 101166479114282) (lf 11879587985)) (node (lf 35737416622125) (lf 1026926280371077174) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 137998105378828) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231))) (node (node (lf 14564139145) (lf 136354475368544) (lf 7969885257028256448574) (lf 14564139145)) (node (lf 172627486793770) (lf 131948912263226) (lf 172627486793770) (lf 172627486793770)) (node (lf 15034212510) (lf 1130496975964553252) (lf 15034212510) (lf 15034212510)) (node (lf 3457357) (lf 891813890684928012) (lf 3457357) (lf 3457357))) (node (node (lf 12819095703) (lf 136354743943196) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 16644735066) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 1130522266477199422) (lf 16175177933) (lf 16175177933)) (node (lf 900814492802809900) (lf 7010456384819777716246) (lf 900814492802809900) (lf 900814492802809900))))) (node (node (node (node (lf 1138821) (lf 12080701526) (lf 891795196571336726) (lf 1138821)) (node (lf 123708011454621) (lf 94566456180780) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 125359358738518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361578709332567638062) (lf 1130525565817438282) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 80999653353768227677749252) (lf 16644137018) (lf 7305676355290286866468) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 16644472918) (lf 58827831877675) (lf 58827831877675)) (node (lf 112163810721930) (lf 16846028880) (lf 112163810721930) (lf 112163810721930)) (node (lf 17249018097) (lf 7305631303900850290696) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295408787) (lf 16644735115) (lf 101166881767472) (lf 14295408787)) (node (lf 12148170915) (lf 1008906380545622070) (lf 12148170915) (lf 12148170915)) (node (lf 990910679573217428) (lf 1130494776001740822) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3309863) (lf 999873891047030792) (lf 3309863) (lf 3309863))) (node (node (lf 86871888846986) (lf 126452293746699) (lf 8191291225207982391364) (lf 86871888846986)) (node (lf 69823216705583) (lf 1008911876090445888) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345375905) (lf 1130525563401519142) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457387) (lf 6125012668180596998164) (lf 3457387) (lf 3457387)))) (node (node (node (lf 872488965) (lf 16644472843) (lf 8781397861293667696666) (lf 872488965)) (node (lf 15235113123) (lf 1035922479409578028) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 123153758814298) (lf 126457193447558) (lf 126457193447558)) (node (lf 141303419363537) (lf 5534653800828964536328) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 647175) (lf 125357211607104) (lf 999900283486847014) (lf 647175)) (node (lf 1351106279510458404) (lf 15302295678) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 1130512367248523272) (lf 114912724033677) (lf 114912724033677)) (node (lf 3318163) (lf 828755799051681800) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 9329164374) (lf 1071961177267748926) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 105559156588602) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 1130496975293464602) (lf 136904298930377) (lf 136904298930377)) (node (lf 3424567) (lf 828747003226963980) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230797) (lf 136351522717724) (lf 8781650087062056714310) (lf 121506572230797)) (node (lf 106115691421881) (lf 136352327778368) (lf 106115691421881) (lf 106115691421881)) (node (lf 125909249589412) (lf 138001058758704) (lf 125909249589412) (lf 125909249589412)) (node (lf 3383707) (lf 747678908983590932) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 1008906381418037302) (lf 8781505947684724785178) (lf 13221666949)) (node (lf 125906229436549) (lf 116561118920768) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 136354475262048) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 7231790284410349322248) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 116561655423048) (lf 8781587019075087368230) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 125356539854902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1130496974353940492) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 999900281473581064) (lf 3211535) (lf 3211535))) (node (node (lf 12416376969) (lf 9060728922) (lf 999913478834339920) (lf 12416376969)) (node (lf 16711622839) (lf 112158642372666) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1130500274231050272) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 8781397853597086302220) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 900805693153017884) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1080973869248757832) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 14497022040) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035913683047514123) (lf 7674737328758622568468) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1122437) (lf 5771837451) (lf 7305676353091263610912) (lf 1122437)) (node (lf 12416589991) (lf 1080976072835465292) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 136354877915238) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2105595) (lf 7969669054559328321544) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 1035940071326973963) (lf 7969849217236121141290) (lf 1543675923)) (node (lf 62125695672337) (lf 864791192469504054) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 1130491477332590612) (lf 132505178579089) (lf 132505178579089)) (node (lf 3277083) (lf 7453376393276635529224) (lf 3277083) (lf 3277083))) (node (node (lf 972878684649324680) (lf 126459138850827) (lf 909831585313407038) (lf 972878684649324680)) (node (lf 12953559221) (lf 123153758814266) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1130511269615927332) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 101164465848332) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 136349911695388) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 131956697890928) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 130854635290686) (lf 15906480301) (lf 15906480301)) (node (lf 1008900880973791243) (lf 7305658333195195957270) (lf 1008900880973791243) (lf 1008900880973791243)))))) (node (node (node (node (node (lf 286725) (lf 1080958477897957420) (lf 936849887629803542) (lf 286725)) (node (lf 10625756967207516225552) (lf 1008905284121002028) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 131955623329898) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856929871) (lf 1130525565414785092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 221195) (lf 9328869434) (lf 999900283084193824) (lf 221195)) (node (lf 12416491657) (lf 15302557876) (lf 12416491657) (lf 12416491657)) (node (lf 50033081294923) (lf 16845471756) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 6272586614173472079880) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 112158642372619) (lf 7674737340853250474026) (lf 12013707411)) (node (lf 12953460909) (lf 918834387998048310) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229187940496) (lf 138001058529300) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178785) (lf 8781541966586139164680) (lf 3178785) (lf 3178785))) (node (node (lf 50029725442067) (lf 16644866183) (lf 999903577860980798) (lf 50029725442067)) (node (lf 12684992669) (lf 1080990361923141690) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 1130534359360454692) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490139) (lf 7305793435686459179020) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 123157382692871) (lf 6272613645666841002010) (lf 1204359)) (node (lf 8265006124671624773776) (lf 918828888023990316) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687899719) (lf 131956697071702) (lf 56630687899719) (lf 56630687899719)) (node (lf 16108085478) (lf 1130525566220091472) (lf 16108085478) (lf 16108085478))) (node (node (lf 6346382602072256233604) (lf 900825487919087680) (lf 7969885242734605287460) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 16644472922) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1130485978969063432) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248821441) (lf 828752500516749320) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295474325) (lf 123151745466379) (lf 891809490222497840) (lf 14295474325)) (node (lf 99517816152213) (lf 8855473083357955145782) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1130511268676403222) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 8456585227) (lf 7969903275824812474438) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 1008911878103760960) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9445746397715736690848) (lf 104465013653546) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3285391) (lf 7305604288900155785236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 100059450884107) (lf 8781442897289941483546) (lf 2483134469)) (node (lf 12148056227) (lf 136350985437228) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 126452293746778) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837136) (lf 6493884492663606050824) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1187975) (lf 105560230330379) (lf 855775195645329446) (lf 1187975)) (node (lf 97318390292621) (lf 16644472938) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 137997836943368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3227913) (lf 8781415865796572561416) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 15301959770) (lf 107764488405060) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1080969471201902650) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7674539165976971395084) (lf 3522875) (lf 3522875))) (node (node (lf 8117288054694580748428) (lf 8486322014807327686684) (lf 8781650089261079969866) (lf 8117288054694580748428)) (node (lf 106115557105825) (lf 1080973869248593992) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616103) (lf 1130517867491098672) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539327) (lf 891813891221798932) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 100064887128118) (lf 7674737332057157451802) (lf 319495)) (node (lf 10847144907794593103878) (lf 136352328220736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 131956697071722) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126035161941164210) (lf 8191020976244990836744) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9731940489) (lf 1035937872303685643) (lf 7010555475006696325162) (lf 9731940489)) (node (lf 3154468903) (lf 100064014319670) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 108861046964236) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195157) (lf 7453340364479616499720) (lf 3195157) (lf 3195157))) (node (node (lf 14563942549) (lf 1035951066443415563) (lf 122058139566174) (lf 14563942549)) (node (lf 16711622837) (lf 6040502330) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 1130512368859136032) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162443) (lf 7969759128750899150860) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 136353670201372) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 136353132757068) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 138004682702958) (lf 61030076604459) (lf 61030076604459)) (node (lf 85771236130844) (lf 909808495569223700) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 286731) (lf 12080070667) (lf 7305766419586253045782) (lf 286731)) (node (lf 12953329823) (lf 819749698637578284) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 131955623444592) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 1130522267014070342) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 126453166161978) (lf 7969885240535582031904) (lf 1269899)) (node (lf 96768164659336) (lf 16644735156) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829174300739) (lf 16845668388) (lf 58829174300739) (lf 58829174300739)) (node (lf 1810621) (lf 7231817306008113594376) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 14228185178) (lf 8781587021274110623786) (lf 14161207443)) (node (lf 132503030833297) (lf 136351656362038) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 1130514567077117972) (lf 14295916739) (lf 14295916739)) (node (lf 3178789) (lf 909801898499457032) (lf 3178789) (lf 3178789))) (node (node (lf 85231410240267290920763402) (lf 126450951569419) (lf 7674737355146901635140) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 131949851967546) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025179297) (lf 138001058676774) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375457) (lf 8781541968785162420236) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 126455917625355) (lf 7305631313796454940698) (lf 1335435)) (node (lf 2886000675) (lf 125358554054700) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 131949851967574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974385) (lf 14899019870) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 105558888153099) (lf 7305676356389798494246) (lf 7527046286980775231620)) (node (lf 94569476931722) (lf 123157382774880) (lf 94569476931722) (lf 94569476931722)) (node (lf 1495237412451287052) (lf 1130494775062216712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3195139) (lf 7231871349203642138632) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 7114244107) (lf 882809992917844030) (lf 99516339626117)) (node (lf 828761849185206420) (lf 100064014712886) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348809) (lf 1130525562327777302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3506477) (lf 6272568601973985820684) (lf 3506477) (lf 3506477))) (node (node (lf 1279038238836817932) (lf 131950724497520) (lf 8191291226307494019142) (lf 1279038238836817932)) (node (lf 12886466718) (lf 125357211500608) (lf 12886466718) (lf 12886466718)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 828750302298767380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 900819990092513334) (lf 936849887898239002) (lf 10000343173)) (node (lf 12148121765) (lf 1008906384169500726) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 16644030554) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153054011731607728) (lf 7969624018563054534664) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 86871083401350) (lf 1080969473014235200) (lf 7674737338654227218470) (lf 86871083401350)) (node (lf 103915728511117) (lf 864791188308705334) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1130485979237498892) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 7969786148149640167432) (lf 3178765) (lf 3178765))) (node (node (lf 10805764245) (lf 7114276871) (lf 999907981276201030) (lf 10805764245)) (node (lf 106115288719541) (lf 109957203165242) (lf 106115288719541) (lf 106115288719541)) (node (lf 190221619118106) (lf 122056126218266) (lf 190221619118106) (lf 190221619118106)) (node (lf 3350935) (lf 828750301761896460) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 918820090991296540) (lf 999917871512141912) (lf 8117414157133615890572)) (node (lf 9445602264933595545776) (lf 109959619231816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 1130534360165761072) (lf 127008828350631) (lf 127008828350631)) (node (lf 98966515712011) (lf 1071957876316946452) (lf 98966515712011) (lf 98966515712011)))) (node (node (node (lf 1368199) (lf 105557411708935) (lf 8781559990880253329434) (lf 1368199)) (node (lf 12282290339) (lf 1008916279774150728) (lf 12282290339) (lf 12282290339)) (node (lf 119311039013063) (lf 131956697186416) (lf 119311039013063) (lf 119311039013063)) (node (lf 136356019617974) (lf 6272568599774962565128) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10805715081) (lf 109960491941960) (lf 891813892698193962) (lf 10805715081)) (node (lf 7449468967) (lf 864791189785149494) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 1130517865075179532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227927) (lf 8781505937789120135176) (lf 3227927) (lf 3227927))) (node (node (lf 12416458889) (lf 1080987063388209163) (lf 7674728344649111994430) (lf 12416458889)) (node (lf 16711688377) (lf 123151745499194) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 137999447556128) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293515) (lf 7010555458514021908492) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 85770363420700) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1035940072937799756) (lf 14161633475) (lf 14161633475)) (node (lf 199018785882154) (lf 1130514569895690302) (lf 199018785882154) (lf 199018785882154)) (node (lf 94567328596012) (lf 999880488116797460) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 548899) (lf 109963242962955) (lf 7674737329858134196246) (lf 548899)) (node (lf 12953329821) (lf 94564040261676) (lf 12953329821) (lf 12953329821)) (node (lf 7822338331541218279556) (lf 7114276950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438291535) (lf 1130517869235929162) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 24740957921293) (lf 9329000506) (lf 7305658340891777351716) (lf 24740957921293)) (node (lf 1400875) (lf 126455917625430) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 2056376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 210015244632126) (lf 8191047997842755108872) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1220629) (lf 131955623329803) (lf 936849889374634032) (lf 1220629)) (node (lf 132504104607889) (lf 100064014581814) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 1130488178931875862) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211559) (lf 8191327221019652587528) (lf 3211559) (lf 3211559))) (node (node (lf 87421711769747) (lf 136354877718539) (lf 7674755369545411149892) (lf 87421711769747)) (node (lf 69823350956063) (lf 918839885556187200) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890896033) (lf 1130514568285077542) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342697) (lf 5682272796012252938260) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597603) (lf 131953475846155) (lf 7305649328194964455450) (lf 1597603)) (node (lf 15235063971) (lf 1026943871886295084) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 123152416637018) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454063665) (lf 15972810856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385041) (lf 1008911878707740736) (lf 8781442903887011250214) (lf 385041)) (node (lf 26941055131661) (lf 126459139489894) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1130507969201946632) (lf 112713566560397) (lf 112713566560397)) (node (lf 3260675) (lf 8191102041038283653128) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957683957892) (lf 16644137046) (lf 972881985465417790) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 918839882200645690) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 1130493676758532122) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 6125012663782550487052) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 8855211860285916020764) (lf 972886378143219782) (lf 86322065875085)) (node (lf 35738356162593) (lf 1080969471202246720) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 138000118644778) (lf 125909316706469) (lf 125909316706469)) (node (lf 3219847) (lf 7969714097152671875092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 100064886964278) (lf 7453340374375221149722) (lf 11074117765)) (node (lf 15369281669) (lf 123157382692922) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874309) (lf 8855473106447699329120) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 5903624711100845686792) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 105561572507659) (lf 8781541983078813581350) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 100061329965110) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 1130491476795719692) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 909828288926007304) (lf 3293453) (lf 3293453))) (node (node (lf 10805764233) (lf 131948912263179) (lf 999910180299456586) (lf 10805764233)) (node (lf 12953526455) (lf 1008918473160097850) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 1130493677161185312) (lf 15101304989) (lf 15101304989)) (node (lf 3522881) (lf 7969714092754625363980) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 85770363158556) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 1035937872572366920) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846534) (lf 138001998348358) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 85771235835932) (lf 7969876226739257507860) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 9740205138888510980100) (lf 112155286781963) (lf 8781650062872800903194) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 1080973873812209736) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 126452293779558) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153058410315055288) (lf 7305586267904576503816) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14027071633) (lf 1008918473160097803) (lf 7305766430581369323562) (lf 14027071633)) (node (lf 62126769446959) (lf 8486367065097252634678) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579145) (lf 1130534357749841932) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162395) (lf 7969876220142187741192) (lf 3162395) (lf 3162395))) (node (node (lf 828750302433935496) (lf 123154363039840) (lf 8191246185913173721150) (lf 828750302433935496)) (node (lf 172627486793754) (lf 16643735610) (lf 172627486793754) (lf 172627486793754)) (node (lf 15034212510) (lf 1130500274499485732) (lf 15034212510) (lf 15034212510)) (node (lf 3490125) (lf 909828289194442764) (lf 3490125) (lf 3490125))) (node (node (lf 14966579351) (lf 1035913683316555804) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 125359359688800) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175177901) (lf 122058542137406) (lf 16175177901) (lf 16175177901)) (node (lf 94563771711499) (lf 7305604289999667413014) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 1204357) (lf 12080300043) (lf 8781541974282720559126) (lf 1204357)) (node (lf 12953329809) (lf 7379562415175108132908) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167501956) (lf 1035951066443415638) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 110621361578709332299202606) (lf 138002266128458) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81000833945388945089052676) (lf 9060728890) (lf 7010555471708161441828) (lf 81000833945388945089052676)) (node (lf 32438747488291) (lf 123157382692954) (lf 32438747488291) (lf 32438747488291)) (node (lf 13691871370) (lf 16846143582) (lf 13691871370) (lf 13691871370)) (node (lf 17249018081) (lf 8191075019440519381000) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516339626131) (lf 14228111371) (lf 1071957878195994672) (lf 99516339626131)) (node (lf 12148170899) (lf 1035953270835429430) (lf 12148170899) (lf 12148170899)) (node (lf 972894631594852500) (lf 1130496975025029142) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326247) (lf 8781650052977196253192) (lf 3326247) (lf 3326247))) (node (node (lf 85772310036618) (lf 126453166358630) (lf 936856481612562500) (lf 85772310036618)) (node (lf 69823216705567) (lf 105560230543424) (lf 69823216705567) (lf 69823216705567)) (node (lf 9445746397716005191888) (lf 137999850209318) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506539) (lf 6272586620770541846548) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409359877) (lf 16644472971) (lf 828755800259641370) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 8855473077860397006892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 16644866138) (lf 1646665) (lf 1646665)) (node (lf 141303419363505) (lf 5682227753418909384712) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 385055) (lf 1035933476472012864) (lf 101166210678822) (lf 385055)) (node (lf 1351106279510458380) (lf 126455917658214) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510062301325) (lf 1130514566271811592) (lf 121510062301325) (lf 121510062301325)) (node (lf 3350935) (lf 7010528434717234380808) (lf 3350935) (lf 3350935))) (node (node (lf 10256777031044682629126) (lf 123154362794074) (lf 891820490707484740) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 1008911876090232890) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 1130500273828397082) (lf 15101272265) (lf 15101272265)) (node (lf 3359035) (lf 7010456379322219577356) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 819740897981153308) (lf 1071965570348154950) (lf 88521223348365)) (node (lf 106115691389105) (lf 125358554284104) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062975421309026468) (lf 1130507971886301232) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408255) (lf 828755799856988180) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 125356540518454) (lf 7305793443383040573466) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 105565196566592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 126459138883686) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056371) (lf 7305577260705321746440) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 109960223178824) (lf 972868785957175334) (lf 5435957257)) (node (lf 3288719403) (lf 1035927976698921014) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1130500272888872972) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 101164197412872) (lf 3244303) (lf 3244303))) (node (node (lf 14563860617) (lf 8456454155) (lf 114361558171728) (lf 14563860617)) (node (lf 16711622839) (lf 15302557754) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 138001058627616) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 828755799320117260) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 900805693421453340) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 109959619362888) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 138003206307928) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 85771235967004) (lf 7969885233938512265236) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1187977) (lf 9328836666) (lf 8781415878990712094752) (lf 1187977)) (node (lf 11879637129) (lf 136353133527116) (lf 11879637129) (lf 11879637129)) (node (lf 972888033719779464) (lf 136355548889194) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056429) (lf 8191029983444245594120) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 1035940073810214988) (lf 8191210146121038413866) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 900819989488533558) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353737) (lf 1130493676355878932) (lf 132506252353737) (lf 132506252353737)) (node (lf 3375389) (lf 7674737322161552801800) (lf 3375389) (lf 3375389))) (node (node (lf 972878685320429704) (lf 126459139154022) (lf 936853183077679166) (lf 972878685320429704)) (node (lf 12953559213) (lf 15301689402) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 1130512369127571492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 1071957875780075532) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 85770363551772) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 16644866260) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080994217999302828) (lf 1130534361105285182) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1008900883859898412) (lf 7010528442413815775254) (lf 1008900883859898412) (lf 1008900883859898412)))))) (node (node (node (node (node (lf 548869) (lf 136350985707564) (lf 999900282413105174) (lf 548869)) (node (lf 10805829789) (lf 136351522848812) (lf 10805829789) (lf 10805829789)) (node (lf 117111478853765) (lf 16644735082) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856929839) (lf 1130534361507938372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 352267) (lf 123154631229498) (lf 101165808025632) (lf 352267)) (node (lf 12416589961) (lf 126458065748070) (lf 12416589961) (lf 12416589961)) (node (lf 58829174317131) (lf 16845553686) (lf 58829174317131) (lf 58829174317131)) (node (lf 2105533) (lf 6493947543058389352456) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 112159515197516) (lf 891806191687614506) (lf 14161191059)) (node (lf 11879686289) (lf 116560447389750) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823225868432) (lf 1130507970007253012) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3211553) (lf 7674755336560062316552) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 16644866187) (lf 8781650082664010203198) (lf 50031738724379)) (node (lf 864795044384964764) (lf 126452293746746) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025212121) (lf 1130496976098770982) (lf 123710025212121) (lf 123710025212121)) (node (lf 3539291) (lf 7453376395475658784780) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335431) (lf 123157382692875) (lf 828750302701420570) (lf 1335431)) (node (lf 1335331) (lf 8265060173910305767468) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 15301853270) (lf 56630687883331) (lf 56630687883331)) (node (lf 1966319) (lf 138002668781648) (lf 1966319) (lf 1966319))) (node (node (lf 7526974222789667537028) (lf 918839882200645643) (lf 891802893152731172) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 12080627802) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1130488177992351752) (lf 44535388921869) (lf 44535388921869)) (node (lf 1157561459784024256) (lf 7453223270889304653832) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12147925125) (lf 123154631229526) (lf 8781541988576371720240) (lf 12147925125)) (node (lf 103915996881045) (lf 1035927978309894198) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1130512368188047382) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375405) (lf 7969660049559096819724) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 9329164394) (lf 909835983359918150) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 125357211336768) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9445746396616225063072) (lf 1130507971483648042) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309935) (lf 7969687075554907602964) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 100064886734902) (lf 855785094605422618) (lf 2483200005)) (node (lf 15369281699) (lf 94566456573996) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852103) (lf 131948912394330) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153054011731837104) (lf 828739306377019400) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302673) (lf 105562445267008) (lf 8781505954281794551846) (lf 1302673)) (node (lf 95119232770189) (lf 12080627818) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3260681) (lf 828759097586614280) (lf 3260681) (lf 3260681))) (node (node (lf 12282224791) (lf 126452897726554) (lf 909835988728627270) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 136352327270458) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 190221820584010) (lf 1130514567479771162) (lf 190221820584010) (lf 190221820584010)) (node (lf 3211583) (lf 7969687071156861091852) (lf 3211583) (lf 3211583))) (node (node (lf 8117414157133615939732) (lf 819740901202378780) (lf 1071967769371410506) (lf 8117414157133615939732)) (node (lf 106115288670369) (lf 109959619199048) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 1130522265537675312) (lf 57731273252903) (lf 57731273252903)) (node (lf 9060401163) (lf 936849887495585812) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 581639) (lf 136351656796214) (lf 8191246166121964421146) (lf 581639)) (node (lf 10847144912192639614982) (lf 918844287226576968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 16644866154) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712130791) (lf 666607518621007880) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 136352864723016) (lf 7305703380186586021930) (lf 10805715085)) (node (lf 4228243499) (lf 7379562420672666271798) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 1130512367516958732) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227925) (lf 7674701293364533772296) (lf 3227925) (lf 3227925))) (node (node (lf 12416360585) (lf 1035951068926492768) (lf 1071978769453793374) (lf 12416360585)) (node (lf 16711622837) (lf 123151745466426) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 1130514567882424352) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195211) (lf 8191120057635816423436) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 136349911531548) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 112158642487372) (lf 13624729795) (lf 13624729795)) (node (lf 199018987479114) (lf 1130511271360757822) (lf 199018987479114) (lf 199018987479114)) (node (lf 98967589584907) (lf 7969930269934786052116) (lf 98967589584907) (lf 98967589584907))))) (node (node (node (node (lf 548875) (lf 12080734266) (lf 7969849206241004863510) (lf 548875)) (node (lf 15100813471) (lf 864785690750566444) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311429) (lf 16644735102) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 1130525565549002822) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 7114014727) (lf 8191246169420499304480) (lf 1400971)) (node (lf 101166211170440) (lf 14228553854) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979639883) (lf 16845684774) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153058959399813308) (lf 7305604282303086018568) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 12013756563) (lf 14227816459) (lf 972870984980430890) (lf 12013756563)) (node (lf 12953460881) (lf 100064014549046) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1130517865612050452) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 7969930263337716285448) (lf 3195173) (lf 3195173))) (node (node (lf 85232590831888008332066826) (lf 126453166194790) (lf 7969885260326791331908) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 16644030522) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490641) (lf 1130507971215212582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408225) (lf 909804097522712588) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 126455917928550) (lf 7969714100451206758426) (lf 1597579)) (node (lf 11208532131) (lf 136353670332460) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 16644030550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913489) (lf 138003608305758) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139275) (lf 105562445103168) (lf 7453250308979743342630) (lf 139275)) (node (lf 11476942986) (lf 1080987067951743072) (lf 11476942986) (lf 11476942986)) (node (lf 114912724082885) (lf 1130496974085505032) (lf 114912724082885) (lf 114912724082885)) (node (lf 3219847) (lf 7305658325498614562824) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 9329000534) (lf 891817192172601406) (lf 117108525670533)) (node (lf 846776247694688404) (lf 1080963974583681078) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622493385) (lf 137998776467478) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522861) (lf 828744804203675660) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397525) (lf 16644137086) (lf 936857581124190278) (lf 88521223397525)) (node (lf 105565935550622) (lf 1035933474525855808) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007363) (lf 1130517867088445482) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 7010483405318030360596) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 918834388870463542) (lf 999900282681540634) (lf 11074084997)) (node (lf 15369347237) (lf 125356540854326) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 125359358820448) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153054011597390000) (lf 8190984947447971807240) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1187857) (lf 136352327852096) (lf 7969885243834116915238) (lf 1187857)) (node (lf 103915460010125) (lf 900819985864540214) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 84671790792716) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 855785093397463048) (lf 3195149) (lf 3195149))) (node (node (lf 10134659209) (lf 9060565082) (lf 108864000032838) (lf 10134659209)) (node (lf 12416639157) (lf 125357747929146) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 1130525562596212762) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375425) (lf 7010483400919983849484) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 85767947239452) (lf 1071975465952804952) (lf 1302559)) (node (lf 9445602264933595545760) (lf 1008916276150272072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 12752191550) (lf 135805726941351) (lf 135805726941351)) (node (lf 819740903416971292) (lf 7305766418486741418004) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1630343) (lf 105557411708939) (lf 936833391868379162) (lf 1630343)) (node (lf 15503515811) (lf 125357748813896) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 16644866174) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905775325369) (lf 828744803935240200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456905) (lf 112155958018059) (lf 909828291207708714) (lf 11879456905)) (node (lf 7449600047) (lf 864791190053584950) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298487312) (lf 122055186694156) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3277079) (lf 7305793433487435923464) (lf 3277079) (lf 3277079))) (node (node (lf 14563942537) (lf 1080987065200279648) (lf 882809987549134910) (lf 14563942537)) (node (lf 2039993) (lf 126450683035706) (lf 2039993) (lf 2039993)) (node (lf 105785658223678075989245982) (lf 1130534359092019232) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342667) (lf 7305703363693911605260) (lf 3342667) (lf 3342667))) (node (node (lf 12819095707) (lf 1035953269090598940) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1080976069211586636) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 114361960628286) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 864785690750451723) (lf 1071938082557460500) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112162266251275) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 1035922479140782124) (lf 15100813469) (lf 15100813469)) (node (lf 8412634141899923931268) (lf 16643735638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438291503) (lf 1130522267282505802) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42333143932933) (lf 131948912001035) (lf 828755800930730020) (lf 42333143932933)) (node (lf 32438747504683) (lf 12080463958) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385855918090) (lf 16845881406) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 210015244501054) (lf 693629116385280008) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1243008891726479364) (lf 16644735111) (lf 972878686393663536) (lf 1243008891726479364)) (node (lf 1080969475564863632) (lf 1026943872557383734) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510330671253) (lf 1130491477466808342) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227943) (lf 972852293282758664) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 136354878021734) (lf 909834883848290372) (lf 711654513434574986)) (node (lf 34638576148527) (lf 116561118478400) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441489) (lf 1130517866820010022) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359083) (lf 7305586274501646270484) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 131953476067440) (lf 7010510430214329516058) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 125355869159468) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1080987063388209242) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1657386792662138960) (lf 138004682096744) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 385035) (lf 1008911876090232843) (lf 855785095410728998) (lf 385035)) (node (lf 24741897609229) (lf 15302295658) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1130511267736879112) (lf 121510062301381) (lf 121510062301381)) (node (lf 3285391) (lf 8781397851398063046664) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 9060728918) (lf 999903583229689918) (lf 1237015)) (node (lf 170428463505446) (lf 116561117970490) (lf 170428463505446) (lf 170428463505446)) (node (lf 14564368585) (lf 1130494776270176282) (lf 14564368585) (lf 14564368585)) (node (lf 3309873) (lf 6272586616372495335436) (lf 3309873) (lf 3309873))) (node (node (lf 103914386186389) (lf 1116987276057215004) (lf 8781623065464292442182) (lf 103914386186389)) (node (lf 175926223028272) (lf 105561572851776) (lf 175926223028272) (lf 175926223028272)) (node (lf 129757741859012) (lf 130853293113386) (lf 129757741859012) (lf 129757741859012)) (node (lf 3416479) (lf 720657311219318804) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 100064886997046) (lf 8191210137324945391642) (lf 13221601413)) (node (lf 125906229502117) (lf 12080463930) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1035951068054077536) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 6124985639985762959368) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 105562445430848) (lf 909818391173873702) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 100061598400566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 1130493675819008012) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 936849886690279432) (lf 3326221) (lf 3326221))) (node (node (lf 12416458903) (lf 131950724382810) (lf 111063023288394) (lf 12416458903)) (node (lf 136902151184567) (lf 1035940071326974010) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 1130494776672829472) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7010501415318493364236) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 864776896402423836) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8855473093253559795784) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 138002266783818) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1008892087766876188) (lf 882786897804951572) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 9740205138888510980100) (lf 112159514787898) (lf 828755800662294560) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 136352865091656) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013001) (lf 1117024664419172454) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905708208312) (lf 7453160220494521352200) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 7453340383171314171946) (lf 14027202705)) (node (lf 35737416605713) (lf 864791191127326774) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 1130485979774369812) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195163) (lf 8191237149027105013768) (lf 3195163) (lf 3195163))) (node (node (lf 972865490509791368) (lf 123153758814219) (lf 891817186803892286) (lf 972865490509791368)) (node (lf 1414164371814563866) (lf 8456454202) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15034212510) (lf 138001058660388) (lf 15034212510) (lf 15034212510)) (node (lf 3539277) (lf 936849886958714892) (lf 3539277) (lf 3539277))) (node (node (lf 14966841503) (lf 8855473069064303984668) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 136354475966560) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676941) (lf 1130525565012131902) (lf 15906676941) (lf 15906676941)) (node (lf 94567328825388) (lf 8191048005539336503318) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 1335429) (lf 12080734294) (lf 972859989864153110) (lf 1335429)) (node (lf 15100813457) (lf 864785692495446060) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1080987063388209238) (lf 1630279) (lf 1630279)) (node (lf 110621361574202983892762670) (lf 1130534361910591562) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000834017446539126980612) (lf 8456192011) (lf 936849888569327652) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 15302295642) (lf 58827831894059) (lf 58827831894059)) (node (lf 112163810721930) (lf 16846274670) (lf 112163810721930) (lf 112163810721930)) (node (lf 17249018049) (lf 720650714149552136) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670547) (lf 9060434006) (lf 7305766433879904206896) (lf 117108525670547)) (node (lf 12282388643) (lf 1080989267109216310) (lf 12282388643) (lf 12282388643)) (node (lf 990909030104334484) (lf 1130500273559961622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 86871821664394) (lf 131948912394247) (lf 8191327254005001420868) (lf 86871821664394)) (node (lf 69823216672815) (lf 1080969471202115648) (lf 69823216672815) (lf 69823216672815)) (node (lf 8302034753247350751392) (lf 1130534359494672422) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3539307) (lf 828747003763834900) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483101701) (lf 12080701566) (lf 7010528444612839030810) (lf 2483101701)) (node (lf 1351717) (lf 1117019162968637484) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 15301853274) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507191877809) (lf 5903588682303826657288) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647215) (lf 1035933474257109003) (lf 1071957877524906022) (lf 647215)) (node (lf 1351104630041640972) (lf 1080990366486626406) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 1130517864806744072) (lf 130306155323533) (lf 130306155323533)) (node (lf 3482023) (lf 7305676339897124077576) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044239291965446) (lf 123151745499147) (lf 936856486981271620) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 125357210992698) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 138001058578458) (lf 16711950553) (lf 16711950553)) (node (lf 3391803) (lf 7231817308207136849932) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638221) (lf 7084369465202851627036) (lf 936859780147445834) (lf 103914654638221)) (node (lf 106115691389089) (lf 136353670561864) (lf 106115691389089) (lf 106115691389089)) (node (lf 129757741613220) (lf 1130511270421233712) (lf 129757741613220) (lf 129757741613220)) (node (lf 3441023) (lf 765693307493105684) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 7674728324857902694426) (lf 1105927)) (node (lf 1368103) (lf 1008911881727639616) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1080990369707851878) (lf 57730333810761) (lf 57730333810761)) (node (lf 1859795) (lf 7453151213295266594824) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1008916276754251848) (lf 999890383721447462) (lf 3288604689)) (node (lf 3288719399) (lf 100062672142390) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 138001058463756) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 1071957875511640072) (lf 3260687) (lf 3260687))) (node (node (lf 14564139159) (lf 9329164378) (lf 1071971072872398928) (lf 14564139159)) (node (lf 12953526453) (lf 14227947578) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 1130507970812559392) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 7010528436916257636364) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 900805695837372444) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1080973870188331080) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 138003608961118) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1080949681804935196) (lf 8191246162823429537812) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1646729) (lf 6040272903) (lf 891813892027105312) (lf 1646729)) (node (lf 12416508041) (lf 14228553814) (lf 12416508041) (lf 12416508041)) (node (lf 972891882211819656) (lf 16644030570) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056413) (lf 8781325793804024987656) (lf 2056413) (lf 2056413))) (node (node (lf 1812127763) (lf 112157300195339) (lf 855777394668585002) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 918834385582129206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178546321) (lf 1130494775867523092) (lf 132505178546321) (lf 132505178546321)) (node (lf 3391773) (lf 7969885227341442498568) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320413320) (lf 15301689355) (lf 8191327250706466537534) (lf 972878685320413320)) (node (lf 12953559197) (lf 16644866106) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018337) (lf 1130514568150859812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359067) (lf 7453340366678639755276) (lf 3359067) (lf 3359067))) (node (node (lf 10625612834976808796176) (lf 1080949680932519964) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182403) (lf 126458065141862) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999)) (node (lf 125355869429804) (lf 7453250300183650320406) (lf 125355869429804) (lf 125355869429804)))))))
set_option maxRecDepth 524288 in
private def p40333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb62f28dd6a5bb1b3c3da8732a57b024406640b1816209dc058808b256e327c340867b25ba073c0fb81f303de07a41ea83ab066609e469092bd1b754bae97280c0a57b4b3c95e52e1a5c20302974c7af0dd92ec65dc8bb50c1a2ec2973c67d0cf6191a972c6ed25c71ebc36e52bd9966018c17180db1a7e4af407f92e18dbe4b7e11a813aa5bb490c04592db80da033296cc6e106024b5e35d8736a5ab4b546a781e11a294b560ec81dd1a594b4e003842a80130b8c17e925b0e62002403180670d563474693871f242e0a94968c5e51a514b3e04280871a754b3607180db197d02c6045806d01620ec419c92cba4860332964cd3d03b2347a963d2c71aed06f604581bd24994b1e1598da2a58b1d9c24a52c38f661ba2058c6810cfa022c95b82d3193e031c0e781f703e607bc0f48d83010e0ba40588d751a3234d46aa8d8101be137c93f92c1811606840d180a500a633f2058cc9f01164adc6c182e9010e07a40f981f7039e02c46ad8d1f1b92137c95d92c1196149fe031927ea58309fc6dd52bb80c600fc06c925580e61bd606086b7a4aa1b02058cc9f01164adc35b8d8304560ba404381e903de07cc0fb81cf0d0219f4169806d0cb2194415980b10dea0ce41d5827307660bf42ea8731242e1aac38f82a50bca34a403192b88deb4aec058c08b0162037c07186f51ad249bc6b352bf8a52050295dc2e9010e4aec39886ab0db24af66908ddf00c6137c06052bb85d2022c17f86331a42376403186f524de375a6c1c1e903de07cc0fb81cf1b4234ec68e8db31ab20b8c042806309be037c06086d90d561cc46d182e306720eac1d98303146718c46da46fb8f4a1bea37ac2e9010e13642f28a33054a1c8435786db0182037c69985451ad51ade018927b006a007c340867d01164adc1698c9f0cf609b413783ab248a0ec41d980a9014a073c0fb81f303d2128c0d084a107aa09fc32386b70dea347c68c8d151a5234b415985e50a8a28ca37ac0632572179437a8a471486182451d46f58bca136437a82b31a6a36046c185450c62311a37acd5b1a7a32c46e480d90de91ade35b8d1ca4871a0433d80c701ce490a6bdcd7b195611146be52b985d2021c6e18d7f1ace386c15980df09be496a35bcd591b4234ec6d98dad01be0b8c04280ff09be151435b52b7846e0aba95ac467082d4ace1158087097612c47038e1f00920f6c00b52b18b8210c2957c3bd255b0ce41d552ab86660ecc94f52a9860a0eb2953c2df00ca030492d86dd07661acc1d587170666098a952c3b306660eaa932d25324b638a49259264a54706c494252a180e600f4689529f85fa4834131529d8f661c4a94dc7b50ded4a66340867d05ae0b6c94bc08f25254a5616d929384620aba948c1e90ae2086c1d6528f8f661d62946c4cf00ce077406086d90dba1aac35987790eba13ac2af8428a5171ed436d46b7831e1bdc37d86af0d6e1b6c3b580c10016124a944c1e907820eb237ac0ff00c6021c93e80c1052e0a645c5818d16e21bd42b086ab0e0a080293ec0ff00c649f23e8c6810cfe022c04681c90fba0a6c3e8528783fe030492a8704a50b02340cd524fa49e06940458cf4a48f1974328806b00da0d1c92352838d561b04039528183d20efc1d6527f81fe030493ec6d90db61b7435586af0d661c1437b86ed0402063c2af813ca4f707bc91f527984c649de37787a50e3149d609d80730dd21ecc360527386b20d1a938c08f055549be258849ca4db1bc4116826324d71aec38d47998f7a1edc3cc52698e36499e06086bb0dc149968f58e32a4c70cec1df83aaa4bb023492e5261845a098a92fc5791c654976084819ea4b70bf492cc0c124af1cc492ac7b30db1494e07182fd0e621aac36c80c1099a133c924525187c216da927c1a1034606946898cf5249b014c052524b89b6135c924ce13242e387a923c0cb0761491606383b08f570d6c33946bf8d7e1eaa921c3d5075949061299214a47f02340cf523d8cb219442eb523b8cfa19ec18892398c56191a91bc401246b155c28c501da03a3fec2e2901aa4670c64195523183ee0eb2917c69b0ce548b634d86708e9f0d7433b47398e9e1eec39c522b86ce0caa914c213024a071a913c4e10c89489603f847e8eff1dfc3dd86fca447043c33247438f0a1e4c3a152218f761dfa18ac31501991ee62ab85f7081613023d4c7b90f761ea290fc5b7243b1a2428c521b803a00cc20a521987ce126a90bc09107ce128290ac35f06f60ca2908d2111e1e112477f52138d3a19e2908d20b1e26113477e520f85fe483638987b30e61482e22f84471e0548263af82358f4a1bba119c233046a1992903c06f086548162a984c6a4071a7c33c52018cce19da277c4cd09dd47fe8f591f0a3fb154c26551fb818a032c11251f98a7619e21e2c3c501e60c5a8fbc7b30ef1126e048849aa3eb166c2ca868ea3e7142c0638574a3e332f42a28cc2a3df094c2df51e781220f848f351ed80de119c1ef8434a3d707ac2c88574a3d301a42378434a3cf12bc24d51e588de10ca12dc46f0a15092e12d824b006d478e2ad868ea3c3154c34751df891615328eec7bb0f71476e32a91d98d3a0d7429f8674833304440cc51d78a1a143c01b46078c0a181c060518787160dca861d18722ea172486151d5846e09ca8e9c55f0a8d2fa627284e917d1) (ReplayFast.packedGroup 6 0x28ec5208a3d05421794308864b24de36546a38189030e4a9c4d980df01b64cc48ff8d668d770a2404380b1260e194432c85df03e6497464f804905c64a644fa8a3f24c60ad406a86baa4c7021c66c8cd119aa02bc06f81d124d128fe26984df09ba4cac6738e0b1c1e024424e82b50aea13e451e49f58092327c51f89f509a6137c26e8e0b23d6383a51fc0db01aa055465049f5a5320a2405886510cb2177c0f9925d0092327c96b9263260e07cc92e82e30cf619448f589e9056a056433a8a3e93d3021c66c8cd119e24c8c05746bb85c628c450b8a3b1482180c97f428981624c1c32886590bbe07cc92e8c9f00920b8c99c82891b0e36ac65784dd01b64c7c66d803b0d76112c22784451b5e36c46d491e71b5a056466d8d3b259e1a0433f81c91ab2069499e89f5091627a299ec1d1034a4cee060809d264f1b643d986cca63f4c9c99c80b1051232bc6d5808b263e112c2228daf1b5203ac25d805701514c9e99c80b1051232bc6d5929901164c7c22593271b5d0a2604782ab05124a6299cc1f30d0219ec1d683b1067605541ea53378116012c05253358c0627e2999cb870c062e0a4fbcc43170a061c4fb53318d0219fc0aa932f829e071a996c6810cfe012c02681ca8d7700ec35d807704ca1b0400a86ab0eb210aa51eca3b1482180c51e532b89b2137470453298d66062499046bd8ec6030435e86e28d771c4c38d86ab0d761b043b092d2a63f02c4144808b260e194432c85df03e6497464f8049263e4c9e075932583e601ac06653238e2e077435993218dba030298fc67d0cf6192c98f4289811607cc15583b1058e0cec144531fa59a0b8c9678d3b1b5636bc65784dd0c66310c5c28189263b030436c86dd0d561acc360875d25a74b4c03b531b818210ac36e93198f5e1d7297fc1f324ba0eb41d883b306660c0c39886ab0db21c4c060826925fd4c5619d828aa5af021c98386510cb2177c171867d0cf6192c2bc92d7015e1c4c38b86ab0d661cc436e930d0c66382c6a48e2509ba0774060530d98e22e1414d82fea5af021c1718d971a6e366c269863303ba31c45c280c105361b8496b82fea60f01940338d92a5ff062469b52cb84ca02ee11382ae815f08b413240498162327c6c480bb259602bc067804903e64c1c6d0931525fe371407081551ab54bfe025822d03e6497469e82ed25fe1c54357930d262f15e46e452ff85da019497f5315996203646ad926305214c3604592c90e421d9c9378dc30bca1514152849705624a4625180a8a4df022c9374049a59602cc05d8c9f0162362417680651a3e01249838da1045a4c3465880d91ab64a8c9488d3d2627098c988c0ff25bf4b7c38c530d8162327c05d8049260e4b2c0678dbb009636246d0822d01164b2417680650d0219f433d86590ca20a1432385d71b9616e416985c50152099438b86b30f464c346e2862f147a1864987c29b17094c362588dc32617179462e40499a3e4b2c06780af0176327c96480b11b120bb432c865103ee07bc0f48dc91a7a356c07f80e101b237146589309050a175c6e585c500914c26340867b0cba19441a383d507550126025808b00ca1a0433e8d750452099438a871b0d5e1aec3568761261200d41eb82af002e0b4c02480a9097636fa984c4a123d2370c6e0930187ba14a421852cb8176022c64f92c90162362417680652596073c0f78d3d010a030436e86b30e2e372c2e28265044e08b498052cb8176022c1d683b106aa491c965530781160aac16383ad07620d5414553058b9210aa981d23f00620aba980c2af1b414a4619992910755088e9518d5a8177327c96480b11b120bb4032929919ba49c46d080bb2602088c1d85301845a0bb403286dd0d661c5c97fc26525f717146e55291877e36ea05dc0b11b124a649388da1045a337464f92c905da019419982630e2e1acc36e80bb0447020c0e781e90182034c6ad40bb844637146c4929924e2368411682ed00ca0ccc13187170d661b7466e80832592197432880bb0182034c6ad929124e54b2626c84dd1b86485c6e0529199ba020c8f58dc909be030406881551961360e2f283dd0a8a126205dc0bb24ba34f40ee81d11b9247ac6ad42239b124a649388da1045a0bb4032833304c61c5c35986dd19ba020c06b84d30182073c05d925d1a7a07746e480650106134c17687170d661b7406b80c1039e15e205dc1cf1a3e4b240e981e1250a356c9488dc88163327c05892991b0602ec0e783ad07620d541388dbb0cf61a041ea81cf00da337c15a92fb04464bf607a80cc844719f433d864b0446292631986311c4d088e51e8a49148502ee64f8d8301624a64938806d017607a494083ad07620cfc1388dbb19be0ecc15a92b909a6137c97d80cd01ea088c2ba8e24a5f7202c401860d100129263068a4881771a0433d80bb07aa0eac1d6833f03ee36ec174808719be0ad406a8ddf1a42137c03180c10db21aac39882ff0c62378205dc2e9010e4a649388277067209fc1d583b1076607dc0f980bb25f64ae466a8ccd19ae4aec65052fb9ab635d465892bb1a3d4ae604382b501aa002205dc0bb09b2137c26e92b925f3485c7074d8381624a649388c9f1b460ce46c183b0a5ef1bb409d52f589a6137c6d791eb1b654bce07c80ff24f634ea978cd45242e351a977c073000604ea96cd2d90181)) (q (ReplayFast.packedGroup 6 0x6729b7c6810cfe02340f79351033648ec96683ad26de024c0e692891b754dbe0f7925d26a21a0432e865126de0c441de83b106560d1c1388ac30c462af49b8c609193d4dbe0f786810cf63374951936da59a0f5291dc1ef24ba197432882f100924b341d883ad24760d1a9b5c39906e906f607381bca6d312ec05446e58dca1ed436153679a7617946a351f1a3e2329a9b2c67b0cfa47ac9b1c64f0c4d4bce50b82f10d0219ec97983ab076207a41ea52f3942e4bcc17886810cba194433d834703e60eb41ea815505214d8632c865126bf176c315535d85ba0b7c6c352f385e20124340867b26b20f540f483b1247709c491d8622a57f018c6d98dab25e6078495f5359875609c4315535780c64d6c16e8a4126ae383c66193591c5d4d6e0318caf1b6a36ac9acc45100f14d5e26d84d719764d2470452ff89b6135c97f535583e60cec1d8535381ca4cda9a8c10324f5493606380c924994d3e9a793511996068c66853518352069467c534f99f634cc0d38cd4a69b037c66a5263a4c634540e88d16a69704ec07f80fb19f14c8e3d9871e98eb4c8c63a8cdaa6934a649a3c03b00e54d166d692171b554a9e04782ab055e0ac411392a6a687127494c84a3268300ec04e533f80ca498413485c91b554ce63d78716a653036c06a8ca0a6470ae415a8d72a63f1c2498ac7af0d894c3e0328a3ea61b020404280871a6e361c0f79302a617136426e92ff9b2a485c6c952e780c603049728140a58b03e407f92c4a5c714a492cc5791b35012602480b1142e496296bc0e301811cf63dd873ca59b0eb41aa83b0a58b49ec69b52998122485c24e8ce70962382a948c0df01b632a25d7cbaf176218245db4a1786d2285a931c1d303b234ca92cc2432611483e2928c1498eb0acc66b4b29965a2ca43048b22947f00f40394a1786b20eaa121c65d0ca207a4940834707610126058824300910a266ca85c91c11012614480b10092285c51f8d9498e31ed43674a41a4b20bfa51fc0b1193e485c51ecd930b86367250bcc9f051201242e28a17242e387250bcc9f136717242e28e108d670ccc93046af9a6e351c2e492171a8901260f9925d051202c464f80491a6e17146a846ab81be038c6ab91eb1b2d01260f980490af2327217dc5791c4901261448c9f0092179433e867b0a8a31243048647188d01260f9925d259e0a2464f804905c602c46c38d3b00ca17246d592170af226cc6d68db309b207742a280c10db21b6c36e86ab0d5e1acc39886f70ece1c5c17d8a1704c60ccc1d583b3060628c630486011891285e15885c91b56485c6d684d90cfa19ec00880150452063c24c84931ae60684300860d0132312c4af8cdb0c9627d607589e980aa029217dc06509b20b8c06086db0d5e1d9c36c86ab0e624a9c17f80150c021262144c1f324ba327c02482e301620a2490b857905f6090c6c38db31a7636b426f86bb811226cc03281f30af236cc0ee86bb0182496c36e83b30d660eac38b833304d126ce06f80db1ab2055465746bb83e615e46d981dd0112019492e82b10d76030406780db01aa32bc66d899fa6624cda35dc0650dba1acc38b82690acb0ccc1d8424383e6023c15582af0762090c98a42fb83e60a242bc925d193e012417180b105f615942f2894d1a6e1aec6cd494d810e019411680af054a1c543d1c7b50e411aee64f80b100920a240f982fb0aca179432c86510a8a175c6204565810e07cc2bc921724ba351c6ca8e1b03ba08b426f92a701be036c6b3815519790bee0438579242e497417182b105660ad435d86330c620be417d85651a8e365470d81dd00ca02bc26f92688c3f4b8c38b456589b217944cf856500ca26cc4a6456589b217944cf808713d215943598717015e36722b5c21b07a9159604586dd0f46030430f81dd0aca075c2b58d351a9230d46998b9d00aa03ac10d80a4933f021c6788d811b363894045805500ca03ac05480af094612ec38a8e050d5e0f6c96246bb8af2497417186bb09b2179430c87a30d661c5c4cf8d9b00ca02ba4cfc67d0cf6191c4cf8c47015e26ce2a28d368d770ad415982b1010e15e490b925d05c633ac6a38d951afe386c03280af00aa137c0ee87150e2e1abc35986f70dba1e8c060861901c60a6c70a808b242e49746a382e301d602942bc81a11c36137c0ee80c1031a037c07e8d67037a3432144c1f324ba327c02480b10cfa19ec32c86510bbe0a2435d89b3142e191c4fa4a1785660ac4043930705c618cc318933305f60a6c63a8c41142e182c075926f146203040c48d509463022c04393070db61b7435786b30ece1c5c0578d931b2a35c41ee849500aa4a4250bc087260e365c7058d49015e1374994871693eb4c3c63849b38d760a2404380b1260e194432c85df03e6497464f804905c619f433d89b31a6e08b405787130e2a1aac35787310e420a942f28d4724de192c6a480e30c664c324d9c67d0512021c05893070ca219642ef8c9f009219ec4d9864b149227d24fbc603188927d60f9925d05c627dc6388c43170a31e49988611259a4bfa4d9c6810cfa0a2414a89b305a6093c35d80b1260e194432c85df03e6497464f804905c649bc973930b142e27dc99889f4942f18c470e49f59b2a32f405780db241d26ce35d8289010e02c432886590bbe07cc92e8049193e19f433d8a31142e) (q (ReplayFast.packedGroup 6 0x3640e981ff02764ba438453a183de0eb29cfc78b0da94e7604580e9059627a29cdd2891a794e5e2228d42a70f1c9400b937d8f161ae29b8d25d03e2189c5d3cd2d0d2234c251bc0c10d6f1adc03a4167803a012c0e6819c82a31a0433d816102ce0f3a0a6c6810cf605440a683ce941718fc3134891877a0eaa3c0c7bd0e3f1edc3c042f39a8249746914297a4ba34fa0cdc29705e628dc5d3889124ba282c6de8d2300c61c7c6af80df03a6066c0f88df726e2369c15792b7006a363c25082df1bda022426b8a410c5a189c9acd3591bf94dc606f808705ba4dc46fe86270c5618b42e08a41129a136c6c785d11bd14dc626f9370833749745058d230e3e357c0e980631b7a2e9c340867f033e066c01880250066040c0e682af1b4e4ddc6fe937109b24de62508deca6e30b7404380df26e14dde33d867d019a189c075864ea6e329049acc6311bf11c7e5d38a0b1b7a07940cf819b254600c408181a119c2341c04180d50086026c36687b30e3e0abc67080831b7a369c16e82a5045a08ac6c78d79247709dc6e84a21855e369a505d25d0d0219ec505923b174e1a0432e86510cfa0d2c1a292b704ee0d541698a2094172e9c340865d0ca219f41d98a2115ee0d2c1a292b714152bde1d98af726fa2e2a91dd3812599291e3198b8894432864523838f1441224651b82f3052e48ec4488d36a47735045d386810cf64adc91d93591432291c1c78a2106aa0f329acc6810cfa4d6291dcd410d0219f491d935985a609dc69f52cd95ee2d0a91dd387143122461798a370d0219ec12f938111212e9e340867d011e022c16b8802912328dc6a08ba7171622445a14ba7946e350432e865115ee290e1ac8342947701949308263017634ea51bc2f32475282e13b82d285e70a5c32e865105e6282c51b925d270a07bc96683ad068e0c1418882711486188c9b88a3a946f0a5c1798a37075629161de8d3e946f0a5c17986510cf628dc18283bd0ce6291251bc29705e6197432883ad03e628dc50b8346946f0eb40fb8d4f03e634540e780c9251234cc13a827d26b24adc69a8ca7193e34ec96784df05d24aea505c2f30cba1964328867d148e0c141d583ad03e64de45d3834685e70bcc32e86590ca219f49bb8d4114160c1457b8a37071e4de41a18ba784ea16e46344a3785e64ddc6a08a0b060a2bdc184865d0ca228dc1388ba7068528de3118baf1aa5282e9bb8d4105e6197432c86510cfa291c1c783991442282c1aa834304ea16e451b537785e61974328925d26ee09ec1a58c9715ee0c149c3ca470732282a57bcaf707160e645db4af7965a0e3c57b4ba78cb20a0433e85b9174e0c1451b5377a4ba0bcc32e8651068a4ddc1828a47270e282a9bbc65d0ca20d14179937715ee2edc9c3c3991ba14dde32e8651068a0bcc6e8838f07162cb2179c65d0ca22e2c50c830516860bcc9bb925d270e0d149cb537b8c4e175a9bbcb8b1a8222461c98adf14ae34fa179c3ad03de4dea14bc65d0ca20a5c5c582f311224ddc92e938503de4b341d68347062209c45c48b830c464dc29bbd37b11230bcc14b86590cfa22449bb8d3ea6fb0e4c56f489197161974328925d270e0d1456f889126fa2d0a448c891112a1a0433d83cf061e4e4e0f280cca70f196433e9377850216e45be42f3852e2e2c91d937727360bcc6de938716860e4c56f8a57869e295a9c3c2b12712368492e8d1f1b7a4e6c340867b06aa0f4456f81e5270e0cd413b8d8885e74e6c179836916850bce9cd925d17161974328867b0cfa0be45c482f307262b7c1a5827124710bce17b82f305624e24449888f1b4e4e4c1598d8f1af208b414282a9196a1c8c9ba87af0d8a01ca9cdd25d17161a0432e86510cf60f341a28b43272f2b7c9bec3931ba14dde69f8d3d24764ddc6a0536fa6de0c0a9bbc2e1052e224c44a888f17160ac41558d3b05664ddc69a8ca704ee036c69b8d51045a0aa439187210f5e1ed438b873324c202bc1c985c10b8a0c0c6a9936f8c5a188a91dd37b03de48ec9668dba852f1a0432e8297272e4df49a8832b26de2b1a9ccc5630d2d4e5e50b8297852e325a9cacdd1272709dc13d8d79056636f29c6d2991bd94e2e6f684d91bf94e2604682aaa70b07bc1d8537d852e35049bdca171a7d0a5e158829726f60e641c589a7176e4df41558d3aa7030da41e6537d87124e129bdc29705624dec1c7938126fa02341558da2a6f70a5c1c4937b24ba4df29c1c22705594e069c69380a6fb0ac49388d3a852f0ac414b938327124e2c1c7937d1a7e4ddc13b8281194e34dc6a88d3d00c2036c93082b50e361c4c668878b0f66022c02a86c90e620c0c31a8d4901d602a425d8d43272311749c7c04100ed4df69be8d3ea71b0d541a78a62a7172cb41ac8d3ea7134e0c1cc838b176e0da469f538387124e0c1cc838b270a2eda9c3c295078e4a8c63a8cdd056e35d29c2c08d0d0219ec1b49384a70749741c4865d0ca24dec1c79383270e09dc1a59380a70f497404686810cba194433d834515ee4e161e781e5042a066a9c1d25d0d021974328937d068a0ca4528537d8cba4df41a7921515ed4df69be938186d22bda9bfc1e525454df61aa8a62a6f719743288b2d068a4de61ad8c7ea6ef0a1c1428d3d056634d292ec1ed24b94dce0469372a6eb023401d803d19c2341c9b9c103036a) (ReplayFast.packedGroup 6 0x4a4413d8d5aa75317945058d6ea6af4f743ae87af0dba07940f781cf00c24d5c13b94031af2355404382e7280d4d5e9ee875d0f5e1b749df81e503de073c6d19357010e50246bc535783de4f6c9df8da327ba1d7c3d286ef0eba1ebc36e87590f661b0436683330302066c0f281f1039e032c038867b0cfa08bc13982752752375c04485e527f6189c2e8862d0c9e1384a048d5f27aa36f406c829926ad502603082e71aba501e06c80c0a80b4efc33d867d0c5a191c2e88dab1b8235946f482e701b650061da8302a753196432892170baa189c33d867d0c9e4ea40f280c90d0219fc32c849d094249bc257803305ae16dc0ce825d024607329eec33327b6032c064806127ba50046bd822f04ee09cc6eb85c1242e12846f08dd507ae11442154d7b819201840388d7f242e12846be83d707c214a46bd8428a8074efc6d182771ae550069ed806103de0ccc9ee92b1277e0324a018dad268a12842948db507ae5002958c0cb019237b490b84a11bd200d41eb8529256209caa01c08727ba4f6c0f281cf0192018417392bb1ace485c2508d6d1aca0f5c294940188a210a29ffc52916d54f769df93db0302066c0f281ef039e02249ee85e51b4e35641778da304ee4ff695d8d72a7bb0ccc9ed806127ba4fe42e0930127f617446be82771ba94fee6c282771bc94fe606582730c5608bc6c253dd81124efc9ed81e503de073c9fc862b01124efc03085c1260217446f48d6527ba36aa9fccdfd1ade36e49eec2e725754f6e05b8181033607940f881ef24ba073c0308d1b1a2e348c69693bf01b24f6c68e808705ce030436c86dd0f661ebc360875d27ba0ccc9fc8d290bca4b4c69853f98196032403092170942349c01a83d707c209cc69285c127cb111421553dda4ba07c469693db03de348c05b8d1b277e347417381e51a2e03640e78061010e030436f87a50e961b743d7875d0db21ecc36092d31a621a441d283b51a4209ec68f52d380c218ac2e885c11a4e34bc22892d2941b160427840b783ca07c40f7925d039e018405b8a0d1a2e348c69680d905d64f6c9f293dd01821b743d78717017703249308263017634729f2d25d03de283469182eb03ca345c06c80b70cba194412f834b0302066c03086810cf60f4468f83b510924dc2506c1e500e228349f293f781b24a446ad53e5816e073c9f293f585d64fb29f9c0c924c2098c9f8c0bb1ab14fb603092ef0f161c6c1318011000a49d2506c0b703e2073c064806127ca0bac9f68a0d25de1e2c38d926104c64fbe05d8db2a5df018436486f125dd4fb69f282eb016e07940e7806101b2034466a9373058a33ec6ac80fb25be4982506d3e505d602dc0e78061141a1e9436f871904c609a400685c1018218ac585c4df249528369f282eb016e49740f7865d0ca2097c1a58181033607940e7806127da4f9c5858869141a0c243138b2f1ade1804303861f8c3e09a2506cae52712283414d8d58961702dc92e81ef0cba194412f834b03ca07c433f867b0d2215a42b08d6f0c4e18fc2d18b0aa7db1c2c37793e5016e49740f7865d0ca2097c1a581e5162a4fac3488aef27b20c443138d6ea7cb02dc92e81ef0cba194412f834b03ca07c40e780c900c24dd46af8df701b201cc36086c50d8e1ecc3d787a50dd21c249f3813b027e2c5407c856327c94fae58a838f15ad4fa66b392171ac94f9e38586ef039e0324030813b027e03e42af93e5833a068410053e381820e9436f87a50e954f7e6ac93bb1aa94f660e780c900c204ec0ff80f927b102de05b8181033607940f7925d00c21a0433d8d171a46036417593df07a24f4c1da937110de0e6446a5371a4ba079468b81ef1a460ed40f88d2d27b6073c060925b0db20ac43d993890e623474181829b0c5a4dc45a453e19a56282c69853dfa4ba4f7c666803b03e234b49ed81ef1a460bac0f28d1701b2073c03093dd24a94a0e94186d8a7bf49740f88d2d27b607bc69182eb03ca345c06c81cf00c24f7406086d90f661b049b98a3f19ed4f7604380831a3a0b1466653db89ae136c69492171a4d02de0f281ef0192018419a93751abe036403986c10d861ecc3da86d90dd21b3c9ea80b705be0b946de8da727120b1415782b119c200c404d93d9834206729eac1ef03ca357c06c81f11bee073c03093d51a0e03ec09e85291bd2485c6f6808927af135c06053d583de07946af80d903e237dc0e780c900c24dcc0818ce1033a020c0d080c109ae134426d93431bd94f4e6de83351a3d4f4607f81d9010e0dc419a818d27664ba437c53cf95ee2d0a945c01701824a2c35653cd8dc20a8c392c78b0e494a5e6ba92971b414f2e9e58d52a77708c49dd53cb86e236e29e4c6e3085e1d8e3a68762858b022c16282aaa64f4c9c06053c78db603028fbc0c109e247dc36c46e58dca045a9e2c0d901a2355c9bf8cd8a78703f407d8d3724ba346a9a5d34b0276023407c819ca78336841b88dbca77f023c95b53bd834206949ce8cdea777023c16082aca7732c941cc8c78a6f71964328937aa76f0dc40c64cfd80c203449db4ccb807600f467e8ccb273a340a9dbc09b00ea4ed698a86d0a76703fc09d53b186e20a8a9d7c55f0a914eb604382a2a75748fc08181cca7530234340867f003a016402a819d033e07940e653a7871e0eda9d2c7bd0e7f1edc39f53a380c2)))) (q (q (ReplayFast.packedGroup 6 0x324030867f0cf601d436087b30d52005c1eb84a10ae237b42d383db07ba379c6f4846908654e3e9a080b71a8203fc04281fb026e07e406c80c900c24f6403a86c10f661aa400b83d7094215c46f6857b271d4f6606380c9007200ec0208ce1278a379a9c7c0b71a82021406c81cf00c201d436086c50f661ebc3548709002e08041ed93db1bcd28860648227045a28829a0c1fb026e02dc0fc843d27b237c49a08de708b637cc2c58570a68302dc6a080ff010a07ec09b81f901b2073c0638061271e04f437487b30d9a1c149ed82010af6141425184bb268233829edc0c70192068c0d28d0719c2014c9e2c4bb014d4e3e06585710b1637cc29393c31bd14d1e05b833307560cd46a080ff03f604dc0fc80d9039e032c03081a1271e080438487af0d8a1bb49a3813d087a15c49ec8df10b1637cc293845b27894f6621e80cb0896115c9e2cde91bce4f0e1ef8432a71f07ec05b8333075604dc1c681f8a68f0364985c06100f14bde37b87b50e0e3666100838d8af615c209fc3b301720ccc1d581fb016e1a0433f8d8f07160e4c6c6813f038e04945b1413f816e34dc0fd80c7019219fc33d89d5034606940fe8cff19b22dec029816b014e36642d384bb09e6364422d8b508173036409b80b7039e018405c81391a6e02149d986e90dde1ecc3d286c10dbe04fc060838d25df35c45b3c03f00e50e3606c80c7019201840398039007633649ce80a51b120b1c9ae426780762d9a09fc65d0cb2194498592ff1b3e366c31581f70696363c9f58af7091e365490b85da8273036405b81cf25d604e469e82671a6a4eec09f8d3a84cf036405b81cf00c208a49f692ef05da1e2c6a9871b04cd04e60e792eb0272036403093b30dd21ecc360838d268e3372975c0d905be4fb21c6c061039e4ecc37787a50e321ba43d986c101b20e349f6807305da001401f8a1d04cf099c93ac5c10c552d9e0d2809a943b36e49dd8d84871b073c06c813f85ca4fb205cc0b90d0219fc0fd80b7039204e603081cf02724ecc37487b30d821bbc3d2871901b2073c03093ed00e60b7c17282ed000a00fc94b8267058a17043158db88273036405b81cf27da0b7c1728d3d058a34ea05cc6810cfe07ec05b81c90342036409b81cf0192018469b808501fe4ecc37486ef0dda1ecc3d287af0d821b7c37c818d031e02e46ca9217093a49bc25a8d931b2e3644225938e817302140e7865d0ca215146cd81f70696363c57b838d091e030205bc1cf01921974328925d03de07c40f280b727b602e409c834b278a363c6cd8d5727aa4f746c39389055e0ac40188035033a12840d08d95011204fc1da93eb1b124f9c16287a519b21b4c04d413fa7aa4f140ff93a30e164f0c3d28cff0da64dcc04d8cd882734f6c0f281f103de0324340867b0cfa4efc09c8299027e135c26f84d109b6492c9a2862b0c4e17447088d651bd2382c704863f093a4a6493784af07a20b5c6e084f51c020ed415a845d14390a6633f867b010e020c0448d5919b636b49a2926f0a52168c6d78581124904fe09c93bf01724f6c0f281f103de073c030813f1b4e356406c8b6701821b7414c87af00064bda5b3d3bf1ab219fc33d82ef05c236e46d0862b0c4e18fc2e885a31b5e36ac2c0852918460e6c5b3429983ca4efc6ac80d919f904fe14c80b927b607bc0e78061027e000c9ba813b05ce4baa09fc29901724f6c0e780c900c204fc0ce80f924e90a660f2807101b24a4406882991ab504fe0f28071027e4fdc0f7813f2506073c9d4c06124a94a0e17382dd1b7904fe09c93db0302066c0f281f103de073c030867f0cf604fc14c8cfd01820b9c174829f1abe37f431586270c7e17442d18df11bd216042948b6699fb0184941442d99aa4dcc67d42998302066c0f280d901ba35a466a926f2752359a09fc1a10302066c0e7806101a204fc14c9254827f034409c80b927b607bc0e780cb00c2026c67e86d10d9e10f43d787b50dda1b6c09f80c10a520b9c1748de91bfa174421c4139a77e02e49ed81e503e207bc0e780611bee35ac6d980d9010e0b9c09c80c10db21b743d987af0e0a1bb49ec83b51bbe09ec6e44139a77e07c46d980870192503470d92170942383c01983e1099e13740ce8e051c4a38cc0d08041088a49bc3138cf10c7e33f415a8dc881734f6c05b81e503e207bc0e780cb0192018419980b91b3637dc6b593bf01b236cc6ef808705ce09dc6c0803f04564aec03986c10f661d64354940d1c36485c2508e0f006a0f5c1f08273002e38142e08139088a10b2a06c4d509b2383c719940b8ba218aaa04ce330723179470d40b9816e07940f781cf0192018405c93c51b1e355c97f93d527ba361c9c482af056200c401a819d094206846ca808907221ed4367809b19b20b146c483b505c2496a1c8c6db0e0e03041c881fea7bb02dc9ea92ff03de363c9e281cf00c2021c1739254a7ab00ec01e8cd926e633fa9abc061272102e606493bf26ae02e426b84df09a2136c92593450c56189c2e88e091c22382c24e84a1253212bc31f8033007638046e0819d08ba0ad40d08cfca6af07940f7806127ba1d643d986c126ae00fc9ea94091abd4f569ab803f27ba1d643d986c1277e079403093d51ab2502606c8072a80f0bbc6dc53d5a7ba1d743d786dd03ca073c0308071010e0b9ca0480c101b2) (ReplayFast.packedGroup 6 0x32415782ab006a0ac4250925b09b2386a932c06105d60cd406d8b9d0002021405b81cf01924b1450f92650d22137c9f15265a4ca4f2c986c2b105552e7631586270b8218b451dd3f704d1000617580b7039e03242b38a3b0e361c4c38b878b0f661ebc37086c90e621d241d286911aa6189c31680011a7a036c18140018c4e02dc0e780610c7e35246a880dd09a2118c060800100ed287e9868ad693d302dc9f88d410172357c09c8a21026e505c9ed820b00c24c4c6e889e927d637f450f93d301b6505250fc6270c56032432c86510bb6485c6f6854516762e7418482ab143e0a6c6d353eb816e35040428a21026e073c03082ed09be4ae49e993eb04ca1c6c3c586e10ec20304a0780d11bda33842a282c5173a506e2f28da6a5730bb403080db01821b6436e87b30f5e1cc438b830304ca18b430085c1175d27a605b8d41010a28840e780c70192018410483c727a6036c16f94151bfa137c92d82b10556369c95c82b319c227a46bc541585be18ac31385c10c5a09949fbd20d06054fc609b80b9041604e405b82431a664fdc9f882df05ca0bb46ad8d591ade49c41858626a7e303240308d5d077a356c06d94151ade18ac31385c10c5a0c0c39a87af0e2e099405793f0a8330abc6ac54158bfe0122105c0b9026e02dc10594151a82090c699541783d607dc6af541584160ecc9fb8c96a82710d4a08c43d00ed503e0649217094237a41eb852909b610c29f5c5c51bf14c4e51081cf00c24c4c06482df05ca0bb46de8da71bfa4fac15553f7827202e409b824307560ccc96282df05ca0bb46ad8d591ade49c49f5c3090c4d4b1603081cf25894f6e6fb82431ad5082e09c80b9026e02dc0e7865d0ca20e24175833506964fac57b820b0ace4ef49ed8dc901b64fb29f3c1cf27ce09a438d878b0dc2030424786111c3638cc90b9360a7b70cd417581cf00c24e7c57293db0f161c6c13493e78b8218343158e32a7b7018437893b2a73f021417580c900c20dc40c38db3055e0aac1628227056233c413180d10076026c9cf871aa77b0cd417581cf00c207ac962d2c527654d1e15882a2a58b1bbc3d2871927e5159e6a781eb1a65082e57b833527d60bac1c48137016e15740fc820b0ace0e3c9624567816e073c064806110d22c3c29285290ace352c6a2934701821b743d7871714754d1e90b80b7018e036c06880dd1a7a33446a482c50b3211b49b3850b0c7e354a105c389026e02dc2ae81f927d64c341c781871392082c58d855f161d4c3657292c58ad22b5209cc0b9026e02dc064865d0ca234dc6ab824303d60d2c6c78d9b027249f42a28d95242e12846c980350a520abc6c3837115aa0e4c5b5527da7d604fe1c5839316ed04e605c8d5703d6366c97f81370486363c32e8651069602dc69b8085039e032403081391b3e189c316813f1b0e0abc1558035056212846ca854515de0c2c6c480db05c24b62577caef17420e6459d413f8172355c0f58d9b026e090c6c780b71a6e0dc409f8b4916761ba62b48b38827f04dc05c8d570486363c17381391b3e189c31681eb1b364bfc104813f1b121aa61e38d8c827f02dc69b8085039e031c064806101b64b6415882b5056633644f48d70827302e46ab81eb1b3604dc1218d8f016e34dc34881391b0e0dc41068b48827302e46ab81eb1b3604dc1218d8f0d220bbc97f80b71a6e02140e780c900c20abc1558035056212846ca8545174236341e38d8901b6496a05cc0b9027e04e435486e9066622446c646e98d5202e409f813903ee366c97f92c5261a02dc69b80d9039e01849d993a30dd21bbc0d287b30f4a336438286df058a08140608d870b020ba46cb8a0b1b3d1aa609f81fb026e285c98441398cf604e419983ab0d0207ec3548a1707a93776158924c8d5304e419981f701b202dc0e780cb00c2224469f8ddf010a03fc93e8d77007e08a467f86c10d8a1ecc3d786a90dd21c2400b813d040a0f5c29485250b0237546ee8dd908da10ca93ec0b71a7e021406c81cf019201849dd93bd1b4607fc93e82e50e1603043d284d109ae136c36993431bad33fe0308b66827f02e406c80b7039e018409f8cff25d64d1c6a08dbd01fe4ecc9d186e9034206943d9934119c21b0403a939d007e35e29a3c1cf027e33fc06c93f499ff04fc0fd8137016e07e405c80d9039e018469b8d8f01fe4ecc9a393a30dda33640d081a30f5e33fc3a4924d27b6361c17393dd86e20e8209fc0b9027e323a9edc2b100c20b141638d891ae20b8401f82fd00e64e3e98a8734a68f02dc69b8085017203640e780c9034a07fc37a870b06e21e946c386d305560ac401d809a8deb03fc04292f7031904fe0fd80b701b2073c06580610d0219fc33d83351a823744510808501fe04fc0d081c9268e07fc1e887090e160b143d787a51b4e1ac436286ed0dbe0b9409e80c10dea01d400b843d08460f5c2198de88deb00fc1408d78827f02dc19a8d41010a288406c8137039e031c064806126824e3c6f893d9007200ec01f804119c235e46f380a5014e4e7415884b527a637b416f84cd24b502e606c8137016e073c06380c900c20ecc05c8333075604fc19a8d41010a4d1c9a08a21271e37c49ec8039007600fc0208ce11af2379c053939d096a4f4c6f682df099a1bd403c53d9816e350407f808503f604dc0fc80d90196)) (q (ReplayFast.packedGroup 6 0xe9417682ef1b1d0e966cf82eb1bf9099e1d280bb03ce07cc05c80b7039e032403082671b3e354c6b78dfd1c66492c04280c10db21ecc38689e91b720abc155822704620ac46c2803f048127a605b8d53010a073c030924b01821b6c3da87210dee031c0648371045a0a8c158924f031a064400980030a8a387c90b849d0942384c25183e1267a381c67a844524de4a347144267874a02ec0f980b9016e099c6cd8df71a9e27a46d9837124d2136426e9297a5f2386a934c9e91b6608b405b8d4f010a073c064806101821b6c36e87b50f5e1c843ae82a90bca386c90b84a11c1e0f5c1f085c9143f4f9470249e9816e353c04281cf0196032403082af006a089c11884a11b02386c01f84d9041603042e085c90db2383c3d9926484cf0e9405d81e703e6073c03086810cf6137c13383d113d249a404280c10dba1ebc3ae8a1f252e355c6c78d951b121a4498952b9876a2e8294bd2b90cf61a040f981e707a20324113822914420abc94b86911ab236b4989c3b50a8a2e8295cc4df039e018404280c10dba1ebc38b867b0d0207cc0f383d10416098c2e4833326861a4498992b91ace151493e53438b82032c0648de91b4e0abc01a843aa6271a4495c83b5260a49f295cc08509be2e8495c93058a8a370a934c67b0d0202ec0f981e707a2137c05b81cf019234dc6a08d331a7a34ec34883b5055e235411392b893d319ec34080bb03e6079c13383d109be02dc0e7808713d234dc6a08d331a7a08b41da92b884cf137c1d280b7039e03240308267033634dc93492cf1a764d9c06085e5242e128436e86af1a8a0f5c1f087af1a861d749f25269816e073c06580c900c20abc1628035044e3344041803b0182082c36c85c10b921ecc6a292658d82504a133c4df074a02ec0f381cf00c2021406086d90f661b044f4826719fe4f7a133c4df074a073c030808501821b743d7875d13d2287c36f87a50f121b643d986c10d9a02ec0f980c924ca4c1434892690a8a36b415582c50562099c6755305810a03246d382ab058a0ac41338ce0a4d30e9405d81e7039e032c32c86510ada15fc2c092691b5636c46d7846d2597175c21c5269816e1a0433f82c5277607244f681a519fe335a932c4df074a073c030808501821b743d7875d13d2287c05d81f30cb2194420f85df191e137c0e78061010a030436e87af0e2e03242e492cb1b23369c6d686910a8a311250fc0c900c2120c250803507ae0f841578da91b0e49949a249e989be0e940e78061010a030436e87af0e2e1d7436c87b30d9a02ec0f381f30192196432889e9242e127425085df09460f5c50f83e109c249bc9348d91260a339c0d293429b2302146c88cd90082069404e530580c24b162e480aea4d301846ab8d651ac249962e493e4943f032405d81f303ce137c0e78061010a03044f484a107ae485c36e87af0eba287c6ab8d691aca112c9824a1f817202ec0f3867b0cfe168c06481f309be073c030808501821b7c3d2874b13d2127425192170db21ecc3bc86cd143e1a441b883a3170e2dec0fe8581268617246cb4a1f9be237a42c0844b09d527a664b87498d220dc45bb860f8a8a32621d0c3a11abd181e2f28b70874b02ec0f381f3017202dc06c80db01a203746998d5f1ad635bc6ad8cd51ad20b149378d590743359c1b885e50a8a2dc2105d26904c904e606d80dd1a3e18fc69540bb8002321a05cc00103ea346c09c80b71a2a02140fb8d2305d607ac68b80d90cba19441a581cf00c2196405c83b515ee49f468f80bb1a6218ac31385c10c7e09942ed8d2b0e36485c3c58d290dc2133406040bb827202dc68a808505d603640e7806101761c6c3c586e10d92030424784d309ba4d2469440bb85d609942e28d2e817300040fa8d1b027202dc68a808503ee348c17581eb1a2e036432e86510696073c03080b904ca1704105862b1a3e34c42e48d27242e34a426c80c10db21b6c3d987b50d9a1c8405d8d1d06e21794154420b827202dc68a80851a2e036469181cf00c21a0433d82f107a24b34a0a8d310c1e4ae209cc0c9044e08b41578d1c8173018400081f503ee348c05b8d151a3607ac68b80d901720214175865d0ca20d2c0e786810cf61c6c389878b0f661b84398813927a60f4418192cd0c5a181c3138d30827307d400081eb1a2e036405b8d15010a346c0fb8d2305d6073c030871b0f161b8406087170f5e1d2439186d50cb2194405d8d1d045a0dc41d182a90c2234c431586270c7e176c6959217099a34a205dc0b703ea345404281eb1a2e036406482ab058a0ac41338ccc8173021417581cf019202ec38d87130e2e1e2c3d987af0dc21cc43a480c107420dc468e82af055600d415884a105fa34a468f84d9099a4f82000c65d0ca204dc05c8139041627a41c483350696000493293db01a24c4c19a8389026e02dc0fc92c501fe0cd417580c900c2287c1b8821104d2098c2e08227045218ac15792971ae636e466d8691273a082457d4211839e1c6c38b878b0f5e1bc43a48141074a158c2b48aef04222c429edc1cf277b0cd49fa539f89b213749f452c5871202dc0fc8ddf1b920f1c577939f1599499605c8139041627a419a81370cba19441c4834b00020bac03080db173a499498992c51c654c4e19a93bd00014b1604282eb258a36cc1b88ad715ca4f9c56f52c5839e) (q (ReplayFast.packedGroup 6 0x10a42228e068e67018405b8001017202c49df9257192e4b3c0e780c90e6632442f28a3301821b743d7875d173e26d469985671a8e079c90b84a11a2a35141eb83e10a524e5c2144b9f9466032403086910c1a287c0f58d67242e12846b283d707c210ac2228d60943f03240308e1b242e128470783d707c2287a519d39f09be28ca4dac3710002032432c867d192a32645c08277093a12841fe85bc8e674b3c0e7819b15ee0ccc3998d5925ea079c0f58d1d1b6603fc97386910a5231242a293448e67073c06380c906e22e2c3488733136a1c843da86db01824e7c519c4dd03d64a5a511d2171c3526d633d867d054e0be43238b888e67136406086db0f6a1bdc390876705520a9c00a801105620ad424a818d094606840558c848d93073c93480c10dba1ebc3ae8ded2562485c1998de90a524b9a305c001277e369c05b92cf0192018401f822b002e0a941eb86058bca4de205cc0010172189c05886c90c0a0ed49ac46058172000431380b10cf61a040fd83d10d921ccc9df9257016e4b3c0e780610cfa182c3028d531b724f2c4d88b3b16860b5c92d9253091e38a49378e1e8c0b02dc00093bf259e073c03086048c1702dc00093bf259e073c0308dfd0c0b496c302860b176d1cce313935905f2189c00093bf016e1ccc5a192cd279609c45d7473385f2189c00093bf0e662d243018db905664fea399c627016e00049df93cb053628ca364c67b0d0207ec00080b90c4e02c41e893bf016e1b243998bb9173e2d145da829b1b7234ec6d386910316061c1cc8db303ea4e8c68e4733a77e0ed49ca8da68d9300049df80b90c4e02c492b867b0d0207ec1e880b7039e018433f867d0e660ed43648d41012606940e482d713691cce96792d917722d145da8611279637f2364c3b51bfa1b2426984d909ba4e32364c0b700024efc96781cf00c2290205cc67b0cfa02e43234301a656384c26a8e1e817737dc0fa8d22817302ec05b8001277e4b3c0e780610cf619f431585d10c9e0c0415886c905ba0ad405c81f71c5e33c4399926f0d82386c3d9940d141f1b6406040b986021b2415a82b10cf619f4000864f0c56174431680b7277e4b3c0e78061141e1ccc70880b919e613549378e1c941f0c0436482b505ba19ec33e80010c9e18ac31681fb016e4efc96781cf00c21b0436287b30f5e1b6439a80c1280a500426a8ce1141349bc6f64733818e0324030807926ae01cc2288e0100724da467346c9800218ac2e880bb0c5a4efc0388db303ee07d492b8da71a3a50049c7935a860319ec33e80010c9e18ac2e880bb0c5a02dc9df92cf039e01843408a0905ae49bc1808db31b5636b40fb84d524ae2902180c67b0cfa00043278681277e282416b926f0c56174405d862d016e4b3c0e7806105ba1ccc0fb86c906020ed46a28d4709aa4b62399c0010c56174405b93bf259e073c0308e0f1c361354520430185ba19ec33e80010c9e1a049df8a0905ae49bc31585d10c5a07ec05b92cf039e01841e886c9076a0dc496c830116762d0c39a8733091e1ebc3da8e1d1c121b1439084510546001403b4a09800218ac31681fb277e1a0433d92f307a2495c36483b5141e288c1cc827114111b26000862b0ba201846fc8de908a20bfc39b80790f161b224d8c3b506e2283a05dc1fb00024efc05b80c90d0219fc33d867d0176134426f84d709b64bc492593450c5617443278e091c22127493791e7253213d40e482d71c02069415a845d136102ee316867b0cfa191c05b8001277e4b3c0e780610176495c06089e90db21ecc39894012475495e94182e11b4d27a60608a410db21ecc39894011b4e0acc6bc40bb942e02ea133d257018102ee00081f303f64efc340867b07aa0eac19980bb05ba368a05dc0b700024efc96781cf00c2030436c86dd0f661ebc360875d0dda4b4c9d98d3e81734efc6da82dd01821b643d9873128020c0c6fc83b3255a3782000c0b7039e018405c80bb03e6079c13386270c5a27a40008d371aae363c6cd92ff010a036406086d90f661cc49ef94011b114f7e05d81e70002355c06c80b71a6e02144f481cf00c202e46cd92ff01821b643d9877904ce189c316863f1b3a365c92ac58108c613c2000c9e904ce18ac2e080bb03ce02e405b80c900c2000492a8d4f1ad6021406c93e127c637241da9415044e08b49ef53e38c4e18ac32c86510c7e176c7129217099a386a9f0c1cf01821b743d787170192082c05793eea7bf0abc6d9525593d2099c31585c10176079c05b81cf0192018492a8d3301b24bc49ed82af006a089c250820b0112351a9edd2cf1a764d26116820aa5e3135c26d92f0a4ab27a4133862b0b82189c05d81e7039e0184042925526264d0c10584d709b64fa29a1c0db01ba356c31f8d68a6270324113822d28314956042800113d2099c31585c10c4e073c06480610cb2194406c85db083e485c9898227000a08b4157934509ae4952989c62d0416099426884d70e2638543d9863f0e6250046e152f981820ed492bd257060528861b88b6c800327a4133862b0b8202ec0f381f3017200040e7806105e6357c5108df7010a0364105926989ae136c6f692171bd127a61338627017607cc06489e905d60b7c1728da70e1a36f24f4c2670c4e02ec0f980c91b1e0b9c1708d871b121c3618482aa84cf02ec0f98267074b) (ReplayFast.packedGroup 6 0x35bc69887590dea068496952b186e24ac40f3932b0d2234c470f85290a8a2d92995cb7716d615142948d28a63b00049df80b725eb066c9b38d52a5630e240e780c701924ac40d092d325ea06941d08d6ea5eb33ac67a854525e3179424c52d3818e03249e252b186e21a0433f8191031a15140088e1f05461a4415889d526d20722956c00124a74efc648523b816e00049df8d3b039e018491d524b80024efc6ac80b71a76073c03086810cfe336c0e481a513da36cc91dc1f51a3a4ecc37a838b03fd27b6348854513d948260e781e703d634746d985290d2215142b751f785ce501a5dcc39f072e02dc00093bf259e073c0648061093a12bc93784a3177236e46d482ef1a5f32540604bb9873e0e5c05b8001277e4b3c0e7806105ce03045dc8c951c0e350c671869106e200ec697933d03ce3582697d3ff1a49325636c87b30d82018450f4bb9816e00049df92cf073e073c03082e701821b643d986c1177207ac50f8e04977302dc00093bf259e0e7c0e7806105ce030436c87b30d822ee450f8d6097730b9c1cf80b700024efc9678061177207d46a78e05192a33c25dcc2e707120e7c05b8001277e4b3c03081f9177234946668d15192b010499e4bb9816e00049df92cf073e073c03082e701821b643d986c100121d645a7cd43143f010422280748eb30dc437a81a504f6337a1cfc39709ba327a1cbc41f001200049df80b7019201c432c867d0c4e18fc1cb84db09aa133c7128daf1a92389c70a81f708a212846f883e106e211ec2db8b4e872f0024313863f0c5a18ac2e08001016e4efc96781cf019201843ac83971b6a389c173844b01821dec36e84ed0f5e128c3ae849d08560f7470e43978eb20024313863f0c5a18ac2e080b700024efc96781cf01920184228877b1772287c1cb842f085614a41eb83dd094234a40f38d66872f4b3c0e780c90eba1d7c3d787a50dba1bbc06082e71ab234ec6d781e709da347425180ff0a5212740a08dad073e0e5c2a28b76943f018406481cf00024efc05b92cf0c5617043ac84510ef60024313863f0c5a32540f58db3143e389264acbb900c203240e78001277e02dc967862b0b821d64228877b0012189c31f862d1ab235a450fc2e709e203042bd86e30ec6287a5dcc0610192073c00093bf016e4b3c31585c10eb211443bd86270c5a32545dc84f10af6287c3ae87af0dba030417385711b65287e030842b07ba15c450f4bb988a21d6400486270c7e18ac2e080b700024efc96781cf1771325603080c9039e00049df80b7259e18ac2e0875908a21dec00486270c7e18b45068bb99b5e0b9c519477b8ef61df43d7874d0eba1b8c21580c107ae0f741738b67894236b2508c58123ed1d660048001016e1d646a092af1a7d1d6600486270c7e18ac2e081cf0eb237e471381f303ee112c6978b671c5d1d6631585c1039e01842288759176a2ee46af81e71a4603fc5084bb98012000495781e91ab92ed6a0b8df703d235aa3acc4510012189c31f862d0c5617040308bb50aba07dc05d8df1177210ac3ac838d8f661de41c684f09773001c00a93d8976b00240008bb51bee2ede9578dde976b114400486270c7e18b431585c1039e01845db81f3176a2d9e07f8b66976f03246f8858109e21dec3d7875d08560f5c1ee9378976b07ec0048001016e07e45cfd2af1a412d9e0308a118a5204f4904842e80130024649473385ce0dc400980150326124415440b98a521a445b54009816e00049df92cf039e0324030867b0cfa02e4004862b0c4e17042e8862d0c9e138439982e1173e079c0f58a1101821b743d7875d16ce2ebc7178d2f260214a470e843107ae12825d7c45114652d9e05b8001277e4b3c17081cf00c2030436d87b50dee35147078dab1a4e0dc407f81931482151415a92991c11284633d867d0c9e138400093bf016e03243408b671a8a383c6d58e1109ae0dc4704849d253249bc8f384f5056a0b5c700845d14212d9e33d867d0c9e00049df80b701921a0426d84d50ace36cc7178e1b06e2114424e926f09ea33c416b8b66973f1ccc170867b0012189c33e80010c9e18ac2e885c1017202dc9df92cf039e03243408d331ab235b46b2837108a228cc26a8d67093a49bc27a82d719aa2d9e15a8a109467018498e47338012000431585d10b8202e405b93bf259e073c03094170e6635646af8d6d1aca35ac16e81f308a2136c68b80c10a524f22399c0b9282e0024000862b0ba2170405b93bf259e073c03081e703d2348c92b8df91bd237dc228852909b61af42174009800202c464b873300024efc0589257017202dc96781cf00c21a0433d8baf136a030400486dd1a6635641e887af06e22d245a1875d0bca2e7a4dac4d9146500260f580b9000202c49df92570e662ebc05b92cf039e018406086d90f661cc400486911b66377c13b89b51b01002605b8001277e4b3c0589257039e018406086df0f4a1d2c39983a30db21ecc36081e701722ebc0048b672805002605b8001277e4b3c0e7837103360a6c0044baf816e00049df92cf039e01846b78db903d638cc92580c10db21ecc39893fb136b0acc17e473380024efc0589257017202dc96781cf0192018464b87331aa635bc9e581e703d634c471980ff2496030436d86dd0f6a1ebc37b875d0326151470f92170942384c1eb83e10a52))))) (q (q (q (ReplayFast.packedGroup 6 0x405b81cf00c207e49578d5d026e32560ff92a5276504de05d80c91a5a151469484a1192a0f8469240bb8eb20e7c1cb80b700024efc96781cf00c204dc0f980bb1b4e37f417480c10db61ed43b38c871b0637b2643c0b700024efc967839f039e01843ac83971bfa369c17480c101921b262508c9507c2379a0c1c759072e02dc00093bf259e01840c38183190e07ec0f381e9176a348c6d38dfd0a520ba460a85e50d91321e30581f7072e182c64f81f300024efc5d38bb985d234746d98529182a184c60c4ba78c1607cc0048001255e0e7c05b93bf259e073c03080c10dba1ebc3768d2126b214a46ef460b83421d641cf8397001202dc00093bf259e073c0308da71bfa357c17481a3034a03046838ce10db64e7492687b51af20ac435687210c151d661cf8397001202dc00093bf259e073c03091f701821b6c36e86df0f6a1ebc3d286f70e421d743c487591a122ee40f381eb174e321c671818d1ae6004407e80ff054633dc1588275037a346415b8ccc99c707ac0f38001277e02dc064806127960dc49048daf1a3a36cc6d6844b0a5212841eb8428974f4b3c6718b77032603fc5d34ce3a7960dc468e8db30d2214a42b74c87834202dc00093bf259e0e7c0e78061072e47dc0608d09177207ac0f387590dba1ebc3ae86db0f6a1c8437b8009030e35cc6718d2f04ea321c6ee82b1054635ec1158d189bbb031c064867f0cfa0294055802100ae12842604c87990e33d405c8ccc9a5f024c0d38c871a2602e467b4ce3839e000405b93bf259e00241cf839723ee01840608d091772079c0f58d731a5e1d6436e87af0eba1b6c3da8721019219fc33e82751bba4b049ad92d31af60ac49268ce31bc2131a6bdc0b700024efc96782a3054e08ac6c28d810bca35ea6eec001072e02dc9df92cf073e073c03091f7018234245dc803b0eb23774227844b02ca38826eec0b700024efc967839f039e01841cb91f7146d35ce6dc8d1d017236ca684c397016e032498e84a1192a0f846a14bb98eb202dc00093bf259e0e7c0e78061072e47dc06086df0f4a1e2436e87af0dda1b643d98705177235cc6dc8daf1ab2342491d8db30d2216042b64d73977202dc00093bf259e0e7c0e78061072e47dc06086db0f6a1c8437b800906e2063400882a305624ac2684cbb90eb202dc00093bf259e0e7c0e78061072e47dc06086dd0f5e1bb436c87b30ef21c140648daf1ab2112c91d8db30a8a16046d684eb1937128c24e4bb9816e00049df92cf073e073c030839723ee030436d87b50e421bdc06380c90342326c5dc934f19ae0dc46978193002203f41518d090562015c0524cd79ab2068c6804bb9993606843ac80b700024efc967839f039e01841cb91f701821b6c3da87210dee002406380c919ae0dc45dc819326ae004496082a305620294956844b19d9335e0d08759016e00049df92cf073e073c030839723ee030436c87b30d8200246d78d590896069466d939d1ae6332e01f80749937068405b8001277e4b3c1cf81cf00c20e5c8fb80c10db61ed4390800905e2061c5dc93571936001401f8ccb1ae6335c6ee82a2a6d3128c2754c9b8eb202dc00093bf259e0e7c0e78061072e47dc06086d90f661b0403a844b19354d6e68e8ccd1a3249349a3c22b268d4d66030813ca6af06946ac8d5504560adc15152d3818e032424e80a719d6151467852c180024efc1cb91f7073e02dc96781cf00b6014c6978ce29bc30f842504bb984ea00023acc001277e32441cb8bb9263a02dc00093bf259e0e7c0e7806123ee030436d87b50e420dc46f082a305621d626f0c397016e00049df92cf073e073c03091f701821b643d986c1001200146f0845100ed1d663ac839717724c741b8800100124ac695684511bc309ec6f052ad816e00049df92cf073e073c030839723ee030436d87b50dee1b643d986c10012031c13a8077000600ec01f818d1aaa4b0466b4d2f80c234ba3acc39717724c741b880b700024efc967839f039e01848fb80c10dba1ebc3ae86db0f6a1d9c39086f7018e03240f381eb0eb24ab47028d2d1c66386c1ed80ff0bca0634153849503420ac42518099015633c2956c06126561a447038e1f1a6211141ed852908511d660f581e7072e2ee498e8371016e00049df92cf073e073c03091f701821b6c3da86f70d5a1d6401c805b00ba015c643932b0d22387c6988d8507ba03fc1158016990f34b46888cf101fe069c0c6475983d6079c1cb8bb9263a0dc405b8001277e4b3c1cf81cf00c247dc06086db0f6a1d9c39086f70eb2089c154940906e24ac499583dd25591d660f581e7072e2ee498e83710eb202dc00093bf259e0e7c0e7806123ee030436d87b50dee032c064803701f2064c643932b0a8a4ab63488e1e990f0e5c5dc931d06e2073c05b8001277e4b3c1cf806123ee030436d87b50dee032c3ac80c9006e03e40c681a125a61d9c39093571c3633c41ee93588eb30e5c5dc931d016e00049df92cf073e073c03091f701821b6c3da87670e421bdc20f86590cb600841eb83f1255a4ac49ab875903d632723acc75903ea32723acc0b7071207e46438371016e00049df92cf039e018406086db0f6a1d9c39086f701fe06340d092d30eb233546b393598bca0a9c04c84948eb3002400081cf0eb14d5e1b880090002073c71981eb03ea) (ReplayFast.packedGroup 6 0x4b3c0e78061018205349578c9f19ae2e7c90b80b700024efc96781cf00c2030436d87b50ece1b643d986c102be34bc9788dd69a5f032c03083d7000e50442194cd7817637525cfc0010efb4efc6d1414d8dbe1e943c486db0f6a1d9c39086f7259e073c06381f9029a06440c780130efa0dc46f48dfd242e4bc46f6477d8dbe1e943c486db0f6a1d9c6d38dab268a35646d98db909261a44251856d0af616042bf8daf1b6211b4282414d839e031c06481a1029a1b8c3be8de91abe485c0d181a51bda341c67085e500a6125c25180a68efb0dc45da8b7716e2485c1c8c69107211b8e6b78dfd249e0dc4158819300220a8a0a6cda71ab2335c6d98db90d2215b40fe814d17410e7e000800901761d6405b93bf259e073c030839f173e1df40f9874d1a12061637180c082bf02ec004800102be07ac0c292171932342e2a28c9c99c734b42a28d288d8b38cc2a29248830b09ec6ea415f817600040e7815f03ee07d40c28d0919c6342c305921728164e2c1b88d250dea1b12692cd3109b234a2305c1f503ee02ec05b8001277e4b3c0e78d6525ee182a685d3bf1b56502c5dc4d099a120b9c1748de9281637f2684d3bf1b4e36aca0591f699c706140af81f503ee02ec05b8001277e4b3c0e7806101821b6c3da86f70e42182c90b940b136a338c0c6801101fe0aa49688d3099c7057c0c289b50db21ecc38281f7039e0dc46cc8d5e936b1b743d786ed0db21ecc38281f700024efc6d3923b1ab1182e6938dab1bd203fc9db4185830e182c05f8079030a1b164da8d6e830b00049df80bb177202fc0c281870342002405b92cf018e032c03081a3034a338c26984d9253234346758e09273a49346bf82b1007e08ac15187230f5e1ac4362801700ea0f5c21e843299c7069405f8185030e49249278cf5099a123c24282b1059638a45ac82a71b0a4acc3918c958f5e1ac25dcd34509b236e203cc0bb001202dc00093bf259e0184313940b0c7e38446d58e0b08c62ed439187af00f1182e0af81f503ee00049df860b1772321e8fb8d2e9773057c0fb81f50c16061c0d080bb001202dc00093bf259e073c06380c900c2030436c86db0dba1ecc3da87af0d821c1437b87210ece1bb45d38bb5242e2ee46b794171ace1ccc2f28495054e128c04c82b1015633525dcc187034207d40fb8009016e00049df92cf039e01840d181a517724ecc19985710af6081464f8c870bca3262643c0b700024efc967806105522bdc002934100e92ee667b8ccd273a4d6a5dac1a11aca068c0d28d0b19ce4e7492693471af92e9e05b8001277e4b3c0e7806101821b743d786ed0db21ecc38280bb0012369c9a28d591a3a36e4925939d27f9182e0d080bb001202dc00093bf259e073ca058d651a4e36ac6f481a505ce339c9ce92bb1af9057e05d8009016e00049df92cf039e01840c1875902be07e45cf8c9f05d2030436c86dd0f661ebc38286ed0c162e9c6968c951ad52e9e3058001277e02ec0c180b702be2e7c64f82e900121d6496781cf0a8a2e9c90b8d6724fe34a25d3c0bb016e00049df92cf039e359493f8d268c1702dc00093bf259e002405d8759039e01840c1815f173e327c17480c10db61ed439081a1030e2e9c3058e0e974f061c0d080b700024efc967800901761d640e780610306057c5cf8c9f05d2030436e87af0dda1d7436d87b50e4215145d392171ace34a40d181a51a1a33ac9ce924d056235ea5d3c545030a061c0e7867f0cf635946938e0926b2069494c855f0ad213842d18b7a973f002400080b703f24abc05d940b1ba901e6362807882bf000400480bb0eb24efc0c180b7259e073c03081f3072e0dc417380c102be1b6436d87b30f6a1de437b8721073e063400882a9173e383c719921707212e7e00080bb0012196433e854524921a4413a85b917011d663ac8b0b1c1e503451147598c4e502c31f8e0f09a2382a0afc1a100024efc05d818303e60e5c1738371016e4b3c0e7806101821b6436d86df0f661ed43d287790e421d2c1cf815f1c1e38cc305cd6b242e068c0d28e1b1a2233c42f2924d05620a9a0afc39705ce0dc42a292490d220e8c0af8d65242e0e820afc67f0cf6068c0fe8b7b0b42057c0a98d04873f02ec00480010c4e502c316863f1c1e359470892551c150e5e6f48df7242e15146f64183a68a15146d940bb816e00049df92cf039e01841cb839f0176354c69d8d0905d2030209bc5e51bd902ee5cf818301762dc45bb8397083e19643288c9f0c1a17545b740bb973e060c05d8759039e182c09b81f7282e1bd4691413781760e7c1cb80b700024efc96781cf00c2327c09b80c105d2349407f8d1c826f182c5cf81368c172e7c05d839f072e061430581f71a4a2e9a5cfc0bb0eb20e5c00093bf03f607a45da8da71bfa321c69185291bda17942a28c148307060c05d8759073e0e5c05b8001277e4b3c0e7806119c62e7c0608d731772327a5cfc0bb0eb2002405b8001277e4b3c0e786db0f6a1bdc0c780ff173e348a671c18301761d641cf8397016e00049df92cf039e01840c58ce3018234946b9c1f71a5f369c1748dfc9a4b00049df81cf0192018464f82e91a3a36cc294854526b236b437784a10f4a0f5c1f0875f085211146d44ce38eb2073c36c87b30e0a04dc6cc9416826f1b743d786ed0db21ecc38280bb0012)) (q (ReplayFast.packedGroup 6 0x18b431f85c11b2a370c06d82df14752bde03580b70a8a062c0c38189010a0004030841f09b62bdc52b84e11772182c6f680d10076024424e84a109460f5c04e86d10d9e1ebc3da86b10db6005c14e80c09773196432883b10c560cfc2ed4a5780d602dc33e854514ae024424e867f09420f84265806b000219ec31380cd01d2193a57bc06b00022bdc05a8dad174f024424e8627169713ec0664af780d6000433f867d14ae024424e86f90942369c1f0935509960334074924294af37b49aa8dd6816f15140c4808500021a0433e8371016e060c04792b705560abc11382310df204e4504c627019a18fc3acc0eb05b51be60478489855e00d4250413980c238546ca80dd09a20bac09bc62b0173170410540b786e215140c48001083e01e400480f5016a4af46d6400989b6151404280010cfe19f40048091093a12841f084cb01ce0332004c0611b5a385404792b701ba002203cc4db083e1514042806100f2138405a8dad1ab20e7c048849d01b200ec251933d05c2057c31340b58cb2194404792b726bd01e626d8545010a000433f867d00f2024424e84a1094600d41eb83e10996024c05a80b7055e0e7a05bc08501ba112c94640b585c2033415780e91b4101e60308d671b5a385406c808f256e0026157844b1b2a08c41758d7f018200fc35b4001816e002406d80d101ba000469e8cd11a9249bc505931c8003002406e80d101b6000403c81e903d602d494c80b9017604e409b8df71c3638cc1b88606826f04e405c800901a2037405a929900f207a42448b7116ee1be434881368df302e42448b770002002406d80dd016a02ec03c81e71a6238a45b285250ac638ac2cc8b6c891304e4000800901b6037405a80bb0172034494c807903d2079c1b88d231bfa37b42f28489241e37ca244c07903d2000400480db01ba02d405d813906e237f406892991bda17946708df11bd202e4063846d0b322f2c28284bb1bce11746fc41398002002406d80dd016a02ec05c807903d607a40f393bf0196369c6d58d1d1b6636e46d78691183214946d8846d179a10cc1ef8da908ba36d205dc6272816370431f8e0a8173002406880dd016a4a6403c81eb03d2079c06d8001277e0e5c0c1848906e202e436280bb1c361a4409c8e170a4a2daa09cc0b500f207ac000800901b6034406e80b90d8a07a41cb92990176386c3488ceb1c2a38249df818306e2031c236859916a2141425d8e0308ba387205dc0b500f207ac000800901b6034406e80b90d8a4efc0c181e9072e0dc40f3865d0ca217941068b4315ee295c1a240b98c4e502c1d08e0a816b01e40f581e903ce002406e80d100024efc09c80b50df21d641b88b7116ca2ddc4da85e50d2202ec05c8d2c936b38cc2948d308eb337dc6918dfd1be23384294926f026e305237ccda71a3a36cc6dc85290d22306205ac13900f207ac0f381e90012037406880db00024efc1cf84890c160dc405c80bb0a8a02d46e440b98dc602e437accf124de3892371ccf524de38a205dce1f1c361a4499540b580024efc00480d101ba01e40f5839f03d2182c1b881e7091203fc09c80b5016e4b3c1ee85451c66179405d82751b01182e6fb8df119c21514504448999c633349378d2a873f36cc66d8daf0a8a49bc6d6413980f207ac0f381e90012037406d8001277e189c09c815f073e182c31f93c109123722305cdf11c4a0dc4244c52916c90e7e00093bf0012036c06e862702be01e40f581e901a20e846f88371073d0e8631f8cdd1b9249bc982439f80f2079c0048627027207ac20f80dd01a203240388e2519da389c2a2852908a238545a5849d096a11ea0afcda10c7e36ba03cc00901b603640008d5b00f24abc6ae4079801203640688cd501ba35a49378d6700024efc6ac80791ade17946af815f06e20f6c5b88d61091212ec5ac415f801203640688cd501ba35a49378d6700024efc6ac80791ade179406d8d5b016a02dc9678d5f07420dc46b581f51a2e03fc05d82751aa902ee030803f04564e1c1544079801203649a186268013000405b80bb0012351490b940b2639002605d8009016e00049df92cf039e01840af807903ce07a40f58d090eb2030436d87b50dee1c843b3839f28160e7c90b8c91029a2e9c07f819306e2325a0a6cd31029a37f21cfcd271b5637a40a6c0ff06e2064a03cc15f017602dc00093bf259e073c030814d03ee07d46848079073e182c90b86e30df21bdc3da86db018234949c5837116ee2dc437a86111add1be60c7819101fe0dc469146e3800202ec0fb8d09016e4efc96781cf00c22ee44da80c0873f01e40a681f503ee057c05d80b700024efc96781cf00c206841cf86e3173e485c692938b01fe0dc45bb8b710326184437c8d6f24921ebc0d284cd090e1ac467a8e2916a64acc9fd4b9f9c26359418084d3034a4a62371c1a1073e01e400080bb029a07dc68481f502be002405b93bf259e073c063806101821b6436d87b30f6a1b0437b87210ece1b8c5cf9217174e03fc0c983711abe37b49a092f1176b001c03a4ba79a4634a439992f0973f37a41b88bb4873f01e400080bb029a07dc68481f5277e2ee45d34079800202ec0a681f71a124efca058dab0c1637a41b88078829b00049df814d073e02ec6848c9f05d200249578da2829b0e7c000800901761d640af80b7277e) (q (ReplayFast.packedGroup 6 0x1de436e87af0eba080c048844b113a0e9c27bc4f109da157c251842907ae127a1d3c6510cf618045ee8c9718fe302495785350ce9080e000920d0ac2490c6f883ad1c2e0ecc10143a383ba02141b883a30002024403680cf01990e8e173806d052a485c0488b0b00020184340867d01821b6436e86df0f661ebc3d287790eba1d2c1d386e30d220e8c91d8a4924de479c5dc82d7093a03345c68a1b09ee0be46df8b51088a3702524c67b0cfa192c6e28a49171948ee5c5921701222c2c030867b0cfa13843258b8d0c0218cc6e0844b1bfb349421783d70abe4da424f46e396160b9c03080c10dba1ebc3ae86d90f661de436692170cf619f47098dcd0dc61384275864b171a378631a8e368dc702443718ccb856a326c4ff43a79616018406086e10f161e9c90b80010cf619f490683a70d222e2c66586010c8a2e32665c61d0c5a37821d3c001241a2c2c03080c10dbe1e943a586dd0f5e1d7436c87b30ef21b0403692171c2638a4275844b074e0ccc44e85c104e608bc6658d84913b112c51945658c1e000444e856501b2036c06880dd0c1637f470bd20d251235a22b2c4890012227430792170aca385c585808503ba327c174806101821b743d78717258a01246c74e17809237a22b2c009161602140ee8489113a327c174806101821b743d787170eba1b643d987790ca2183c90b86590bbe000433f867b241a48ec9218565170e2e2c3008e171b0737a49448d650b46360a70bc44b0b9228346c792891aad159604281dd05d2018406081870aca385a921d217000213ac6f483ad077a375291dd23b1c15159636c87b30e0a00042b292099bd2482494485811ac9385e0008d8f1c2e0eb22b2c6dd0f5e1c5c174800100c208b42e4826b0aca325a906c091241948ee174800100c2365c6f8822d0b920ec4199826aa41337a41d692890766080c6b2489d8012183c24481dd010a0dc490486911716194490b86590bbe2e1c3008b8d0cf619f40008bb90c961a445c58651242e19642ef8b870c022e3444e8091000219fc33e849d094203345dc920f87c203a42655209a412034406e86e2a413367c11682e70ca2485c32c85df01222c2c03080c10db21b6c36e87b30f6a1ebc36087790e421d7415192091b9a287c15a83e119ea12d424f5209a42e384c0488b0b000248242758e29241b03dc5b3cb67094113ae030844b09d548265c38e218b8e38da275c0910ad2158421484eb07ae128c24f4e17877a36326fec73524de371250fc0611c26287c7034df3a42e19ec33e86451bc112263078091091232424ffc03b013d27f64ff89fd0c0227e26f0cb8b0cb219445c686010baa2e1a6ccce1f0cb219442ef8289170d360e2c08b7a9afb018404792b7055e36540138035044e08c41768d7f018200fc36c820b0f66170493282889af702442508029174d35ce06d84d5175d00260048c9c9ac30c0c90692609a47133403083dd1a4534be31585c1099a0374042806105ce030436d86dd0f6a1ebc37b87210eba1c5c3998d251c1e502c0578d9a9a4b0184691c44b0855295e1de8dde8e6b036c0688cdc8273036c26d85c7175d02de3bc84ec801315140ee80850002018400480b70c4e18ac316863f0b821d645dc8ded1b5a370c1d680db05ba0ecc18187350e6e1ebc3c587170dc202bc0608d9509b6502c70440b7800219fc33e81390c4e02dc0048545000219fc33d8ded1c2a0eb452b92891412168c6b38cd78b02221a52bc67b0cfa193a504c315077a491a004c545016e000400484e10c4e18ac31f85c10eb228245dc8a3b8002189c31f875919ae28ec066806d00de4d8251dcdc30d0219f46914a098a8a07740429345073e057c6da84db01a20b845d74759811e0abc01387588013000433f867d001204e6048849d094200a451d400980120b9c504854503ba02140308ce31c2a037426880c10db21b743d987af0ef21d7438b86270c5618b42e0818b1c12502c6ca8335045a09aa004c54503ba021409c8009012200a42504a098a8a02dc00086810cfa01ac50486270c7e1d6452b8dad1b86335c0668d23811633ac16b82b50fd9335e6e18dad07121a0433d867d01ea03ac6b383d1179733ac16b8b4b856a26c252bc091169612723acc6810cfa023c15582af019a08c43ac4a0980d6000433f867d00120b9c5048091093a128451dc0cd07c2295c2654a098a8a077404280611c2a037426880c10db21b743d987af0ef21d7438b86270c5618b42e0818b1c12502c0578d948317134406e8061089613c42af842e80f3000c03a40098a8a077404281390df24d140048078827336b404792b7055e089c09c40b78312061c0c58a3b016e34b40008a091bee0ec41d6833307664e8c6b592811bbd2bde316830294130dc45048db30047009c01182ae816f2bdc0008627016e2ee6048849d094213ec5b3c02901992bde33e80b70122127433f84a107c2132c0148001019a295e0749376816f02dc2a28a3b0316061c0008ce31bda0ec41d6833307664e8c6b392811bad02de2a28371016e009c0118029055e2d9a51dc18900d628ec5048df726aa377a504c08500021a0433e83711b66023c95b82ab0df20abc6cd8e1b044e08c41758a571412389252bc06101ba133409b4a3b80d600040308545016e2bdc1cb83b1075a0ccc19f83b314ae2ee4313862b242e) (ReplayFast.packedGroup 6 0x1bdc0048e290dea492407b8371045a1ccc249888503220a8c251809903420ac40558cf4971b002400086590ca2177c98e8c9f0b92251c6208b6f188a0dc434886031b660c3462146b780024d84313806f0c7e0c346cb8daf05d608b45db457d8f6a1d9a05cc60b0171134604780cc884f024424e414d971a124a05cc009010a018421384a5029a37dc6c78de903ba01bc90b8ded09a20e9464f80c10db21b6c3d987b50d821d9c97b83d7002a2e3421e80b889a30004313862b061a17046fc8da708c60b9498244a589a2133494b414d83b6109c00480850002018435b83a501821b7c3d28789263a01bc0a68d9b1b3e1a444af856d0b02355c24cc0f30199053690b808503b6018406086db0f6a1d9c004849908c212946d4837116ee15f40ed808500121b6c3da86f7144205340ac8e2a9b531b7c3d287890db61ed43b381db0012021496986f4894b10f4037808503b601841eb8015017302e421a44998db61ed437b86d90f661b040ed8009010a018424c84a506e201e603c81928afb4bc497744a5a42e01bc36f87a50f121b6c3da876703b6002404280010dea4af4348856d179a15f42528d7d061a124c2738c4a894b4d146d8849308d212946d4531d8cb219447078e130bbe1a446228b771892256c300837118960c346d546b783b60024042800100c24d84313862b00de485c31685c1061a1adc98e8d9b1b3a361c23182e706e203045bb86d90f662d943bc856309e14c760ed8009010a000403082eb01821b6c3da8767260a118c70e8db50926129c1b88cf3110a03a4066530580c2030436c87b30d8201dc002820a8d6f076c0428061000e4c146ce84631b0e1adc17380c0861b023c155830d01991ade03086b6a60b00540ed808500c20bac10552f7a5e2124c6d384a7058a3382977c6911c354b4e270867f0cfa4af4348856d09c6124c5f39345058a131a95ece1b1b66124c16284a719e1126636c87b30d822e32213c009010a018432c8651083e133c2259361074a177c2138df71b1e327c0ee85c90182311462086d90dba180c3d987af0ef21d7427885632579109e20f9361074a112c2678085000201840ed80c10dba1ebc3ae92bd093203cc2138b6781222d9a960c1570685109e36e87af0eba1b6c3da87670ca2107c32c85df099e002404284271a4a4b0414485c909264bc425392d19b0e0b1466c52c18dba1ebc3ae84cf0012194420f86590bbe109c6928e219c42367a213c3dd084e386c70f869118891266267844b083e4d8436e87af0eba1b6c3da87670db21ecc3bc86c10012288424c8091093a128425183d709da28c469244998896133c20f8009010a2e3469282890b9212646cd8d570c022832510c4e10cf619fc2d180091c6635bc37a858114414af620f8429085e0f5c1ee924f0512387a959cce1058a369a5dac061176915960ed8009010a004c1ee819306e21592958c001075a1a0433d91eb26d94ab606092e502794a9633d867d26c54a661eb83dd249e38525dacbb508514a366f891eb1abd49fe0c081d124c6357c19f83b0a4cb03a496d5255a3d64a246f8524f81221282926d2470199492e3168b8b0c122e12921cb85171618245c44b85a6662e125abc67f0cfa024c25384c716b22d6c3068b56a4770cd4904c5e515bd385e6ad91eb1b89384670291eb1ab20b1466a4e0599da0b146d74dfd9b720b1467a4b838dee1c843b38b829be7024425083e10052127433e920d019a03a48fe4dbf87121a0433d8e0b1b8247ac6b283d11b070ed45a14c8d800215d42bd86270c5632149b29404990b0bc405d940b0c4e18b427884631c212ee603080b8976f018409b4b8d80c22ed25c1c37105ce076c04287330bca12541548895054e128c008822b056206340d08099190a323402a80ac94af0a249a44a498002120c9a284dd099e36e46bd8dae9467023c36c87b30d820184157823125dd2276113820a8013182c00446f58db21ecc3608cff14391b8e19a93ec816b13dc05a8daa89ef107c26a84f68c370b841758d888c1f19ec33e86270eb2193a305c0010af1159620f84f7816a36b21d1ce3307460ba426e808500c208b42e4820a893f13dc04281db06e2127a27bc0d101ba1bd224fce3305d213dc90b8e0f09ba024403080c10db21ecc366849f1b9228cc2b28e2524de332c67845658cf619f427086330c962e343068b88893f485c27b8e331c1e1374174806101821b643d986dd0f5e1d7436d87b50e421de4000920d1c4a127c69285c31c5d127e174809107ae005424f82a9094637cc30184ec89ef485c7078445089638148f38e2489d7170c5c144899b3638cc32c86511c1e177c1d3c5c917050e8e6cd8bb70161080e0008a570759002664e80090002183c24485650746080c06c80d101ba182c70b80b084071224004860f0aca0e8c64f82e901222c2c0ee808500c2030436c86dd0dc21ecc3d7878b0d9a1de43ae87a7040602c46de8397074e332c30543a789d618cc27b861a84070024585808503ba122430785650746327c174806101821b743d7875d0db21ecc3bc8001241a080c1d38001241a485c33f867b24862e2c6c184f78122018422586e30c0213da371c44b012201846fe42038002483404281dd05d2061c10183a79be24abc6ec420380c2030436c87b30e0a485c000920900c2030436c87b30e0a)))) (q (q (ReplayFast.packedGroup 6 0x1df451093bf190e021403080c10db61ed437b86d90f661de436080090172138433d867d0c961bcc225800109e20dc403c44f19b7218cc62584f10d2215ec2ba8db29443138405c867b0cfa1df4325841f0012021403086590ca20e942ef8a210182076c64f8a091b79288622586d90f661b049854a098c66057a4adc6910b9231123bec0b909c24a923bdcded0bca311a03cc009010a018403c46f3a78237345b88b770d93180c5b946139b9214a468f42fb883e36cc6d68d1d07ba4afc29486f30ec610a20afcc4b188e183462140bba6ba0b946c440b98012000417880b900da057c17d861301762c2c64f84d909a603dc066895f0c22254a309c2fb083e135426d84d3241a282c18044d39c4a38546f9857485f7133c26984cd094a49242ba940b1be638220afc0b900020bec0af81db24fe4a2492a8c3682bf0bec05c93bf00da0bc400480850302000403086810cfe057c3099289075a0ec41d98333067e02ec64f877b05d2030436e87af0dda1b2407b920d019a022c4a981c90bca1f546b381a519d51dee0008daf1ab2347407b80ff019a4e8c04581a519b51b2603093b31a55184e0af82fb01724efc03682f10012000405d86130ef61df41fa46139be2327c07b920d12b603321facdb91b4e36bc34880f70de90e8e1b8869116ed057e17d80b9277e0024000815f07624abc1998d7d193e184c1fa85790745184e0af80b900020ec419f82fb277e002404280611a56347490682e91a520304700857d0db50fd604280ff0a52305460c861325cd057e17d80b9277e0024042800100c2057c64380c10db61ed43b383f50d92021405c93bf05f6057c0368009000230d43bec37116ee221434880cd01ee38a20afc2f100c2189c3158a0b02be17046f892991c4e0b9c228931a87eb369c6f88c9f241a38046f642fb8172000417d81db24fe4a241cdc579186d0bee17d80b907364abc3058dde87370bec3be80b900020ec419f8333075a4abc94484e1277e002433f867b0aba38342d18c9f16ca189c504830b12a60a6c3fc42fb81720214000806105f6342406086d90f661cc43bc839b07ea1dec508c5791bed256e4ee8dec8ef74efc00480010c0f15e424cce0f1b6638cc90b83710c0e386a1fad40b191a383a1cdc08500c202e417d8d0901821b643d9877907ea0e6c64b43f581724efc03680090002502c6428de91b5616041b88d65110a126217dc0b9277e0024042800100c20bec1fa8c8701821b6c3da87670d92369c64f8df71c0215d46f98dec8d931b6c3da876701724efc000849f8af200240428e331b66127c7008e1a87eb112c20f80b9277e182c6fb84e1001201c46d98d2f06e20fd470d42fb81724efc004808500c20bec64380c10db61ed43b3839b1b4e327c7008ded01221b221cdc0b9277e01b4004818100020e6c07980cd110a257c34893ca87371b7c3d287890aba02e49df800914421a445bb856d06e216046ac42fb8896138405c93bf00da0024042800100c219fc33e86270c5a0bec1cd8d5f01e60334045809119c2131c6f68565894e23ca1cdc55d0aca284217dc0b90c561704313862d277e01b40048085000201843bd80f3019a0244442895f05f60e6c060477b8aba112c20f84e10012021403080710cfe19ec2d1877b12b63564060837105f60fd64428b4d093a12841fa847a8ef7160450689410ef5383604280611b460ba406086dd0f5e1bb49d98d209c030f74978477d81724abc3be43a3874636ca5b2cb7716da158c5b24d258a5204f261bc1db03ba37da61ac0b9277e30d46d1456589c219fc33d81fb0b02168c2b24c3584f602e24adcd5f05ce35622b2cb6d187630d414f839b1b4d0bee36e87af0eba1b6c3da86f71a4634942b28dec8173000405c8c3705f615e44ad42fb993e2c2c26c82fb241a36c62bc8e1a986f133c101c579094902e605c8001075a0ef49238009040630dc6cb80f7241a282c0668d95193e023c4a985e51b0d30de05c8009040636c464f8001075a0ef49238c371baa376490b80f71bae033404789530bca368a6d8c001075a0ef46beca0b1bb130de10180b900020eb41de924700121964328841f26c2327c2ef85c91bb2252c5c6c0f70199080e05c8001075a4a24004867f0cf613842bc85a30406355c6cd8581187630d44a08a090c4e30dc3018c9e84074a245c68001075a080c5cfcc9f0622189a101cbb709c200041d88333251219fc33d85a3173e080a5dbc001075a0ef49448d5c973f021403082ed0012160461d8c350c1a187e30f80c0971b07740e88d6a94470b9493040b98172325a4eec08f2836254a1c8cc9f1b1e1964328841f0b92177c4a3894b019902e605c800900020e442bc8a2289e700042ba800903021a0433f83011c16024424e926f23ce47ac2c584f3039238045cf8e0d08b62772511c95b161638cc26e84d914464c724add3610c4e485c31f8e2509ae38521c8c60b07211ade18582aa8723076c05c8009010a000435b83911b36365c6cf869101ee256c37ac95f01990e460ed808501721adc1d28009171a107c90b86f5176e0dc45b8839116ed2ede90b841f00de076c04280011b522edc6be93449b5338946d980f709a12ede037800900021a444af80cd03021a0433f80f701d203cc7028d69039227b60d289ec8deb076c042806101821b6c3da87670e42) (q (ReplayFast.packedGroup 6 0x15e46d5845105f5127e2788001017201e409c813f0eb218ac2e08d7b1b5a0ec41998085030201846c392b126ba187c35d92d4827f00041d88333075a0ecc0308daf011e4adc93882af1b2e0ac411382df253d04e6278807901720024042800100c21df409c93bf24ae030436d87b50dee1c843b3813f0c42127c3038df1193e37a490b8ded13ba1794978849700260054251818f054a068415882b519c203ac0554607a4ae1df40428371110a064c0c886c9002203f40d082a305620ad4159877b0746181a24fc621027e01e43be808500c213c405c8139277e495c06086db0f6a1d9c36c87b30d9a002424f8df1193e38046f6809124de332c670449f8c4204fc03c877d010a018427880b902724efc92b80c10db61ed43b387210dee00240008371110a064c0c8801101fa068415182b1056a0acc364877b0746127a3bdcd1319ea361402c877a8d932ddc5b8867b0cfa192c3648e288c43494c09c413f80f21df4042806109e202e409c93bf24ae030436d87b50e421bdc09f86210c56502c2e08de9175e37e2310c06d01720024042800106e222140c9801105460ad49528d7b0c56033451d85c101d633cca058d7319cd04fe9df862b281617046d58baf1b6904e603c877d001202140308621074a030436c86db0dba1ecc3da87af0d821bdc3b38717027204fc3d38df11bd2363c64f92171bda02bc97885c107b647b46f347a780f21df4042800906e2064c399c0030c3b0184039413f827201e43be808500c218841d280c10db21ecc360813f1be237a4037923d23da379c02089f4827f188405c80090cf619f409f8d9f0c1618746cd413f80f21df404280610c420e9427880b900121ccc09f87a693eb01dc21e84388f4f04e431084f10172002400086810cf636e46d5806f0c161264348895f019a03d41e892b91ab11cce33d867d1b5e192c71487330b8228c40af4733811e030436c87b30e62187c1058333044e49f415682b105f904fe047813f09e104e603c877d010a018431083a501821b743d787170db61ed439086f70db21ecc36084f10172002420f873302721e9c1b88d8f258a327a3d3c6510cb2177c004808516e22ddc442819303222dbc00880fd034218341518d13143e0ac415a805b19ea1dee07580a4827319443108659083e177c1d280790efa13c4004808500c204e46c78da7193e023c2e48c410416311411386030de70ab41588a40827301e4310877d010a01841d280c1027228cc6c34139801201e431086510cb2107c2ef877d010a01841d280c10dba1ebc38b86d90f661cc4278877b011e04e43168a4106060ac493e82ad0666089c13141398ca2196420f85df00121bcc04284f10c1638cc09c8e368ef7107c6dc933f0b922dbc1cc8c44827f0abc09f82aa8e67194432c841f0bbe19ec33e8d970c9638a4379c5c90de6310a310c0790efa02e404280610e661e9c94180c10db21ecc36086210ef637a46c7822d177247b46f393911bf11dee042806101821b6c3da87210dee13c4004837116ee22140c981910022068415182b1056a0acc3bd806101821b743d787170db21ecc398926117720e4c9b7462180f21df4042806101721e9c94180c10dba1ebc38b86d90f661cc427880091b2e37c4116926117720ccc310927d15ed1e9e05c80010f4e183c6d347a780f21df427880b900120214030865d0ca20b8406086d90f661cc44fb86270c5a0c0ca00927d1ab24b041a5477d83b607449468c368ef733644fa8d708e67107c9b0413f844e0ac409f461d8d22191c62486590ca2312c300856d8bae3112278c0b9192501e603c84cf0c1612920a6c371066a2b5a03cc0b90efa012427080b90cf619f43be864b09e20024000814d0ada4efc3bd80790c3a181a03cc77d0ada4efc643808500c2002427884e1017219ec33e864b029a1dec0ed80c10db61ed43b387210dee1b643d986c1030201e22b6c00107361df41d2814d09c202e433d867d0c9613c4004808500c215b464f8d8f0ef618cc504808f0b82290410582b1270515b63be83a5010a018406086d90f661cc40a684e1017219ec33e864b001215b43198c4b16e60e3c181456d8e66023c3be83a5010a018406086d90f661b0400484f109c202e433d867d0c9605342b6806f2492367c3d38077087a115c9e18e068f4f021403080c10db61ed43b386f7001200e40038003000a00ec249818f027e33d425181a1056202b2399c77d074a053400085790e651dee64f8de91b4e18cc90b877a827f021403080c10dba1ebc38b800924b604fc1314733810a018406086db0f6a1d9c39086f70db21ecc36084e1017219ec33e877d0c9613c400481810932187403cd2491b724f2c399807916e61394249461d8c661a44625456d8cb2194470985df1411053627080b90cf619f43be864b09e200246de8dc11b9a485c6e1860b1b921a445a681db010a018417780c10dc21e2c3d386df0f4a1e2436d87b50ece1b643d986c100121a442b6861d09d2139c0a64b4d989218046254a2181724a924fbc0010c1d13c627080b900121964328867b0cfa107c3be864b09e202c464f85df1412057c6c485c90de727dc62044f180020e6c3be8a21277e321c00480b909c219ec33e864b0de6112c042806101821b6436d87b30f6a1de43b384f1193e369c3198e0112ae13b464d8dec89e3) (ReplayFast.packedGroup 6 0xf7426a80890c360234000819f01f2497403080c10db21b6c36e87b30f6a1ebc36086ad0dda1c5c09f8487093b346c971813c890f0234000819f020603e492e8061045a005c01e8cf7066a498209fc08d0002067c0818d01261e361a05cd28324ae368203cc0090336000405c80791a82327c046819f0066181409f80798172000433f867d00f24efc067860f0dea1384048849d0942483c96d40798012000403c84870122485c3bdc4a11a8a00cc0cf448780f202e400080cf090d1d660308d311b72367c0ef833524da13da38cc71924c11abe0468001033e03e492e80090336018404484d90bca361c68e833502761bbc3d286df018203640688d592546336a18ac009017e0234000819f01f249740308db91c6613dc0438b0b0dde1e9436f83150181121e00480011a8a1bd4037808f05560c1c0664079800215e432880b90cb2107c2ef83a50012000403080bf00f2120c04884a100660f5c1f0923f1a86354c6a786af088a1374348842b13361d743d786dd01820344243926f19a101e605c800100f2033c3ac4767811a00040cf80f924ba002405f8d31136a367c19a92e7062b036406883148eb3194432c841f0bbe00240008d491aa634dc6a786f501ee1a442e4808f1332033203cc0b9001202fc1d28001019e037420f83010012354c69b8d470b9201e2067c6810cfe033a37ac00925e91af668e93a31ab1183e004819b000235246a9920d26cd080e3288659083e177c6d982fb040513de0308d3109da367a279c1df1a6234a4278c5e51a3913b619a813a862b35bc9518cf485f736e42e48d86840736e46c38d1d0d220cd4593418b8012322205cc00900021a0433f82fb1416002400086810cfe062c05c8a0b0012000427784f109da080c18a44ed89da189a18ac6270c56170405c8a0b090e002400080610cba19449b0806f0af20c3418a80bf0c420d2c92e8d3705d64f6a278c627083e13b49b044ef8cfe19f4046808b0122334426385651a8d13b6000831325b5134e1758d8687eb171c6a840b980120004340867f01720bee0678d408173282c00480010d0219fc05c818b9a92033e0469285033e009408182fb019902e600480010d0219fc05c80cf28160fd46a240cf9416121c31585c1019e0b9c14a80090336018433f867d26c2485c0c5808d011634dc6a384c7099a122c43b8907073a4f6a0c5ca0b090e4d8490b806f0172189c31585c1019e0b9c0438009000201842bc80cd017e129407980c10db21ecc3bc818b1b2a38742319304831718b450584870012066c24584ef09da118c71785811ad902e650584870c4e18b431585c1019e0b9c043800900c2133c225860b017e030405c86d90dba1ecc3d787790eba062c2768d4f1c36128c046849c890f002400080d901a203746b48ced25463522067ca0b00120004340867f019e4efc69d83f5811a4a140cf810325b60bee07480f30399099e94786c0827f00240008d411b4e023498140cf819e002400093610c56189c037841f0b820c349a28daf1b0e36d404484cd05d6118c2bc80bf2609033e06880dd1c0902e6004819b091602e205fc1df03c634b492e8d4e81730224225806100f203042e086d90c461ecc31680b680f3018404486bd1a4500260008079019e036406d800901721cd46ad808b2502493205cc00900f203645db400984ce0004004807901b6034406e80bf027e033c05c8ce1193e022c9378ded0bca253c06640b9800201e4067800904ce0dc444280b884cf002403c80db01ba02fc06c82670e6a385c6de8dcd1b42022c6e492b70d22362417d92fb18890bee03c80db04ce02fc39a808b1b424adc91e42678002002403c80d101ba02fc06c8e112566099c03693bf07ea36ca133c07901a24b4406c80dd1c2202fc6fe80010012033c133931d00de36a434886f484cf1964328841f0b92177c4a38c450d2236a209fcdc51be238a4702837107462dc42f284d282734a6c3ad40bf800204e4505807901ba036c1338dbd06e2002406780bf0e6904e603c80dd01a2036c0678009000237146f88ced1c0a0dc405fc08b01732204066407981720bec02482fb027201e405c8001075a0ec4315862707660ccc316813f144235ec13880bf2562121c27892ff1b3513c60308d60890f370c26b8dc8827f0004133860f027e35ec6d684d7256236ca17dc13901720024340867b05f6121c58584f109ee13cc1b88b7116ee184471991eb07a235bc364c3b5167513ce09c8487161601e49c58c9f1bee485c26e84f2890f0bec09c800114421b24036940b1af6121c6f484d51bd9121e31380011af600241b88a3b16e2221424380cd09f62d4a364c13900021b249348a108d93002405c86810cf61b249c086208d9319743288a428d770ad450a4621a4fa2bba17dc13900020bec5858c9f09ba13642bc92968c0f0ed457744f782722c2c03c8e291c4a137426c84f3242e3852278d2c91b990bee09c80b90002183c17d934509ae182c6d942fb949213da133cdc50eb2368209cc0b90272012409c8001076218ac13881390172000427882fb05ba181c95286270c5a0eb41d9808500c24ac46cd81dd04cd181e27882fb05ba000409c830387620ccc1d683b300c2498438987b30e620c0c24fc62d0c4d0bee000813907620ccc27880790172018409f8d7b0eb236d424f940b067e))) (q (ReplayFast.packedGroup 6 0x33e11180ce84870a1c1a1422382aa062e0008c82819f282c03580010cfe19ec33e80cf0336351c6538d491a6603bc0668579011613bc2d18d4f098e122c2c088f6819f282c0588077259e4d8431585790b82033c6cd8e1b1ad63894032822d099a04fe070820a819f282c33d867f0af2168c20f806b0002033c8f883970a8a03bc1b88e151ace335c06640cf941619ec33f85790b4601ac0008b6506e232d46f88d5f01de16044a080cc817b38540708d668167000465480e1197d02c60008caf050e368a03ccdb90cb219446d585df05f6364203bc07705ce0b946c7407789a6369a039cca7050e34fa024c333000218848f882871bae01062a28dde80730a8c008822d032636542a28d9a80134dec3114001800200e4024800907620cfc0209289019e498a020c041001200e400080b08083002401c807300020104046806d250a0eb433d868107620ce414b40738446010601c800900020ec419f93bf0092498c96a86f525124d92004c0010012024403b80410013002401c800124ba0eb41d8824307660ccc2bc808d0002067c07c9285034249740248073274607846b540739a2e075c696400980e6012405980bd0072002400080611a6e34f403c808f24e20abc15883ad0762089c95540798012012405980bd0072000437a83031a75012601c80010092062c03c80b1827e02c203cc223000200e403c818b8092024400080770092010603980091a6e34f416f8040809300e4024800107620ce41d6806d0d0219ec0c5808d250a088c14bc3d504320332111c001019d062e01c8049000201e61d88339001234fa024c0390cba1944024807924ba088c05dd3a1270a0ef41a3407981b6036401c8009273634ca024c039000219743288049075a0ec41d9833300f2023492e9285033e090c1a381a1006203e41de82af01761af203cc03900020eb40048d3705be291469e404980e600e40248079011a00040cf8025250a00e49a880730e6901e60398039001234f46a38d3700f2135c2668d4f2562352203cc0091a8e022401c800100c2030495386dd1a761ebc38b86b3076101ce01c80090002197432883ad07620ef414b83468073002400080391a8202340cf803326f2002401c82f31a8201e41119375033602240398d8f277e369c05c85e5193e062c9d481e103a637dc9b28d5e83171354a058de880e70224004803905e635040468001033e040c6839285034201e41119375261e1b0c3da86cf00e607840e98df71abe4a349518ce1094e0272039c079007236f40048d41011a00040cf81031a0e088c98786c10f661b6416f808900c2030426b8a10807301e40048001007201cc9df80b9027e121c90b8091001200043bd80910002062c03b80090002018469e8d15259e354c06d84dd01821b743d7875d249e0f5c1f08d43088a10a429485791a9d062e004806124ba34f49678d5301b6137406086d90f661b0492783e1169d04fe0368ba7254901ce03c8073007101de0cf8033094101ce30d8041a42e002400080610df2493c01983e1247e350c69e8d451a6e34ec020844501b601dc36087b30e260fd405740398012066c0c58039277e1bd492e84f3031600e49df86f5011a00040cf810300f2088c8fb806100e634346d6803d010e33f40608b0b1b6101ce0c58039277e1bd40468001033e040c03c822323ee018404480730182135c26c925e80e700240cd93bf00c21b643d986c100e6179451f8d0080e71b643d986c100c24a8201cc0090002121c03c818b027e0e9401c822324ba183c0c583a500f204fc01c925d0cba19441a5839d00e6136464f4073a71202240468001033e03e4111925d00c2030436c86dd0f661ebc36086ed09ee13b416393d500e50b1e044806101821b743d787170db21ecc39886cd056200240cd82ff24b6180493e820b04d2122c0028229066a027c68c82c7199913b60308d1f09da36221cec08d0002067c07c925d0d5e1d6201cc0090002354c37a8d3d1a8e351469b808909b2121c06d808f0012066c03080c10db21b743d987af0d821c5c01c8d15066a187c1318601044e1bca01cc0db001200e4080930f19f100e6037808f0012018467f80731a6a00e40208231006e0f7c6a1413f831601e4004819b027e4efc37a925d044613cc8fb860b0dea0234000819f01f2497420f83010012066c030839d0112030436e87af0dda127427885e5136a04f2278c0611a4a36ca24ec4f11a610e760308dad1a52386c043852925590c566e18da10bca373209fc605000215e40c583a500f20e74046925d044600040cf80f9083e0c04030876701821b743d786ed093a062c03c83a5073a49743b3808d0002067c07c865d0ca20d2c111841f060204fc18a93890562184a3b3c651083e19642ef80891c3e34a470d82890a5224aa309c41f0ca219642ef80610ece496c52085c926660e2c30f43159b864f4c68f861301124b9a09fc39d24ba088c20f830100c204fc1018315010e295a1cec41f0ca219642ef8301001219ec33e8d531a7a351c69b85c90efa075405f8d3323d6192c6a48b850c660e7463c477d8b9202240048d3d01b62ebc6a8418b80f2062c0468001250a067c012810300021cd633d867d0c4e033432786810cfe03d407581cc8c1f36543718d288c0b002400084878af202fa111c00101b2036c1118734827f) (q (ReplayFast.packedGroup 6 0x2140e78077016207ac0c1829706e20e9c68d8d971aae018c07f84cd01c2030436d87b50dee06340d083f5861237721d3c1eb00020e9c19a83f5194910ce2d38570874f08b4032862b0b82282c0e780cb0cfe19f41c88adf15ae09ac260848f0e360f7c3c586e1018202cc2358432852f07ac04281cf1b5e35646c38d1d099a038403283350c3d060e340867f0cfa131c0e4818306e20e4410483351b2e355c1d38cd88413345c69583a71999060e6d78d591b0e336c68e84a7034a0cd44e040b18cba194409f834b141601e420f80730196000433f867d03f202c4104862123e2060c1de83710722130423593c28413189c505820906163772058c67f0cfa1264263829706e20e441de833501610a5e6d78d8719b6060c253833515fd04fe039862701921c3403981f51416079c03c841f010a01dc14b84a106e20e5c2758d9b045a04fa275c1e70d0219ec2a28621050e0f3a09fc06503ea079c31585c11416073c9f18d6b027e3892250c67b0cfe168c6d78d59030636cc2c08b1118760e645b6448799e235ac71283a7834a129c4e643978cf619fc2d1800123e2330c65f8ca90b022db21c8cadf15ae122c568429780e607d4505867b0cfe079c2d1865d0ca20d0c143800123e2330c657837116c901e603c82898002088a03cc65100e64d8432c85df0192197403c8d951c3e0a241d393611c3e0a2432886590bbe1a0433f81e703ea386c3488d99188a0dc40c38dad13f20b140e4407980e64d841d286510cb2177c1809307010a073c06486810cfe1974243834b00f207ac14b8391052a4eec16282ab055e07241588227072e13ac6c98d1b1aae4b446b883dd01fe069402280d3002e128404d44eb866a349c68b8ccd0b92034c1054397872e28f44d9839795ba2c4c0c389c48723194432c85df07220e5c6c98d871b3a0dc42f284ea852f194432c85df0d0219fc6cf8d311c260cd471b85c715ba2c4c9e58187058a07244e240798cba1944243834b00e64d84064829700f213b415544878ca201cc9b086810cba19ec0f381f509de0a1c1a183cf008218821d3c34b1a520cd456e8b23164e0dc41c786031b5a2bd435b8b24872f0cd41cb83711a390e46648830d86e248220a7c001195e0dc41c840b18d52188203cc0791b6501ce058800100e502c6058808f055e009c000814f196a03bc066414f810a0c34058808f055e009c15582b1058a4eec14a865d0ca219ec33e81db074e107c2bc8b8d090e053c1a5923d0c8a134c70e8d951c3e385494b862f0b8a1a4463c44d38cf619f4322867f098e126426984f3077a0cd40af8d970c5e3672279c4f3165218343008b2e89a7367c19a8e291bfa1b142538afe890f00041cd8cbc829f02c42bc82c50d0219fc32e86510cf60a1c1a1814f02aa072c1e7934f009213c21cdc001198e1364656806507350e9e0ed8085061a02c404782af004e197432883a706962e3464c867d0cfe0b14263808f27760aac15882af004e02140ed84870ca219642ef9307044e0a5426984f70aca0a1c6c645658cfa19fc26383351a56333469384a716ae17241cc8bec89ef0b1414a84f30aca4b4427b8d9689e713cc58945658b92382c67384f7894e2c0c3068b0489e72c8c2458b0089a702146988e291bfa287470980ff09a513b627983bd09d913ce32886590bbe13cc6cf8d931b3636742a285c3162513ce6858b13161226cc4da8e12890f0c049838001197a2e341cd43a78ca20c3418093070162023c1578031004e0aac15882c5277619745c683a7090d13c64e489bd071e26fa277c6510cb2177c0008cad198e32ec8f8895b19850c36058808f055e009c186862689db0c1431044d387ba011425380d7013e005c250cc950da1126633e867f098e338c6958ccd094e2d4c5f3839915fd121e000839b19790e9e143834302950e6e0008cad197e32ac65082eb008a129c06b80cfa64e027a058c0b10736121c6a040b1800202c406792f51922088c32e865106960dc41d38d951a52387c19a8ae50d2236c2244c78b0de205021d3c3710cba19441a583a709122dc424e85e5066a367a244c3a70af20ef21fac2871a410f5e1de84990c420e8c1e38de4877b151467183351b350e9e1b88ad715be15142f2925e8447088c65a439d937a0e4c4e54397866a349c698849d074d0e460008cad194a48ec66343399b66060c181c6911629033e64480b1019e4d84037841f0af2282c32e8651069619fc33e814d01de033404584c7060637b41cb8df10aca3382181c371108e221444a887719c6122c19a8d9484470a1c6e8414d8cba19441a58001195a329465a91f10299033e505865d0ca20d2c000867f0cfa32bc6d38dad1b0e347403480ef066a0334045886510ae131c245884e816302c406792f5060615e420f822301de01ac19c8ded072e327c4ee80cc867315e420f92f506720e443a4929687230dc4077806b0bca2254066433986e215e420f80ef00d61b1444280cc858f38cc33f867b058d0c0e11180ef060637b46f483910a8a2842181c6510cb2177c077806b06e20c0c6ca8e091c3e172444680cc860715e414bc371052e17945c5869109110a5e32886590bbe384c7198545052d0b1e2d182c71c510bee2f29242858f0dc41d18b6d0b0235ba14bc371074638845b74223800232d465e8cc706e217945b8857923e1) (ReplayFast.packedGroup 6 0x6f4060828905ee377c2509260851347ac0ed93dd02aa0ef20dec67f0cb6123c2428b590976058428f8b5e8073021437b8721037a00e20abd1eb009200040a691f102ae0a2219cc3710092186c0ed80850d0219f416b84eb06720ad406a8a150fd228642a2848f1b36030411693cc89d700048f886bb1941134e8f5800119620e6c6e443d7a3d600041eb8cae894b012430d81db010a1a0433d83d1094a361c6c48d5706e20ed406f886d16862cec24785450182366c36c85750f6615ec3828204894b01cc2bc839e89430e4c50d828505a512660008ca916963282244c6df01810e7e032867b0d0201241e8861b03b6021403c8183073e0dc421a815b0a8a35ac1da80df1686123c06086db0f6a1bdc3908039056636041428dde82b719ec34083d10cba19440ad44358cba19446e483f58a8a056e144815b0c410e7e049867b0d020f44270865d0ca236846ac839f0c0e0a240adc15b0695060e340867f0cfa0b5c0e4818306e20fd421a85451ad62d2c6784435967628541da82b519a90fd66ad8cdd1b9206942a289ce8307368466d8d591b6606941da854513ad01e60008caf196232a48f883710d9101ce02486810cfa01cc03c8d8706e2060c21a857509120fd416982851b1912266c48d871b2e1a0433f867d05ae131c66c84a7056a284a21acd8706e210d46cd418380f2361c1b880491b121a0433d83d11aae0ed459d854524b101e6024807300f215e40c14487899a4b5a1fac0ed042e4cda0c1c0650c36076c0c183d706e208b421a8e25099a0fd221ac67f0cf615140b7859d16c90fd607680851b92038c06086db0f6a1bdc39082a3037b0ac499b81bd0342344407e818c87af36cc1cdc545041305b414441838d0219fc33e82d7098e060c1b883390412371471282b50a8a285219cc6810cfa0b5c66e8cf10a8a285463a828505131a0432e86510cf60d0c1e686208413129c5098b53056a15146e441838d0219f416b865d0ca2368466d8db31b5e15142538a2516a62f9c63a8399050a0d0c57f4079809201cc30d86810cf60f4403c857901ca01940ed808501620dc411681830db61ed437b872105460ac499b814f034206440c680ff19c5060e0a88dc51ad2389406f93d682a3133406080e301c2356a0a7c0e50d0219fc9979336816319ec33f85a31b4235646d98daf076a15142c08b9a80f319ec340804907a219fc33e84c7039215e4340867d05ae19fc33d85a300f20dc42438545139e2d4c5b68b3b142a02640fe8cd480f319ec33f85a31b42336c6ac8db31b5e129c1da8581172501ce30d81db010a00046568cbf195e32c403280e3099a0dc411680c10db61ed437b872105460ac415a82b3194232ac045805500e606f40738ca3014a03f40d0818c80e70dc42bc83968093000432e865100e6032406381cf009235046a38ca71a6e022403282eb00f24bd46a993bb058a0aac26c8d3519a20ac402280b1019e034c2b38d330d22079c0b7834b1a2a352c19a8525161d02c60008ca7094612a42538d431a9211d4184850680f334dc17580651a8e02240e780c9141618ac6a485c1099a02c416282af19a2089c03c40b19a8e282c6a484cd0c56170469b81cf029e035c0708cd11a66081c058414f85d601949ed404980920a22058c62714160fd203cc0d7041501260248001197a0a1c6eb404981620e9403c807301921a0433f865d0cb21944024834b030607ac0a793bb058a0abc0e4803502a20ce40428001195a32946638ca919563284032833509b201140d280d3138e4cf424589c282a301cc064814f055e00d415582b10d0219fc0c181eb058a07249dd82950cba1944024834b016201e404281cf0196196433d867d0736131c32285d70b7210d42388671048613cc0a88209066a365c5ab92d082a31a0433f81c9073227f40c3934f02a21882121ce2919ea129c5f5414f80e6060c32e865100920d2c05883a500f2032c32c814f048611bc96543038bca4f3a17dc06527a10a5e0d289bc8487053c32c86510cf619f432285d704860dc417d86590ca2175c33d867d0c8a19fc6cf8d311c6e0cd456e839115c213042f0846b159d090e6dc8d87052e17146da41838cba1944024834b016201e420f8073019219640fc8183052a0b14157803504860c0c19cc5d723d10c0e0008cad194a331c8f88cc3066a0c0a121c41f0cb219442eb84d28307090c1b883d70305090e6dc8d871a3a0cd419c4049816201e403981e703ea012409f846f0196196432892ca83072b7c56b85e50d8904fe00086810cfe331c8f88cc319520e8c65782c5039227b4650404980e607d40f380b1074a01e420f81cf0d0219fc33d867d0306090c24482c5098e072414383cf009204fa244c08509420dc41638e331ad6389426c85e5170603843da86db111e0302163c54507460b1a121c65d0ca2090a0c1c67b0cfe168c0008cc723e2330c65f8ca90d22160461d40b180f2021403981cf0192282c31586270b8218b40588d951c3a019417581831a5203fc19a8489045a4b7c13544898e1a36b21d3c33501fe0bac0328371045a2b5c572826b0ad2122438d41839c2a107c0e780cb03ce07d46b380bd1c36129406086d90f661de4506843d08aa4f0c70140b180e6189c064870d016104fe3108391030e13c2058c65d0ca204fc1a580730c5617043138a0b00f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c97c40938c4e18b431580f12816076c33d868107a24efc05c92cf00da060c049808b019a07e413886210a8a0e846b58e0f281a0ed406f806725b20ac44cf40bd80924a9203cd3bf000232bc6588ca902b60dc403c83b528162d0c59d92a50c4e32ec2458b35198a13d425d8b33088632da024c03900020c5401c8001027e02f40248039277e4b3c13e81db277e321c03680010cb219f46638caf09b217941b88895111e2e0c3da86db0eb61e8406080b3171a07d4652838d19760e4431686190b8247b42db8b7c872300049df8caf06e21794340867b1712492c13d8271079e0c0a1c6c4d900020f741c6862d0c32170c662438d911e2e2c0008b890c1210ac218843d0a4e47cc2c58cc0817b00e4000831500720124313862d2816282c9df92cf03b60e446d68e15017a382470e82e700ce133c22480c1071a1b621c8c1db007218ac2e0940b14164efc967827d000232bc0598cbf1976331417384cd00ce0f7419cc4492635012601c800100920c5613e8cb4809300e40008049027f09f465e40498072012413e813e826f377c2a28da307463792024c039277e282c13e8001195e0dc41cb4039809200e40008ca702da34fa024c0391a6e01946a380890092350430d8d3d03361a0433d83d11a6607541da80df026e4bd46a9808f09b2030436c87b30e62496ca0082b10c022274156413781be35041da8d3700ca066c09b848f0c0e0ccc5ce41378112127c06f81d500ca4be2057c22901c6133416f8065026d00e664b80af055600e2186c391071e2c12181c37106050aae0f58578842300046578cbf06e217945234039807201241088e1f1c361a4470f8dc31b2a1964328867b0cfa0c52108c2ab015e00e4024833904220c346cd86590ca219ec33e86470bae38bc31885c517622e141c78c78861b1964328867b0cfa0c321aac001195e47c41d18cc286730004663839b1c650aae01c80490cb2194433d867d055636546e18e1f1c361a4418ac6470bae387431885c518f10aae33d80490d020f3405780390cb2194433e82ab062a366c186c6470bae0c3218ac2ab04221964328867b0cfa0d5432385d7061a38bc31885c527722e12186c5450d22057c62482f78c023112155c00102da331a108cdcd1b9215143488dcd1b12196432892fb0ad908261598a14815f00e4024861b03b60214340865d0ca219ec1e88209019202bc6ca8dc31c3e359c03283b501be084470d81f5069634a49668335159a2bec1b886110c0636b498692d8815f0824064867b0d0201241e88039015e07d417b82ab19160ac432e86510696188430d81db010a324c1da80df259a123c647806524b50bde32e8651069619ec34083d10c360a8c17b8d571ab235bc68b833506190bde31081db010a0ed406f92cd091e127403180c10dbe1e943a582f70bca324217bc1db1b3e36e419a93dc85470c549e093ce815f19ec340804907a20004057843519610a5e59d8b430a8a0a262f28e32841319ec340804907a200e430d82091b2a370c6b38065076a037c6d882119ace387c0ed808516161a440608ba116921b640c387b30e0a07fa104c049041215e4057c67b0d0201241e88039042219ec34083d1015d08460008cc7195247c466183b50d222e82057c0af1939082633d868107a2000465880af262d06f60328264829b023c340867d252a0aaa057c65d0ca20fd203cc001198e32bc65485e506e2360a01cc0490d0219f401c808f05560abc013823105b602bc07380cd0cfa012401c808f055e02bc1138035004e186c32e86590ca219ec0f3862b0c4e0d2c2e0807903d6079c0008cad23e2330c652806524fa099407f8335042102be33d80490cfa00e404782af044e00d401386590ca218ac31380af00f200046568ca9252201941da9414815f00d401380010cb2194433d867d196201e632791e50bb500e60ed80490cba194401c862b0b8201e46ca8dad015e079c0f5834b1a520e9c70d40af9b5a08b40328dc31ace0ed406f941480f300e4313862b00921974328807903ce07ac1a580af06e205340b7922d041a18841de8ae2815f07ac0f385c10c36361c6d98d1d00ca151407f833524fa084413440798072189c316862b0b82031c024861b03b60214340865d0ca219ec1e8807903ea0d2c3108209037a0dc41448297015e355c3558d1b076a50040318b430e6e123c93340af86e2076c0428065045a02bc38d87170f161ebc370872305520a8c24782b101824cdc06f81a127a2345a14bc61b03b6362468f93d300ca4c440574289800232b46588ca9194a0ed419a8acc837b07d40de42098cf61a0402483d10cba194401c862b0c4e01e40fa834b0c42170430d81db010a19fc33e82d7039206f41b882090512355c5a58cd885130194057822d00ca1c6c38b878b0f5e1b8439182a90546123c15a934d0181082632e8651069636246ad93d3052e33720dec61b1b42361c6ac8d1d00ca0ed406f83351739056e340867d05ae00046578499196101e633d868100920f4433e80790c9e0e7c6cd854502b500e60248039037a000465e816d1bad06f66d683711b861a0433d83d11ace0ed42bc815796762d243748e1a80e736b46e186810cfa2f2a01cc04900e612948f583d709a60ce40ab820909a60dc407a91eb0c36076c04286810cfa15146cd806500721ed436d87150e8e) (ReplayFast.packedGroup 6 0x1c4c3d987310cba19441a58dc30302066c340867b07a2359c06f83b5159a0bf414d82b1271236b2057c18b04fe0a140b6925d00e6062c044818101660bcc6c78d5f1b7a37e46bc81d305be037c11480af247e07c46fb9269041617042e2862b193d02be11482df011206040cd803301f2040c6838047015e082c132848d042102be04485c10b8a171c64f8de923d202bc6f840b38cf61a041e8925d00e61974328834b031602240c0819b0c3618842478491091607540ef8209018e080c6ad8d571aaa0cd498993f30e361e2c37086b90182035421680fb0165080e0ef861b24ba01cc11193730406037c1da80c124b61b6415887b3266e1c140d081fe84470e440a68223076a31d492d422399ba35d46d082b7008a033a104d25d00e6186c0ea808d033e03e408182091aae355467d83350452011c1318211802e4df438d4209811a067c08192850342077c30d925d00e6080c06f83b5250d080e0398d891a0635d49e9822924f2055a0ead25d1a2e347c68c81d501be0ed492d82b105664e2468e41838112079494281af03424a8c92e8001196232949948ca119460b8403181df0086060c04d86cf0f6a1b6c24380c1197e135c8f58cc28307000415882b5271232ba0b3d3bf00ce230c693940b0939054604481510182371406f8d6882af03ec09d40498002012413d827d196502f61448db2816b00cc20d40b3808e005a024c03900920794079808d033e009406640b181621882049c0931a4101de0008cb28093000411180390302497432e86510696066c04686810cfe19ec02480ef050e0f3c03b9389058a0abc1848031247e06740f881cd016601fc0b485a10a1502ce33f867d098e02d203cc0b30c4101de33d803924ba1974328834b00920a1c3398659017a175c34083cf074a01dc0ab813700fe05e46eb925d0302066c340867f0cb6127403c80931b1a13e40b381cd0976147c2a141378ca219642eb80690302066c92e8103247e07c403f8439026e4bb46f241578cb2194402485d705060a1c6eb80ef02ae49740c0819b0d0219fc24e8079012636340b381cd01460c5a0b3c1df24ba01cc0469285033a4d2c0f880330dde47a43d28719026d055e340867d26e604fe16c8316809b013404686810cfe059a09bc2031b5501e6310849d091601e419a8d870bca367a05ec03924ba1974328834b0092282c143800906124e2403bc6810cf60f3c01c925d0cba19441a580771bae188492e80730302066c33f867d0112123c2458da31a42077c0498079098e4dcc6c692610e361e2c37086f1018204ec07d8cfb01c2343a05ac6211bae02ce2458d21012601e2058c48b00f1024e19a8d8c80f30c34574407380c6019468d40498302066c92e808d000232b465e8ca9194a0194175808903aa0cd40248cc709b21794657938927760b1415782b11956328401880d3008a033c91f848b03e22c543488cc2809302240328001141632fc05984cd01821b743d7871724ea09ac113822d055e32ba01cc00100720124653827f1a7d012601c800100e6012401c93bf0d0219f403c8093016209fc13c82d31bae0aac1b88dbb1bbe151450a82b31aed02c6049837100f2012401c93bf000202c405a80bd04ee32ca05ec00119621a0433e8cab05a6082205ac00123fe4a92058c001196232f433d867d198e0d548f5864b0421024e929803880f300e413e800104f632ca024c04900720004039ccb504fe3742024c67b0d0201241e88039277e000433e8079197a370c6b38dad00e60ed41b88b491686055c0498e1f0c06191c5a2409380964efc340867d254a189c0c1827905a501e633d868100920f4401c93bf0cba194433e8079012602c407880bd016a11bc13f82790c8e0b4c2838137266e4cc41a282a3060635bc1218d84826f4efc33f867d027e1324181827123d902d6340803900924efc05c867b07a201e404980b1017a0c0405a80f10cfa09e4169933704fe04dc32c86510baa197499883450af20a8c18193f91ade090e15989b082b7051408940b586e2076c9df92cf0cb2194413f82790baa0c5405a813f8d0219f416b8dcd1ade31d44d840bd83b619ec34083d1277e02e4967867d1b4236e46ac84d901be0ed413c86471b6a18c446489e88163024c01c80490cf61a041e8807903b64efc05c86590cfa02c46488371027e09fc13c82d30b72090c14b80bd01ca056a14bc4cd09b238a20adc6810cfe19f404580a9266e13040e3846b07be049420c40bd80724efc64883710cfe19f426380bd10fe223c2458872817b1a0401c93bf009219ec1e8807904f209fc3288673012632441b881db01724b3c05e815b04e20a8c1818de11bb1090e340867d05a619ec3288673259e196418085d5062a02f407293370d0219fc0e3867b02d210ca05ec6590cfa16e433f84c7048602d60ad85e5249502c605882c706e237246b583b5052d024e01c80490cf61a041e8807903b64efc05c92cf0cfa502c05e84e10c4e18ac3168093016a0dc409f827104fe09e431082d3062a0e340c1815b82b60e446ad80d519a90e4606f80d319b90e3626a848f1b7d0c560338dd4830703c404580a909f215c20adc0c10db21ecc366815b1ab635d466e81a5008a0adc04d415b98ea290209fc67f0cfa0134025932d00a24d3c26489cf13a2122c4e640b59b42356405a8dab01be)) (q (ReplayFast.packedGroup 6 0x78e0f18ff303c2415a0f1c1df03b6078c7fb4605a50a3fda24ac0f50929177e0ee81db2021167e1ee84510b3d16962aa81cc8b3f0e6c133c26700e915b60f681090315159e2fd84c88acb14f427bc5a50d0a167a279c10f031513c69019213044908ce3328233006e16ac12e44ef86b2052a276c1df066a04ea275c5590d1d134e1f583e90cc9133e1c18328838b0cd407d81c524ee04ea266c42d08291296329867289430c64194449f87861a3a24ec4a30139126632186410d1d121e0688486892f03cc28285070c8247d224ac5910449124e0fb80cc820304040a5449180ba1052247c201013a31c43834301885a106208bc11706021b42246d31f0401121e01d861c840704f411a8202890b1b04059448387be481a237c3df082902de17e80b688770f7c03c42d587be05b2168c4fd0c9d07fe16a868b05a1074607f81d10da21b4c9748223027607fc19983b3075110e63688437a62a187221ac0eb097602a2219c3df083110c617983b8885f154c112442d87ca0f8c332442b8dca1872214c69b0cf10fd61568584869303d428243418682195c1a4420b80ca082a1ebc0650c3d0f4e0e992ba87a3021c9d842998aba0a621e5c0891c010ef626b930082af074c0ab43a783a64d621d2c1d325d50e8e04189fe874300048f8439f88c2482a03ac06100e90636042818c84c70194131409f8106027a152c0870549063e042818e832702140c9439b80ce10aa04dc08301350e5e04484948723019c214438d80ce10c21aac067085d0646042819084d70194135426980ca09a20a0c063028104f6031813c8277018c09d434b8112124a18ac089092d0276041809c8143020c05042a9810e0aa2153c087054d0c363d8873a86171edc39443038f6e1bfa0eac7af03a90c063d786e685fb1ecc50742f78f661d92179c7570ea90b1e3ab8744858b1d5c39742af8eae1c0a156c7930f210aae3c9878485471e4c3ba42978f261c02144c7ad0f3509ce3d6877284cb1eec3cb425b8e9a1e52121c78b0e21089e3d2878884471e9438541cf8f6a073a104c7b50e1d005e35c801684071ad400b41d58d62005a0e7c6ad002d07160328a2283871564914419f81e2096a056c08b015902a604580a8833b01b4139419b811e0aba0ccc08f0559052e035814a814f022c05340a581160292055c08b0155065e0468198831702340cb4183811a06720b6c06f086d059e03784388013120c004415f8cce48b20a8c3e7240d053e03691d4829b0004661413780023302077c0011979033e0008cba8183000465840bf8002329205ec001194502ee0008cc481731eb439540b381b64c3a058c1c50d1a070a057c3810bf60b4a03cc06f087501ce2c6804d83d615da024c0f50a0d01061e986870795002601c865d0ca2002492e80ba801300e400483ab0cb21944024804118920c443138c470bae02cc64f40418092066c01c80090081012601c8009112234fc01c80090756196432880490622189c03c4049807201061d881f711220102004c0390cba1944024834703e60eb4004830524e1002603980390ca21974024834703e602bc0268579033607cc1d686590ca20c4414180090bae327c05885451892057c059c609188102c66cd8db319e2360471782e5056e17144a640af8072194432e83472512053c01c81f32551013601c86510cba01241a381f30af219fc01c92890ca21974024834703e60eb433d867d009a34cc6a78d3b25ea334450584c71a92168c2c084a716aa0a6c1828a26809b00e494486510cba01241a381f3075a02bc0268d590bca2e7a026c6810cfe072402685450faa22140d28cdb05360c143fc404d9b6602f40268cf0815f00e403980ef0ca21974024834703e64932049c74d0edd01e62eb8c9f02be180c17b4073809201da026c627034a0c2c3e887ca8093285c01cc0af1bae00e40578dd08073013401c81e5250a06bc951808903021974328925d015e0d140cd867b00921a041e681830c42123c2458073277e02e4690806303be01e413c8c751aee341466f804701aa033a03cc049015e36ea039c03903021974328925d015e0d140cd867b00921a041e68621091e01340c1808d03ca067c07c92a3011219fc33e80730126186c05884c723d605bc05f86751a4204ec37787a50dbe030403c80d519bd01e66e48dc70a4a2c32026c0af1ba200e402480af00ee02240c0865d0ca249741a2819b0cf61a041e68621091e01349df8279017201e405c8dbb1aba077c03180df076a4b1c92d40798112497468b8d1f03aa0ed40b3404d8072060432e865124ba02bc1a2819b0cf6012434083cd0c42123c03b8089011a01cc049861b00f202cc02681cf02a236ec09b8d5d2526037c1da925b01822b3436e829b0f5e34043768156826f01a432e8651007249740578345009219fc33e9373029a131c264813726c20f7c8f24151a4ba345c68f80df26e1013692e8181033601e430d809300e61884247804d011a1a0433f865d0cb219f4942819f006203e408181cd0656028c12e85b7097634840ef813b25ca0542057c0490072497400080af197a37b46e18d2904fe0a1430d80631b2a35fc19a822904c61c6c3c586d502da0794951928519d6068404180d50572011404d416d807201240578001197a09fc6ca82851afe08a46f6861b24ba34a4031833504c6) (q (ReplayFast.packedGroup 6 0x324047874d0fba0a6c1d887e5073243aa3a6c369019202343a681870af2413c3c2829b125e15a44d34785811e023481e474d86d21d343c287958536254a3c2c0c9011e0ec487547658782086c30283690192023c40387e10eca1d9c4d483b1135e189c3c489a28ecb240c04c87650536268a3b2c08b011e3d721e0c3690122023c1e088070f2a25643b289030f0a268a3b2c9a30aae2564403808b011a0a6c3b281870fc220f41bf813103951e561e0891a8e770ae47ae43c186d21cec3d2879512160dfc064808b011e02342ac81c90fee15cc7bc904f21e20dc415a9137078244623cac73b0fa61e9439d83690192023449085730f291e9639d879a8c6f139431b479b9242249c2b0893a8e771e6c1bf83690d3e03241d8873a8f43199c339479b8c0a0da4064808d0ae60ec43cb904f226e0e643a681870fc91e5e3cb89410ac6257a3cbc55f0ad225e23cac187209d1e4e1b4877d8d3e19ca302c60510ae022c04687930f9e0dfc3be88528f27061c42d80c9011a15cc42a855f1a991816433869f06d21cdc064802f011a086c3e78857030e215442985310cea199c03c886b0af215a430290710a4e419a3b3c5530ecd1e4611083d48f1708841e7478987321c0a3c2c29b091643ba3c0c5f10d1d1df62ac821503911dd67d68f9f034a3c823b3c5f30ee91d5e3ab873506e21d9a3bdc24f03fd086e1bf808b011a086a3b3c08b011a1d9c39a4779856e0acc7b647779eae0ad484e47758122022c27c84c68eaf023c3ab8775034a069c7d547758eae022c0478f1f03463d2a3b7c08b011e02340c380990ede3ce41598f368437155410d81c88ee70a6c24590f71ffe0cd4857476f8116023c0468f3320620ad481947678ece0cd47ca8ff103523caa3a5c3810e951d9e045808d20463e6c0d48f348ecb023c0468d388ebb0a243a0475981323d123abc08b011e023479b902503523e723aac75510d60e3c425475587160e6446b474d92be0e6442b459f89aa167a3a5c24d05b11cd6045808d0e631cd43988faf034e3d3a39ac73520511d2614183d48e8f142c26347458c06416a39dc215079d1cde01580c902951cd67d081a91e791cc60d181a51e451cbe0d38f548e571584442472980ae02a2391c23904761992390c6f1070a029a38dc5770e33031c28447178b1a15da38ac0f70a111c4e26c83dd0b920e32388c08909ae0bf22e8c0d501be38fa2c1c57f0b063c422a4c127066107a60f480cc83d703cc0f542a9a11a45cc154839183d20ea2154c3c7077e447a133c267072107b63c08548831b17440ce418983b203fc0c64045808a07b2005c4d90bca0ba406b84a7013a1b3499182f7072e0c5400580150c1e0624154449d81a200ec24a85910a0a068424e470f839e1b0a386c063255908ae11582b727590bfe335866483db129c15c809f25ba0bfa084c1ed0212052a385c31907060caa383c7830512180c2f3470581d202a2381c29b0c064402380c55b0146073237bc53f24250ab615687c28da70dac90146cf86ce19fe091832a8cfb0934194461f82560d84195454f8aa21a3a256c10303151076367861f0f3a1e7c1578085010610743ed81ad022a0a8c2a789650cfe12b4489454f810a0aac4cd80890d6e252220ec97b083a25942aa89950d3a1b3c4a4899b010a0224338892b0ca219a42b488610a9e1e0c3c38289058e1b4c33e868e883b244c04480851336252435b878304e61b3c2ac841d09591bce28c865b8cbe16da256c65b0112020c29083f3080212b447d46cf932a14e4489465b91ca2654367869d12ca1a6c4c884e91336196c4a4892b0e3e158429686c48d9f1b3c08a899b010a0224041870112ca1bcc48985590fb6252435b8787055e06b2379c6f30ded1c064ca86710cfe1bcc38046f78dee1c0632a851912251bde33889948de71bcc37b89128dff1a6c34746f7881625ea37ac5f10c9d1bce1f98083011223ec3678913095a1ddc1578115010a020c0d687db083b04c441644138826008420e46f181d602a2377c057096a1bb61f084148dd319c432985b88d9f239436789128dcf19842de46cf93360214044808312921b3c2ab855111f6259427186b70f0609cc25546cf9292266c04480830a42146c32d892b05561c7c2b487c30f1e1b9c34b86cf12ca15c42c291c11f22138c25a88fa8d9f19544ca869d0cea26544cd91db06da1b3c43046e7933619544ca852d12ca1a748ed867510c20db445f86e587261a5a370c5690a9d1b7e1c783768da7266c04480870be21b4c4c846dd8d460c4432346c98d9217aa0f5c1eb01991b6e1bd868e8db30c6419646d5881616f2369c98d0bd7180c2f546cf872622fa364c2650ee11b163c785848d7b101490f46bb8b5a00da35cc68b0d0e191235bc5610a95196e04280890cb51ad603f84808d671a8c18883d48d6316b42d58036865f04c4197467d86fe19f445f838b11151abe092851a8d5b0be415e46ab81721d02354c0850112153233fc551122519f6042808706ee222a32dc54d1291192e13987828c8714d4916464184620662310c0890106184a30fc089010e17b44c6461b86be0cc230cc3050799184e27384aa8c23021404181fd035500360328761263249ac990800d0379183e04484d905f9182e1ef8469240d181e02b80a68bbf109c92783e123f9078e0f181d90bbd) (ReplayFast.packedGroup 6 0x3b642238ed692b701b44ad49c19e06110477c49bd818a006439086f1136717d4347499b9dfe3bd42218f16932301bc03489911dde1164781499180d211042268ef8924f03bc49380cb0af124be1be82da924f01bc0348f151e02113478d43f38052006425b8517082903be47b887300d20fcc077858b02d63b6a077c87307e6249c497806902d63b72004c06d00d200a4927800901dd24be0348449125d249e1f9899110e50fce47b88731336111422e845707e601bc493858b2371249e037816b124d266e47b887300de266c2c5816b136645244dac45122b926ce037844b1363118c8a7499f88c646424cdc99b02d60594842499b80de266c0b5914c933710f422584512396164c2cb899b0a2a468a4cdd1a301b200040148019083210542fb84a309761a3c0b58913209e10e47bc49999dba110c76848f78bba23da4cac45d23692646037806902d63b4a4a0c94108c2118c8da4941a35611948d7487380de01a44398e5d12823f6c4c6c4631fc1250643985dd00d201bc72e8fdf1fc211947ee858b11ef1e344b8487391ee112c228844f1fd63fa47f6858b10e510e60d284389223398c2238e6091ef01a4732806b1ca239642ee88f71caa05c473184470a4e39842c8892291ef01a4732806b03f605dc488858b11ed2446034891091ef21dc73045dd80d215ec2ee88f7122321cc73248f7922215ec2ee806f00d223dc769816b1dfd24462bd894091ef1e3447b891092f7110c77949118bba01a44bd89111db925ee2ee806902d621cc78a4911887a01a42ee8ed90f1a110c4888ed092f316a42dc49658ab6253a4adc069051924be0b58ed691f7183c36048bd81120f4a2eec5dd125e215c03788bd11f611944ad816b02c642324adc16b01b21174232843d0f1a0314037918f2356141425184bb1f1200ec30e86c318e202740d08025003225344a7c36302692536095883891f71e3447b88fa917b113c49785dd02d6114443991cc8bbb177422888731fd917764978857087a1e34062806f1fb63f84285850510c2119422e84a31fba3f4c25784bb1fb23c9401d80d10bba3f8c31f8fc1019601bc0b8836906b23ecc46783af076a3f3a2eec08900de3f840358f9700da3ee402f85ff05da171426c85d90dba05c445e8fb303fa074c99d45d98bba194c2ec492f80de24bc4a4cfc508a23f2a497c92f02ca251e037893a92831e3447b493b92761194227914e925f01ac034892f02f924ee8a5845122c524be21e878d00de150c28a892b92561174222914e925744f42289144924f4524222913e924312641484913819606da488c5150a8510e601d84390139045e0d481169217242c81681a71ea5242e0d481a31e8123ee037816b236923de296893291cb01a40378cb891b717ec05184ca919300a400c85f30be2105a461c3dd069522fe0658025247d227609a81749123032c1ddc3bb075d223e4478e551c720694729488f911e38fc0d38e80911f06a40d18e3c822f045c04e470f8e1e01d2440c06f00d23b4c2248edc90ef01bc0348e670892397242ac35b10a51e363c6885510af21cc440485590aa215c065836f10a60ebc43b88e91122228c1c98577226d21de2a0885690ab0dac34f88570f1a19cc33388731102223c43b885491231504426487780da21dc85d488f8a82238a445c5f10b6d0d5e33483570ef92206037806910da46e42318f0090db112c2248f1a90af215c1b7887322c1215e3c684e100d601a41b7888110e605f40bd88570cea1a7c8fd888b024a21b423088da911723742238854910301bc034847e90ff01bc0348f190b923bfa436c06f00d601a478a8e7d0a4e3c0242fc6270bb91e361b7878d10e621fa42bc6690cce032c33c92030d360ebc42b885f10da44da43fc06b00de01b48b0914d200e42ec29386770cce24a443bc5c722c921ce065857690c3031428585f30a09215e037806d0b8218a4428c85121be43442e190e090a321448dc85c5237521462e385c923a11e361b7853910a621444308853019615dc2a0852b10aa215c1d7913710da21cc212878c90e723a41c988a290db22f41c9899890c301bc036885b8cce19cc2ee869b0c4d215e065857710aa14e4295877d0cce1e3442b84251221215e29c854111b51e36065857700da24dc49189290b0a1e348ee86930b92170c86f485580de45323e1c69707eb0fd43e14853819601b403583410cd21df41d6484f876e0bce17987c48e030e14380482d8706478a373c6e706511fde2d485da8fd31b1c3af844b17691f6e16f800c8fa70b7c10541bd84520bb40de47d18bca225207ec0fd034e063a0c9c545032505060ec80ff028119361f7866484d70b9413546498c921a0c3264783821a052a0dbc1b709591dfe144878283571dfc0d547cf80f211f23e5c535246d1eee1a8870a8f6b1c1c3da47b78b5216da3dac5610a8d10261fc8409006d1ece1b1807f02f502d600e80b48f630e4c1dc47af80ae02b23d6c6670ef91e963d283c08f4f022c04785f904ae0b623d2c08b011e0c1412681fe8f0b0934198474d8d3e14e433a43c187821d3444d4765a1e63dec15a911a8e9b0f041b4869f0c0a19cc333857110fa22344508797112a18ac30691668c0b14fc36943c186d218141e086a50eca1d3429f86751006032433388010c560ec4405860d073244ea3a6c3690436)))) (q (q (ReplayFast.packedGroup 6 0x154c25b84b3117e06f40db8fc52292451c824854502ca24f42c0907e837b01a401480190a26105445f84b3096e154c76b8e591daa3a242a28165127a160474c41b7887a00a400c80010a26105445f84b3096e03bc035844b200a454c82685290013151448f4001887a03140148019000200240db81bd041212dc20a85510a090826037806904123b4c22d913c8413113c2208ed0837b06dc0048001087a01bc0348fc91db2452c1f98445228106de000843d0052009400c81bd0aa615542a88415036e253c10441b7804a00640db806f00d20e9472e845b1fa50e9622784411cb506f60048001087a031403580690a0a155c2ad81bd122e05dc1b691fa841301bc0348e631fba11147ea41bd800210f400480c50a0a156c2ab8025003206de09a8367122d00fe06c843880130004077855d087a01bc014802500320e942c1800902c608240de803f2356115c8c7851712ca105201fc06f00d6116c230918d202a145c29289088013058c27b4001836e01ac01f800108a2113c80f80ef001200fc0008451089e163c1e191288b1f01b486e4001807e01bc0368001219e11948694001807e01bc0358001026f405c232901a8003002401f806f000202ee89184652249000616f803f01b603bc0f08009017604dc2ae93ed0dc60ccc000852506de24ca000c001087a01bc7ee91730d8e163c347859b89720b322c7c0cb0d4a0eba1e1c4db00be078429487c70777036c16f82fd0e1a1b043994137826e10f4062850500da01ac02f83c308a2088c89490dd203e12bc25d80db05be07848e183bb1f250f0e09b843d018a1414037806d00d6017c8919017219e0b3406d81e105be12bc25d91a51f120eee388803b0d82187209bc06f08ca113c09b89230afe3f840b19090826f14b41b789708177251c01fc06f00d200fc2cd800901de02ec09b81630b1e01bc03580690bb904de21e80c50a0a01bc036806b00d2017c7668eff1cf63acc26d81e11e2e110c2e38ef5095e12ec7848e4d077a03543ed40bb81de01bc03480bb1dfe04dc2ae859b0d8e10f478b84431dea12e4347869d078502ee077855d0b361b1c21e8069132212e443f844d01761a3c34e83ba90ff01bc0358069019e39d434785250d3a24ca439c44d08b23bba363c68702c616822cdc06f00d21b1a004c06f00d200242cd86c79cba398c2268e668b3700242cd8451089e3faa2cdc06f1fba11947f0458380de160c2cd8fdd08c23f6a2cdc44f08963f9a2c1c06f00d2244472e400981de00240db806f0b0624ec343855d087a0314037806d00d60a040b185a10a16141431f85d90b36114422790dd203e473c29485c91251166e037806d00d60b3425786c708ca42948469017219e46dc2cd91a48d8f01bc036806b237a429c869901b2122469c2cdc4df05da22f22c1c6870aba10f4062806f00d601a42c181630b42142c31f859b1dfe177673a8e9b0a4a15fc491459b80da01bc2ec806b00d2163c73d8eb310fe14a4494458f80d2148c22689230afe3a7a2c1c06f00d200fe7698ed9089a3b72004c009087a0314037806b00d200fc1d289471da63b6422084991da2142c25c91f502f90e9603789c3074a113c2259158874b452c2309148807f00fc0db420980de01a44e789ca807f03bc10483c9001210f406284990a16141c14083170d3a166c25182b1074a0f0c1118451089e12ec84990a9007e3e4a1e1c0ef00d601a41dd8e7b0a5224ca1ddc0ef0a4624ca1d2c0c5087a141c037806b00d20e9477f8e750a4a24ca1d2c4a300de0b3425d83a508ca4294846803f1f110e960379091214e3e2c01fc0d9007e33fc9da809e859b0b348c7846523210b3622d899484471114228844f23410826004855d087a1a3c0b185a110c206da0dec55d00de01ac0348e9b1dfe160c73a8525124506de0378069036e0e7c0de89d11df906f6226844f1e2506de0db83bb13a106de037806924223c5a077c43d0bba21cc47b80ef124e0824225844508a2113c44883a5239210f42258445089e2244228858f000201bc8d084b90d1e277449d80cb018a01b403583c3050242a484990dd203e00fc06c81d30c3a1b04363929d044608040db83170c7e473c2e481bc836f0b340db8f93034a41ca448c9c7233e16248cc43a5924e0824227844b10e623dc077858f074a45640b185a6874b21cc47b80ef124e082422789d713ba1144037806d00d624ec84990dd203e44a406c81d3074a0b7c3718333112246024eec59102c645824ebc58f139e113c2288445000210f434784b92341273e22783bb88a2112c8e4420981de249c037894111ee03bc49389cf0b1e000421e80cb00de01b403585890b22275c8a59017219e423406c81d3236a11748c784b90d1e082489182df074a1b8c19983bb22e5082603783c30502429401f806f00da433c062861d0d821b0c94e820913ba0c5c31f91b70b8a06f24eec229056209024ebc0ef124e01bc49d892708ca116c47b80ef139e16442c4858f000210f4037909123220d6425c868f13ae22448bb49d780d601bc80d81d301b201b49de90d28973031425c88c90a0d273e03789d68b1f01bc4e789d10b1e275e8d98465237127460378940939f112c228844f239a163c8e449cd83be1b8a4e5d2111e2e01bc0349211088e3c4a4e3c0290032145c4e2c5530829270e03780691da6) (q (ReplayFast.packedGroup 6 0x32c062806d00d6009c18b849903660d640cc83a905521194869901b220e41a417d9176855301bc036806b202e3e2415490cf01a2045a100c06f040205c416743a1819603142ad842e859f250425d82cc837f06fc3474201818a006405380a9070a01bc03480cf087a125c0b88940822f077c9de40bd817a01bc6b140bd822e0e8447284630402000406c803d017a0b3a1d0c57b09190b3e037806b2035045e100811711ca0004035806f202a03ec06c803d0855080608b8001019601bc01281a1034608040c59064840300040d088e508c6080401280cb031508060d1806f20d102f60e980bc83a3000408a806b00d205d208bc11703a601ac03781d7203223940008069022a07442c5817683a301ac03780d9007a10f406285050946406c22e90130c3a12ec3618f3118e20f2208bc8e50002036401e843d01960314037802504021414430850b09460b3c08b83a107a6156c25b818b1216074422e84370da20f247c5443781b200f421b41d1819601bc0358f85202641741e480fb03a21b448b592e909d90f4e25180d9007a01bc03480cf00be1a3c24c863b07a6117430e86c10d8631c41e48f6f1f1a3e1416f84af0c1e3e1a1e9c03d1f1644941e493b501650e86062843d0a16218428284bb096212f406c803d00de01a4067805f0d1e126431d848f05da0e8422e918b11f618721d0c2ed01b201bc02f91a7224a183c2424117818a10f428288e500de000403681171eb212ec864845d21a5045e035806f00da3fec07d80c50a0a128c06c803d022d0b3e167843d018a080428284a311ca000406c803d00de18743618c7107923392167c0c5087a0804285850511ca000406c803d00de009c25d84b10c3a1b0436183a1059e06646ff803d00de01b4035805f08ba434c80d91a7220e03ec21c43a181b201bc02f802712b60c2431f819907420f4c247860f231611748d3448fa32611748de43d385da0b9488443a180de01b40358ffb219642b484a90d501120ba426c83d28403239400080d9007a0804164c4370e1108062bd88e500020364065806f004a08040d082c90316242a164c1a100de01a40678115087a03140358019014e154c25d84b105920e840bb42c9818a068400c80a50346036401e80cb00de01b4035805f004a0b24167818b20c640d4820905d20723fd41ed8cff01f60fcc361448d8b02215a21cc3db07e50f260d483c887e7021c11681ce8793034c04e43bb819600940d9818a835f00a400c8551138900fe02180d3022d005632f851e801f155c205800d8cb6147a004c5c705be037c006838d001e00543e94001807e00240378069000226647694001807e00040378069035e05ac72e43a18b2e1a3c34180c5097e26f428341bd889225ea0d7c009007e06bc00040bf8aba032c03580690052009405f924f247e14a41d0891e835f06bc034844302d6396a0d7c06902d6399a05ec48d0c3900fe0d7845d007e02f40de806f1fc102f600480bc874b16644304209933e46320d7c06f001200fc89e800102d63f4a077c5f10f6d02f6037892a807f0024037892b00020024222845102d63f5a004c001087a03140148019035e002420a8515017a112c228803f1fd102f6034843d0052006420a8515018a21dc730803f8a661412004c009000205ac25180ef035e136c004843d0002032c062806d00d2017c05e83a507e6154c21c81e10a5208242288fe91f7612e425784bb09f216647f28f291f6e022401f83bb1f523f0c1e483170e024a12104c1e109b601b4034805f1cc2395c1048e67095e12ec27c85990b8e397c71c8e55077a034c98c932105da189c734443980d201ac21c43f380d206bc077806b07e614a421cce5108a23e621f9c3a501de06bc21e83f308a210e21e4c3c9093d10e61f984a309b60314036806b00be3fa47dd8f99095e12ec28581e11fca3ca404484390e263fbc31f83bb1f8510e6068808900da3eec02f80270eb64c64638932107460b9415881991f7d0fce03484a309b601b4035805f1cc2394472b84af1cbe0f7473385c7077a1d6c2be834b0a8a22fc72943c382e207321d2c1af00d2112c2248e668413020c0448e39096a397a0d7c06f00d206bc1048fdb131a3972104c009037b05ac00041b787261a520d7c009000203bc21e81af02d601bc2cc802900323ecc0db8533082906de034806f1cba01ac7cb80d903c215ec06584a309763c9401d803f1f4a4a140d0848e835f03bc0d78923127a15a44ba41af800210f40778009018a14140d7840b128615842af8936835f0dbc2a14009887a000407780c500de01b40348029003201dc0db81bd0972082420a84a3095e12ec0048fc51ee606bc28583a5122624821d2c06f228e41242a2890c835f01a40378ed301a201dc2cc859720fe1a3c4898439209100260de843d005200641048415095e12e40db806900ee0004077806b074a39647378ed50a5206bc2cb868f1226002474441af80d200a400c8415095e3b5425d84a3018a142c76e83dd00d201ac73781e100da3aac26d80770196017c01285c7077a1d6c2be834b0a8a3a24489818b093206bc76385d10fb50e96077820900d61144804852912110826034800100de14544a48e58837b01a40de8209136a3b5a104c1bd089622020dec06900de3b4c4d89148836f10f400080ef00de00a400c8513082a) (ReplayFast.packedGroup 6 0x1de620585f70ef11eee2fb85b68f57049429047a78a721b4a30fc5610c3d014e02980e901491e662b4856118411de62d685b6801b0494006477788be1164226918c8e9f16b412385b88d9f16b412485b8893f183424f86ce8d8f17c4363423b8be208ea399c6cf0f321cca05ec0650179126e349849b0b091d3602e84188e671834349472f8ad2306a390c55f184d159632b86610ba913f627e85648e3f150436947178ac61a4a35dc5bf0b72103c35d471386220f32388c84f036d1c3633583468d8716a433586c28e131a6c371c6690f55193627c864487db0fb432646d1847e25e2367c60d0bcd1b1e34d86448d8b13f432246c384e2176a360c3090cfd126e2ff9226847708ec24d443188621f1233fc24f05a5196e00088de8c6719a43a7461f8ac6304230ec5390a35183e29985a08bdf000447345dd8002228a2e8c5390a3116c638f86c48b47081c066459b84e2176211dc3ef24a108c611d82308b2f100c3db458f81ea142a2c1c403091d15f62d48516891b0c14246457b8c121a4a289c5131809145e33385d48a2718245ff44ed8c0618345eb44bf8c06183462a44bd8c06183460041d58c06183455f41d183a2075225cc569183912de2b49136896b1a842d142c3858605f2259c601180512c630685ee89570e3c5bf420184022f6a118c2310b71127e144849d8f821a5212cc2590b79125e3048694892b0004409448f849e16fa246c24f05b5121608181348873079411244378eba17ba217d3a50d2910ae0fa814a807b037c01e40dd81ba1fa2166c7790eed09062708240837b11440de422384460b320c9c1dd03250b4635082d087a30b9c1e843cb89aa0f2a1dec06707790fce0f8857487a70e0c33f43c980860f221e3c55b11b50db61b6874c878b0dec30f43bf87061b3a0abc06302ad0e8e06883a2829b1a748fc40cf810a02246a380870df234ea05fc0cb00d201bc06780bf0af20532088c1f102210eee1c087a6874b048c3dd419783e2065a1d0c03503390e7e044892d23a62542162c36f0cf10a8e1d0808901060a8c40a839f106a1394255877104ca021c2f68830854720ac1cf8835058a1a243418089010617dc4188817074a1e7414482a30f821884255882709c218cc1dd859d0a7620ea1ddc55d0d2621021d2c39f106a022404385eb10810e8640b85f710550e7e2f8882a858b022404388310bda1e7c1628083010e0af43f385f910550d9e1b7867285fb199c3c942cf8cc2176a161c10102fd0b0607580aa84d708b4135401980321cbc81742a98aa2146a131c0f701e613da130c5e118c1090e07482cb062d09062258208846f08045ec860117b90806304860317a907460e8921083ab0744789839f1e2d07464e789408223044491f41c584520bac13141af8cca10b40c5c5b1006d04ee11b8198826f1a6c05dc3670ce502ce2aa83850d4226ca04dc1f3075d017e117819c807b06a404d40278aae147a012c5930b2e1a3a000c00106de0d8c41c40198352068c7a3400180d200f400088811dad0006034803d004a2664000806900d600f473780fb00da3aac03b8025087a031402f80191c8e010c05d84a3095e12dc76a84d507ba02cc28580bd1d32009c375813703b23a241dd8920804f020c03680691d56017c0138c71039e0fcc1148ebb1d4a066415882c1013e03547634137807a01a402f800100da3aac0358e6f087a01dc00c8e470176128c01284af1daa13541ee80bd1d3203ec065813d0a4e14a476c87171db502f6021808301f6074c1e480d30da21b3497481d505fa098409d40b383a2000408a806b00d202ca05dc001022a10f4062806b00d214140e880b38b3205ea00cc4b9018a006425d85050a0e1c8435081af0d1d00f6012843d018a01bc2258451007a034406c892b127645747bd908709761664282409d8486090201ec001007a187401284510896000401e843d018a01bc036806b00be009c3618c71125624ec85e900922ba07442cc80fb0a0a128c25784bb22ae3dec1ee809f07e60ac40cc90f28053459c8aa85e521e1009603788e5005224ac05988e5000201bc01480bd007a10f406580c5004a453c23191490b32141425184bb1ee6034430e86c318e202740d081a703164122059c8e500de24ec014c0bd11ca00040378029058602ec16182a9017a000447280b300de01a4067843d018a006416789410402141439091f4816704dc07d80db087a032c062806f00da017c4a083a523ce071423290d3234e0b7c05986c10d864b0c63884ed22ee0efc24e83a12371071606d80cb018a01bc036805f219e07148d282df01660efc36086c318e212741d091b2874b3e2c2328f8887430784388413780de01ac09b42c382e202f204dc2b901350aa605e88e500de05c416641c581b601bc036806b202e433c8b982df139900a60e283c7087a01bc10083a500520826104845708ba46ba014c0c50052006446483170bf617e420b4201887a01bc2cd8940838b01bc08a843d018a00a400c81c502e225041668505082a105c2ca851b0cbe0a042dc41c5878e0e8410082f103f601bc03480cf087a032c062806d00d600940b8894108560f4c112849509f20f14161835903160ea415481e308ca434c80d9107038a45da1e9c38507a510ae06291f50932142a1e9c1a100de25041e383a104020bc40fd8069019e))) (q (ReplayFast.packedGroup 6 0xcaa0e4c533055100362f8800d0706094c1b189ec8367022c04884c88343088c4cd4073a39a46cc2288f14801b01cc2ad85f1151a102c00641958be2103c45f40738be201cc1c282310d81044633582711025039607280a8821f05bc0e640778b7e16e42d5841480e717c454680730ab2049403b86a10222193a03bc5f100ee2a3407783ff024a01cc3a7810f032a12544e54195818628f434387be821f01dc0ca823b0bfe03bc54685150a2217c4039855903920ffc092874f03661a1c340864f0f7e289c3788349018600dc058810f030206820d9c559147a039c0c093a10072289408781a185fe2b2c503869314c9065603b80ef151a14542f880730ab2049432386490d0e1bc41a481cc80ef01cc2f880770d42193c5468559024a0446509811080ef01cc2f8874f00ee1a1c91c40778be22a342ac8073147a20e491c867b024a475c03b85bf0b6e147c3308653023e08ca03bca8d147a20e409283ff139601cc54685f10ab201dc0cc8125148e144428a81cd03f60f0c11d81950bfe299452c8acb071e10c20cac57113ea2b2a092c5f1082222fa03bc62b0db901ce54685f1024a03bc4bc85a907fe09d403985591292204a039c0770d0e049418980ef0e522a342ac8111024a03bc54685150a2201dc2f88979050209d4141824706261ca420883ff0b5249c418881a11026195c33583ab092a29140d98159022600dc03982fb0f2e1e6a03bc5f1024a25e4141828100ee09d40778a8d07fe1564347863d1179049618985f1062228ec0ca8729151a156452b8124832b16fc2db827505022732092ca3b06262a3435c812503291ae631585050d71065620883ff24e20c4c1888a3d06b2263418f81950b5a091c136823c832b15642088a3d07fe065251dc313151a15645248255015228ec52bc6a1022128ee54685590be200342f88313151a292412a824705060a0403b849507fe16d43368a3b147a070c01b91d7244529261898a8d0ab217c42df85b90e52197c2d6819d14ae1a1c08885f10b7216b40ce865f062616fc3948a8d14ae28ee3438a3a82e305c45244a578ab2049428d83c3039a29260b7828e948f1bc45104a45816204240ba4a3f819215da2e7c5cf0cc908660b58169052107261bf86a30f7e193c063821901d6072251ec559024a21824e6c6610ca6273251dc505146718ac32249d193a22eea518c4270071289e0628504944b48fc06580368223049410b85330b4202c4088851a85770a6c15d449f8916127a060d2f30181288e2f885b88e77438c39d9096944318ac32442cd859a43947af82b92131286e0488a1a83934eac0e4443188621a5250fc0c70a09287602e85b6928f305c4a38c2a94370f8401b4a19806a00c493d924f007127d65528ab113ea2b1250bc799182e158c61c4a15818e15e2509c4f90de1283e091817a93a32e3c1c58b30938f0e3c1dc47bf8a0a193a349c7bf0d26271c3de829b0e7e283a4d8c9b113a128461c78ace941f4dac59545e984ca17a2506c3df13b928261c5829b165927fe215817493fb0d1c086866493f346e443691ca93ef11242318ed293eb158401449ed8b721984194411d823a00da4eec31b063a00da18fc31f13b92636036898c886b015c21a49e983ea05f24eec321006d0bee87890bb200e413c17d913693af443c8c0837120e516068af8581211127465a3839915f127361a189cd068d065601b80cd040e06540e349cf871e1a5c9d28376939b07cc1d649c7885e1efa118c23103351a4e34a89c70d25272e2ac91d7006e047c28d49c7836e0e3c56c856115ad27160918330885f0e3c217837693870e3c1c98ad4937b44d488b83b5210526d68988545208d26ce59b839915d526c61c9838f15c5267e0fa83408d330e3c1b993a50d3126565ef84e317dd1efe4ca8b74820f0c343df4105820a041c33245a38cce176a1e1c5590786146a109c2130b4526660e481650395159e2ad8566932b07b45b4499186ba0d0a24bc38f092d263603580cb075a0d024bdca7b09c629d24b2c24f05b1177e2ef920492b7421c88d83b52271253e06383ae92931954357494789162f924a1c35f0d65250629f815e8a77199c34e853b0ce107b62b481ed0d251dfe3bf91de927b18d4520418b8b5e062a49dc3fb0a3d1c4e3518712926f0914128803692670d4c49947118726180c38848fb8ad207b434b44bf897e23ec62c48158ab624823d5c5590f56205430e493382620caa495c3650ced24a61b786768c3b049430e49278c060be489549218be61bfa48fc77f0bcd244e327828308f5244626980788f1f0d8c1e9449b8f1e1ef424d490d84a616ea24dc5630935242632b867291f7180462b48f78be225e2473c5f10b7d23961b4817e8da317c436840e7838e072c07380a891b7007c01a84149193014414642ff8b520bfa45fc2550b7d1d1e045809101861d1a451c8a317ed22f690385d891472fc42968bbe9123139c2748a668387156409281c30e52072a2d8d3af0abe16c2440c5e11581175631385d48fd3122c3f4487f8ac2183424591c490ef1a0c2dc4861811a022c0e5485781d6142a427c48b0f691eae2ac87aa906309dc339482b86de480240bd155228612a47bc473389161cca40ac6550a2219c2409d2070bb5165e2fb85968fd315a438385468f5714e43d547db8a8248023e3c5a90b75) (q (ReplayFast.packedGroup 6 0x324017802b00360d2c3b4931926720e6c21e844d02961064199833f04d63acc29c89588027170442c8091011600bc00d808d1cd638ec73e8e770a8a136c0ee83dd00260d2c3b4876b26321bec1c6839b01fa148c21e84431ca239ec73985150831004e73e80911cee02347358545011638ec2538e7912b2199c0488e77011638ec061802f0036128c2548e73082e106c29d86430a1100462e0885900ce02440458081005e006c047808d1492295c39b8013146e078c0398e6b1c7639b473e8e770a8a0b9c26d83dd01a639e400883cb069639fc25184a9144a39cc239841680230b9c2a283710eda1dac04987250df606140c98191012a00441e840d380ce035c19c407394ae1f4439b801303be1704033809101160204047808d02723c2c7278e951d8613541b882e700e61d6c98c929b2642062406981a71d3a058c732407381223c2c1ee84d5005e006c1c6839b0a4e10f422180731dee14e420c413983be199c2e08091005e006c047808d09b614a409c8e911d820dc4173813d071a0d541ec843d1de21064499879a827b02440478ec10116392c26d806701021d6c98c87a3264208ac06a8ea705023b2a09cc5c1011602341de875b253604e409e8e3d06e203fc0c94139877a1d7c11382350a52136c0ef808f011a3a1407f8545028204e41cc856e827b17041de931909b6077c0338081011a0b9c09e932101aa035c7438e9304f6282c2ec40138b8202440468ee51d16004c738813d1dd1004e0488ee501163924333802f003628fc34e853b126619c420c858b037a3b8400984a911b104f60ec80ff0a5204f41de47d18cce0324045808f0ce61df434186870d3a1a6c31385770bb2299c13a82d70fa23af47768ec90c6228ea3e8ca750fa2228446b8a099412202a3e8c091011a29ec3cb8f0b1d2a3c741b887d094f7270c4574a75811e3aea533c0c30116023c09f829294af199c1ad8a44949329241b1883c949326bc524866b148929264338a470c322342523c3931d9d1866045808f07820df418286190d060b5a30cc37d0c31291613885db0cc20d0a09cc08f011a3a147368ec3077a04e40c94a3b900a268414d8898944f390c75082b91d7121665138859130d28de064857894570dc47714859811a3a3c0478ebf01223bec064866706de2162513ca27130e0dbc0468e8f011e3afc0488efb019228ac42cc6730d3a1a6c31385771e0a21642f28952945700b4334862b033a28a678285c51d5d289e4cb836f1da52896313815f0c551aee0478ebf01223bec78285e5134615f44c744d18bee1aea191c03500660c8a208c24d098500562ab840b002a0f0a011c2d90046134212cc5f908220962509c2d901d2029a124c5ad04920f0a501c381049a0b4a1d1d3b5074527d654c84e914d5273625d8606939700c40ce48e5842a23924e3c4ff0c9d271685e9009066a44e2275c38509d524be12785f9125d266e12785f90b7126362ab840b0a31250e2f88644800f433486a90b3000e3d62174c03b0d710b7617482e505ba42d2072c5330a41012e02580e48de3015437848b580b614621b9c39906e50bfe2fc82fe9157250c45588b492eb17dc2df49718ab2147a4a4c34f0941250e0d488b485d744bc2e390b684d30bac13447b197662d041cc8af480eb034403a449d893a0a242f342f385e61ec22cec59d01ea1682499c69d0a6219c2491c8df21ae469c2e491c691bf237c86585c321b1237e2e385c52351068e46f81a703463d4246fcf3f035240aa45ec8bd1e4923767938fa7034a3ed2469cfa3034a3ec245ecfb3034a3e9245acf4d03463cea455c1a7204d21de0178416859300ec16448599e02151477d446788ce120a42ac0c70a0d20fe2a8883e8e170074385483f8a66169a40dc087010a3cda385c033082d10b601a8033064610b236ec3e700f11b562f886dc8d9f04ac19844d989b2280a366c6830f6d13665158a29094b0d9412983e506521a2c34384a50b710f9632b866110ee19ca18ac36306290e5e4ee803702320caa1a6d1d7025614dc28e43158be2094c3a791ef0b720cb41f2805b023200da17bc1310e150a9e18c8932854b097c14541c186f6094c0e0414f85fa0dac1ab814f051507961a6923283830d3425041bf8b9217148a740a183ca023497e409f838206fa005c3dd09aa019c04481d9030a4f1c04987a318e20d2c9d681870141001e2f282e309b2129c00582b5000e00141cb82a50e4a1db2005c4a7056a179417180e309b2002c04f86cd26460bdc153818706291ae60308a368d5f484c33c869b0a1504f63af8235027919f641f867d0a22158c40d469385e6271a33ec78d1071196e28888cf0f1a234c2b188aa8c930d641a0463d8ab21aba30ec4452339168e00088dd0ac623a22b3c36902f914464b885110f1a01bc00088df124614a4292836f0a82452a288c78d019601ac42a885912ea144432d85410e3e248c45a83af0a460e4c807451186de01bc0359002800714a4001448d87160cda108c5a900de01b42d141c5845208440e2404386fa123201ec04300791316051856689870e0c4e2449586f6250a218c5590c390f0e2fb86d4874f17e436742678cd2476206ec06325c1004e26286890985000e06e844b046a0e9c009800304cd0bfe127897885f70e0433e423b8b6e1d3c204423380b61052118c14b063a) (ReplayFast.packedGroup 6 0x2342e285c3000e40e2039c1df0b8a170c8564043802206240c280130016023c4d18997100e01cc44d829b06b2010a039c0110312061440389a311360a6c03980d304ee29d2039c08b011e09fc03941e3811e3af413c81e283bf077c88441898026002c047818906ae0c4418289a3132e226c31289a9100e0a6c3008ec5221209f40efc5c721610626009800b0022023c0c489a3132e0644184880711360a6c0ef827d050e010a0efc08f1d7e170c3158ec4834f0a6c44d41918312030c18b83bb10790626061808b011e1b8c38486830d0e259418b4043a156171c876401380161b0c008400b8022002c0098043050609f447b8094808716a4021899b0781025631385d8808716a406483a91336030c18b88f70502069c43388d1148e26ba009c04302e6004400581890c56025400986ba808700442fc800b03120324045804306120ea404a81df11810626045808f032217e4021899b049e0a1c32982d90d0e19cc0c4419185060a1c06183c1062e17c42dc8653245e062606483a9005a067443388d11136265c1c582ea801700440c4800a831f242c45e41898192022c1d4892f02e5034e045808f012f289c04b8e410566391204bc2b5056e3a8a005c0110122022c040808f011a062406982270f92219c4d188d10e6e226c0c8838b1d163af47248ee51d9239c414f829b0542035426a83dd03b203fc00584892516122c37d8097031d089e00880d30312089c0d380951181089e00880d3034e18ac04a81df0d3617c432340958c5600b40ce80951451077e3158993133a218c4c7860307263bb20d3c57d0c4e17c434d81628027004c04a898e8323023c0468ebf14563a3a04ac5c70129058e2d486670bb620c44bc40d382c6034c0c8808f034e0e3c0ef84a510660a6c6d241e38116023c16641df81a606440d3838f030a02440468a370ff20dbc4da9136834f21ac0d381851015069e1c589a70116023c14d8f5f21ca0ae484c82531085064e1c7808f05f21c0c890896b0ac2254a0c8c0d30192022c047889503221a0c343869d0d360b5c2bb88871142189c44c87ed0e56249a0c8c0d3108e00b41b786731142199c1c9819d05d62232069c18910e2062442581850fe2231c04780d30d36235c46686270f11034e46387f105360dbc463808f0ce6235c333839901a623020c4c08b011e0f042fc837d05ad058e4d18867011e00b409f88d1030a201c0b1819d04f223dc4d482f911360e2c14d90e482c70614403813f11a2268c433808f02c6265c2ec8737113617fc1c5829b135e24d487a8ffd0a521a620b1c8d102c60e2c44d41858116023c3bd413f86d2186207ed0b50b8e449a008c01101fa04fa0b1c08b011e0bac142816282e703240b9413f827e261a0b9c3c10751058e0ff82cd100d050632b82ce827f04fc34d80c9005a0dbc339867902de199c0ae816907620674045808d016221743ec8757111104fe51b8163027e0dbc04886670116484c33c81410d061a1426381b308ea1d1a09fc02d0cce06740648657076219bc30c853f0186006c0168141027e1a2c2fd831702e60a2a09fc08b0036023c01681390d1a04fc14182d702e709740b4832a827f030c045808f027e0a2a0a0c6230281058e064892902c619cc34186850d3a189c2bb81390282006c04680c90f2600bc0b186730d0e1a7434285770d0624a409c808f0116217c13e827905ae01fc0b78169133205cc47c8417030a1f743eb87df109e1f520c2c0c9075e0244045808d0e6229ec3cb881682e722844af890710161dbc3f2416382e624a207ec011130e1c2433480c90dc60d6c34186850d3a19dc313857701fa04e40a0c13d11f202440a089ad12de268443f89568283262c4b18981109e251209ec99312ce263c4ce894b109e23f209cc0910116131c23b874681fb09c442f40d38c561834880407384f21cea008c0d300220324048808f01fa265c4ce888d06ae0eb4460838f1dca1c243148073131d03f6069801110b2170c0648987131622241ab83ad11760e3c77687090c51034e0088859012a171c4be40958c5600b40ce80911d62023c04a8eb70b86263a009c737005a0674047862b002601cc04a85c710c626741cc888c812b3aa42f28eb680e73af42f28eec802700b40ce80911dca39dc75888df066a218a008c0c90022004c33583b08027004c039885e802728dc009801107122164064809507621c242e0809101160204047808d135e25644d189350a4e14a47858e4f1d2a3b0c26a83dd0bca122c0ec8f1d1206172c3b38eb512e60b9406987c2812b176c039c011019209c41d84013946e0044048808f011a004c7428ec11cda3b0c2a280948027004c00880c9005601cc0a5809106763b52039c011012a032401580730916052c335833b067e1764313922f13450256064802b029619ac19d833f0bb2189c917895880e721641ee84d500221704064802b00e602541a5876926324ce41cd844302960ccc19f826b1d5902561ee84d50b820324015808d0296025438e87630736110c74685451ded01ce42c83dd09aa00442e080c9005602340398139087a03f41cd41398022170442c80c9005e00ac00d808d082e04e407ec76124d603f209cc3dd09aa1704064802b071a052c19d833f0bb2189c3b387971db503f60a5809586660cfc1358e830a8a3ad2039c3dd09aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb3a0e2c0fb066a0712134c33502ae49dc13442dd8c7e0c5a0f2c37b03c9000e06c8002859f0b8c99042cd8b9a174c33242bd8b96173a15dc6890c9d0ace0f9814a85430b2c21a429f8bea0c24501429d91561dd2145c4ab17550a1e3d88b8707162c9a135cb21175a0e2c5c0425b84b62bcc1cc8b3e84b70e4c1c78ada847f1ec41c9838f15b908d602f8292845726c44e8422795e20e6459e421b8ab61302104c05b0269078e0f7811283bf083c27b41dd871e0e4c56c41db872628420eccb0716c60e2c5cb419396d62c3c1c58b9883231a6c1624189926e0cb20c2c44b087e3be20b9c455235504fe29f8570827b007c01a841882733c4422891ac81ff1e342d1851081fb0c4414940d58262035206bc17f09de05da06ac3830ab22182069c12310c103461a886d8808b17dc02240b783ca1e92039c29b00e50206045808f0e9501ce048808b011e023404c8f631e6e122c0c388948033006446e40458aae102c0d9401385e61b92003c013008a25cc064809112b2001c48189a3091624d42b9855f1c31001e039808100260114003802f240e155c27a800b130d020602280910f72261a039c0451235019e245891f0a8d0116003802f00f2001c01792070077199c2a089288027001c0178013240e14ec03c401380261d9c48189a3135e0324048893512b215e424585691c31004e01d88070102004a01dc0131136268c4d7821b0fc226a4045808f011a0a6c301862720863da40d2822120f9004e06483ad11a2226c4d189a9135e189c301838f1bf5001e022803b000e004c0394007800e011401d88d10382261a003c04500760ecc0398987000e011405b803b076601cc068897311360d3c18c82fb100e265c03880c90186023c12989a30526133c14d82f103221f8411280670c5a07f403a845120f503460228007016e00ec1d9807311360d3c18c82fb100e265c038898704a6268c14984cf05360bc40c887e100ce1d9c04c890280e70c641a786690dc618cc00883450d0e054c919403b816e0114064802d033a1e941d4803b113621c4446836511420354175403b808a1e9405b800700e200ec4688073118100ee05b8045000e01c41d9803b00e60d8c02280b7005a06740038071051e094c4c3407381920ea4016819d0122023c0468365051e1d5412680d30af218ac49180732186151409c87f88077032402283b3075202dc016819d000e01c44cb886306ca0e2c147803b049a200414d898e816f011400380710192170405b84a500260d94333885b0ce609c41d786830d0e1a7434d857714ce189c126827501a222544d388c71006064c4d040d181a221c443e88a1110e22643f68563124d034606483af0eaa00ec14d87fe8077022c047803a816f1704022800700e2022c047889b016e219c06b85d90aca03f41e0880702e623441c589a3053600ee7af803b01a2024404790f70b3e43d207ec08b011e093417d827b03fd035e0038071008a02dc06b83bb130d035e433889b0782201c46885ff134626bc14d8373274a06da05bc89b069e0c6413882fb0bb20a4414788070bfe0bc411f89a305760a6c2f487268103022c182892f130d01d601d85e300ea096c36540678116023c15e8f610e4e170c2f44045800e20f41b780b7008a004c064808d075e019c43888d710960e648234067816e004c39b80710102199c03340818026032405b83af008a01c4047802d011a0674148882f01020c24315807301a6035450488a081ab0e3c1c9884681a7414c2e39036810302dc009882f01920ebc0228629010220da05bc0450026032404686690dc60d6c3848011148a1a743138577016e034c040888d133a263c1c7874481a702344ab8899135a25bc2b0838f20ad02062f088430122022c040808f011a1824821905b20d63d2483682e7072a135406882e8816f023446b88cd118222e445986090ac241d2022c01301920dbc1d68045016e19a43848633148a23342a088c10bc2229205bc8d710e203241d6884b073215e445784b711650116064801306de0eb4022880f071e15e440f84b71045019e06480c3011600ac00d808d0cee19cc29f85390d0a1a1c4cc8225113901863438672808b0dbc00980c9075a011433487090c6629144d68541133a1784476404591420184048808b0102023c39b886b071644c4897900121d63dc422884d507ba076407f80d100761c3c14e86b880871144104401381920d5c1d8813e802303241d6400b8bee077a003c1890026002c00880c900860d5c33486e306b61c2434186850d3a19dc2bb81df027a061404881df01a6030c28480c9075a001c312808b011e03f40f180670b860bbc75f910521ce3d8488182790c5e035c022909a80cf02440458081011e023487490431ed24424885910d05c2076c06a806709aa112431a84a7016d03f651d85e103ba089c30480fc844f228414d89a683bf1d1c20181b283bb15043f940fd8116023409c80fd1e920ad482241398f2a221207ec0c9075a03f443888951142221c2b0892681fb0dc46fd40d39006201440587fd0ff2213c26c4007811a024431280c30116020404782910272142409e88df00e60b7400380fd01a6019c2e384d520763d6c87090db01aa0ad40ee893c81a7022c040808d21aa41ac7c691bb2362019406a82b503ba135c49e4007811e01cc04888df0116) (ReplayFast.packedGroup 6 0x2f0a174c2e90a35134e3528790886b155410b81c724ba05e20edc1db15ce076c21a8b3283b71b041c581db15f913463918198831314cc0c441ab8356153205bc12b016d0c1e18380cc896f14cc112411d870a04721b9c65f06e50006000873a85d30004174411b8002046a0f5c00103d506260008188887b000421e418b8002062a249c0010d61102600092fc862b000418a439780020e5a11dc0010475084e0008212878f000450d43c58002277218fc001063d0e6e000893686ff000426841af800206ba1b5c00108110d4600084928497000412540cd8002033201bc001006d072e00091d6814300040518701078e02840e5411d8bf6028c16c40ffa346465c2a2906080db00041cd406b800204b408e40698d421b12000c00100d20dac034806b00da150407f806880db01a4901800080d300041b4806d00d20a3c4c282531071095e12b85f913d90d361b0837b0d4a1e2a175c5f70aa6134a154c6a30de90906352837f0ad505f62b1916080d714fc000806b00d208840be42118cc60aa2073c6630a3d032e8c490c70b8e45e2037c52720210006000836310720dbc000c06f0002245c29b894d06990316098838312e2198c195406f8bde0006429800106a2032c062806b00d2150450785cc8003032c1d780e7000201bc036884d11d223841c9821104820bac4714351829a19f2120c06d00d62712073c5dd119e039c0a6865a839b14a481041878a4e403a073c36f119d02de1e28351048202dc18e853901ce261449b40e7839a0da438382410a720d4412883c50cc6186407380ad063a2fac51c89f3013227cc0c18c3d030e333a10ec369043906160c28f130c3a46ba1b6c511231102de1bd812b016d09061bd812b06c248cc1a687a504810d36034806b02f509060958351078a198c28e805d0a36155c1b0863d063a07240e6865706da0dec3a2834d006e0ffc1bd8361246609042818a1f07621c4a120c3610e0e1ebc18e818318a22fac5e989f3187a28e427181870eb107361e2865706da04ac1a8825316fd061612081851e05039e1bd812b06c248cc2ac80e7042a073408484b6869b168c1cb83f706991d1618d83c4801f17dc00746f3880a14d433886830d0a1bca35ec6530caa14d435e45e5a31245ec2f290fe800745948a784db229e421c8ae900900063b723a1c687038d1cee046939288d711ac16a47398832105439ac5f712f105ce22181728e5f46848da843f23911cae04180891e851c9e8428f79034a413a392ca0113d615a44f3449d8c06127238ec087010602247b145278a4e14a429291728a4f45d4293917e85af4efc16b470f884a063a383c3810f0913ce0f784f2873b031c285426b873a09ac4ea46fb8e5e314a372c5610abe2f1a36dc1e7029514ee07b850a8a2314ec28846cb810e020c7b042e98cc61434287893705d1175e2918525201907c60f8923f0066493a26cc6570cc2175a255c18709b10ee625583b883ff0c240ff43398d1a1a2c19c41ff870a1a1c345824f03fe123a361c7430d6d1b060ed8b508d77006c43b41ff874e1bd407581fe8d731cd43f046958066008409a439d873a09ae135869513b11a6690d82088d2b0e644df411781b2045a135c38f0716272212dc25b04d519fe08582b28cdf195c32e86630e46066a321c399273118e61cc86968253285c626411b823604a401b41858892061230dc4d51185168e29b85a28b0717ec2c142dd81ee0b7230cc557127510461b184108bff1a7c00845e9811649920f4c083103502fe07a80bf03d2001c94492f31b9503ae07589cc86430c844fe45e78bf21b022f1cbc1179a158c5e445db846a0a422e9c20d00810f4632986610cb20f422e6c4f10585153e1ef92b480772b1454b85d3158e1a6c56186830a9e2ab42b185cd156e176c3db803b14e613a4544840b0a06388a2edcac70a9e2ab42b185cd15862af431186091c61174e5448a970f5626e42e985390ce113ae2fa84ea8ba7174c531854f155a19a45638a510027158c00945d3958a1e9c54445cf8be2271a240c66712f209dc3fb447f890210ec23f45cd8a9e15c22e5c5410321004e0fe80128b4704a4203851c8b3f1a74339457d8f06040428d45778cce16a44bc8831102515ce34a87a90c7115be33386708a9f2b142a5c53f06de484a1cdc2470735151e2fc837d060a19fa29dc53b18ee183463e453b8c061824639451198f632043008c7e83ff066c0ff44d38d4a1b6a0f5c1eb0c9d0c8e19184d289df0ca432b8674854f0e0c15344d989161dfc2f344b7809605d2255c739066d0c3e091817e843b087418744a9871e4e62187c30f07a912862018974891301bc506443d806200d446d84d108310c0602d8300886b0e2c1cc8b90882f030c064822483130d8c2a8812b0a36198c286850f03110f66484832a86a70d4c91943d189a605b21e5c9c315d90f064fa8a92877b285c62d426197a6098463543bb806a06621d4c36309850e6e35885ba872b17cc35091e0871b1a842a743738a1a044211dc23b0e9e1ac420488be86ab1034013435186f6186a1a5c31906a2049c196405980b2013c0bd433f8b721a2c250433b870209344a443398996131c1f0924e865f304c2b18c3285e7158460f42ef89161c1c2a542e987060cba173c0df14810b8e0fb857685c31a1434184c1099203ac05242cf81be)) (q (ReplayFast.packedGroup 6 0xfc629c851b0d0a19d21ecc4170d710f5603e87be841b094c10643618ae20d821e7c43f22dd0f36224844322d90ef606385da86f708ac288913a8423084419541c182ce07021b0c32f226d031e06383168383109c1f84003816e000c0e0835717f9000e3d28003047602dc38f8bfc86bf27945f98b6109562f8a19ac601091d0cbe2d1861f0d610c961978c450abe30a218ec32f18ad04a650b83bd025209062af8c2e84472c5c5bc8c4f146a1e24629421da00a44cc19a90b8842b169c07b84990a0d0796447844f031d078e2a28f0c826f193c27d932503c60332090c121026e119422c845f1de506860d0822310e60f620c2c185043a111422b9170830b45b4770844b22d5048609b812108b6114c78941219df211848ce404180661062001c185081e0d7c0c280030082090414184c28083000c090812306be0614001837b03ca0cc41958283063a085402082b302f1061600183250d3e0612192c325000604843528184824302dc2a140d581aa04c409042e984620ba420943258006048c4724137826e0c9422a84571e2d0c96787845d239108c62ac855b0825061610a812303090876771843f1dcd000e05b8002840348d402281ca81b30364100420d8be227b209bd1a12332118c77a40fd80b61062001c00306f60d8407e84e506c21a8c1bd82830a1e0f541e69233041a0ec207ec361000603f4001813706c21a8c1bd83252482125410e820d02ca13c45fe413786c21a8c1bd832b0cae04dc0c2820d0442150c118418586c20dec0c283ce89cb0cc40b086b2846348cc11844d3a26e401c19a90ba897f094c5fe440f86c20dec901877d02d2195c91540038006301c00184a517f108c6118817a87fb17dc1fe86e680070ecc001433d8cd6290a11bc51d0bc61b945e7418586560cf40ba40d9846e0362021c04303090f6611189c0869b09dc40942eb881e0bac23184551da10bae76e845722890b2628a812187f6048214dc40b0a050816294915083e719841f8416b96ba0a6c51640d989da2f7a001c00301b22efc1a6837b06c2134c31380d907120bc40b58bfd181e07cc3018de505d507ce6078be30c0613942b941ef853628ba0b5cc0b01b30dec1b084d30d4a099c29f84ef050607ca001c00306c2150c4518dda80070d84901869f0dc60d843d6862301b2188c001869f06c20dec2b389e302d607bc8b3915f09d2276c2b189de83df180499a416b8a76163c1ea400385fa188c00180d9897e1a7c1b0837b0efa195c90a832b02ca05a40a983d521123b7c805939d01b2074c7be82c90409000e34f836106f605ac1ec85670c461a7c1b0837b03de059c3be8657242a0cac0b2816902a60f5429d939d00061c9c35a82370b0105ae2b3869f06c20dec2de8657242a0cac0b2816902a605ac1ea81ef0a764e740b380030e4e1ad45ef8563178916f634f83610ce5159e34f836106f6159c1ecc16b07b1159e0fb83b08ac30694824450981ea1422293d151217e171c8b4450f82c21d22207d15d1dae117489f420184022f7205dc66701750056022812b00290b6e18e831b0b7a0ff4207803684af0bfc16d424b84a60d8c03f823b0526095c013c0c3062d00562058015087a092c013412182420caa097cbe109ce2fd208fc12f023e124a286c253094113ce2f891ee8787102c4ba40158786011430e801487d305b41f485188243198c09040b3874a02ca267c34f0a4d06f601681bc86ff12e41bf40b786f602da1fbc0d507ed12e62d5865a896b0214395433d867a19fa21ec50d0c31071603281c4837b007c21e40b786be06f405b44ada2ee3bac222916e823b066c08e441b80b6106a1e2c6630a1e14341cd832c86ab198c30c812085d303541744121863604841aa83c48477094c2568363065a0ca408c823a895b198418d831d06d62432165c2cb0e0907ce1b18221069a0b0c0f9856686fb0df418284b4891f180c6314287880a239a12bc38104ad08fe11f8286865f0cbc2b084b883df13cc0f784ad06550ba609882e887ef04c41c180c50656101c1fb83c4825b2e541c58b5a80d704b4128824500d50c3e03f8363061d04b61c184cf066204b41e2406b870601ac1e2832a862b094c511866106290b6e2fa830903fe123c12785f905b5092e287824a8753094c1d441bd84a61b3a021c043037a3bbc22a8efc8d6b27dc76b845122911ac63908c3e8cfb094c39a46458c8e09d432284670bb102ce1b1878f0706048c1d4865d016505ae0b2816b079d179e0ff85e68cb70ff43dd464d8b521fdc1ef88128b9f0c4c2e7433f880a01fc29b87cf0b56143490f40d186960d64003825301a20cfc08c849284771a2c11d463d84aa091c01b46078396181a2ddc5bb0b7e197c90e461d8b5616b40904607823607222fcc0eb0c0e03a451045ef800e00dc24983fd111517762af8c568b4b13ec06642a986220aa2160c16705823dca21dd22508761ad22cec62b0b39168e37d8c308b13146c239851e869314141a480f7008113fe27f80cc82671a8434485890c89048609981208b3b1a842f9864c857722d428d42638d42098c28082bb0b3915ae02e88c88aa7040c0c14121824200da293c26d048a0a3a1a5c251069512d61b484d28143156c05040b3863a02ca1cac6a109f2154c2d340b38aaa085c2d280b3072a1bc402589ff096914762f185610ad2) (q (ReplayFast.packedGroup 6 0x39e073832c81ab0f1428f40d381a60e641c98b3481a72b441c78ae88103000c040825304b60eac1b04081805e1a3434580d30e8e0204196866105b600bc040832d01a61a34345874706aa0354311865700060eac343825b0ce6084206ac6870d1602ec4bc8bfc8103000c1d580810256188c06a84a51146150c288822b23050356017812b00060e0412d80d501fa0eec12640d581a600bc1c083830d1a1a2c06a935300fa142c26540d580060204095825b075603540878bbc81ab14ec1494081800600bc34380bb02560eac45185430d1625e404040d3805e1a1c069811d01a904be13581db03261c3c11f411d81a612942818003075604ac097410f82ce061206ac9090659034e00180b38756103a029c14b02e900be029802f0166034c0178053024614fc21a40d381a6188c00183ab06f5034e02983d3005e014c2aa81230986085c0e3810902ea09e431384d8818b1a7405d406b8c4e01aa040c25b226901ae04783ab1346201c44d89af135208ac381402f80a6000c017806b01a61a240408a3d005a246c252825b03e500be06a80c501aa00bc08783f909e5043e0298003075600bc01a8199021e0fdc0b5410f80a600bc00183f703b100be06a802f018b0bec337829e805f000c02980d505a600345e9818d045600bc1d580c507be0f8c1098bfd046204c428d82c9021e04740d3d18922f2114477640c5818a13cc1698bfc823b31bc630860d18cd035601a80030756014c0d3811d077612e415b80d5072d0ade0d38053006a047425c83bb00060eac062816b034e12e415b41ef980e07bc5b0424d875605aa0b9c173097a144a08ec24d0239084e2b283d2834f069c1f583df121a014c0628003006a0adc20881f3875606640b541a7834e014c0f982d90426069c0f980530a820b660198035005e0dac1fb8bfc843717142e190c0834f014c1d4805300060eac0d3803903e60f8c118841302621c1c2fe868f08621a9a0f9c1a700a60f4c33181f2834f06341f783e10436145c0d3807f08f61c542ed41a78436129402983e1018a000c28181a684370b640294213842619da0d3c3ab04b62ef40d383cd22d611548b841a7a2ee0f3c8be418d80060eac02981a7043600e40c6855b01a601ac1ef86270be620b431d84c0841b08ac106418d80a6069c10d800307560ba4035802d011e1cdc0c680d30d121a14040862b0176268c4ac8903100e226c3b9886685d3014c0d383df018a189c174922f0cce18aa174c3eb07be24345fe421b81220f9c03541a780060eac02981a70ab60ba401c86270be62484416863b098e086c04580d500d612e45fe42e9834e014c31382e9102a194491742e980a6024403582d987c203141d48bfc834f014c0d3862705a748bc109c657077d070e5bd8ba507162c6a0d3c0530752048c0d381c3061e1ecc91282070e6e10220e1c2e905a5069e02983a9034e104409183a905a6104c35d823103860424087821302e90b4e0628bfc834f14dc5fe410f8096043a0c9c19307960e644e18b3882e730342598c08827f0c9418e41398272118c4368f00824f176416e8290815f049c3bb80af233a111c8c841278e5e05cc8cc8449231d02be2298441235d014e02982fb0cc2266c02982fb0cae069c33b805305f60ca402981270bf61c1c17d824d034e154c00183ab240219bc0b2816902a604fc05782d9051e07e42f442519dd645f42259176824f014c12681a705f60c6c128812709de1a0c0cd82d2824f014c126870705f6069c1288127049a02ec341866f05a50cae2a0892a86530c6c383824d02d20baa169ca1305a50846130836c841b150c4518571025245fa0d3c053049a1b3c5fe405380a6069c37b820d0421069e00183ab034e0cac252867d0497144411586231bf5069e02981a700060eac195824b094a094c19883290cae198411583bd0c4614446fd43bd8f8e08cc1ef85d48657014c37b821180a62ff40d3c533034d07660ec89b3071e0e4c56941a782560842029c00307560cac0d384a500a648bc32b83290c820e5e12d816a80a70cac0d384a50006096c02983ab03820ff2128c2510a91014e19581a7094a000c12d83ab00a60706320816b9b4a05ac5fc4053834e000c19582230382014c1988329024f05a418d82ea80a7129433380bb0d061a143a38053048a09441cb85af024e0b8421986270a2d049e2d792170ba9014e00183310652049c0b486610526014c18b80f70baa1224265422380fe1f6c2a08191077a0b0c2e680f508fd07060d384a50656000c1d581c10322113a0e0c1a7094a0cac5de8003034e129412d8419245e195c91581690cce194c32a822304a2091419584130756059c256800703820e5a227c503025f096c097441980060cac0d384a504b6140c1d5812f97f604bc6f74223834e0ca432b82230ced0bae0ce828e84470cc40b481a70652195c91785030006198c32e84d1094a0cac1d5862705d62fec5de913309d2088a175c41305d6076a1fec3290cae19da15bc00304b5069e19584bf06560ca4330841900060cac1f883290cc20cac20c832906360cc4093832b00060eac1158bfd181606645df82b70cfa0ff460385110c460e5c88081a7100d0ade28180ad17d2428c7c090f9056e28ba20cca2317f90fc61258bfc8657000c1d5812b0656198c32b83f1081f08ac09485711be9) (ReplayFast.packedGroup 6 0x9440c6917108a23b9a126c5a90b6e182c24041c58dea0a0c2f8888b12260fac0e24035806a008412e405d8cce1edc4bc867309020174237424b80062a0a0dfcd8b037e149a122c69b0f4108f62f8869b0f4228ca11dc015001908c60018a84844f165c00642238cd2264210fc4b90c7a0dfa109c24902d614cc4c640e58aa20392108c48b09390816518868e83bf000c5604187a2ce0814805412580060492037c06f030d049627b821f03be064441e80cc815b158c1fa8716812f000c01d406b8cbe1984089404386de072c00180ad012e09dc1b78ac115962ae456484a1008601ac53e852b1562139c0a38a9a815b0dbc0018ab90006025c13b82871519025e13d827f04ee000c1b78a7711022ae4564800d144616ac0b68a8d000626ec09283c314fa095c0568a070276025c04c845119c9083652f8aaf05f228120d2c1a51ef508068ab84a71ef5041e19b81070d2d07ce2d48667069907be34984a883bb000c53541d58a4614a480f412b86de04aa0e5c0031519071e86785251ff5071603c847a838705b40d041c180062ae20d9c4030019068e1d58038832b14e421886550ced01be2eb806e831b118c2248ee280830074020418989be13748a641858062007412e4183827e109411b4081880a02042db416b8cbe09640e540a58aa214cc30381cb07fe146202ac0a5003a01541bf413986a2267c06640378be21d3c0ca84b9006d003e3bc800e823704e44fc400f8972046c00741478ac6051a0adc3d105aa16da0a3c585055a15ea0a2c6690ce61a0c3db89790cf616a413887f706420f7c31e41378c1231a2098c15109061322095c539240104a629c86328247075401d40e39dba01847bd40db81c6036c76b411fa2ee172486240678ad2019a08ec09909163e3a08cc40b040102861c280a0805b007c016410f86de035207ec6bd0de501b602381c4805b00b403640e786d2174a068c6090c6d02ee34c81768103197c08f897080d7101429785ba80c30e8c243403f8326076c212823e805305fc36d817a80372f8c04c8a2e802b17c4168401180aa0b2a001c01100060d8c01f831904e21c3419e8147075900460088365094a005401f82a70e12030431181730ae20cbc8b3401580220d94252801b007e0cec18c8669002a04ac1a5832b02321b8c33b867b0d0a05a418084cf01010056008803f0cd20d94030923280230044091806a802300545fe803f00d6005400d80290676000c286859d24e202ec2a18119062a03440c18011021d01ae00a8029007e0d3c08e40158052006c073803f00360054014834f130e03f2014c029097e00a45fe803f00521444311833b063204a40cc806a825309b42d69271047900a6095803f069e1b641298bfd007e0d3c36c82530a22188c00d8029080204da087c9d71135030e9ce864e81031a0c17081b3010100a62ab92330d16030a00dc02906c60e9400d40c18cd2167a039c279068101ae0f78db6808710142dd402986c6006c035866906560d8c00d806b0cd219dc039824506c6006c0358709025205141338503000615c408c834b094a104c19d83190cd249c4311816902a60d1c1a2827501820044488803700860fb411b802917a101ce1b1801b00d604c44a4406b828a12fc001806b06c6006c19d807304760d8c00d89490d160514094815b021e13ca0adc1450a220d7c6034145825604a61b1801b24661a1c371836300361b64129800300d704a4035413784c238d2098c6870dc504a61458c6e80e7268c3f0889b100e240c0398958824f068c4698cc8821f016c03b40fd82561b6412292330d0e10f41a582f70be60c6400181cb073605140ad80fd09f610e40ba8279050604dc1a040fd8be628ca05dc52b114613d421d40b383860774113406b98ce2fac6308c6f093e30f201fc363003500be137828c803700bc345806b003601fc01f825311ee03e201fc02f0d1a006c03f80fd00060e0c1c0822317f9006e035802f0d1600fc05d80b304a60c5400d876700ed02ce05d86f7016502ee01f806b000600bc1d58381024e1294917865704b602ec0e0832c8177000c0178687024e02ec252803f04b601ac21483ab064e05a41758035037a481c89c810f1779047608e8bfc824f00fc00183ab041903e63a782ea81672ff401fc06b0166035401f80e78ece062206ac539085100fe017868d025602cc06a80030706039c196838126a610f425183ab04560f641e2839b0a3603e40b7857102523f44845803f1f05039e1d5835504560f6206ac003005e01ac095811d016610f41c1868101aa19b407383c506aa0cb433282450b65039e39b841702e90356017868b0d1a04ac05980c3087a01ac00183ab07020e0c3408687240e08ac1ec83c506aa0cb432282bd0522049c9ce8338818706cc06a40b380d604ac08e802f0d1a0e0c343868b0006030c35d83c50312146c29c80b2818704ac00180d501ce148406180c90e6e14cc25b817505060f5208ec25314461984196410f821e3b84228916a821f11742218ee280d7000c017838307021a34035807f01fa088c1f840fd825614dc0bf817b03ce15f2040c3ed006d01ae040806b005e1a1c29f8678818b27a4161406b80d6000c1d5824a80d7020406280fd04a62ff4017800307020204062806b031103f604080c5005e1a2c4bc8bfd010204ac19686630391)))) (q (q (ReplayFast.packedGroup 6 0x21c7b485711ece3d7c34880cd12ee157c4ae40d18106021c067c35d1eb903364568939071e21ea051c0a301a2033c34d84eb123a028c06880cf0d3613ac125890f1152021404486b70f0e0b1c04386df10f1028e05180cd12ee049448240cd8242028c066893f026615a449240cd8112033447887b511fd048609c896c820f000c40840d1810a022404380d10d36041c45b896912da25dc03b85eb0eba1b7a083c0a3020e048446588970146021404381451356241431087710e7a0de20a2c085010e1b7c3a082c704e61f1425481450c4224c20a2c0a311dd04e60428089010e232c4d5889712aa1b0c36f4133810a23d44b4896d12ee0bbc49f4125810a022404189ab12ba24e4309864b275d033604480830c2603343b89221073d048604280890106021c30987710e7a048444988c50dbe2692090c0890106184c3b88265023b021c2f64107810a022404388a71202241447f85eb0f3e0b1c36f887481a306ec1c2810701a21a3a083c0890106021c0838cdb0df233aa083c0cf14324dfc0cd80e7819e497404480871a3a36b414c81f11b6502de073891901ce02dc41d40e780061b4c29c881881a3000c15140cd8112020c04386c90c250316001883a818718443e64073850a01ca05fd111225e0ed483f40bb83a20b5409040ad874205b2055c0031529029e0018ac880bf000c01d404b89d214b4025405d8a5a13a40a340458d3a017a007c045001d00b6018802c807317c434d803901de15dc1ff805c814b000c5374067874e066c2f3403b956200ec5548067060a151c127814e8073199c34d8673007223da033caa900ce2aac17f803a80cf02940538ab10b8200ec3848aaf155217845598a6d0246160c03340a79566029452f8077014e2ac452681b70f7a1cfc8c382950b8200ec1b78aa9074e179c1278aaf05d6178403f8a6c814f01dc52f8a4d15660e4c052803b104a209c30486150c2e17140838393056212341dc830d03ae1d4c17393a6814b2ac412580a5155e2acc01d8829155203f453680a70f821afc0688a790aae0924205816b0ba1029e0528aaf1566297c24b8076814b043c125403b95522ac441480a500762934048c35b028900ee559803b01222abc55880a505fa08343888a5e814b2ac41b78aab01222abc01d86010c46378a048c24b021e2ac2040c5f101020032033cab314f200ec5498067153902360b682d50b56222a03bc00314a901a6333869b0ce6057c2f880ef090211a41ef857680bf1a7c059404f93de17844f8404b8c0602b201cc4b903e5007e371805e802b005400dc5330a7e072a00cc00314ed00562f886a10032009432986710be20064012801500721a8401085a902da02342d0801d003e15442aa84f70036024402588e703be03ac119817702fe0da41ac856d056618ac0ce822b10a21cc4392404b84aa0062012ca1d0b7100662f880250b6e02443508015011a16842a88039082a0f7c1318555014e006c00181910d3205dc2b68a771376079400c4025802a1a8404685a1012215442f8803900ee006c32985ab0b5216d4338816d03422efa00dc039002a024404685f10d42006c2dc88e70cb219843298051099a1544307401b802a024404686a1050609e4142824f0dee012c012868d0b420864299815d0d42005404685f10e9e06643278091084e00e46c5800d0e3a013c00d90771eba06a47de401b85ca08b400d8f6b1e9a3de47ba8f2f01be075c26b89470a52082c2e082c0809f27ec4f589e1136e122c7ba90ef056a444a012c5f10d420a0c32785010e9e093c0cc809100960a1437b8427011a08ec012804f02f215b414e856d023a27ec4f589e1264a122c82590ef22620dc44e9404f8072013c35085f10506193c00182850dee005404680250b42154411d824f0122012c13c86950d321214077816d03be26ec6c580690b8e0b042b0907e80d341440d29086804b1a842f882830c9e0a1413c8091011a164c0ae80252612081201cc015011a13f200ac08d0be21a8401c8069002a173c31588f704ea0a0c1408579019204e429e80c48073030c2f886a10072003421486e902be0a0491c40398122109c2bc80cd018602942f886a10122095c001808d03ee18ac01c864702660e1c10a40a5942a024412b80ab0be21d3c06680c30006109c04688f701de057c08e80bf03ee07d401c80a501760e1c1c640bb8d3205e2052c25500060a1405280ba819b0c442bc81f701cd030e06186a10be2162c048853100ba28ca061c6a10b16161c04885f10c9e0c2415480030af200340fb8387040902fe50a80cc812302341ca84f90be20244363823d049a18aa048c4f90d42024400681b3044e0714250409181221a8427c85f111ee28ca048c4f90be21a8406185de811b02fc35085f10b32193c04680f3041e0332046c6a10be202fc2cc864f0b1a094c3b38281000e0244045808d22ca45748ab90510402151447940bf84b2094c2f886a1017e16440f5864f0116024400387670502240c100915c823b001c40387e11346240c08e8958817f04940ff85f123ea02fc12841ff842e088400181ff070d096612c859903210966363853f1449094e2f886a104a614fc37441dd875607740c9818c84a7000c47b862b04a61a844a1425389f223dc0ef8a7d15962a9401d860d00ce2a6a128c5f10d4213e42ca8204831b) (q (ReplayFast.packedGroup 6 0x764015d17922ea039409f40018be21d3c34d86730cae1954384819d002a000451981130a0a17bc01b9177138a1d5442340118be21d3c00f870900d2067434d8075005605c42e5801f06221c242f8869b00560a041c886730ca20a0c3a78069033a0c4c03380150c5a004401c808b013e0152008c01f050617c43a7870900d206741888067002a18b400883ab007300fc01c40758dd20a0433c402b803e0c4438483ab06de00aa01cc41f007100ae2f8874f003e1c24034819d06221a6c3398653004a222c06a802b078e172c03a80370bde023c064862b029600fc4e285e510c901d62f880150e9e007c1888709083e1a6c3398653004a288c14185cb00d2067418980670c5a02a4046803980ea063416e81a701ca04fc01c4075846e01d2046c01f06221c242e58069007d00e67748451230900ae34d86790a821a6c33986531116486c015801f0d3619cc3298a23050600e42d2841f0e1201a4188801503ba060c08d81db226d00e60a181f9020605d200fc69b0be2191c3278191003e11dc01c862a803f064400f85f10d36193c236846701de023200fc5f10d36058c1b7869b0522007c14940759f063ba403a918481cb086c08f40dd8006296a008c01101d21ca42df407780ee080a068c077059d01b603b806c819f01dc9d440cd80ee0372062c0770fa5030e03b81ce802f01dc00b40b980ee0f5a05bc07725cd028e448897a81331e8434189788113000c552408780062a9a042c085223a18d48af40858c5e18c488a408394fa26ec04c8a0680ef02dc08380770106000c3f34083810a020c04380030112028c356872d052e184401d40a38112000c06280a3054600ec41a80c30d360644181852b1082126c40e40898a960312042c0a301c901de03b891d018a034403b89770d3a028c3f1895d010a0224041854d03561e1c0fd82af035a0454066407781a2033c49f80b7116e021403b838f0171033e067879f058e02dc042808701ce22c436f888281cf033c3ce82ab0d51033e062869d0112021c067811d0bd612c4073841d002a15bc2988914823b021404489510dc224b2073c089010e039a067c0c50112021c067897f01cf17ac258898312821072067c787058e02dc042808701ce033c46240e78112021c25882ff0839034605180e5016e0214044808301a2257446a81fd0355034600180850112034430886fd24421adc41040e580061f32068c0b71021033e36f8892819b154441f853301ca072407591e70b42065c25a40a3818a02dc2a580a2817323ec49240a3817219a406680a30112021c067838906b643bc09d81250685033e0428089019e0d7482540cfa74202241ae91308173033404483ab019e02e444f8845072637aa05cc0a3019a033c1d581a3010a0224041808701a22024434838b06ea41547bf8741037206ec05c86ad13561a6c3c0898881a3033406783ab01120e3c6f540cf810a21bc46a88b710924dac16387c50c8622b2066c085019a157407380cf01a221bc424936b274a18e2068c00301ce03342ae8085010e273c40640cf819a157405180031022033c05180d10e120512068c0e70146034409d81210ea21ef4384811d112e0be41db83890446049611c8198823b0e3c254811c82430214041808706161cfc35686df0e12225a073c0cd07e6039c1d2884081cf227c46a83ab10d20e2c042836f208d034606683f3010a021c06888d5113e04941d58869071640fa068c0cd07e6021404380d1024221bc0428087075621241cc903e81a303341f98085010e034409283ab108a0e4c81f40d18aba0342066c0870df2033409980831ece039c09c90fd029e0eaa073c0870df20334073886f029e0eac422839321f9039e06680870df202144e780e7029f0d6c87840e7810e0eac424839921f903460438085139d033e04280870fde1fac4e78808819b028c06680cf01a21fec2b187f481a3033406780d100ee158c43d40d1819a034420e80a3010a020c04383770e8202e40738145057e1b444b040e7819a033c2b18085010e0ddc3a0828901cd0476042808706ee1d0405c80830d5a24c2073c92d01120472067c0850112021c44f83770e820a242f689a4819b1be409980cd01ce033c09cc1b9036a053a073c5630d2204e2067c89f11aa020c04393a11ebe0e2c067886881a3170437c81330146020c04386dd01a204e40af893901ce1b2c291842502d63d92073c89f101223540428083010e06e40dd81b50362039c0a783770e8202e40bb86ad075626ac1a982a30dfd05de043907921ea15fc21290fb02d71504475415f810a021c2b1887b085e22b20a7c8d5113e0e2c0bb886881a3170436e86f9026603440dc81b5029e057c348816b02ef0d4c420415f810e43d42e190fe829f1be409980d10362039c0da81bb0372028c1d5835305461bfc0a2815f029d0346041808701a24e847af40d181a205ae34888d5113e0e2c434415f8c1218044d24133814649c4099414f9356158c4984145810a020c04388b712ee01dc3fd896d0dbe1aac3564139810a022404388b712ee01dc4b484370dbd04ce04280871a710496043808502430d6c81e40a38112048404180a319d104862b880a30df204841c281e90106021c66d93a11ebe049440a8626824b021c04181e924ba3cb47b392190d9614a40664121814607a49d080830146) (ReplayFast.packedGroup 6 0x204024803a8103041c0a340498c0a001a018c031030a0baa017c02f0242045c09c8eee805f020477c813b1e05004600880490106021c089802f1d25021e8ca854520bd020e0908117016501260248121022e3bda024cf110226466a008c01101fe04940244081824a04b48c8406f80b6007476940698f4e001a00ec05b003a453a033c0070cce1e8432686cc80a70e742c78052803b04848a44015800e1a14162400f81ce452a003c01d000601740e081cb001e019c00380690102070400a81430ae229f4565808300de33bc3d780ee80d3003c54d8a7d00d22b2a037c1c1002a050c0ef8733012d019e0078a9b14fa2b2c033806995921fa404b406795362b2c2b481c1002a15c4716400f8396003c0e0406186ba099c1ab81290dc61a0c343869b00ce3b74034914f0266016c8a28503094612ec7bd8061223601bc8508087223601bc850824f01c619043b240878976000c3a6803505ae0a42030c503094603dc030406f9ef60ae407140698dc61a6c342868306ba18cc133806922ba0494305914480cf1b8c342868306ba04a4003806700b6021c7698ed702a2045c76883df00de0b52043c0070dc61a14341835d0252044c090913f22920f7c0b6815100df01bc2638057012210ca037c49112f2104a033c6e30d361a14341826706ba019c0348dd280c30c5c158806080d3028c281406784ce1b8c34d850309460d741ce85750c66045408f8ed11db612ec2578e471daa019c03780ab00d214a430d8e6f0126054c0ac86d71cb20f2474c406f8b86189476f4069815615a42ee4067883e189c2cd405b80b6047c09c8ed680b7051476e404ba25a04cc8974049a0de472c2a291be805f3c1c2a28f10803b000c02540119e36078c74b400d802204ac00640118022019c017801d080e1034028805b10aa14cc02480d6805f070400683ff00ce001c03480f701e2181c123802e80d300440e0840b080a141a033c01100860702008c0cb00de07040338a1f00d20ec42ba805d013e004411587991be901be20581c080d30034033837300d201bc00383fb063e09c43358111031616940a4927280df09c4335800708ce19342ec81410e164d840d7406984e2119c2ec863f0ad500460018aca801b0034053805e801b0044053800d0382010c0e0800314ca18ac36a400d80220034033c4050381003600880030382102c0538043001a287c00383b301aa03ac03389bb010607f46694011821e1e9c05380690a06155c1ce8043010e0ccc00891ed011e023429c85750afa01bc612408f8022029c0218ba9010e0e4c636408d929e142a034c0a7010e0ccc03440878022029c087812900862c7a034c475014a11cc38c86d306de065416180690bb5010e202829a802314e40088043080a18cc0018a4e808714e4008862d014e0274281840b0c662c72008c62d014e0044281840b013a000c55a4011814e47b423a8473080a18b43698333014a1c641d7862d0c4a0ccc270808f0006023455a83930022021c02182f10469004600883930119029e05384050a960702053c54b03be070400a809d014d0516096915c82871e641208c5a8033108400c413f8846006209dc43f003104e62248018826f111c00c4133888a0062096c44b0031049622b80188243118c00c411f88a2006208ec45f0031046e2268018822f115400c411588860062089c45d0031041e27480188207116400c40e9884a0062073c52d003100de26d803681030004040407780c601da025cab914b22b2c02e80671592012c01d837d1596039c53e8a65071e084404b40e781ce2a3441e821281cf019c5648acb00760174025c097151a213c53e80a50032012c54d402b805603a4073901c81d3170c0ea402b8056407429291b681cf071c29285c5236902be23c80af003102ee05d801881cb11c40b340c98f9e032206cc4e30031035600a80f509fe003411240cb802a070202ad059230a15148bd403f807e0152064c1c3003102de19980d3025901ae035849281673a342a28ef0809f013c00c40b180062972054c3ab003e064c059823f0abe2142052c0a50a6a1f2c32a867706de02960018ab90b2e0cfa051c8570261027e1b485f1002a1a8c15483110f7e49141a44089a29e07548b240878c1215ca02ec00300ba028c415808880bb2a840438a91013e00640448a9f00022a8c02e854b0075028e04485391501027e54f808901fa2a0204ec5e10031023e0018a60811b000c55d408b88a6006203ac1f7075d01a60798224807f00fc306860118d9015662e833518bd00fe09b8c648033000c01f8019025629a201fc03f000629c201fc03f0b820364311801906de378a01fc0190002029201cc0a3007500de0f08529016d005e04e80168003000400a85708057148c0e6401f80de02ac008c0e5019500062e5801f06221c241d585f10d361c24034816700221d3c00f819d0622019c00a8001021e0d9c3298a23050600ac01b8f0122ea4064847811721a100de11b803703b20632015c69b06ce194c00f8a230506043c384806902ce00441888015005607648ba818d046d00ae38481090be21a6c00f807502a60d9c329888b14460004034816700221d3c0ce831100ce005416e82a1005602c40c7826a80031a6c00f8311062617c403a874f0e1201a40ce8171050209540b3801102b20594000403785ba))) (q (ReplayFast.packedGroup 6 0x27408385f7000a1d3c024819d138900a6011800100062a6400a80230002182404e86251c69009602f850301020012011c009003a08c200fc0f700b500560418008801f012c767400d8036002600780470caa01dc34280a3019a0024002801f018a000c0068a7f014a146438c84750585003600a8003150a003c023865500ee1a1405180cd0012001400a80c5014a162428c82bb0e321c6c2a78101001a0222007c0a3004600240028087018a0194047839d0aea003c036803d01ce05f2007c02300ca03a4047802300ca021c0b3800f00bd008e01192450012026c0024023810e059c00f8023017e26f408d895a8047002400280f7013500262708009010e008c16a8025023a04dc8a74025810e008c16a914b0272458a011c0870046450409d81672295008e043808b026e059c89e40218076041c55f401f811e021c062802b006a0024010801f00b900860528508803f028c0628087011e009401580350012000c00f86dd08ce032428480330042131409a8028803f023c2b880a3018a021c00a802b006a002423e80230e3202d4312814b0052007c1d0841a8047028c0628087011e00940158035001211f42b880f5000612ec311802303ce081c0bd801f13960822011c0c5010e01dc34186230d0e008c01c827505ad00e604785710146021c14880a90e6e0c1a01ac58f017500ae02380770caa1a1400a80030085009e01c8004804b0094051808f002a021c06280030056031c079802725b60134022801f02ce01e403f8035051d011600181550062052a015c0a3002a000c02281850db6000c00a8035008e195403b8685011e021c062805904ba08bc148807f01da05840b6851b0a1600aa022c003008e195403b8685002a0a4c021c1610a362a12012c087018a188a00ac0a300c601dc34180470ca600942db874f011e021c06280bd0186046400a8043000a02bc02280d9016d02f605180b300c6373a057d12f026e44d200fc063003d00ae06580ae803f007c05e80d100562142065c02d027902de05b80cb160902362af805e805b091c016404980920232030c049025d001e0308006816f012405b40a9809202a2000c001000d026604c800681ab09140034045808a001a060c0c1000d034e3d08006804f012401340c78092031a068c0490325033e9178006819b053400340cb8092034a062c429000d030e07e8006817b012411f40b380920762058c6e3000d029e2ff8006814718cc003409f87ca001a04dc6af000d025e02493a08127012404d40918092090a047d213000d021e90080068107150400340778cf2001a03ac669000d01ce333800680db01245d14065809202c2031c0490755016e024831680af19cc00340478cee001a01ec0491765007629c800680330bcc61640138026278a00bc36f000d00260048006800b001c00280098a8201fc3ed847e800b001c0028061009200248a4801d222a015c0238d8b05be00141998017010605740b4900500e63f1c07d80372462456a004c007000a0ccc0238d8b002e020c29f815122a6007488a82df00ae002476b815d02d205bc80280731f8e420407d82e303a6033426b915a8013001c002807100c1001602480471b16020c01e815d02d205bc8028fc7210200142e08269075644ca002c007010600f40ae900502de42040e9915d003a445402b80471b1614fc00c816722a6452426a85c70012016c002401d800e011c00b80830a720a0c76b915d003a044c89f82d507be019c3a640578106036c06f816f210100160238d8b05be020c06280b9000a0874067815d1dad011e00b8279007b3b5c8ae801d0226120c89f4017800e005c1228709010e001c041803d02ba40140b48fc701f6427c023816f2102074c00b82450a7e362c114801922a6015c8a483dd00da01dc899805b8a520b8c8ad4057800e005c1228166807b015c1474017807a097c147804900b6454c84f803d04520194041815d02d205bc8028fc72102074c02380fb002e45241ee806d018601dc89986eb0a52055c8ad833300e9005e003804900c6020c0ae900502d23f1c07d909f008e01ec03e805b22a600f411480650a72059c04c8433227e0c5c1ed82b1002d018e152803c80b7054401e825f012a0066003808302a2452429c915d00b6023c2e3811502ba05a40b7807b1eee02ac89f90051f8e4204376813f0032128c05e403d9b16001c02b803d0cce09c48ae8dd90006018c89f811522920c8c9034063800e199c138808300f614e46ec8003085a1ce201ec05704fa4454041816f2102057480281d302d23f1c031915d213e021c19981570dd64ba4638803d1eee023c8a9809108d6452426a80d10c52457a048c083227e04540729148811f001c04185390dde054489f81152291021e003915d010614e40569149022a44fc0de819c80af001c76b80830a7201848ae801d022602b489f86670132104c219836700ae1a0c34281308107001c900808322b20b5489f810322b9020e8ac914902364572040c1071329005600a82d507d1004e02480dd0106021c040824b011e004c0018a4a810f001c1ad80c1010e023e0018a8e810f012406e824b03fa000c04181ef14a5020e0018a7e8103152c0034069824e063c099888e805b06f4016404980921c7c0034049800e0bf400386d30a56000c0348a7f150a2a1c0008a8b151e) (q (ReplayFast.packedGroup 5 0x5740b4816f000202c4138800d012e1922001c0090106000c00380d501e2142a001c00701aa002400e8013000a000c083803a800f00040048083001601c4003400b8ae2002c0008075019e188a005c00100ea033c00480830666003c00a815d04f205bc03e8d8b02ce142c0df80050156061c005818905da038405c81d703a6401a00ac001001200460418006801f00040048083001e001c000807500120074001815d04fa0d1c04f8a84801f000403a80cf0012003c0088edf223a459c0ae816902de402c7e6908901f6037c8b48015033e0174042808d00310056000900b22ce0ccc8a88187006e019417a8c248023003c0008075019e00fa007c00100ea002404180b1000e027c341815d00f605a42dc8345014e025c035400d8d0a1d0a005d07f210a14a47fc40018012002c00e80010461002e00780090036020c01180150a06002c2fb8291001a007a005c00b0012020c00d8015073a052c00e80410a0601242ba801102ce003c0ac81530212008c0018291051e00c407b809101422d9c034806100ba013c02a40158012020c0088167004601ba008c00f012a002c00481090106006c0118015004210ac008400f8016024c004800b02a6006c04181090046003c215805300de00460a8860b0021003e0058009004a01cc02b867b003a020c011810b021a0b3433285a9008202cc00740258012002c04180ad004a272c0a540258012006c00e808300460e740ce8005005a04f401740238016057400440218066481a008c01100b90056005800902a6481c0198052801b093c04c80f880170054013802300020034010807301a616a4033867b0d0a09e40128503073a12e400580290c790096011802101a61a0c2d485b70906008c010802700ce09e4037402182ce0024011801d004a003401a8005004e00ac13c800d004600040018629037e008201ac001073a15d43128173030d00ae0b3806f0046009c12780010055009e01180270b72194c02b86850b7e02643a782eb00a2196400a802502b60004311809f001a0024295801d02d21334005806b030200d4270839d009215d402e819d011a16c42698851163100d60068009003a008c00a80010006001401a803b020e303201ac00900460264013874f05d605a42dc85bf00a2003432980570d0a000400a809f0cb20074266800b00d60604012800300ba048c0f64027802a008c0068001000617dc28180268057007c2ed4025802a008c012809901a61a0c2d485b70d0a19ec0398001001a000c326827907820014281839d0016087c014c105081205d2012c0ab00460004006800900522c3c6118c2d0106008c000800d004a) (ReplayFast.packedGroup 0 0x2e000406080010012004400380090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40333 : (runProg 6 (evenMask 217) (s40333,get4 s40333 0) p40333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h87 h93 h103 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s40333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4236,(R Z7248 u28 28),(R u1 Z4 1)⟩,⟨(R Z780 u12 12),(R (R Z5056 u60 60) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1749,(R Z5780 u42 42),Z1749,Z1749⟩,⟨Z2826,Z6604,Z2826,Z2826⟩⟩,⟨⟨Z194,(R (R Z4390 u93 93) u109 109),(R Z7448 u28 28),Z194⟩,⟨(R u84 Z1007 84),(R (R (R Z5374 u26 26) u42 42) u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1870 u116 116),(R (R Z5872 u60 60) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z3199 126),Z6764,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4543,Z7659,(R u65 Z415 65)⟩,⟨Z1206,Z5459,Z1206,Z1206⟩,⟨Z2076,Z6124,Z2076,Z2076⟩,⟨Z3456,Z6866,Z3456,Z3456⟩⟩,⟨⟨Z599,(R (R Z4680 u50 50) u117 117),(R Z7792 u116 116),Z599⟩,⟨(R u126 Z1544 126),(R (R (R Z5576 u50 50) u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,Z6392,Z2463,Z2463⟩,⟨Z3735,Z7004,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4283 u26 26) u109 109),Z7289,(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R Z5243 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1767,(R (R Z5800 u60 60) u107 107),Z1767,Z1767⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6676,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z271,(R (R Z4420 u93 93) u127 127),(R (R Z7529 u28 28) u116 116),Z271⟩,⟨Z1041,(R (R Z5392 u26 26) u109 109),Z1041,Z1041⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5956,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u126 Z3304 126),Z6794,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z476,(R (R Z4592 u107 107) u109 109),Z7702,Z476⟩,⟨(R u121 Z1277 121),(R (R Z5498 u50 50) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u122 122),(R Z6196 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3519,(R Z6891 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z652,(R Z4712 u117 117),(R Z7813 u116 116),Z652⟩,⟨Z1574,(R (R Z5631 u109 109) u127 127),Z1574,Z1574⟩,⟨Z2503,Z6452,Z2503,Z2503⟩,⟨Z3820,Z7059,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4311 u26 26) u127 127),Z7336,(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5306 u127 127),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1820,(R (R Z5828 u109 109) u117 117),Z1820,Z1820⟩,⟨Z2920,Z6717,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z317 7),Z4452,Z7598,(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5410 u26 26) u60 60),Z1103,Z1103⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4624 u109 109),(R Z7744 u28 28),Z519⟩,⟨Z1388,(R Z5516 u93 93),Z1388,Z1388⟩,⟨(R u76 Z2288 76),Z6260,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3594,Z6925,Z3594,Z3594⟩⟩,⟨⟨Z693,Z4955,Z7837,Z693⟩,⟨Z1640,(R (R Z5672 u107 107) u109 109),Z1640,Z1640⟩,⟨Z2613,Z6508,Z2613,Z2613⟩,⟨Z3884,Z7121,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4351,(R Z7375 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R (R Z5346 u26 26) u50 50),Z928,Z928⟩,⟨Z1836,(R (R Z5855 u50 50) u60 60),Z1836,Z1836⟩,⟨(R u121 Z2962 121),Z6743,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4490 u50 50),Z7631,(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5428 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z6068,Z2030,Z2030⟩,⟨Z3388,Z6848,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z583 76),(R Z4651 u50 50),(R Z7763 u28 28),(R u76 Z583 76)⟩,⟨(R u76 Z1432 76),(R (R (R Z5549 u42 42) u60 60) u93 93),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2404,Z6320,Z2404,Z2404⟩,⟨Z3649,Z6975,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z5010 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R (R Z5711 u42 42) u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,(R (R Z6564 u28 28) u116 116),Z2672,Z2672⟩,⟨(R Z4116 u60 60),(R Z7156 u116 116),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4251 u127 127),(R (R Z7255 u28 28) u116 116),(R u1 Z10 1)⟩,⟨Z787,Z5209,Z787,Z787⟩,⟨Z1754,(R (R (R Z5785 u42 42) u117 117) u127 127),Z1754,Z1754⟩,⟨Z2830,Z6632,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4400 u50 50) u93 93),(R Z7452 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5378 u26 26) u42 42) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,(R u58 Z5890 58),Z1876,Z1876⟩,⟨(R u126 Z3207 126),(R Z6769 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4554 u42 42) u107 107),Z7672,(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R (R Z5473 u107 107) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2080 u103 103),Z6140,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3471,Z6870,Z3471,Z3471⟩⟩,⟨⟨Z615,(R (R Z4691 u50 50) u127 127),(R Z7796 u116 116),Z615⟩,⟨Z1553,(R (R Z5581 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2482,Z6408,Z2482,Z2482⟩,⟨Z3754,Z7018,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u26 26),Z7298,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z5262 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z5810 u107 107) u127 127),Z1787,Z1787⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6688,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z296,(R Z4431 u42 42),(R Z7562 u116 116),Z296⟩,⟨Z1049,(R (R Z5397 u26 26) u50 50),Z1049,Z1049⟩,⟨Z1931,Z5972,Z1931,Z1931⟩,⟨Z3317,Z6806,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z481 76),(R Z4602 u107 107),(R Z7728 u116 116),(R u76 Z481 76)⟩,⟨(R Z1336 u122 122),(R Z5503 u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2207,Z6212,Z2207,Z2207⟩,⟨Z3528,(R Z6899 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z663,(R Z4724 u60 60),Z7822,Z663⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5640 u50 50),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2535 121),Z6464,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3826,(R Z7066 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4319,(R Z7355 u28 28),(R u1 Z45 1)⟩,⟨Z897,(R Z5311 u127 127),Z897,Z897⟩,⟨Z1824,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1824,Z1824⟩,⟨(R Z2927 u116 116),Z6722,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4457,Z7605,(R u71 Z324 71)⟩,⟨Z1110,(R (R Z5415 u26 26) u60 60),Z1110,Z1110⟩,⟨Z1975,(R u58 Z6029 58),Z1975,Z1975⟩,⟨Z3357,Z6830,Z3357,Z3357⟩⟩,⟨⟨Z531,(R Z4631 u109 109),(R Z7749 u28 28),Z531⟩,⟨Z1392,(R (R Z5520 u93 93) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6276,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3609,Z6931,Z3609,Z3609⟩⟩,⟨⟨Z702,(R Z4965 u127 127),(R Z7844 u116 116),Z702⟩,⟨Z1650,(R Z5680 u109 109),Z1650,Z1650⟩,⟨Z2632,Z6524,Z2632,Z2632⟩,⟨(R Z3966 u60 60),(R Z7133 u28 28),(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4367 u127 127),(R Z7381 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5353 u26 26) u42 42),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,(R (R (R Z5859 u50 50) u117 117) u127 127),Z1846,Z1846⟩,⟨(R u121 Z3048 121),Z6747,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4510 u127 127),Z7642,(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5432,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R u58 Z6077 58),Z2047,Z2047⟩,⟨Z3422,Z6853,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z587 76),(R Z4659 u117 117),(R (R Z7768 u28 28) u116 116),(R u76 Z587 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5557 u60 60) u93 93) u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2413,Z6332,Z2413,Z2413⟩,⟨Z3665,Z6981,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z739 71),(R Z5031 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5736 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z6576,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨(R Z4197 u93 93),(R Z7165 u116 116),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4263 u26 26),Z7262,(R u1 Z15 1)⟩,⟨Z794,(R Z5223 u93 93),Z794,Z794⟩,⟨Z1758,(R (R (R Z5790 u50 50) u107 107) u109 109),Z1758,Z1758⟩,⟨Z2839,(R Z6648 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4406 u93 93) u117 117),(R Z7472 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5382 u26 26) u107 107) u109 109),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1888,(R u58 Z5906 58),Z1888,Z1888⟩,⟨Z3231,Z6773,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4570 u42 42),(R Z7690 u28 28),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),(R Z5481 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2164,Z6160,Z2164,Z2164⟩,⟨Z3495,Z6875,Z3495,Z3495⟩⟩,⟨⟨Z623,Z4699,(R Z7801 u116 116),Z623⟩,⟨Z1558,(R Z5597 u127 127),Z1558,Z1558⟩,⟨Z2489,Z6420,Z2489,Z2489⟩,⟨Z3762,Z7031,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4299 u26 26) u117 117),Z7308,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z5287 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R Z5817 u50 50) u109 109),Z1791,Z1791⟩,⟨Z2885,(R u58 Z6705 58),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z303 7),(R Z4439 u109 109),Z7577,(R u7 Z303 7)⟩,⟨Z1076,(R (R Z5401 u26 26) u60 60),Z1076,Z1076⟩,⟨Z1954,Z5988,Z1954,Z1954⟩,⟨Z3321,Z6812,Z3321,Z3321⟩⟩,⟨⟨Z485,(R Z4611 u107 107),(R Z7735 u28 28),Z485⟩,⟨(R Z1340 u122 122),(R (R Z5508 u60 60) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2280,Z6232,Z2280,Z2280⟩,⟨Z3545,Z6910,Z3545,Z3545⟩⟩,⟨⟨Z680,Z4925,Z7826,Z680⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5644,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6480,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,Z7074,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4330 u42 42),(R (R Z7360 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R (R Z5323 u26 26) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,(R (R Z5841 u50 50) u60 60),Z1828,Z1828⟩,⟨(R u121 Z2954 121),Z6731,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4464 u60 60),Z7615,(R u7 Z335 7)⟩,⟨Z1123,(R Z5420 u93 93),Z1123,Z1123⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,(R Z6840 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4635 u109 109) u117 117),(R Z7753 u28 28),(R u76 Z575 76)⟩,⟨(R u76 Z1423 76),(R (R Z5531 u93 93) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2386 126),(R Z6288 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3615,Z6938,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4975 u93 93) u117 117),(R Z7852 u116 116),(R u7 Z707 7)⟩,⟨Z1656,(R (R Z5694 u50 50) u117 117),Z1656,Z1656⟩,⟨Z2658,(R Z6536 u28 28),Z2658,Z2658⟩,⟨(R Z4068 u93 93),Z7142,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R Z4372 u93 93),Z7392,Z141⟩,⟨(R u84 Z952 84),(R Z5358 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1853,(R Z5863 u117 117),Z1853,Z1853⟩,⟨(R (R Z3118 u116 116) u122 122),Z6755,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4523 u109 109),(R Z7649 u28 28),(R u71 Z367 71)⟩,⟨Z1182,Z5436,Z1182,Z1182⟩,⟨Z2055,Z6092,Z2055,Z2055⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z591 76),(R Z4666 u60 60),Z7777,(R u76 Z591 76)⟩,⟨Z1461,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1461,Z1461⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),Z6352,(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3671,(R Z6992 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z746 71),(R Z5044 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R (R (R Z5759 u42 42) u60 60) u107 107),Z1706,Z1706⟩,⟨(R u126 Z2809 126),Z6584,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4204,Z7173,Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4275 u26 26) u42 42),Z7275,(R u65 Z19 65)⟩,⟨Z798,(R (R Z5231 u93 93) u117 117),Z798,Z798⟩,⟨Z1762,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1762,Z1762⟩,⟨Z2848,(R u58 Z6661 58),Z2848,Z2848⟩⟩,⟨⟨Z267,(R Z4412 u93 93),Z7503,Z267⟩,⟨Z1027,(R (R Z5387 u26 26) u107 107),Z1027,Z1027⟩,⟨Z1897,(R u58 Z5930 58),Z1897,Z1897⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6783 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4583 u42 42) u60 60),(R Z7694 u28 28),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),Z5489,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u122 122),Z6180,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3503,Z6880,Z3503,Z3503⟩⟩,⟨⟨(R Z647 u109 109),(R Z4706 u127 127),Z7808,(R Z647 u109 109)⟩,⟨Z1566,(R (R Z5624 u107 107) u127 127),Z1566,Z1566⟩,⟨Z2498,Z6436,Z2498,Z2498⟩,⟨Z3803,(R Z7051 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4306 u26 26) u60 60),Z7325,Z35⟩,⟨(R u65 Z854 65),(R (R Z5301 u50 50) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5821 u60 60) u109 109),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6713,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4444,(R Z7592 u28 28),(R u7 Z310 7)⟩,⟨Z1088,(R (R (R Z5406 u26 26) u50 50) u60 60),Z1088,Z1088⟩,⟨Z1962,(R u58 Z6001 58),Z1962,Z1962⟩,⟨Z3325,Z6818,Z3325,Z3325⟩⟩,⟨⟨Z509,(R (R Z4619 u107 107) u127 127),(R (R Z7739 u28 28) u116 116),Z509⟩,⟨Z1372,(R (R Z5512 u93 93) u107 107),Z1372,Z1372⟩,⟨(R u76 Z2284 76),(R u58 Z6245 58),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3572,Z6921,Z3572,Z3572⟩⟩,⟨⟨Z686,(R (R Z4948 u26 26) u117 117),(R Z7830 u116 116),Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5651 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6492,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3880,Z7100,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4342,(R Z7368 u116 116),(R u65 Z69 65)⟩,⟨Z909,(R (R (R Z5338 u26 26) u60 60) u93 93),Z909,Z909⟩,⟨Z1832,(R Z5851 u127 127),Z1832,Z1832⟩,⟨(R u121 Z2958 121),(R Z6738 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4472,Z7622,(R u7 Z339 7)⟩,⟨Z1127,(R Z5424 u93 93),Z1127,Z1127⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,(R Z6844 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4644 u60 60) u109 109),(R Z7759 u28 28),(R u76 Z579 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5538 u93 93) u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2393 126),Z6304,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,Z6964,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4990 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5701 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R Z6552 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4100 u50 50),Z7152,(R Z4100 u50 50),(R Z4100 u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4383 u42 42) u93 93),Z7425,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z999 84),(R Z5366 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1865 u116 116),(R Z5867 u127 127),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6759,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z387,(R Z4532 u50 50),Z7655,Z387⟩,⟨Z1197,(R Z5441 u60 60),Z1197,Z1197⟩,⟨Z2070,Z6108,Z2070,Z2070⟩,⟨Z3445,(R Z6861 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z595 76),(R Z4672 u127 127),Z7781,(R u76 Z595 76)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5566 u50 50) u93 93),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),Z6368,(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3689,(R Z6998 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z754,(R Z5050 u127 127),Z754,Z754⟩,⟨Z1741,(R (R (R Z5775 u42 42) u50 50) u117 117),Z1741,Z1741⟩,⟨(R u126 Z2816 126),(R Z6596 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4224 u109 109),(R Z7192 u28 28),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u117 117),(R Z7250 u28 28),(R u1 Z5 1)⟩,⟨Z782,(R Z5197 u26 26),Z782,Z782⟩,⟨Z1750,(R (R Z5782 u42 42) u127 127),Z1750,Z1750⟩,⟨Z2827,Z6608,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4391 u93 93) u109 109),(R Z7449 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5375 u26 26) u42 42),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R u58 Z5874 58),Z1871,Z1871⟩,⟨(R u126 Z3201 126),Z6766,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4548 u60 60),Z7667,(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R Z5460 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2077 u103 103),Z6128,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z3458,(R Z6867 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z605,(R Z4683 u50 50),Z7793,Z605⟩,⟨(R u126 Z1545 126),(R (R Z5577 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2472,(R Z6396 u116 116),Z2472,Z2472⟩,⟨Z3738,Z7006,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4284 u26 26) u109 109),Z7294,(R u65 Z24 65)⟩,⟨Z804,(R Z5246 u127 127),Z804,Z804⟩,⟨Z1770,(R (R Z5801 u107 107) u127 127),Z1770,Z1770⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R u58 Z6677 58),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z293,Z4422,Z7534,Z293⟩,⟨Z1044,(R (R Z5394 u26 26) u109 109),Z1044,Z1044⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨(R u126 Z3305 126),Z6795,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4594 u107 107),Z7714,(R u76 Z478 76)⟩,⟨(R Z1282 u93 93),(R Z5499 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2194,Z6200,Z2194,Z2194⟩,⟨Z3521,Z6892,Z3521,Z3521⟩⟩,⟨⟨Z653,(R (R Z4716 u60 60) u117 117),(R Z7815 u116 116),Z653⟩,⟨Z1577,Z5633,Z1577,Z1577⟩,⟨Z2504,(R Z6456 u28 28),Z2504,Z2504⟩,⟨Z3821,Z7060,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4312 u26 26) u127 127),Z7342,(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z5307 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,(R Z5829 u109 109),Z1821,Z1821⟩,⟨Z2924,Z6719,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z318 71),(R Z4453 u117 117),Z7602,(R u71 Z318 71)⟩,⟨Z1104,(R (R Z5412 u26 26) u117 117),Z1104,Z1104⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,⟨Z3352,Z6826,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4626 u50 50) u109 109),(R Z7745 u28 28),(R u76 Z520 76)⟩,⟨Z1389,(R (R Z5517 u93 93) u117 117),Z1389,Z1389⟩,⟨(R Z2289 u107 107),Z6264,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3595,Z6926,Z3595,Z3595⟩⟩,⟨⟨Z699,(R Z4958 u109 109),(R Z7838 u116 116),Z699⟩,⟨Z1643,(R Z5673 u107 107),Z1643,Z1643⟩,⟨Z2619,Z6512,Z2619,Z2619⟩,⟨Z3885,(R Z7126 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4352,Z7377,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5348 u26 26) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,(R (R Z5856 u50 50) u127 127),Z1837,Z1837⟩,⟨(R u121 Z2963 121),Z6744,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4494,(R Z7633 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5429 u60 60) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6072,Z2041,Z2041⟩,⟨Z3390,Z6849,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z584 76),(R Z4652 u50 50),(R (R Z7764 u28 28) u116 116),(R u76 Z584 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R (R Z5550 u42 42) u93 93) u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2407,(R u58 Z6321 58),Z2407,Z2407⟩,⟨Z3651,Z6976,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z5018 u42 42),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5715 u42 42) u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R u58 (R Z6565 u28 28) 58),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,⟨(R Z4119 u127 127),Z7157,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4252 u127 127),(R Z7256 u28 28),(R u1 Z11 1)⟩,⟨Z788,(R Z5218 u117 117),Z788,Z788⟩,⟨Z1755,(R (R Z5786 u42 42) u60 60),Z1755,Z1755⟩,⟨Z2833,Z6636,Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4403 u93 93),Z7458,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5379 u26 26) u42 42),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,(R u58 Z5894 58),Z1879,Z1879⟩,⟨(R u126 Z3208 126),Z6770,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4556 u42 42) u107 107),Z7677,(R u65 Z427 65)⟩,⟨Z1223,(R Z5474 u107 107),Z1223,Z1223⟩,⟨(R Z2081 u103 103),Z6144,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3472,Z6871,Z3472,Z3472⟩⟩,⟨⟨Z618,(R (R Z4692 u50 50) u127 127),Z7797,Z618⟩,⟨Z1554,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1554,Z1554⟩,⟨Z2485,(R u58 (R Z6409 u28 28) 58),Z2485,Z2485⟩,⟨Z3756,(R Z7020 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4291 u26 26) u50 50),Z7299,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5266 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R (R (R Z5812 u60 60) u107 107) u117 117),Z1788,Z1788⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6700,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z297,(R Z4434 u107 107),(R Z7568 u28 28),Z297⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5398 u26 26),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5976,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3318,(R Z6808 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z482 76),(R Z4603 u107 107),Z7731,(R u76 Z482 76)⟩,⟨(R Z1337 u122 122),(R (R Z5504 u60 60) u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2242,Z6216,Z2242,Z2242⟩,⟨Z3531,Z6901,Z3531,Z3531⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4727 u127 127),Z7823,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5641 u50 50) u60 60),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6468,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,Z7070,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4320,(R Z7356 u28 28),(R u65 Z62 65)⟩,⟨Z899,(R (R Z5317 u26 26) u42 42),Z899,Z899⟩,⟨Z1825,(R (R Z5836 u109 109) u127 127),Z1825,Z1825⟩,⟨Z2928,Z6725,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z327 71),Z4459,Z7612,(R u71 Z327 71)⟩,⟨Z1114,(R (R (R Z5417 u26 26) u60 60) u127 127),Z1114,Z1114⟩,⟨Z1976,Z6032,Z1976,Z1976⟩,⟨Z3359,Z6833,Z3359,Z3359⟩⟩,⟨⟨(R Z545 u107 107),(R Z4632 u109 109),(R Z7750 u28 28),(R Z545 u107 107)⟩,⟨Z1393,(R (R Z5523 u93 93) u107 107),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),Z6280,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3610,Z6934,Z3610,Z3610⟩⟩,⟨⟨Z703,(R Z4966 u93 93),(R Z7846 u116 116),Z703⟩,⟨Z1653,(R (R Z5683 u109 109) u117 117),Z1653,Z1653⟩,⟨Z2652,(R Z6528 u116 116),Z2652,Z2652⟩,⟨Z4056,(R (R Z7135 u28 28) u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4368 u127 127),Z7382,(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R Z5354 u26 26) u107 107),Z943,Z943⟩,⟨Z1848,(R (R Z5860 u50 50) u60 60),Z1848,Z1848⟩,⟨(R u121 Z3059 121),Z6748,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4511 u127 127),(R Z7643 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5433 u42 42),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z6080,Z2052,Z2052⟩,⟨Z3424,(R Z6854 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z588 76),(R Z4660 u117 117),Z7769,(R u76 Z588 76)⟩,⟨(R u84 Z1438 84),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2417,Z6340,Z2417,Z2417⟩,⟨Z3666,(R Z6982 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5034 u60 60) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R Z5741 u50 50) u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R u58 Z6577 58),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4199 u93 93),(R Z7168 u116 116),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u26 26),Z7265,(R u1 Z16 1)⟩,⟨(R u76 Z795 76),(R Z5224 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1759,(R (R Z5791 u107 107) u109 109),Z1759,Z1759⟩,⟨Z2840,Z6652,Z2840,Z2840⟩⟩,⟨⟨Z247,(R (R Z4407 u93 93) u117 117),(R Z7484 u116 116),Z247⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5383 u26 26) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1893,(R u58 Z5910 58),Z1893,Z1893⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6774,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4571 u42 42),(R Z7691 u28 28),Z436⟩,⟨(R u84 Z1227 84),(R Z5483 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2173,Z6168,Z2173,Z2173⟩,⟨Z3498,(R Z6876 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z625,Z4700,Z7802,Z625⟩,⟨Z1560,Z5601,Z1560,Z1560⟩,⟨Z2491,Z6424,Z2491,Z2491⟩,⟨Z3763,(R Z7032 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4300 u26 26) u117 117),Z7309,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z5288 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5818 u109 109),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2888,Z6708,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u109 109),Z7581,(R u7 Z304 7)⟩,⟨Z1077,(R (R Z5402 u26 26) u127 127),Z1077,Z1077⟩,⟨Z1955,(R Z5992 u28 28),Z1955,Z1955⟩,⟨Z3322,Z6814,Z3322,Z3322⟩⟩,⟨⟨Z486,(R (R Z4614 u60 60) u107 107),(R Z7736 u28 28),Z486⟩,⟨Z1341,(R Z5509 u93 93),Z1341,Z1341⟩,⟨(R u76 Z2281 76),Z6236,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3546,Z6918,Z3546,Z3546⟩⟩,⟨⟨Z681,Z4932,Z7827,Z681⟩,⟨Z1606,(R Z5646 u127 127),Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z6484,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3866,Z7075,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4332 u42 42),Z7363,(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5330 u26 26) u42 42) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,(R (R Z5842 u50 50) u127 127),Z1829,Z1829⟩,⟨(R u121 Z2955 121),Z6732,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4466 u127 127),(R Z7616 u116 116),(R u7 Z336 7)⟩,⟨Z1124,(R (R Z5421 u42 42) u93 93),Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R u58 Z6041 58),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,(R Z6841 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4636 u109 109) u117 117),(R Z7754 u28 28),(R u76 Z576 76)⟩,⟨Z1424,(R (R Z5534 u93 93) u109 109),Z1424,Z1424⟩,⟨(R u126 Z2388 126),Z6292,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3616,Z6939,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4977 u60 60) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,(R (R Z5696 u50 50) u60 60),Z1657,Z1657⟩,⟨Z2659,(R u58 (R Z6541 u28 28) 58),Z2659,Z2659⟩,⟨(R Z4088 u107 107),Z7145,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4377 u93 93),(R Z7393 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z969 u87 87),(R (R Z5359 u26 26) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1855,(R (R Z5864 u60 60) u117 117),Z1855,Z1855⟩,⟨(R (R Z3119 u116 116) u122 122),Z6756,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4524 u109 109),(R (R Z7650 u28 28) u116 116),(R u71 Z368 71)⟩,⟨Z1184,(R Z5437 u50 50),Z1184,Z1184⟩,⟨Z2067,(R Z6096 u116 116),Z2067,Z2067⟩,⟨Z3430,Z6858,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z592 76),(R Z4668 u60 60),Z7778,(R u76 Z592 76)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z5563 u93 93) u109 109),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),Z6356,(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3675,(R Z6994 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5045 u50 50) u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R (R Z5766 u42 42) u60 60) u109 109),Z1712,Z1712⟩,⟨(R u126 Z2812 126),Z6588,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4208,Z7179,Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4278 u26 26) u107 107),(R Z7276 u116 116),(R u65 Z20 65)⟩,⟨Z800,(R (R Z5234 u93 93) u127 127),Z800,Z800⟩,⟨Z1763,(R (R Z5796 u50 50) u107 107),Z1763,Z1763⟩,⟨Z2849,Z6664,Z2849,Z2849⟩⟩,⟨⟨Z268,(R (R Z4416 u60 60) u93 93),Z7505,Z268⟩,⟨Z1032,(R (R (R Z5388 u26 26) u60 60) u107 107),Z1032,Z1032⟩,⟨(R (R Z1919 u103 103) u109 109),(R u58 Z5934 58),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u126 Z3301 126),Z6786,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4584 u42 42) u60 60),(R (R Z7695 u28 28) u116 116),(R u76 Z470 76)⟩,⟨(R u121 Z1270 121),(R Z5493 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u122 122),Z6184,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3505,(R Z6881 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4707 u127 127),Z7809,(R (R Z649 u93 93) u109 109)⟩,⟨Z1568,(R Z5625 u109 109),Z1568,Z1568⟩,⟨Z2500,Z6440,Z2500,Z2500⟩,⟨Z3806,Z7055,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4307 u26 26) u60 60),Z7331,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5303 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5822 u109 109) u127 127),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2912,Z6714,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z313 7),(R Z4448 u50 50),(R Z7594 u28 28),(R u7 Z313 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5407 u26 26) u50 50) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨Z3326,(R Z6819 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4620 u107 107) u127 127),(R Z7740 u28 28),(R Z514 u12 12)⟩,⟨Z1373,(R (R Z5513 u93 93) u109 109),Z1373,Z1373⟩,⟨Z2285,Z6248,Z2285,Z2285⟩,⟨Z3575,(R Z6922 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z687,(R (R Z4950 u26 26) u60 60),Z7831,Z687⟩,⟨Z1633,(R (R Z5652 u60 60) u127 127),Z1633,Z1633⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6496 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3881,(R Z7105 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4344,Z7369,(R u65 Z70 65)⟩,⟨Z910,(R (R Z5342 u26 26) u42 42),Z910,Z910⟩,⟨Z1833,(R (R Z5852 u60 60) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2959 121),Z6740,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4474 u42 42),Z7626,(R u7 Z340 7)⟩,⟨Z1128,(R (R Z5425 u50 50) u93 93),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z6056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,(R Z6845 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4646 u109 109) u127 127),(R Z7760 u28 28),(R u76 Z580 76)⟩,⟨(R u84 Z1429 84),(R (R Z5541 u93 93) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),Z6308,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3644,Z6970,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4993 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5702 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),(R u58 (R Z6553 u28 28) 58),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4103,Z7153,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4387 u93 93) u107 107),Z7427,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1001 84),(R Z5370 u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1867 u116 116),(R (R Z5868 u60 60) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z3195 126),Z6760,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4535,Z7656,(R u1 Z389 1)⟩,⟨Z1198,(R Z5442 u127 127),Z1198,Z1198⟩,⟨Z2072,Z6112,Z2072,Z2072⟩,⟨Z3446,Z6863,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z596 76),(R Z4675 u50 50),(R Z7785 u116 116),(R u76 Z596 76)⟩,⟨(R u126 Z1539 126),(R (R Z5571 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2454,Z6372,Z2454,Z2454⟩,⟨Z3691,(R (R Z6999 u28 28) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z758,(R (R Z5052 u60 60) u117 117),Z758,Z758⟩,⟨Z1743,(R (R Z5776 u42 42) u50 50),Z1743,Z1743⟩,⟨(R u126 Z2818 126),(R u58 Z6597 58),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4227,Z7220,Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4244,(R Z7252 u28 28),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R Z5201 u26 26),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,(R (R Z5783 u42 42) u117 117),Z1752,Z1752⟩,⟨Z2828,Z6620,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4392 u93 93) u109 109),(R Z7450 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1873,(R u58 Z5878 58),Z1873,Z1873⟩,⟨(R u126 Z3202 126),Z6767,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4551 u127 127),Z7668,(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R Z5463 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2078 u103 103),(R Z6132 u28 28),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3469,Z6868,Z3469,Z3469⟩⟩,⟨⟨Z606,(R (R Z4686 u50 50) u60 60),(R Z7794 u116 116),Z606⟩,⟨(R u126 Z1546 126),(R Z5578 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6400,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3739,Z7009,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4285 u26 26),Z7295,(R u65 Z25 65)⟩,⟨Z808,(R Z5260 u109 109),Z808,Z808⟩,⟨Z1773,(R (R Z5804 u50 50) u107 107),Z1773,Z1773⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6680,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z294,Z4424,Z7548,Z294⟩,⟨Z1046,(R (R (R Z5395 u26 26) u60 60) u109 109),Z1046,Z1046⟩,⟨Z1925,Z5964,Z1925,Z1925⟩,⟨(R u126 Z3306 126),(R Z6796 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4595 u107 107),(R Z7716 u116 116),(R u76 Z479 76)⟩,⟨Z1322,Z5500,Z1322,Z1322⟩,⟨Z2196,Z6204,Z2196,Z2196⟩,⟨Z3524,Z6894,Z3524,Z3524⟩⟩,⟨⟨Z654,(R (R Z4719 u117 117) u127 127),Z7819,Z654⟩,⟨Z1578,(R Z5637 u127 127),Z1578,Z1578⟩,⟨Z2505,(R u58 Z6457 58),Z2505,Z2505⟩,⟨Z3823,Z7061,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4315 u93 93),Z7352,(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R (R Z5308 u60 60) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R (R Z5831 u109 109) u127 127),Z1822,Z1822⟩,⟨(R Z2925 u116 116),Z6720,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4455 u117 117),(R Z7603 u116 116),(R u71 Z319 71)⟩,⟨Z1105,(R (R (R Z5413 u26 26) u60 60) u117 117),Z1105,Z1105⟩,⟨Z1973,(R Z6024 u116 116),Z1973,Z1973⟩,⟨Z3353,Z6828,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4628 u50 50) u109 109),(R (R Z7746 u28 28) u116 116),(R u76 Z522 76)⟩,⟨Z1390,(R Z5518 u93 93),Z1390,Z1390⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨Z3596,Z6927,Z3596,Z3596⟩⟩,⟨⟨Z700,Z4961,Z7841,Z700⟩,⟨Z1646,(R Z5677 u107 107),Z1646,Z1646⟩,⟨Z2620,Z6516,Z2620,Z2620⟩,⟨Z3886,(R Z7130 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4356 u117 117),Z7378,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5350 u26 26) u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,(R (R Z5857 u50 50) u117 117),Z1838,Z1838⟩,⟨(R (R u121 Z2964 121) u122 122),Z6745,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4495,Z7634,(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R u58 Z6073 58),Z2042,Z2042⟩,⟨Z3413,Z6850,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z585 76),Z4655,(R (R Z7766 u28 28) u116 116),(R u76 Z585 76)⟩,⟨(R u84 Z1435 84),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2411,Z6324,Z2411,Z2411⟩,⟨Z3661,Z6978,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5019 u42 42) u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R Z5723 u60 60) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z6568 u28 28),Z2735,Z2735⟩,⟨(R Z4120 u127 127),(R Z7161 u116 116),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4259 u26 26) u93 93),Z7258,(R u1 Z13 1)⟩,⟨(R u76 Z790 76),(R Z5221 u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1756,(R (R Z5787 u42 42) u127 127),Z1756,Z1756⟩,⟨Z2836,Z6640,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4404 u93 93),Z7470,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5380 u26 26) u42 42) u60 60),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1883,(R u58 Z5898 58),Z1883,Z1883⟩,⟨(R u126 Z3209 126),Z6771,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4558 u42 42) u109 109),Z7681,(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5479 u60 60) u107 107),Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z6148,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3488,(R Z6872 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z620,(R Z4695 u117 117),Z7798,Z620⟩,⟨Z1555,(R (R Z5585 u93 93) u127 127),Z1555,Z1555⟩,⟨Z2487,(R Z6412 u28 28),Z2487,Z2487⟩,⟨Z3758,Z7021,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4295 u26 26),Z7300,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R Z5271 u42 42) u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,(R (R Z5815 u107 107) u127 127),Z1789,Z1789⟩,⟨Z2878,(R (R u58 Z6701 58) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z298,(R Z4435 u107 107),Z7571,Z298⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5399 u26 26) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5980,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3319,Z6810,Z3319,Z3319⟩⟩,⟨⟨Z483,(R (R Z4607 u107 107) u117 117),(R Z7733 u28 28),Z483⟩,⟨(R Z1338 u122 122),(R (R Z5505 u117 117) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2247,Z6224,Z2247,Z2247⟩,⟨Z3533,Z6905,Z3533,Z3533⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4728 u127 127),Z7824,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5642 u50 50) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,(R Z7072 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4322,(R Z7357 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),(R Z5320 u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1826,(R (R (R Z5837 u60 60) u109 109) u127 127),Z1826,Z1826⟩,⟨(R Z2929 u116 116),Z6727,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4460,Z7613,(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1116,(R Z5418 u93 93),Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6036,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,Z6835,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4633 u109 109) u117 117),(R Z7751 u28 28),(R u76 Z573 76)⟩,⟨Z1421,(R (R Z5524 u93 93) u109 109),Z1421,Z1421⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R u58 Z6281 58),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3613,(R Z6936 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z704,(R Z4968 u93 93),(R Z7849 u116 116),Z704⟩,⟨Z1654,(R (R Z5686 u109 109) u127 127),Z1654,Z1654⟩,⟨Z2655,Z6532,Z2655,Z2655⟩,⟨(R Z4059 u26 26),(R Z7136 u28 28),(R Z4059 u26 26),(R Z4059 u26 26)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4369 u93 93),Z7387,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R Z5356 u26 26),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1849,(R (R Z5861 u50 50) u127 127),Z1849,Z1849⟩,⟨(R (R Z3069 u107 107) u127 127),Z6752,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4512 u127 127),(R Z7645 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5434 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,Z6084,Z2053,Z2053⟩,⟨Z3425,Z6855,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z589 76),Z4663,Z7771,(R u76 Z589 76)⟩,⟨(R u76 Z1439 76),(R (R Z5559 u93 93) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2425,(R Z6344 u116 116),Z2425,Z2425⟩,⟨Z3668,Z6983,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5035 u109 109) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5746 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),Z6580,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,⟨(R Z4200 u93 93),(R Z7170 u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4267 u26 26),Z7273,(R u1 Z17 1)⟩,⟨(R u76 Z796 76),(R (R Z5227 u93 93) u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1760,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1760,Z1760⟩,⟨Z2842,Z6656,Z2842,Z2842⟩⟩,⟨⟨Z261,(R (R Z4408 u93 93) u117 117),Z7494,Z261⟩,⟨Z1023,(R (R Z5385 u26 26) u107 107),Z1023,Z1023⟩,⟨Z1894,(R u58 (R Z5914 u28 28) 58),Z1894,Z1894⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z6776,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4579 u42 42),(R Z7692 u28 28),Z440⟩,⟨Z1228,(R (R Z5487 u109 109) u127 127),Z1228,Z1228⟩,⟨Z2177,Z6172,Z2177,Z2177⟩,⟨Z3500,Z6878,Z3500,Z3500⟩⟩,⟨⟨Z626,(R Z4703 u60 60),Z7803,Z626⟩,⟨Z1563,(R Z5607 u127 127),Z1563,Z1563⟩,⟨Z2495,Z6428,Z2495,Z2495⟩,⟨Z3800,Z7037,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4303 u26 26),Z7313,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5292 u50 50),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u103 103),(R (R Z5819 u109 109) u117 117),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2897,(R (R u58 Z6709 58) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z305 7),Z4442,Z7587,(R u7 Z305 7)⟩,⟨Z1079,(R (R Z5403 u26 26) u50 50),Z1079,Z1079⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨Z3323,Z6815,Z3323,Z3323⟩⟩,⟨⟨Z491,(R (R Z4616 u60 60) u107 107),(R Z7737 u28 28),Z491⟩,⟨Z1358,(R Z5510 u93 93),Z1358,Z1358⟩,⟨Z2282,Z6240,Z2282,Z2282⟩,⟨Z3547,Z6919,Z3547,Z3547⟩⟩,⟨⟨Z683,Z4934,(R Z7828 u116 116),Z683⟩,⟨Z1614,(R Z5647 u117 117),Z1614,Z1614⟩,⟨Z2596,(R Z6488 u116 116),Z2596,Z2596⟩,⟨Z3868,Z7078,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4336 u107 107),Z7364,(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R (R Z5333 u26 26) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1830,Z5844,Z1830,Z1830⟩,⟨(R u121 Z2956 121),Z6733,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4467 u127 127),Z7617,(R u7 Z337 7)⟩,⟨Z1125,(R (R Z5422 u93 93) u107 107),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z6044,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,(R Z6842 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z577 76),(R Z4639 u109 109),(R Z7756 u28 28),(R u76 Z577 76)⟩,⟨(R u84 Z1425 84),(R Z5535 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2390 126),Z6296,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3619,Z6942,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4978 u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,(R Z5698 u117 117),Z1658,Z1658⟩,⟨(R Z2660 u116 116),(R Z6544 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4092 u109 109),Z7148,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4379 u93 93),Z7396,(R Z163 u12 12)⟩,⟨(R u84 Z997 84),(R Z5360 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R (R Z5865 u117 117) u127 127),Z1857,Z1857⟩,⟨(R Z3120 u122 122),Z6757,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z4527,Z7653,(R u71 Z369 71)⟩,⟨Z1191,Z5438,Z1191,Z1191⟩,⟨Z2068,Z6100,Z2068,Z2068⟩,⟨Z3441,Z6859,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z593 76),(R Z4670 u127 127),Z7779,(R u76 Z593 76)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z5564 u60 60) u93 93) u109 109),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6360,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3677,(R Z6995 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z749 71),(R Z5047 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R (R Z5768 u42 42) u50 50),Z1739,Z1739⟩,⟨(R u126 Z2813 126),(R u58 Z6589 58),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4219 u107 107),Z7181,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4279 u26 26) u107 107),Z7277,(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z5235,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1764,(R Z5797 u107 107),Z1764,Z1764⟩,⟨Z2850,(R Z6668 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z269,(R (R Z4418 u93 93) u127 127),Z7513,Z269⟩,⟨Z1034,(R (R Z5390 u26 26) u109 109),Z1034,Z1034⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R u58 Z5942 58),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u126 Z3302 126),Z6790,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z472,(R (R Z4587 u42 42) u127 127),(R Z7696 u28 28),Z472⟩,⟨(R u121 Z1271 121),(R Z5494 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u122 122),Z6188,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3506,Z6882,Z3506,Z3506⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4708 u127 127),(R Z7810 u116 116),(R (R Z650 u93 93) u109 109)⟩,⟨Z1569,(R (R Z5628 u109 109) u117 117),Z1569,Z1569⟩,⟨Z2501,(R Z6444 u116 116),Z2501,Z2501⟩,⟨Z3808,Z7056,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4308 u26 26) u60 60),(R Z7333 u28 28),(R u1 Z37 1)⟩,⟨Z859,Z5304,Z859,Z859⟩,⟨Z1818,(R (R (R Z5826 u50 50) u60 60) u109 109),Z1818,Z1818⟩,⟨Z2913,Z6715,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z314 7),Z4450,(R (R Z7595 u28 28) u116 116),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5408 u26 26) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1965,Z6008,Z1965,Z1965⟩,⟨Z3328,Z6820,Z3328,Z3328⟩⟩,⟨⟨(R Z515 u12 12),(R Z4622 u109 109),(R Z7741 u28 28),(R Z515 u12 12)⟩,⟨Z1379,(R Z5514 u93 93),Z1379,Z1379⟩,⟨(R u76 Z2286 76),Z6252,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3589,Z6923,Z3589,Z3589⟩⟩,⟨⟨Z689,(R Z4952 u93 93),(R Z7832 u116 116),Z689⟩,⟨Z1637,(R (R Z5666 u42 42) u50 50),Z1637,Z1637⟩,⟨(R Z2611 u122 122),Z6500,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3882,(R Z7108 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4348 u50 50),Z7370,(R u65 Z71 65)⟩,⟨Z915,(R (R Z5343 u26 26) u107 107),Z915,Z915⟩,⟨Z1834,(R (R Z5853 u50 50) u117 117),Z1834,Z1834⟩,⟨(R u121 Z2960 121),Z6741,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4478 u107 107),(R Z7628 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5426 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,(R (R Z6846 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4647 u109 109) u127 127),(R (R Z7761 u28 28) u116 116),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5545 u42 42) u50 50) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R Z6312 u28 28),Z2401,Z2401⟩,⟨Z3645,(R Z6972 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z4994 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5704 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),(R Z6556 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4108 u117 117),Z7154,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4388 u93 93) u107 107),Z7433,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1002 84),(R (R Z5371 u26 26) u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1868 u116 116),(R (R Z5869 u60 60) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z3197 126),Z6761,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4536,Z7657,(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5453 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2073,Z6116,Z2073,Z2073⟩,⟨Z3451,Z6864,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z597 76),(R Z4676 u50 50),(R Z7789 u116 116),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5573 u50 50) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,Z6376,Z2459,Z2459⟩,⟨Z3696,(R Z7000 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z774,(R (R Z5053 u117 117) u127 127),Z774,Z774⟩,⟨Z1744,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1744,Z1744⟩,⟨(R Z2821 u117 117),Z6600,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4228,Z7229,Z4228,Z4228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4248 u60 60),(R Z7254 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R (R Z5206 u26 26) u60 60),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1753,(R (R (R Z5784 u42 42) u60 60) u117 117),Z1753,Z1753⟩,⟨Z2829,Z6628,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4396 u93 93),(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5377 u26 26) u42 42),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1874,(R u58 Z5886 58),Z1874,Z1874⟩,⟨(R u126 Z3203 126),Z6768,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4552 u127 127),(R Z7671 u116 116),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R (R Z5472 u42 42) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2079 u103 103),Z6136,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3470,Z6869,Z3470,Z3470⟩⟩,⟨⟨Z609,(R (R Z4688 u50 50) u60 60),Z7795,Z609⟩,⟨(R Z1547 u93 93),(R (R Z5580 u93 93) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2481,Z6404,Z2481,Z2481⟩,⟨Z3741,Z7016,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4287 u26 26),(R Z7297 u28 28),(R u65 Z26 65)⟩,⟨Z811,Z5261,Z811,Z811⟩,⟨Z1779,(R (R (R Z5806 u50 50) u107 107) u127 127),Z1779,Z1779⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6684 u116 116),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z295,Z4427,(R Z7550 u116 116),Z295⟩,⟨Z1047,(R (R (R Z5396 u26 26) u109 109) u127 127),Z1047,Z1047⟩,⟨Z1928,Z5968,Z1928,Z1928⟩,⟨(R Z3315 u127 127),Z6800,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4596 u107 107),Z7717,(R u76 Z480 76)⟩,⟨Z1331,(R Z5502 u127 127),Z1331,Z1331⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨Z3527,Z6897,Z3527,Z3527⟩⟩,⟨⟨Z657,(R (R Z4720 u117 117) u127 127),(R Z7821 u116 116),Z657⟩,⟨Z1579,(R (R Z5639 u50 50) u117 117),Z1579,Z1579⟩,⟨Z2506,Z6460,Z2506,Z2506⟩,⟨Z3824,Z7064,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4316 u93 93),(R Z7353 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z5309 u117 117) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1823,(R (R Z5832 u109 109) u117 117),Z1823,Z1823⟩,⟨(R Z2926 u116 116),(R Z6721 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4456 u117 117),Z7604,(R u71 Z320 71)⟩,⟨Z1108,(R (R (R Z5414 u26 26) u117 117) u127 127),Z1108,Z1108⟩,⟨Z1974,Z6028,Z1974,Z1974⟩,⟨Z3355,(R Z6829 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z525 76),(R Z4630 u109 109),(R Z7748 u28 28),(R u76 Z525 76)⟩,⟨Z1391,(R (R Z5519 u60 60) u93 93),Z1391,Z1391⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6272,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3608,Z6928,Z3608,Z3608⟩⟩,⟨⟨Z701,(R Z4962 u117 117),(R Z7842 u116 116),Z701⟩,⟨Z1649,(R (R Z5679 u107 107) u127 127),Z1649,Z1649⟩,⟨Z2623,Z6520,Z2623,Z2623⟩,⟨(R Z3939 u107 107),(R Z7132 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4364 u60 60),Z7380,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),(R Z5352 u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1845,(R (R (R Z5858 u50 50) u60 60) u117 117),Z1845,Z1845⟩,⟨(R u121 Z3046 121),(R Z6746 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4506 u60 60),Z7636,(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z5431,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z6076,Z2044,Z2044⟩,⟨Z3415,Z6851,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z586 76),Z4656,(R Z7767 u28 28),(R u76 Z586 76)⟩,⟨(R u76 Z1436 76),(R (R Z5552 u93 93) u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2412,Z6328,Z2412,Z2412⟩,⟨Z3663,Z6979,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5027 u60 60) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R Z5731 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z6572,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨(R Z4191 u26 26),Z7163,(R Z4191 u26 26),(R Z4191 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4260 u26 26) u93 93),Z7261,(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R Z5222 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1757,(R (R (R Z5788 u42 42) u60 60) u127 127),Z1757,Z1757⟩,⟨Z2837,Z6644,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4405 u93 93) u117 117),Z7471,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5381 u26 26) u42 42) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1885,(R u58 Z5902 58),Z1885,Z1885⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6772,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4559 u42 42) u109 109),(R Z7683 u116 116),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R (R Z5480 u107 107) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),Z6152,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,Z6874,Z3489,Z3489⟩⟩,⟨⟨Z621,(R Z4696 u117 117),Z7799,Z621⟩,⟨Z1557,(R (R (R Z5586 u60 60) u93 93) u127 127),Z1557,Z1557⟩,⟨Z2488,Z6416,Z2488,Z2488⟩,⟨Z3759,(R Z7025 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4296 u26 26),Z7303,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z5275 u42 42) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R (R Z5816 u60 60) u107 107) u127 127),Z1790,Z1790⟩,⟨Z2884,(R Z6704 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z302 7),(R Z4436 u107 107),Z7572,(R u7 Z302 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5400 u26 26),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨Z3320,Z6811,Z3320,Z3320⟩⟩,⟨⟨Z484,(R (R Z4608 u107 107) u117 117),(R Z7734 u28 28),Z484⟩,⟨(R Z1339 u122 122),(R Z5507 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2279,(R Z6228 u116 116),Z2279,Z2279⟩,⟨Z3534,(R Z6907 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z679,(R (R Z4732 u60 60) u127 127),(R Z7825 u116 116),Z679⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5643 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6476,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,Z7073,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4328,(R Z7359 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R (R Z5321 u26 26) u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R (R Z5839 u50 50) u117 117),Z1827,Z1827⟩,⟨(R Z2930 u116 116),Z6728,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z334,(R Z4462 u60 60),Z7614,Z334⟩,⟨Z1119,(R Z5419 u93 93),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R u58 Z6037 58),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,(R Z6839 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4634 u109 109) u117 117),(R (R Z7752 u28 28) u116 116),(R u76 Z574 76)⟩,⟨(R u84 Z1422 84),(R (R Z5526 u50 50) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2321 u41 41) u61 61),Z6284,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3614,Z6937,Z3614,Z3614⟩⟩,⟨⟨Z705,(R (R Z4971 u93 93) u109 109),(R Z7851 u116 116),Z705⟩,⟨Z1655,(R Z5692 u127 127),Z1655,Z1655⟩,⟨Z2657,(R u58 (R Z6533 u28 28) 58),Z2657,Z2657⟩,⟨Z4064,Z7138,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4371 u93 93),(R Z7390 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5357 u26 26) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1851,(R (R (R Z5862 u50 50) u60 60) u127 127),Z1851,Z1851⟩,⟨Z3107,(R Z6754 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z366 71),(R Z4519 u107 107),(R Z7646 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5435 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2054,(R u58 Z6089 58),Z2054,Z2054⟩,⟨Z3427,Z6856,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z590 76),Z4664,(R Z7774 u116 116),(R u76 Z590 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5561 u93 93) u109 109),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2427,Z6348,Z2427,Z2427⟩,⟨Z3670,Z6985,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z745 71),(R Z5042 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5751 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2745 u49 49) u61 61),(R u58 Z6581 58),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,⟨Z4203,(R Z7172 u116 116),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4271 u26 26),Z7274,(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R Z5230 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1761,(R (R (R Z5794 u60 60) u107 107) u109 109),Z1761,Z1761⟩,⟨Z2843,Z6660,Z2843,Z2843⟩⟩,⟨⟨Z265,(R Z4411 u93 93),(R Z7502 u28 28),Z265⟩,⟨Z1025,(R (R (R Z5386 u26 26) u107 107) u117 117),Z1025,Z1025⟩,⟨Z1895,(R u58 Z5918 58),Z1895,Z1895⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6777 u116 116),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4582 u42 42) u60 60),(R Z7693 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1232 u87 87),(R Z5488 u50 50),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2180,Z6176,Z2180,Z2180⟩,⟨Z3501,(R Z6879 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z646 u93 93),(R Z4704 u60 60),(R Z7806 u116 116),(R Z646 u93 93)⟩,⟨Z1564,(R (R Z5616 u42 42) u127 127),Z1564,Z1564⟩,⟨Z2497,Z6432,Z2497,Z2497⟩,⟨Z3801,Z7046,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4304 u26 26),Z7323,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z5299 u50 50) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R Z5820 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6712 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4443,(R Z7588 u28 28),(R u7 Z309 7)⟩,⟨Z1082,(R (R (R Z5404 u26 26) u50 50) u117 117),Z1082,Z1082⟩,⟨Z1961,Z6000,Z1961,Z1961⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩,⟨⟨Z493,(R (R Z4618 u107 107) u127 127),(R Z7738 u28 28),Z493⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5511 u42 42) u93 93),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u76 Z2283 76),Z6244,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3550,Z6920,Z3550,Z3550⟩⟩,⟨⟨Z684,(R Z4935 u60 60),Z7829,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5649 u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),(R u58 Z6489 58),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3875,(R Z7080 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u109 109),Z7367,(R u65 Z68 65)⟩,⟨Z908,(R (R (R Z5336 u26 26) u93 93) u117 117),Z908,Z908⟩,⟨Z1831,(R Z5846 u127 127),Z1831,Z1831⟩,⟨(R u121 Z2957 121),Z6735,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4468 u127 127),(R Z7621 u116 116),(R u7 Z338 7)⟩,⟨Z1126,(R (R Z5423 u93 93) u109 109),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z6048,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,(R Z6843 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z578 76),(R Z4640 u109 109),(R (R Z7757 u28 28) u116 116),(R u76 Z578 76)⟩,⟨Z1427,(R Z5537 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2391 126),Z6300,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z6950,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R Z4983 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5699,Z1659,Z1659⟩,⟨(R Z2661 u116 116),(R Z6548 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4096,(R Z7150 u116 116),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4380 u93 93),(R Z7424 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z5361 u26 26) u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1862,(R Z5866 u60 60),Z1862,Z1862⟩,⟨(R (R Z3121 u116 116) u122 122),Z6758,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z4528,Z7654,(R u71 Z370 71)⟩,⟨Z1196,(R Z5439 u117 117),Z1196,Z1196⟩,⟨Z2069,Z6104,Z2069,Z2069⟩,⟨Z3443,Z6860,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z594 76),(R Z4671 u127 127),(R Z7780 u116 116),(R u76 Z594 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6364 u28 28),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3679,(R Z6996 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u71 Z751 71),Z5048,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R (R Z5772 u42 42) u60 60),Z1740,Z1740⟩,⟨(R u126 Z2815 126),Z6592,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4220 u107 107),Z7185,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4280 u26 26) u107 107),(R Z7288 u116 116),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),(R Z5239 u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,(R Z5799 u107 107),Z1765,Z1765⟩,⟨Z2851,Z6672,Z2851,Z2851⟩⟩,⟨⟨Z270,(R (R Z4419 u93 93) u127 127),(R Z7526 u28 28),Z270⟩,⟨Z1038,(R (R (R Z5391 u26 26) u50 50) u109 109),Z1038,Z1038⟩,⟨(R (R Z1922 u109 109) u117 117),(R u58 Z5950 58),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z3303 126),(R Z6791 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z473,(R (R Z4590 u107 107) u109 109),Z7698,Z473⟩,⟨(R u121 Z1276 121),(R Z5496 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2187 u122 122),Z6192,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4709 u117 117),Z7812,(R (R Z651 u93 93) u109 109)⟩,⟨Z1571,(R Z5629 u109 109),Z1571,Z1571⟩,⟨Z2502,Z6448,Z2502,Z2502⟩,⟨Z3809,(R Z7058 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4310 u26 26) u127 127),Z7334,(R u1 Z38 1)⟩,⟨Z864,(R Z5305 u60 60),Z864,Z864⟩,⟨Z1819,(R (R (R Z5827 u50 50) u109 109) u127 127),Z1819,Z1819⟩,⟨Z2914,Z6716,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z316 7),Z4451,(R Z7596 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5409 u26 26),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,Z6012,Z1966,Z1966⟩,⟨Z3335,Z6822,Z3335,Z3335⟩⟩,⟨⟨(R Z518 u12 12),(R Z4623 u109 109),(R Z7743 u28 28),(R Z518 u12 12)⟩,⟨Z1384,(R (R Z5515 u50 50) u93 93),Z1384,Z1384⟩,⟨(R u76 Z2287 76),(R Z6256 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3591,Z6924,Z3591,Z3591⟩⟩,⟨⟨Z692,Z4953,(R Z7835 u116 116),Z692⟩,⟨Z1638,(R (R Z5670 u42 42) u60 60),Z1638,Z1638⟩,⟨(R (R Z2612 u116 116) u122 122),Z6504,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3883,(R Z7116 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,Z4350,Z7372,Z88⟩,⟨Z917,(R Z5345 u26 26),Z917,Z917⟩,⟨Z1835,(R Z5854 u50 50),Z1835,Z1835⟩,⟨(R u121 Z2961 121),Z6742,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4486,(R Z7630 u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6064 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,(R Z6847 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4648 u109 109) u127 127),(R Z7762 u28 28),(R u76 Z582 76)⟩,⟨(R u84 Z1431 84),(R (R (R Z5547 u42 42) u93 93) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z6316,Z2402,Z2402⟩,⟨Z3647,Z6973,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z5001 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5706 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6560 u28 28),Z2665,Z2665⟩,⟨Z4112,Z7155,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4389 u93 93) u109 109),(R Z7446 u28 28),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1004 84),(R (R (R Z5373 u26 26) u42 42) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1869 u116 116),(R (R (R Z5871 u60 60) u117 117) u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 Z3198 126),Z6763,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4539 u117 117),(R Z7658 u116 116),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R Z5456 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2075,Z6120,Z2075,Z2075⟩,⟨Z3452,Z6865,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4679 u50 50) u117 117),Z7791,(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5575 u50 50) u60 60) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2461,Z6380,Z2461,Z2461⟩,⟨Z3733,Z7003,Z3733,Z3733⟩⟩,⟨⟨(R Z779 u12 12),(R Z5055 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1746,(R (R Z5779 u42 42) u117 117),Z1746,Z1746⟩,⟨Z2825,(R u58 Z6601 58),Z2825,Z2825⟩,⟨(R Z4232 u50 50),Z7232,(R Z4232 u50 50),(R Z4232 u50 50)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40333 ok40333)
