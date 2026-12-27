import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38386 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342667) (lf 8191327239711350259754) (lf 155653)) (node (lf 1302559) (lf 8486367050803601473564) (lf 1302559) (lf 1302559)) (node (lf 17114292383) (lf 119858981978166) (lf 17114292383) (lf 17114292383)) (node (lf 53332220182560) (lf 8855446081551400173658) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 10268844169) (lf 12483387450) (lf 10268844169) (lf 10268844169)) (node (lf 15235113123) (lf 8486313016404165951532) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 105558754000960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 93467615510536) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 1144037459715145824) (lf 5436219409) (lf 5436219409)) (node (lf 129205167022243) (lf 9150620983040286703660) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448519) (lf 1008926169741606984) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 7969876222341210996748) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 10201235480) (lf 1253401) (lf 1253401)) (node (lf 16174686353) (lf 8265123228703135580212) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 15033172052) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 7305793443383040573466) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3162479) (lf 111063828348996) (lf 1204359)) (node (lf 1826975) (lf 8486421093999130017820) (lf 1826975) (lf 1826975)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 9372063002007264231514) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 136347495497735) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185285) (lf 918828887084433452) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 119859653066816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 7969876220142187741192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 8043483061248158040088) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 837768492375031860) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1117018059967332424) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 7231916391796985692180) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507017) (lf 8412697165899917639704) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 9150611980239078457396) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 1117015860944044116) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 122056528871456) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 83572212531224) (lf 130855843250256) (lf 2483134469)) (node (lf 88521357631641) (lf 125354795368476) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412128323) (lf 1008908577555415098) (lf 46734412128323) (lf 46734412128323)) (node (lf 6778798116) (lf 8634112179761805312100) (lf 6778798116) (lf 6778798116))) (node (node (lf 253969) (lf 136347495596039) (lf 253969) (lf 253969)) (node (lf 15503581351) (lf 9150503889449974857772) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 9150611986836148224064) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 7305586270103599759372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 1026919677798449204) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 1035940071327039564) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826975227999) (lf 8191327227616722354196) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 64874877435942) (lf 7527136373262611120182) (lf 64874877435942) (lf 64874877435942)) (node (lf 1794205) (lf 1144050653250650196) (lf 1794205) (lf 1794205)) (node (lf 3227943) (lf 108862657576996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 918828891312324652) (lf 8781623065464292442182) (lf 1105927)) (node (lf 8265006124671624773784) (lf 8634103132980131954716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 112163408068740) (lf 131953878499386) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577781959) (lf 9372063010803357253738) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433735) (lf 1008926172358901850) (lf 1433735) (lf 1433735)) (node (lf 58826892337187) (lf 139649520484396) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724033677) (lf 119852807913544) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 8781370831999322030092) (lf 1974385) (lf 1974385))) (node (node (lf 810733705035423890) (lf 9150449835259330035736) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11216124826914795126800) (lf 981883680853753908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972369429) (lf 9150566957436944203852) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 819740898920677404) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550824091) (lf 8043699250522946633782) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862815) (lf 131956697071716) (lf 140202833862815) (lf 140202833862815)) (node (lf 3350935) (lf 122056931524646) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 114361021104176) (lf 155659)) (node (lf 2080595991) (lf 10469572636) (lf 2080595991) (lf 2080595991)) (node (lf 1144019870952112302) (lf 128655075131446) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 123710025179345) (lf 8634103167064992415834) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 352267) (lf 1116998270033264704) (lf 352267) (lf 352267)) (node (lf 55528894275619) (lf 7527091331768779194412) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 1035933474257174592) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830449360938) (lf 7305703361494888349704) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14026940557) (lf 1117021359777448042) (lf 14026940557) (lf 14026940557)) (node (lf 8633913990596238000266) (lf 9372062976718496792620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 1080983764853276744) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 6051252713483388846100) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 1080947480969510936) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 8855419039062914973748) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987383320) (lf 16107044948) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326223) (lf 91270202834976) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3342703) (lf 130855037943876) (lf 1335435)) (node (lf 35736342732825) (lf 9371864809538799108124) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 9150611981338590085174) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 981896878281670732) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229502117) (lf 1008900880974020652) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 128655746220096) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897103) (lf 8191246156226359771144) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013707411) (lf 8855139800492854706200) (lf 12013707411) (lf 12013707411)) (node (lf 96768634470540) (lf 8855274923874838855732) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843385361) (lf 1117019159478976584) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114783975) (lf 107762072190996) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394313) (lf 9150593950447406153752) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557179428) (lf 9150620987438333214772) (lf 3557179428) (lf 3557179428)) (node (lf 50033282596890) (lf 1080989262411497556) (lf 50033282596890) (lf 50033282596890)) (node (lf 3277083) (lf 7453376406470775062560) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 774704907143184412) (lf 7453376426261984362564) (lf 4630814725)) (node (lf 123708011454623) (lf 136349911810076) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 1080966172667084858) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 8855491123045232099428) (lf 15369543845) (lf 15369543845))) (node (node (lf 385055) (lf 14630469643) (lf 385055) (lf 385055)) (node (lf 11208532105) (lf 1035922479140995116) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 9150639008433912496192) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485287) (lf 6272586616372495335436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83417800140907063963435012) (lf 8855247886883911794712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433767) (lf 1116991671688036404) (lf 1433767) (lf 1433767)) (node (lf 8855446076609906966672) (lf 1144026463994544204) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523726942) (lf 87970996813846) (lf 8523726942) (lf 8523726942))) (node (node (lf 120407060603027) (lf 6715425576528734748700) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388631) (lf 100061195862070) (lf 12282388631) (lf 12282388631)) (node (lf 123159933714588) (lf 128657491050586) (lf 123159933714588) (lf 123159933714588)) (node (lf 3162411) (lf 122056797306916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 1080958477897957420) (lf 581639) (lf 581639)) (node (lf 1335331) (lf 8634112140179386712092) (lf 1335331) (lf 1335331)) (node (lf 125358017388676) (lf 8855419042361449857082) (lf 125358017388676) (lf 125358017388676)) (node (lf 16711999717) (lf 81372987424776) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695919) (lf 1053962168901124186) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 8634058105779951190060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 128649974677576) (lf 1695823) (lf 1695823)) (node (lf 62129789599792) (lf 7453250294686092181516) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 84022336846697872777953286) (lf 10201137176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 1053941275965423668) (lf 106114751783085) (lf 106114751783085)) (node (lf 48384216547348) (lf 8486529206778466173004) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211529) (lf 87971265249306) (lf 3211529) (lf 3211529))) (node (node (lf 17594132365324) (lf 8264961085922410414108) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953542831) (lf 8633995060882726027318) (lf 12953542831) (lf 12953542831)) (node (lf 1144037465621479582) (lf 131956831289446) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260741) (lf 7969930279830390702118) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 7305793455477668479024) (lf 548883)) (node (lf 10805829783) (lf 1035913683047874588) (lf 10805829783) (lf 10805829783)) (node (lf 1144016572148727966) (lf 8265123229802647207990) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 15101272225) (lf 8855473103149164445786) (lf 15101272225) (lf 15101272225))) (node (node (lf 1400971) (lf 1105992) (lf 1400971) (lf 1400971)) (node (lf 10773132750418740527108) (lf 8412535047308448284716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 8412634137495366893632) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 108860778528776) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 1144050654123114616) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131661) (lf 100067638165556) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1035951066443415624) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 6493992585651732906004) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233365) (lf 123155503644696) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282405043) (lf 8486511179185817124916) (lf 12282405043) (lf 12282405043)) (node (lf 15034163352) (lf 1035947767908483156) (lf 15034163352) (lf 15034163352)) (node (lf 3277077) (lf 7969759139746015428640) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 83571943604235) (lf 122059079008326) (lf 1597603)) (node (lf 53330676293661) (lf 1026906483659014172) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 9371999931821271629878) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 9150621011627589025888) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552966797) (lf 1080976070084001868) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368103) (lf 1080958476085690412) (lf 1368103) (lf 1368103)) (node (lf 129206509461699) (lf 8412697187890150195264) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324271) (lf 8191327221019652587528) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 774702703623634968) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 8265006135112823734324) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 1144042956669141064) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 118757188632596) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711134344) (lf 9150638986443679940632) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 99517816152213) (lf 9371999930721760002100) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698504347) (lf 1080990361923141716) (lf 14698504347) (lf 14698504347)) (node (lf 3211553) (lf 8781559994178788212768) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 85771235786780) (lf 7969930296323065118788) (lf 13221568645)) (node (lf 106113677893777) (lf 9150566931048665137180) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128261) (lf 12482936890) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780423) (lf 9372026978707803340900) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 1368201) (lf 1144008871808499756) (lf 1368201) (lf 1368201)) (node (lf 43985633050636) (lf 13690830920) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203773485231) (lf 6051252709085342334988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622125) (lf 8265060178308352278580) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 126457528238156) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271902) (lf 93468555034646) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8043492070650799079562) (lf 8043591149838238384156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107986125593821334) (lf 1026920777310076982) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034719) (lf 125359358771296) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309867) (lf 7969930278730879074340) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 98965106884660) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 8855491083462813499420) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 8486529196882861523002) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 84671522357256) (lf 2040039) (lf 2040039))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 102816082665643) (lf 8486511174787770613804) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 14630469704) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 108861046964236) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256632915856606773254) (lf 1116976278525247512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460909) (lf 119858847760436) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 9371972922318135263308) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 93468823470106) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 837755297430192156) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953510047) (lf 12214501430) (lf 12953510047) (lf 12953510047)) (node (lf 1843297) (lf 136355146301546) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 108863060230186) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 7969885249331675054128) (lf 1138821)) (node (lf 1302683) (lf 1144000075715379228) (lf 1302683) (lf 1302683)) (node (lf 4362469408) (lf 9150566945342316298294) (lf 4362469408) (lf 4362469408)) (node (lf 1859683) (lf 9150639022727563657306) (lf 1859683) (lf 1859683))) (node (node (lf 42333143932933) (lf 125351037042695) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413499043) (lf 837764093523214380) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1008911876090396736) (lf 1663051) (lf 1663051)) (node (lf 130857655943338) (lf 122054918258696) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1204243) (lf 7084252369413516525592) (lf 1204243) (lf 1204243)) (node (lf 24741830492172) (lf 8633895980591412068404) (lf 24741830492172) (lf 24741830492172)) (node (lf 53331750412361) (lf 1144037459110920264) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 6494019607249497178132) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550856883) (lf 9371954894725486215220) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007576) (lf 1144034160575987796) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211543) (lf 108862389141536) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 123154362793995) (lf 122059347443786) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 1116978477548601372) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 9371999954911015813216) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 123151745449991) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10847144907794593103878) (lf 112161729380396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634004080183119200394) (lf 8412724209487914467392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110621361578709332299202606) (lf 8191020978444014092300) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 9150359763266782461976) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 98961684234292) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 13690896460) (lf 132506252353743) (lf 132506252353743)) (node (lf 991320) (lf 8191237155624174780436) (lf 991320) (lf 991320))) (node (node (lf 32437673615379) (lf 774704902646890524) (lf 32437673615379) (lf 32437673615379)) (node (lf 99517749035156) (lf 837769591081353270) (lf 99517749035156) (lf 99517749035156)) (node (lf 120410684874907) (lf 1117021358502264916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 8781650066171335786528) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 1026906486276390940) (lf 7674755370644922777670) (lf 11074183301)) (node (lf 123708011454617) (lf 8855446047466539712540) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115943859833552900) (lf 1144016568389894202) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007367) (lf 9150666050922397696102) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302667) (lf 16643981319) (lf 1302667) (lf 1302667)) (node (lf 1450121) (lf 126455380754476) (lf 1450121) (lf 1450121)) (node (lf 13758980293) (lf 1053954470104891464) (lf 13758980293) (lf 13758980293)) (node (lf 8855513644349823500462) (lf 7305631306099873546252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190661) (lf 864774696976515096) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672337) (lf 8855355988668131672116) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 139651667968076) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 114359276273686) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 8633886960198017777692) (lf 1286173) (lf 1286173)) (node (lf 3959832602) (lf 1116992771199664182) (lf 3959832602) (lf 3959832602)) (node (lf 105785658228184424664121374) (lf 136354475212896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 108862791794726) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 100060390408199) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476983971) (lf 9372062967922403770396) (lf 11476983971) (lf 11476983971)) (node (lf 113263053914246) (lf 9150620990736868098106) (lf 113263053914246) (lf 113263053914246)) (node (lf 2040049) (lf 7231862342004387381256) (lf 2040049) (lf 2040049))) (node (node (lf 3288473609) (lf 1117015860944044039) (lf 3288473609) (lf 3288473609)) (node (lf 129205167038635) (lf 8634103141776224976940) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 15704342600) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 122055186694156) (lf 974947) (lf 974947))) (node (node (lf 711652314142883974) (lf 8265060162915189489688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972287513) (lf 9371999943915899535436) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260685) (lf 114359544709146) (lf 3260685) (lf 3260685))) (node (node (lf 10805813397) (lf 864776895194464284) (lf 10805813397) (lf 10805813397)) (node (lf 12550856879) (lf 1053942375477051446) (lf 12550856879) (lf 12550856879)) (node (lf 53332287299617) (lf 139654620758136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 122057199960106) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 107763951239216) (lf 286725)) (node (lf 2214846491) (lf 9150449837458353291292) (lf 2214846491) (lf 2214846491)) (node (lf 17114259631) (lf 123157516910646) (lf 17114259631) (lf 17114259631)) (node (lf 15101321433) (lf 9150593986731289870426) (lf 15101321433) (lf 15101321433))) (node (node (lf 684626317392527492) (lf 1053944576715079738) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8338730055520019054755) (lf 8633886968994110799916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 12885491776) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320979018) (lf 7969759126551875895304) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 9731940489) (lf 1035953267681312868) (lf 9731940489) (lf 9731940489)) (node (lf 6862972516324592599178) (lf 9150638997438796218412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 1026940568519524424) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 82473304375316) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 981868287690965016) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 8412697181293080428596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426767385) (lf 15301640276) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 7969930273233320935450) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3211631) (lf 114362363281476) (lf 1335431)) (node (lf 1318945) (lf 8633995046589074866204) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 8486529217773582450784) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017453136398098442) (lf 136347495497739) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15369347237) (lf 94563637723180) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 123158187999296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 8191237149027105013768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5570224147) (lf 8264843990133075312664) (lf 5570224147) (lf 5570224147)) (node (lf 97318390243469) (lf 8264979113515059462196) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1144039658134208584) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114800375) (lf 7305703368091958116372) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954912905) (lf 9150566928849641881624) (lf 88520954912905) (lf 88520954912905)) (node (lf 6863008549520194945170) (lf 9371972909123995729972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51683154083914) (lf 1144037459110920276) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162395) (lf 130852622024736) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 10201653272) (lf 122060286967896) (lf 4630618117)) (node (lf 106113677910173) (lf 126454307012636) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505150531) (lf 1026922976333332538) (lf 55530505150531) (lf 55530505150531)) (node (lf 55531914428452) (lf 8855473108646722584676) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 385041) (lf 136347495596043) (lf 385041) (lf 385041)) (node (lf 15503646887) (lf 11543412780) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 9371972915721065496640) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 8781325796003048243212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 8043591147639215128600) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 1035926877187407924) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 1053954470104957004) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826908110942) (lf 8781650059574266019860) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 85232590957988797898440714) (lf 8633850931400998748188) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 64874877435926) (lf 864791189650931766) (lf 64874877435926) (lf 64874877435926)) (node (lf 1843405) (lf 123159932829786) (lf 1843405) (lf 1843405)) (node (lf 3260711) (lf 111061680865316) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 11543863340) (lf 8191291228506517274698) (lf 73735)) (node (lf 8265006124671624773776) (lf 8855464061865049227292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026932878448541828) (lf 136351925076026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 9372063014101892137072) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695879) (lf 1008926172627337306) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 8265123224305089069100) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432077) (lf 123151745450056) (lf 14027432077) (lf 14027432077)) (node (lf 62129856716849) (lf 90169349013516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 9371810764144247308312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11216124835161333678096) (lf 1008905279020630068) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734814781461) (lf 8634085144969901506636) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 8191246163922941165590) (lf 3326211) (lf 3326211))) (node (node (lf 17594132414484) (lf 7527091322972686172188) (lf 17594132414484) (lf 17594132414484)) (node (lf 12550758555) (lf 8265060179407863906358) (lf 12550758555) (lf 12550758555)) (node (lf 140202699612367) (lf 136354743648356) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178821) (lf 130853024677926) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 118759067680816) (lf 286731)) (node (lf 6375596059) (lf 981870486714122268) (lf 6375596059) (lf 6375596059)) (node (lf 1144019870952112286) (lf 131953610063926) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 123710025179297) (lf 8855464095949909688410) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 614411) (lf 112159246352456) (lf 614411) (lf 614411)) (node (lf 29140078338053) (lf 819749695819005996) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 1080969471201968192) (lf 44535120453641) (lf 44535120453641)) (node (lf 495454789460115498) (lf 7674638242969750470664) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 10805715081) (lf 1117024658043895920) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695749628042) (lf 819754093060210740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 1117012562409111624) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 87970862596116) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 1116976278525345816) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187619) (lf 9150566944242804670516) (lf 3557187619) (lf 3557187619)) (node (lf 103972048137830297449857048) (lf 16643981396) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3178773) (lf 7674593220167616217120) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3252619) (lf 111063962566726) (lf 1597579)) (node (lf 53328528777241) (lf 10469670940) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 9371972910223507357750) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 9371972933313251541088) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552868493) (lf 1008918476045942860) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692565637) (lf 1026915279751938092) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 131954281152576) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856897071) (lf 7969903241739952013320) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 95119165653132) (lf 9150422829054728552500) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192721) (lf 1144040757645852744) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114783927) (lf 108861583835156) (lf 17114783927) (lf 17114783927))) (node (node (lf 720660063086346376) (lf 9371954879332323426328) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557179412) (lf 9371981916323250487348) (lf 3557179412) (lf 3557179412)) (node (lf 14967070923) (lf 1117018059967332436) (lf 14967070923) (lf 14967070923)) (node (lf 3293467) (lf 7674737335355692335136) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 810733703893778460) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 88521223381137) (lf 139648446742556) (lf 88521223381137) (lf 88521223381137)) (node (lf 42336097181701) (lf 1116994970222919738) (lf 42336097181701) (lf 42336097181701)) (node (lf 125909249589412) (lf 9150639028225121796196) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 1368229) (lf 1053936877918912556) (lf 1368229) (lf 1368229)) (node (lf 43985633099844) (lf 9150666030031676768320) (lf 43985633099844) (lf 43985633099844)) (node (lf 131407411994831) (lf 84671790792716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83418980732527781374738436) (lf 9150395792063801491480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 1144013269854912564) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670224) (lf 119860458373196) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114783983) (lf 7453205264187376533526) (lf 17114783983) (lf 17114783983))) (node (node (lf 120409073885339) (lf 810733699665920028) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282290327) (lf 12214403126) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 131956025983066) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 130852890460196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 82472499068936) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581133446) (lf 1080983766665396314) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884478223274941366282) (lf 9150566939844758159404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 131948912214088) (lf 5436465227) (lf 5436465227)) (node (lf 62129789599792) (lf 96766418878476) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10256524826167014998022) (lf 1026904284635660312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030849709) (lf 1080962874132299828) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734747664404) (lf 8634103159368411021388) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227913) (lf 7305631313796454940698) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 8412535038512355262492) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953542815) (lf 8855355989767643299894) (lf 12953542815) (lf 12953542815)) (node (lf 9371954918371161129118) (lf 136354877866086) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293509) (lf 8191327237512327004198) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 7674728336952530599984) (lf 548899)) (node (lf 1319071) (lf 1053928081825792028) (lf 1319071) (lf 1319071)) (node (lf 1581121) (lf 8412697182392592056374) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 9150621008329054142554) (lf 15101206689) (lf 15101206689))) (node (node (lf 1663115) (lf 1138760) (lf 1663115) (lf 1663115)) (node (lf 10773348923200854310916) (lf 8633895976193365557292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 8855355995265201438784) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 111059801817096) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 6346382606463792283672) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 8043600170231632674868) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1053965465221333064) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 90169885884436) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48929945329673) (lf 125354526933016) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550840499) (lf 8634085131775761973300) (lf 12550840499) (lf 12550840499)) (node (lf 136354476007576) (lf 1053962166686400596) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293461) (lf 96767761055776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 85771235328007) (lf 130855172161606) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 1035913683047972892) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 9371981940512506298464) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 1117004867103031372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239724199971) (lf 1116987273641525292) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314800843) (lf 8634058116775067467840) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438291535) (lf 8781623031379431981064) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 774702704428941336) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 8486367063997741006900) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 1117024657037197384) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121139288) (lf 122055723565076) (lf 8121139288) (lf 8121139288))) (node (node (lf 972865490711117960) (lf 9150666008041444212760) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12148162724) (lf 9150666023434607001652) (lf 12148162724) (lf 12148162724)) (node (lf 122610245066955) (lf 1117019159478976596) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 7969930276531855818784) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 8191291225207982391364) (lf 10000375941)) (node (lf 123708011454621) (lf 8412724189696705167388) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021381) (lf 1008908577555513402) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 9372063007504822370404) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 11879620745) (lf 119858310889516) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 1008918473160097864) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 6125039685380314759180) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516339626131) (lf 837753099212242968) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 8412634130898297126964) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933443) (lf 128656551526476) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 107762206408726) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539944263818) (lf 8264952078723155656732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1035927976699035702) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 126458870415456) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326251) (lf 93469628776486) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 98965375320116) (lf 1122313) (lf 1122313)) (node (lf 11476967587) (lf 9150638988642703196188) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8855464078357723643962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081637) (lf 7969687068957837836296) (lf 16712081637) (lf 16712081637))) (node (node (lf 3288473613) (lf 1026943869403299936) (lf 3288473613) (lf 3288473613)) (node (lf 129204361732267) (lf 8634085127377715462188) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 15033172040) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 111060070252556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834835) (lf 1143997876692123672) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 123157382692916) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 8634112166567665778764) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 107762474844186) (lf 3178765) (lf 3178765))) (node (node (lf 10537361557) (lf 837755298235498524) (lf 10537361557) (lf 10537361557)) (node (lf 17114341559) (lf 1008906378532257846) (lf 17114341559) (lf 17114341559)) (node (lf 53332690018385) (lf 139653681234026) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 111062083518506) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 7969930285327948841008) (lf 1204357)) (node (lf 14966579355) (lf 918820091528314908) (lf 14966579355) (lf 14966579355)) (node (lf 4362469408) (lf 9371927874227233570870) (lf 4362469408) (lf 4362469408)) (node (lf 6913040483) (lf 9371999951612480929882) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 125353386082376) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 9150422824656682041388) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174317131) (lf 1026926274868314176) (lf 58829174317131) (lf 58829174317131)) (node (lf 129207784521898) (lf 130851011411976) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1543675923) (lf 702645109585575960) (lf 1543675923) (lf 1543675923)) (node (lf 26391299260428) (lf 9150404814656219037748) (lf 26391299260428) (lf 26391299260428)) (node (lf 62127843434569) (lf 1035953265466703944) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 93468420816916) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280507029) (lf 136349643374616) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282388643) (lf 8486529193584326639668) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1026943867054456916) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 111061412429856) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 702645106632753159) (lf 130855440597066) (lf 2483101701)) (node (lf 87046201075363972919820312) (lf 1144000075715477532) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8338874188302428700867) (lf 102260219117626) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 9150666047623862812768) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980775231620) (lf 123151745449995) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10847144912193109417990) (lf 8265060173910305767468) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478226456714) (lf 9150593972437638709312) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090855) (lf 5903633720499123699724) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 29139004465171) (lf 6715425574329711493144) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 12080185396) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 981896874993287244) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130777) (lf 8781532965983954173972) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148048020) (lf 102266795671606) (lf 12148048020) (lf 12148048020)) (node (lf 999919527894007962) (lf 1144042956669141076) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227941) (lf 91270471270436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 1035913685531148316) (lf 7969930297422576746566) (lf 13221666949)) (node (lf 123708011454609) (lf 9150593952646429409308) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 123157785346106) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 9372063008604333998182) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433739) (lf 16644104312) (lf 1433739) (lf 1433739)) (node (lf 96768164659336) (lf 128654404042796) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 1117004865827602504) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762365821102) (lf 7453205258689818394636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339626117) (lf 105563317338136) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446929) (lf 9150503893848021368884) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 8412697194487219961932) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 118757322850326) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 8855247889082935050268) (lf 18143888236565) (lf 18143888236565)) (node (lf 3959767066) (lf 1144014369366540342) (lf 3959767066) (lf 3959767066)) (node (lf 12913288357932668928030) (lf 139653010145376) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260721) (lf 111061815083046) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205143286557491204) (lf 100060390408203) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12013854883) (lf 6715425585324827770924) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 9150639005135377612858) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855972) (lf 7969732104954111623176) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 5435957257) (lf 5435957257)) (node (lf 102816082649251) (lf 8855464070661142249516) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 16107044936) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 130851279847436) (lf 974931) (lf 974931))) (node (node (lf 819738705199775878) (lf 8412634115505134338072) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132503030833297) (lf 131953475846196) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865689) (lf 9150666036628746534988) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 118757591285786) (lf 3293453) (lf 3293453))) (node (node (lf 10805813389) (lf 864776895999770652) (lf 10805813389) (lf 10805813389)) (node (lf 12550856863) (lf 1080963973643927606) (lf 12550856863) (lf 12550856863)) (node (lf 53332622901328) (lf 8412724223781565628506) (lf 53332622901328) (lf 53332622901328)) (node (lf 3162443) (lf 130853293113386) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 108863462883376) (lf 548869)) (node (lf 2214846487) (lf 9371810766343270563868) (lf 2214846487) (lf 2214846487)) (node (lf 17114259615) (lf 125356540198966) (lf 17114259615) (lf 17114259615)) (node (lf 15101321425) (lf 9371954915616207143002) (lf 15101321425) (lf 15101321425))) (node (node (lf 106507) (lf 1116994970222804999) (lf 106507) (lf 106507)) (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 981890277923422272) (lf 48933166964805) (lf 48933166964805)) (node (lf 60480320978986) (lf 96766150443016) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805715085) (lf 1117018061242564708) (lf 10805715085) (lf 10805715085)) (node (lf 8633859947400709554314) (lf 9371999926323713490988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 1035947767908483144) (lf 16040730831) (lf 16040730831)) (node (lf 64877763379250) (lf 6051225691885624573972) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 13745439023113) (lf 1026904284635758616) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466419) (lf 8486484157588052852788) (lf 1466419) (lf 1466419)) (node (lf 12691792317210304249880) (lf 15435874388) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260687) (lf 90170691190816) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3285391) (lf 118760409858116) (lf 1597575)) (node (lf 35736342749213) (lf 8855355975473992138780) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033730115) (lf 8486529194683838267446) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 8634103170363527299168) (lf 7181459523) (lf 7181459523))) (node (node (lf 81000834017453136196747268) (lf 136348770959432) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148056197) (lf 11543314476) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 125357211287616) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 7674737322161552801800) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 8412417942723020161048) (lf 10134659219) (lf 10134659219)) (node (lf 792728653582860428) (lf 8412553066105004310580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 1053968763756265544) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 7674638249566820237332) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307817394325) (lf 8412724187497681911832) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 8634112153373526245428) (lf 1482805) (lf 1482805)) (node (lf 51683154083866) (lf 1035953265466703956) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195163) (lf 7969876233336327274528) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 1008889888475185176) (lf 130856380121176) (lf 2483200005)) (node (lf 106113677910169) (lf 128653330300956) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042021443) (lf 1035930175722291258) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778552356) (lf 9150621013826612281444) (lf 6778552356) (lf 6778552356))) (node (node (lf 647185) (lf 136348770959444) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 1008900880974118956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 9150620994035402981440) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 5903651734897633214476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 8412526029114077249560) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433771) (lf 1053941275965325364) (lf 1433771) (lf 1433771)) (node (lf 1008921229322190992) (lf 1080976068271833164) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523792494) (lf 84672461881366) (lf 8523792494) (lf 8523792494))) (node (node (lf 102815008792731) (lf 8855211860285916020764) (lf 102815008792731) (lf 102815008792731)) (node (lf 531454995955236886) (lf 9150449851752004452406) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1843357) (lf 125358956118106) (lf 1843357) (lf 1843357)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 8191327260602071187536) (lf 188423)) (node (lf 8265006124671624741008) (lf 9150611967044938924060) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125357547602052) (lf 8265123232001670463546) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870067985174806694) (lf 76974940848136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 1026940568519524359) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 8412697176895033917484) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758931085) (lf 125351037141064) (lf 13758931085) (lf 13758931085)) (node (lf 7584202832) (lf 91268860657676) (lf 7584202832) (lf 7584202832))) (node (node (lf 810733704834072708) (lf 918817891968155672) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11216124835161333661712) (lf 1026919677798547508) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 7969930271034297679894) (lf 3350935) (lf 3350935))) (node (node (lf 17594132414476) (lf 819740899725983772) (lf 17594132414476) (lf 17594132414476)) (node (lf 102816283967642) (lf 8412634131997808754742) (lf 102816283967642) (lf 102816283967642)) (node (lf 1144037465621479630) (lf 139653278580836) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195205) (lf 7969876236634862157862) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 122057602613296) (lf 548875)) (node (lf 6375596055) (lf 1008892084880998428) (lf 6375596055) (lf 6375596055)) (node (lf 1144019870952046750) (lf 136351656640566) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 123710025113761) (lf 9150612001129799385178) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155211) (lf 9060384840) (lf 1155211) (lf 1155211)) (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 1116998268757803072) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 7969786148149640167432) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 1117024658312331376) (lf 11879456905) (lf 11879456905)) (node (lf 1417261) (lf 7527091336166825705524) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1144034160575987784) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 1143997876692221976) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187603) (lf 9371927873127721943092) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930329) (lf 17046683732) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195157) (lf 93469226123296) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3187075) (lf 114362497499206) (lf 1335443)) (node (lf 35736342732817) (lf 981870486714220572) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 9150620988537844842550) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 8634112177562782056544) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293049477) (lf 1026932874287022156) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436549) (lf 1035922479140896812) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314784459) (lf 136352327729216) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 7969930263337716285448) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 9371648634557661675544) (lf 10403111059) (lf 10403111059)) (node (lf 96768634421388) (lf 864790089333997620) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553310987325458780586000) (lf 1080992560946430024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 111060607123476) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490711134356) (lf 9150611964845915668504) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 29140413874196) (lf 8855491096656953032756) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967070875) (lf 1144039658134208596) (lf 14967070875) (lf 14967070875)) (node (lf 3326235) (lf 7674755349754201849888) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000343173) (lf 810733704162213916) (lf 7969885260326791331908) (lf 10000343173)) (node (lf 106113677893785) (lf 8634058096983858167836) (lf 106113677893785) (lf 106113677893785)) (node (lf 55531042054213) (lf 1144016568389795898) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 9371999957110039068772) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 1080958476085788716) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099788) (lf 9372062987713613070400) (lf 43985633099788) (lf 43985633099788)) (node (lf 131407411994799) (lf 7231817308207136849932) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840614172431630340) (lf 9371756720948718764056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1958063) (lf 918833285667848244) (lf 1958063) (lf 1958063)) (node (lf 1080987069898653840) (lf 123158993305676) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783967) (lf 7674566193072293806102) (lf 17114783967) (lf 17114783967))) (node (node (lf 120409073868947) (lf 7527082315773431414812) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577388711) (lf 981884780365283382) (lf 16577388711) (lf 16577388711)) (node (lf 53332690034767) (lf 136354072559706) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 7969876235535350530084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 98960878764039) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 9150620974244193681436) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 8412724206189379584058) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712081639) (lf 7305586267904576503816) (lf 16712081639) (lf 16712081639))) (node (node (lf 1187857) (lf 1117012562409111559) (lf 1187857) (lf 1187857)) (node (lf 90068884532267570048622602) (lf 9371927868729675431980) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 136347495596104) (lf 5436465223) (lf 5436465223)) (node (lf 7583957040) (lf 7674638245168773726220) (lf 7583957040) (lf 7583957040))) (node (node (lf 10256632912558071889926) (lf 1035911484024619032) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953460911) (lf 1116991671688134708) (lf 12953460911) (lf 12953460911)) (node (lf 48384216432660) (lf 8855464088253328293964) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260681) (lf 7674566195271317061658) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 8633895967397272535068) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114341563) (lf 9150503894947532996662) (lf 17114341563) (lf 17114341563)) (node (lf 1144037465621381278) (lf 139653412798566) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342661) (lf 96768432144426) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 7969876242132420296752) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 1080949679992668188) (lf 14966595743) (lf 14966595743)) (node (lf 532528) (lf 8486484158687564480566) (lf 532528) (lf 532528)) (node (lf 123709622460577) (lf 9371981937213971415130) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155085) (lf 123151745351687) (lf 1155085) (lf 1155085)) (node (lf 11611185315) (lf 9150404810258172526636) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 9150503900445091135552) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139978) (lf 114358336749576) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14027202705) (lf 6715317487938654404632) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 8264961099116549947444) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 1080987063388209224) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233353) (lf 126454038577176) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 16644776088) (lf 1080983764853276756) (lf 16644776088) (lf 16644776088)) (node (lf 3326229) (lf 7969786161343779700768) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 112159246352395) (lf 114362765934666) (lf 1089541)) (node (lf 53330676293649) (lf 1053928081825890332) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 9372062982216054931510) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 8855491120846208843872) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 688139) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628540203047) (lf 1144008871808401452) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 8855419045659984740416) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438291503) (lf 6051198665889813790732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 94568200896536) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 9150449850652492824628) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1144046255204073544) (lf 123709085573325) (lf 123709085573325)) (node (lf 991350) (lf 130851816718356) (lf 991350) (lf 991350))) (node (node (lf 1269787) (lf 9372062965723380514840) (lf 1269787) (lf 1269787)) (node (lf 12148162708) (lf 9372026952319524274228) (lf 12148162708) (lf 12148162708)) (node (lf 122610245066907) (lf 1144040757645852756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 8191291205416773091360) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 10470121500) (lf 8191327254005001420868) (lf 11074117765)) (node (lf 106113677861009) (lf 8486511165991677591580) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926090784102505085681668) (lf 1080966172667183162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 531485236082262054) (lf 8855491124144743727206) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1433745) (lf 15436177510) (lf 1433745) (lf 1433745)) (node (lf 1450149) (lf 123156845821996) (lf 1450149) (lf 1450149)) (node (lf 14027432139) (lf 1026932871938015304) (lf 14027432139) (lf 14027432139)) (node (lf 9372026984762366017742) (lf 6272613637970259607564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86321931657349) (lf 102264782405656) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 8486421107193269551156) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 131955086458956) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 108861718052886) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 8412526031313100505116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 1053942375476953142) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 128657893703776) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 96768163708966) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 12080021515) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 9371999917527620468764) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 9150611983537613340730) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1974501) (lf 87970057289736) (lf 1974501) (lf 1974501))) (node (node (lf 5435957261) (lf 1035951068658057312) (lf 5435957261) (lf 5435957261)) (node (lf 102815948431523) (lf 9150593961442522431532) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 15301640264) (lf 6375989323) (lf 6375989323)) (node (lf 16174948529) (lf 114358605185036) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615985504407) (lf 918817892505059352) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686381) (lf 125356405981236) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332377) (lf 9150621000632472748108) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 108861986488346) (lf 3195149) (lf 3195149))) (node (node (lf 10537361549) (lf 8855274910680699322396) (lf 10537361549) (lf 10537361549)) (node (lf 17114341551) (lf 1026920777310175286) (lf 17114341551) (lf 17114341551)) (node (lf 53332690018337) (lf 136355548954736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 114360618450986) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8191327243009885143088) (lf 1335429)) (node (lf 1302679) (lf 8265060165114212745244) (lf 1302679) (lf 1302679)) (node (lf 12953460897) (lf 8412724203990356328502) (lf 12953460897) (lf 12953460897)) (node (lf 7181475939) (lf 9150666044325327929434) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 125351037042699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 7527136367765052981292) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 1053947873035190336) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 7305793433487435923464) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 702645110390882328) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 9371765743541136310324) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 1053967664244621384) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 7231889370199221420052) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388627) (lf 8634103146174271488052) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905995) (lf 1035951066443415636) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 114359947362336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 702645114081869848) (lf 118761215164496) (lf 4630585349)) (node (lf 87046201075363972919787536) (lf 119857237147676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 12482838586) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 125351037140999) (lf 139275) (lf 139275)) (node (lf 12282290339) (lf 8633995055385167888428) (lf 12282290339) (lf 12282290339)) (node (lf 8634058123378647646346) (lf 9371954901322555981888) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203907735787) (lf 6124994649384040972300) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801122323) (lf 6862999526919656341528) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 981883680853655604) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 1008918473160163404) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712122584) (lf 7969930269934786052116) (lf 16712122584) (lf 16712122584))) (node (node (lf 50031738707987) (lf 774704903452196892) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 8855274924974350483510) (lf 1499191) (lf 1499191)) (node (lf 1843419) (lf 1117024657037197396) (lf 1843419) (lf 1843419)) (node (lf 3162407) (lf 93469494558756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 8191291226307494019142) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 9371954881531346681884) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907840311429) (lf 125356808634426) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 9150666053121420951658) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 1144026463994478664) (lf 13758980237) (lf 13758980237)) (node (lf 9372026984762097385646) (lf 7674566187574735667212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6641530511650192507012) (lf 8265006119719660945432) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215908654132681342992) (lf 9371864822732938641460) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 8634058123372137234508) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 122055857782806) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236557) (lf 9150395794262824747036) (lf 18143888236557) (lf 18143888236557)) (node (lf 32438948806682) (lf 918834385179476022) (lf 32438948806682) (lf 32438948806682)) (node (lf 12913288357382577569822) (lf 126459138850916) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309873) (lf 114360350015526) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205143287027277830) (lf 12214951990) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15235080355) (lf 810742495758942252) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 9150666026733141884986) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 91268592222216) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 1117015860944044043) (lf 3288604689) (lf 3288604689)) (node (lf 129204361715875) (lf 9150611975841031946284) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449862223) (lf 16643981384) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899))) (node (node (lf 819742003801809030) (lf 8855355973274968883224) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953460881) (lf 136351522422836) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 9372062994310682837068) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 122056126218266) (lf 3326221) (lf 3326221))) (node (node (lf 10537312397) (lf 8265006121918684200988) (lf 10537312397) (lf 10537312397)) (node (lf 17114292407) (lf 1116992771199762486) (lf 17114292407) (lf 17114292407)) (node (lf 53332622901280) (lf 8486511200076538052698) (lf 53332622901280) (lf 53332622901280)) (node (lf 3195211) (lf 7969876238833885413418) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 111062486171696) (lf 155655)) (node (lf 6375612447) (lf 85767544700956) (lf 6375612447) (lf 6375612447)) (node (lf 864793395251757214) (lf 126456051843126) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15101321377) (lf 8486529214475047567450) (lf 15101321377) (lf 15101321377))) (node (node (lf 221195) (lf 1116994971498381370) (lf 221195) (lf 221195)) (node (lf 29140078338083) (lf 819749695013699628) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 1026926274868215872) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320782378) (lf 7231916385199915925512) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879456909) (lf 1117019160754192486) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695816810634) (lf 9150666019036560490540) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 1053962166686400584) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 84672327663636) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 1035911484024717336) (lf 48929945346069) (lf 48929945346069)) (node (lf 3691421747) (lf 8634058110177997701172) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601361141784) (lf 15704342612) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293455) (lf 7969732118148251156512) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3309935) (lf 122058944790596) (lf 1204363)) (node (lf 53330676293663) (lf 9150503880653881835548) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 8855464076158700388406) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 8855464099248444571744) (lf 7181459491) (lf 7181459491))) (node (node (lf 95117487743109) (lf 13691347020) (lf 95117487743109) (lf 95117487743109)) (node (lf 15369412773) (lf 981879282807144492) (lf 15369412773) (lf 15369412773)) (node (lf 129206509478091) (lf 126456722931776) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574823) (lf 7969885227341442498568) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 8486204919017992585240) (lf 10403094675) (lf 10403094675)) (node (lf 96768634470564) (lf 8633913994989921583156) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750363153) (lf 1080990361923141704) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 8781442893991406600212) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280490633) (lf 8855446045267516456984) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140480991253) (lf 8855473082258443518004) (lf 29140480991253) (lf 29140480991253)) (node (lf 51683154018330) (lf 1053967664244621396) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244315) (lf 8191237162221244547104) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 1116976279800709144) (lf 130856782774366) (lf 4630683653)) (node (lf 123705863954585) (lf 131951865233436) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 1053944574500208698) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 9371981942711529554020) (lf 15369789637) (lf 15369789637))) (node (node (lf 385031) (lf 14630838362) (lf 385031) (lf 385031)) (node (lf 11879637157) (lf 1026915279752036396) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 8855491103254022799424) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 6051225687487578062860) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801122309) (lf 8486313005409049673752) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452267) (lf 1080962874132201524) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 1117004865827668044) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523792478) (lf 7305604289999667413014) (lf 8523792478) (lf 8523792478))) (node (node (lf 102814874558611) (lf 9150359765465805717532) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388647) (lf 918834384642572342) (lf 12282388647) (lf 12282388647)) (node (lf 1679517) (lf 126458467762266) (lf 1679517) (lf 1679517)) (node (lf 3326247) (lf 118758262374436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 1008900883859898412) (lf 8781650092559614853200) (lf 319495)) (node (lf 8265006124671490523280) (lf 9371972895929856196636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1026932878448541828) (lf 8634058113476532584506) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175128805) (lf 7969624018563054534664) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695903) (lf 1026940568519524363) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 8486484153190006341676) (lf 58827831861283) (lf 58827831861283)) (node (lf 936861435992506508) (lf 126450682986568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584202800) (lf 93467883945996) (lf 7584202800) (lf 7584202800))) (node (node (lf 810733705035423876) (lf 83568521445400) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879702701) (lf 1035926877187506228) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547396) (lf 9371954907919625748556) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178761) (lf 6051252716781923729434) (lf 3178761) (lf 3178761))) (node (node (lf 15944663597068) (lf 100066027552796) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953542839) (lf 8486421108292781178934) (lf 12953542839) (lf 12953542839)) (node (lf 1008928926708908190) (lf 128658296356966) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 7969885243834116915238) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3211609) (lf 130853695766576) (lf 286739)) (node (lf 10805829787) (lf 1026906483658915868) (lf 10805829787) (lf 10805829787)) (node (lf 1144019870683611294) (lf 139650191573046) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15101272273) (lf 9371972930014716657754) (lf 15101272273) (lf 15101272273))) (node (node (lf 1269899) (lf 9328820296) (lf 1269899) (lf 1269899)) (node (lf 55528894275589) (lf 8264961094718503436332) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852101) (lf 112163071557696) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 107761266884616) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 1144050653250650119) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131685) (lf 819754093865517108) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1026943867054456904) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 6272631656766815633428) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 119856968712216) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959873587) (lf 8412724202890844700724) (lf 3959873587) (lf 3959873587)) (node (lf 16644833497) (lf 1026940568519524436) (lf 16644833497) (lf 16644833497)) (node (lf 3227925) (lf 7674611234566125731872) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3219847) (lf 118760544075846) (lf 1597587)) (node (lf 53328528777233) (lf 1008892084881096732) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 9150639002936354357302) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 8855473106447699329120) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 1080976069815566412) (lf 112711552835717) (lf 112711552835717)) (node (lf 8412526040113556504708) (lf 1053936877918814252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416439491) (lf 139650862661696) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833839) (lf 8191291192222633558024) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 6641602569237720039448) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 864790090139303988) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 1117021358502264904) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144050661371723958) (lf 114359142055956) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972861642219094152) (lf 9150620972045170425880) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557064724) (lf 9150639001836842729524) (lf 3557064724) (lf 3557064724)) (node (lf 14698569931) (lf 1053968763756265556) (lf 14698569931) (lf 14698569931)) (node (lf 3178785) (lf 8191264183819008819232) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 85770967351324) (lf 8191246189211708604484) (lf 11074084997)) (node (lf 123705863938201) (lf 8855419025868775440412) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042086981) (lf 9150503897146556252218) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 9150666049822886068324) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187979) (lf 15033524320) (lf 1187979) (lf 1187979)) (node (lf 1450151) (lf 1116987273641623596) (lf 1450151) (lf 1450151)) (node (lf 42336164282380) (lf 112155823800392) (lf 42336164282380) (lf 42336164282380)) (node (lf 140203773485263) (lf 7305604284502109274124) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 86321931657363) (lf 819738700702728216) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 112162266251316) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 125358016593996) (lf 1728595) (lf 1728595)) (node (lf 17114718431) (lf 91269531746326) (lf 17114718431) (lf 17114718431))) (node (node (lf 6862900449933387776138) (lf 810733700471226396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16577388695) (lf 1008906378532159542) (lf 16577388695) (lf 16577388695)) (node (lf 69825498701915) (lf 139652607492186) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 7969885242734605287460) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 918833289358835764) (lf 1368199) (lf 1368199)) (node (lf 3422855203) (lf 9371981903129110954012) (lf 3422855203) (lf 3422855203)) (node (lf 56630151028807) (lf 9150593969139103825978) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974503) (lf 7969669054559328321544) (lf 1974503) (lf 1974503))) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 8412724198492798189612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 139646433132616) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 107761535320076) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256632915856673923078) (lf 1080947480969412632) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16174686383) (lf 1144013269855010868) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 9150611993433217990732) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 91269800181786) (lf 3293449) (lf 3293449))) (node (node (lf 10805813403) (lf 9150404801462079504412) (lf 10805813403) (lf 10805813403)) (node (lf 12953510063) (lf 9371864823832450269238) (lf 12953510063) (lf 12953510063)) (node (lf 1144036915530023070) (lf 131957099724906) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162439) (lf 107763548586026) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 7674737344151785357360) (lf 1106053)) (node (lf 10671579287) (lf 1116978477548503068) (lf 10671579287) (lf 10671579287)) (node (lf 532512) (lf 8634058111277509328950) (lf 532512) (lf 532512)) (node (lf 1013431976446263456) (lf 8855491117547673960538) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 42334217707533) (lf 123151745351691) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148056227) (lf 9371765739143089799212) (lf 12148056227) (lf 12148056227)) (node (lf 396360752573218824) (lf 12885590080) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 130857656139946) (lf 118756383326216) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7674638256168252833928) (lf 6862891440528599253016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26391299309604) (lf 8486322028001467220020) (lf 26391299309604) (lf 26391299309604)) (node (lf 62127843434573) (lf 1117015860944044104) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523817079) (lf 91269397528596) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007576) (lf 1117012562409111636) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162391) (lf 107762877497376) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 1105931) (lf 118760812511306) (lf 872488965)) (node (lf 87045020344130017658339344) (lf 1080949679992766492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 864793387868880954) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 9150639026026098540640) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 1138772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10846928735012479320070) (lf 918828887621337132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 9150566950839874437184) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110620845065368920025317422) (lf 81373255860236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 8264916047727113371672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 918833285130944564) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 1144050653250650184) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121139288) (lf 7969876226739257507860) (lf 8121139288) (lf 8121139288))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517749035156) (lf 9372062981116543303732) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245001371) (lf 1080992560946430036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 8781587015776552484896) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 1026906486007955484) (lf 8781623064364780814404) (lf 13221601413)) (node (lf 123705863905425) (lf 8634085118581622439964) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 1116994970223018042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911075) (lf 9150639029324633423974) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695889) (lf 15704612970) (lf 1695889) (lf 1695889)) (node (lf 1351817) (lf 125355869110316) (lf 1351817) (lf 1351817)) (node (lf 114912724082829) (lf 1035940071326974024) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017710) (lf 87970325725196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 9150422813661565763608) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 8633995059783214399540) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 136353133035596) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 111060741341206) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 8486313007608072929308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3959832618) (lf 1080963973643829302) (lf 3959832618) (lf 3959832618)) (node (lf 12913153249393756454942) (lf 131956428636256) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 107763280150566) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760533807327459983364) (lf 1116991672963498036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235063971) (lf 9150666010240467468316) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 9371972912422530613306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040037) (lf 90169080578056) (lf 2040037) (lf 2040037))) (node (node (lf 2214731785) (lf 1080987063388209159) (lf 2214731785) (lf 2214731785)) (node (lf 129204227498147) (lf 8486529189186280128556) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 15435874376) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 118756651761676) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6715326495144419672198) (lf 112160387203096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766673) (lf 126455917625396) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 9150639015030982262860) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 111061009776666) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 9150422815860589019164) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114341535) (lf 1035927976699134006) (lf 17114341535) (lf 17114341535)) (node (lf 53332689952801) (lf 139654083887216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 118758665027626) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 108864805060676) (lf 1597573)) (node (lf 14966579351) (lf 8412634117704157593628) (lf 14966579351) (lf 14966579351)) (node (lf 12953452704) (lf 8634085132875273601078) (lf 12953452704) (lf 12953452704)) (node (lf 6778806339) (lf 9372026973210245202010) (lf 6778806339) (lf 6778806339))) (node (node (lf 81000833945388945089052676) (lf 126452897726536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148121765) (lf 9150449846254446313516) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 1116998268757901376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 85772107743256) (lf 5570207763) (lf 5570207763)) (node (lf 97318390292621) (lf 837768491569725492) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1080989262411497544) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 96766955749396) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307817394327) (lf 8265123213309972791320) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824099) (lf 8855464075059188760628) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 1053965465221333076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 118757993938976) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 810731505138958360) (lf 122059750096976) (lf 1409392645)) (node (lf 87046201075363972785569808) (lf 123155772080156) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 42336097181763) (lf 981886979388538938) (lf 42336097181763) (lf 42336097181763)) (node (lf 6778798148) (lf 9372063005305799114848) (lf 6778798148) (lf 6778798148))) (node (node (lf 139271) (lf 126452897726548) (lf 139271) (lf 139271)) (node (lf 12282355879) (lf 8855355984270085161004) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 8855464081656258527296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090831) (lf 82472767504396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29139004497941) (lf 810731500642664472) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450159) (lf 1008905279020531764) (lf 1450159) (lf 1450159)) (node (lf 132505178579089) (lf 1026932871938080844) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089087) (lf 8781587009179482718228) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 8264916049926136627228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65424633159703) (lf 9150422830154240180278) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794253) (lf 1144046255204073556) (lf 1794253) (lf 1794253)) (node (lf 3211559) (lf 96768029491236) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 1144000076588236828) (lf 8191327255104513048646) (lf 7231862348606289805445)) (node (lf 8264866511433774596240) (lf 8486529180390187106332) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125358017388738) (lf 128655343566906) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040911015) (lf 9372026982006338224234) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302663) (lf 17046790270) (lf 1302663) (lf 1302663)) (node (lf 25841543503907) (lf 136350985551916) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027432133) (lf 688200) (lf 14027432133) (lf 14027432133)) (node (lf 9372022478413690945710) (lf 7969714092754625363980) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 702645114753925252) (lf 8412580072309605793816) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11216124835161333678124) (lf 12080283700) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119860928987282) (lf 8855419052257054507084) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293443) (lf 130851950936086) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 9371756723147742019612) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550824107) (lf 112162400469046) (lf 12550824107) (lf 12550824107)) (node (lf 140202833862863) (lf 128658162139236) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326257) (lf 118758396592166) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10268778629) (lf 1008906381149601846) (lf 10268778629) (lf 10268778629)) (node (lf 12013887651) (lf 810742496564248620) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250566) (lf 9372062984415078187066) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076801099) (lf 7969741112153366380552) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436088337) (lf 1117015862219309152) (lf 5436088337) (lf 5436088337)) (node (lf 129205167055019) (lf 8634112148975479734316) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448523) (lf 17046683720) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 7674728317161321299980) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 9150503878454858579992) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16174817457) (lf 139650057355316) (lf 16174817457) (lf 16174817457)) (node (lf 53332287234073) (lf 14630469716) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 130852219371546) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 8412580074508629049372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114292399) (lf 1144014369366638646) (lf 17114292399) (lf 17114292399)) (node (lf 53332622835744) (lf 8634085152666482901082) (lf 53332622835744) (lf 53332622835744)) (node (lf 3244363) (lf 7969930282029413957674) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p38386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7048a891130c46155c1ea91f58e421c128f9c1950471462e8c58074a3e3021c08e81db037d01f62fc849500f947be31b8032a3db04940bdc06d02f547ae2708546a3d303e48b051bb842205f6036817ca14b041404680b50b86097a3e8c5cd20711f2e17587cb0fa220bc40e87d70ef60d7404e841323751e5e30690a48eff04841048767105a1e5c8d240cd819a13bc2fb877f105a1ebc401823d06ae14c28f3c61504c1479630a854aa3c71c1c34d448180e212028f0c60b23bf08542f65181a17217b23d4d1810f514776089854690031f8440051db905a1e8a8ecc08501e60c54020809ca3af046c0c18168a3ab00c423351d382e604da843c051210d474638f8704a39f0d1c36f45a18b421c128e6c50d0cc9444618a80f322210ae603382b8819b040427780cc8f0b1e1406651cb822a140407551c9822a471e28180eaa38b455405051c386da03aa8e0c36f01d51e464128790a37f1b8c29751bd8fde1d9a85fc063217d46ee0ec825ca307460c11e5143a28603328dcc337222546de3f887fd905e1ff28dac091067a03aa25dc093097546ce1bd80eaa3630f2c20844bf812612fa8d7c4910a5901f603e9167047946b601b80a0a3571dac3e650bf86c642fc88951a789d6018c21391a6a353018c8d3c48b08e51e263c480cca34b018c0c4816a89471a0425151a38ed6201a8d0c77f0199445e88b82b8a337018c8cd519f8ed61f628cec06300f9466e01d8074a333018c89c51978bee14ca8a1d143057546563cd87a6a25b0054066912d0ead464e40e87d0a26302448985191824a46328c7c0e90a954636036821f02f11f9e41587e68ff31f843fc5155a2aa03323c0c781019944be066912f037d462e8b38236a313018c077809d00ee461e3b58776a30b0cfc20642e981120ba28c1c79b0f65460641287cea2ff202c3f0877ca2fb1f4440e877aa2bf0234083832322bd1d863b0880a8f0f1e1c066517b87120eaa85ec66f0dbd1f263e490bd06b945e610c8410a2ef0e3c1ec513d820a44f23c6c78d105e1da28bac38907b145ce2a88704a2e31414075516f8a2217aa3e2c1030f89442606980d9221145b61c483a8a2d720b43e45169811203348a191128f8320ac3e051678f661dae415876aa2c3019c8b05145831208da0b8c065019a45140b8516582261854132516381ce10428a5c7cb22960d8285bc04d216d458601c80748eeb20bc3ba510fa21e0d828afc05501654576044806704e2454417587bf22b720bc3e55143a2861f028acc06722a1455e10181dd019a027c8aac77f105a1dca89fc0f3062a0d823e2c08d009602ca3b2c6a314dd1d8606687650f111d563de87c50eaa1d843b387f7227d1e0e3c180cca27f44fc03c47f390561fca8a9c7c5103a1fda8a8c271057145060909140a29f02741ae914d8eea452e41787d6a293024c8a3c4ff01d545068a080cc8f3720ac3cd51458f36450e4158782a2831e1432c81688fbb1d843ee513f800a11ca89ec08d03ee442289dc82d0f2d449e0329126a27301d4886c0cd221a1d9a89bc8250f5144d61048168a26720b43de47a5905e1e92898c27306151fbe41687eea25f1e94896c82f0f0144ae20e840ca2531ebc11c41d3811e074a893c1210eb703343c1875b0f3605aa3cec79d104a1f0a892c797105a1d9a891c237029244863d8911f905e1e3288ac091222944763b087c4a2371874341511981fe08da88bc7c5019a1d843c35115868a0c1a0ebc08f03ad444e13882b683af04b40eb511186ba443e06687d5221b20b43bf510b85aa107a884c0530165441e38b8744a20b1c743a25103854e0eca880c08f03ad102e38b87348813102c0728408a1ff039c206427d8afa1cca13dc27b04fa1c4a87ec5250bf543ee12a90f986fa107a87bc7190e6543d60db81e2a1e71c5c3a350f1869e1052877c11304c543b61c883b4a1d7088420690e981d217b2873c7270e79439613b8032a1c71c7c3a350e182ae437e1c983b4a1bb08c420b50db8e264366016802f0c75435e1408347060943561a28302a1a70d0c182454d8aa2156422a80150fc620b43a945438a86035c2a650d18e3e0f02867c01b005e1182866cf01062a4052865c3e52193024413983450609431e2e1821304bd43161d8812902b942162189084a187024c2838431097d43061b090bf8f7a42f641687d4a177034c06b85e6a173035c073825e88f301c423c50b780d6042c0d18082a16b1fd432cc8250f3911ee23d86590cc21c4a859c393076542c606e80e3006509de13a82770e2542be038850708f142b639185e4a12f01ac0899096a157042c108819d04b942a628880eaa14f04ac2af50a58a06428e10a85e6a14313ac298509f805e10b4217816507621c4a84ec10b0422067412f509b8216426603590978352020a84ac1a50b31205e4168816a127065c133c12502bd098613380d304c14246391873ca11f1834846c5030a95422e07282628533054414c8032a10b024c28384b68bd3024c21590848bcb17a407385e4a11314042a5508780d6043c041508589a613fc25b50838a0211e2840c49d0b4541fe13c8302a0fb1274343507b893a16a283cc13503a141de6eb85731b111cde38d8736a0eb1cdc37e83a8a0e70d5c3765071871e0f5a837c27906860b12836cc830afa328a835c357062d41a629085251ac9) (ReplayFast.packedGroup 6 0x497e2809246a427484c3b3525d8992027a92dc0fd03ba49661889206a4af170c23052558ece44ec91652538bf208e2928c16b0cb21d72927c5010a8949361c483d6a09304240fe84e3016911be07e810904e2019c198808905d6209c8a587cd22b61934370876b0f0201d48ce84e9007a11bc2a384e108fe4122925c03d00e914763b3876d0ede208490287b50fba104c28e407d80fa1254209919d249348143b35247885211e282cc20301fa09c4033833101120bac41392450f9a456c326876b0f024674274846f08fe4162922c33101120bac8a587cd22b61dac3c0851b2339490e4109128a4470d3436e46a982a60a5c01946238f9603f47ed82710c4648bc0c092230d511f462b2814a8d5303f4101827100ce0cc4044882705d6452c3e687cf22b61f0489b87b50f023cb415b91130d52076c08e83bd07a640ec11c81c108121d3c3e852418f3605aa910c2210bcd480691b8406a2fb1e443ae50a5a2fa02723e5cfdb04e2022491080f9214a480485292211fb61f2c0899240a47f48143b3923ea48303e41388331206a3bcc188803705d6452c3e691930ed61dec03c8521105148fe03a80371de54816138913322d60adc17783bd07a6101a3e5d0a5244203e47ed827106621f2c0c08ef323570c4401b91aa8f9709c41098ef301f20cc40448311006e1f2a8d7c21d02f942968528f9a8f5306fc3d482eea14b48847ed91af0302084c07c92051f8601540fd90a4a47b09dc15752338ed601e290bc429090146be10980f904e20cc48d79233227a07dc0d2830d242e0bac20987cd0ed6467491dc105206e48c424a9034a46748ec02a920d020a09c41988f2d023a47a401c87670ed245ac88f82eb05de0c3405981d9244946be109923b00aa48341388331235e429479681d9246548ee7e1920d81f20cc4187920ca47309942e2825ca46704748f480390ece1da48b5911f05de48968b68148a4433f6c9129233244148969128f9aa46f0d343a85225a44a48dc7495205882e481291bc105030248be0258082a44b48949179232a46b108c239523381e63bca917d2251f3648bc74952318c26098a917d0b7245e0c340fd87c4a45f3f6c138833105d61f343cd80c1245e06747968f57023a05aa917c04b01da020a900cedb06224802916c209245704840b552219de60c44910514b8662452c17546238096040c04484130c460c343e285c7016d48969128e929007200c29652298e9e0d342075225a44a488e1879222a44f00b409783b5055d1e768a8879d226948969108fdaa4470b5c7e1522184e20224900521f8c92119290ec12104061ddc3b987790f36476c3da8169037e08dc1de83d32437104c203451d847a14741b152198ed6467290bc33101120d7431187d9000648563b58074a42744ec41652118212138405b520f88521192906c26d007646ae17591ab00e9482e2e685a2a29f0c441988089229e000c3115209808209b4903c09d22fa0baa902c089061e09b431152038226097a900c4170c4510be217842d0e2547fe03a9125226947f62e18262a3f70e1c1d447bb85221eec3e651f9866647de0798041062a453a8f8c1130a89475e29084caa39704940bc51c58aa246e62238566a35f014c0fb90a4a35b02dc2e380b2a3530c3426080b6a2a70aec8a98472819b0404066407d80c601f2311c3310c45453e042914ea223021488851a5810a471288bc067222d450e0339142a2af03c48ab454d8aae153223dc07108f5427e02d909ea17f0ccc85f475580d21d5214cc1590531468607d91aea32f13bc8cb44a38116128a8c4c0852311431e2e390c6a0db41b4656515d840a475a417c071239520b610291a4905713b48d44829810a46b2413c33722b901e6031807880eb018c03a407b80c601ea03bc06300ed06fe04381be856f019c15b40a1810a0282052c08501490bae04482ea8383021c0e0447380d211ca04ec0850139128604584a088e301a4238447780d211da23ac06908e90aee03382ba82d701940b5416d80ca05b20b7c06502dd05a60328168893f022c24f409f810a027a051c0850145209629184ca85df022417742ed81120bb20e1c08703851d664158758902320ac40847bb90561eea3c7c82b0f1d208641691a08ea720b43a9481f905a20823fdc82d0ff51f863f08828903b1f8440f48158fc22052405c7e110151fb63f087ec9027207441347e5904a204a3dac8250f691d5e41787568f7320bc3f24763905e1ee200ac76300291d7e3af80148ebb1d7400a47598eb200523abc75700291d4e3a98014a31703dc031918aa2c30d1435e83ed0615454603391b8a26b04840329134a227080c8f850d78122435a869c09121a5435604890d4a18b0164862508380e2420a857c10f2111423e089908e896f024c25b40bb811a02ea05bc08d016d12e604984b8897b024c25e42c580de0b12185c09106150c0e0488302860b0244182430781220c1a83fc09120fd0c26048830882ef01b40bb417f80da05fa041c06b010502d604680b48167023405940b9811a02e20bcc06d02f141e6047907883a3023c0e841cf811e073a0eac08f03a911f6038847c88ff01c423f506f886242ba3e4c05121351ef6037906e8f470d348b846238f920baa1eac0fd040609c4043833300ce04740c781db007245843b3882d0ea61e8c3de801523e2)) (q (ReplayFast.packedGroup 6 0xcc4136830f05d54be63718362a5ef085c096817ea5b7141c96d52f584320f8c1a28406a5e70f8c86a52f1867e1042977c61b0e094bb630d8640a5d70dc420f52e982ae0ed2973c29f07654b9639a8c7882cf049c0e7416182ce006c0b052e38d461d12970c345081d4b7e28886dca5bb04242a452db88621202234c5710ad9117e22f801f08d14b6629286eca5af10ac23052d58e1e192a969c5cf0bf94b461c983e4a59f0a9c1db52cd8ae61cca965c2a707754b261c383c2a58f0e441db52c585f20f92961c6a30d0d4b063158694a57f0e141d552bd8b9e169a95dc7170e654ae61bf841ea56f0d1420652b58ad24ace37d8732a56308cc30052af8df218fa316c62f0c5a00ca8d9c36b23654ab636380eaa55705140f352a985f21a5a953c3790ded4a961c483dca54709cc18252a18116022494d529f8e2a1cca94ec5230999079611881e4a537187434452998aa216a28bcc34507c645e2005c0670fee1fcc88e878300160ae294bc08b09ee208294ac08d020a03aa949c05701694a462e184baa51f1dd43f84eed81f603bc07c8eeca51b11cc8de8078a38f085408991c6a51300fc03280f12502457489d8772a503078404e52798c621a5293bc0f3098e010c050526b807a121c2399019a37a01da80ad0152032124c8085015890e123480a52498b7a170c0e8801b016948fe02580b4a40b0d0437985050db146ae10b812d039d459e04e91670471452e0998393039d42ae07c833704e246aa796c0f50086132405041b9861e09b48a540cda4ee42aa03ec07d250206e40c08f2d019a481291dc21d02f147be31c91eea473166c2f352318a0617b2902cf9b03123d5a796cf2d031e3e6a03ec07d037204440c0841d042648e23d4c72b0ea110d6109825c864710d42198712837306e47f941f789c607ec05a41b99eee06e494080ef1de606e494080f7018603b47ed807d0f523e6c19f841d042644f40fb920504ba0c8c7e18767034a00ec91d807a8f5306e49408fdb00fa03dc7cd80fb1e5a40d419f8213011a20bc061841d240a1d9c01c807b023a09c4060923103b249e43d48f5707a640ac2038487079e0f2491f9020a463084c20e80ed246148fe02b84e1085e11827d7c01b02f13ea628084809e971b143a84edb8aa2168a0dcc1b91fe5155e1c883b283733f6c03e92811eee155c105820304020cfc19b82710112019c7a5923f1db63ebc01b80750ece44cc8b5915122b20bbc1de864d07a606e420887530e9e10847d886530f0e3ea291fcf4b0aae080419f8337083a48fa7a5c557249249ac083808d0416080c0658201067e0cdc7a58faf00da4a2c31191c90a1a3ec47d68fa90ca6122c3aa9158a493080c100833f066e466c3b39205083a3e6a82cc4f109da40ec815865d0901155e2ab924920b14a1e2778820a0b30d3c7798f9b082a4162924c557067e0cdc20e8213247d155e9248337250e1d9c138916b05d60c3417783d30eda1ed48999151077a3e6c94485571e594a2619f810700a602cc0ec823708264a24203528b80da0874075528983fa4422943d19b05aa3f0a924c33f066e10741099249233649ae9358fc2a50b00dc24884c900ee4a0e8c3809ea417087c0bb4557866e09c40448067023a00e40ed80750ece1db48ed87530f6a070411c855724154a0693e807ca4ff1b3c3a8527d85b23a4a894d13b225149ee35e86989e97080c1048f4aa4f3084c20e833f066e09c410481210f520f4c20383bd0f3949de1b887c4a4eb186c321527381de00dc03a527186721e0a937c0e90a8949b61108406a417018c9058820a4d707ec8af5269881e499e1cc83e4a4cb0fac07551c9867e08848e452638442188a92dc15f02ce04a41d9524b8dba1b6c922c6310d3548ae2118470a00f1afc075407d80fa401a906c12502fd1e8e10e806d0f45481e0bc9193805e11e28c6c239013e459e3ba87b080fb01f47f950a9885e119282cc03703ba462a3e7c51124551f2e1e783c90e251e1e28684808c470d3485445178a1a11fa237c62b0d350f5604e814901471e3c3bb407d9eee0f540c08fdb04e20ccc03e831105d6464c3bd80f30112019c3e5820303ba496c3c392070146010c7499021210e40d428b914a87ab3ddc7ed8271066601f418882eb23261dec3e787b501e6022403387cb0406077411c8787240e028c2f884e9098214547499035021e151203ecf771de61f2c7ed86231d2601f40c0818f03123cb47ab80cd843a472a03ec20307aa11bc07e83331eae087409280cd01aa042481a807d206e066c0bc40cd80a609c41998067019a412481a40cd824a014c07e8089248a0c3405980b703b21304066903920b240dc0cd918ca0b312542fc919d0a3b459c11c446f87aa014c906820301fa3f0c23780d501a6042481a851d00ea467401e848b204240ac3bfc649241d147607e80890666019c28e446f87aa014c10180fd20b211bc18680b709c21dfc9259020a0b3080c07e80890666019c81a9059061a02dc260877f019a01d48ce9039007a122c810902b245f10a4286847887ab0f5479646238206012c3118181010548ae3a792228c47188c91786231fb61f2c915830d03fa1f12311c1030c4548be081922f03323d5a915c203066609c417587cd0f3648aa930d1db038148261899208a40f00dc0779206a4b303f40f0803f24b1) (q (ReplayFast.packedGroup 6 0x1c8c9f480e301be179c0688025002e19e42a5888b111b19dc232488b80d63a54038902d2046121c44686770b7e222a9f4c751207e4f9e07180d127594f963b687f5091611c4002807680170ccc00553e38666445a3aac75505714f8610b93df834205e29eec423090a11c29edc26b27b30cec15c52338a5a48cc40353d78096040c04153d589d6130c24f84550fce1ffa9e9c50f09014f46318869ca3630d248d853cf81ae03543a786dea79b136c9e5c42b096d4f26020833904da0c4c3ac87cd05d54f1e19a80f30f054f162da9100a78710e438953c181a2033c215805b0065065e0cb8178a77f16dc84247e1826205fa1acc65301161a0413891170572209c3e383590fc21ada9ddc7130a161a3421c84b8a7734ee42de8dcaa7731c646f4871b18161bf437d83fd18c24eec2e5874f277218c41eb85a305ba126434e53b9a77231829ddc7150ea21a7c3648def27761be442053b99bde42046aa93b907b14ef62e281d0a777170c6aa53b9836e4ede2e38a46928b06dc9b9487190e2251449281431461251609f8145130921c64a289d502822d92425c8711096050c4274871828204fc43853b3836e16929d7c09b03d14eae36193a58e521d429d1c6ff0c854e6e22693958c3a18fa9b3c6fb0ad14bbe224863ea3c7084c9874eff91c61bfc34145638dfe158c32148eb8c3618fa474c09b09a1238e2e785a291bf1a8446bc6210d05229e0588328914b015c05d4893812602449224881869e1b9a43ed0291d36121c81948699cfa3f5c2438fd890c73f4c7ed86811fc5215642a859c90c3023404882a906552156046809106e20a7c1924657853e0eea2cec8810b3a195c43185c510aa171443481b710fa1cf4430889305c6235a449c091011e3dc243ec027003216340af861126cd21a62de88ca90c3024c04891e28caf16742e293a310d621742e1808d011e22cc04d85bd11e206dc765459da7461674435887d071e231432b88691126229c484890d11fe0374067854b0122218429288a491531c843108704914f024c048869b0c3218c43828721120d224e9d1859d0cae21ac43e85bf0b8e23c442e81b727364e5448448698aa216fc4784867871e4d3232bd3a30b3a195a432c3151dcd21861718ff48caf22cc46288ff01ba033c0158019274a22922cec59d0cae233c45b886510c215442e088ca90cb036c06c856f0e7a1c8c2084861811a023c2fe822303fe04e42b4465790aa167432b80dd01b2023c46585e72765195e046802b0032218c45b88930b7e229c04d844708c23bba2cec0dd019e023401580190b3a170443188cf10aa22dc2df84610a8a229c449809b088e147c77f459da76e167432b88cb2756024c047809100fa167c0468ecb0b9600ac00c8863119e215446b809b0b9e11bc45388df08ca1d449d784e68caf232c4318091011e0b8c42a81b71ee116769d5887d01ba033c04885c70b3a19e42a4865710c2219447188eb11520b8c2918ff490c303740678549012623a4433886910c2148c24e903491d30e3c049809105c63fcc171859f07b9195e0498091011e23a403e859f22ed16769d5887d01260244047867d08de1a6434d807d0cae167246ac5210dc916761c788cb11aa23442ce872125dd4ede39188cb119e173c46f53b5884e44b29d9c1b71ef94ec629286e4a75f037406793ad8dde152a9d5c0db005219c416253a98a4617ea9d3c09b05c63b9a9d2c54508c2147c2239022a7474e3443e53a184b206b29cfc259083d4e76227863ea7370e3c9b95399889e159a9cbc69f0e894e5606d80d926de10429c9cf0b1e0e077475b539182860eaa9c7c13910a14e3638d8734a7170234048837906514e261c383aaa70f0a348b64eb59e12077475a48738b7a097a428c5732569210624e8682907f15d49ab483d907a214441f8145108121460a0813f10e520f641e884d028621429c2c14507554e0e30e82e327031274344537f8aa215d40a18568a6fb02340138019011e058c0ff537b850a45b29bcc08d01220ca29bbc08d01220caa9bac6570e254dce17183dca6e30e3c9b1536f8126024493d536d8c3a19029b5c29f06554da62a885cf21014d9e046808f1ed23b2c0f08f06a6cb0b4c20f475384e21d4a9b1c1b707b14d862e785a4a6bf00dc03b918710514d7601380d902fd4d6e2b98736a6b315cc9abc5510ad14d5635e86f6a6a73cc47bd81df1ded44968928168a6a3015c05b534f8d5a44129a6c2e307ad09fe13f82810e254d2e033826b0ea54d263298476a68f022c27a8820a68b05641dd5343820e0c7c05b534184320f8c0e7533f8cfa0c1299ec1112677084c075533982224cde10a80eaa66b4094248903ca6673cbc2488f28a663143c23f532f867a0c74996c27306054cae0278082a653113432253278aa21692992c61d0c8522b602e90a891374c3c075808f07c9222e44d888b089a22b244dc44f088e226a991c3570829406680c8470a6430c3c17441b98d0206e298fc037263b131404f531b8b3e127a98cc68109414c5e1048121037d4c5619f8406a62748543bb5311a30e02723e8c0470fa14c3e048834501d54c3634b90c2a61703e403a53098aca1612983c4930aca01dc3c6814a8eb701943ad5195841206fc8ca816aa60b0174019530384da0c4c17453018c664bfe3968712a5fb0ddc0558328a5f7) (ReplayFast.packedGroup 6 0x22be2f888ae9dfb08148c5484f909e508a767c22506b9215e00581d910ae07840388ef101be00840e880d1002e16fc05a485783b601c47ba451d840a1472427c84f040a01b403882071ec6080c7a3860501c60344a0f8544909f50c4005818f01ee00e407180df01a201c401094130a8a152c26094210b8e16fc26f81d11d9e213c77e844d0cea215a77ec0e101be01c40368efd1ec23e0490e88e0a843038c06884e30a89504ea18800b031e03dc01c9413242a1ecaa09c5f12862002c0c780f70472037c0ec802100e2002ca098ecf0b7a0742a09c1d901a2005c9f5c5c3016922be2fb88ae91c307844705049811209c43ab48e181e2027a466c5c70a8920e601f81df029520de3c787a68f1307848c640a3807e03c4051400b81c620dc06888390a96002c47088cd00e201bc036806b00c2005c7348e911cfa39ac74784f9041a108c9f386f510fa3a1432984770ff21e248248e649073002c470807100d63a4474784831d291e26042833301e61e2241bc00b11c25084038806b1d223a3c241860f1d29176e03580711d2213e407180e10ff2207423b85db0c9a194c39f8e9b0dde1b72005c07100de002c7ec9421285a183ca168837001650840388f2b1f32069444f483781c650b4068854b0dc2151441b803d001623340388061044603dc10393eb27ce1bd403a903328261d9c27e833b10722082a16c8370922002ca11c071205914760c4851d00e9236e18a80a0906f002c4708071203d002e00585c3106d002e005848b090e23840c0807100da4fe47a9889f2845002e2458487119a13e4470942101c60344038806f00d60184a22820d27f23f5c46d854b27ce1bd443e90030ca603e4005942c91b715bc421858d0e72236aa23c5d7103a1e82a22c06d1ea520de245848711c2508407180d100e201b49fc8f53106e15140c494438c2a3e5a41bc48b090e238446680e301a201c4037806d27f23d4c7eb8547106e1bd480147618ec214c2a20c26b056d50ce3539104a853137c2a254279cd250a479554178f4220742ed48e1a84223340388025002e11842e184df0b7e1364a0b944128663cac816902b1eea509c2cf81a511c217dc7cc544180d6009400b84610b7e505c26c84df0b863a547348e931ce2509c2cf81a511c217dc73a5433804a005c23085bf282e136426f88cd091640d47bc859f118d508607180d1004a005c82794332882137ca10544180e201aca1fd43d1d22124c80f543d891a12147475433a09e01c40358e97205e50cca1dc487204950d61188600906f13e4030820d106e50b607c833310421d6c3b3800100e9413e0389435209e123482ac48b2079413e8178ea3892a40b2466c8cd285a3a8c827848b090e123492b90550c0a4142a1cc271222d50de14683aea09f2334a168ea300e2413ca1b8493092a495c825543780e2416c248925720995086a108546a09f3a8c466942d0c0a01c482f8493092a413ca19905c9d4750b4466807100d63a8ca1b8ea71d4a123c92b8e9ca86f01aca1b8ead0906495c750543780d6122424292571d3d509e0128017284d495e012801724ad50d6038806b1d223a5c2448e949d472334a16860500e201ac7588ea9091212147578ea32867009400b84df08c150b6a16806b1d32180c466543180d601c4748542d919a180ca16542f9f3a122c7cc5427a84e1182a16c0712062122c307903ea85715dc39c541d8dfa0eaa466d41d119950a62458f2e877f0efc39948f3887a1864323863f11e550762f8941ca84f008400b85c702bd455e0439156a83b22bc445941d0bf550967a9942383123e5aa09c4c100e201bc0368061090e00f47ec8f551f32401419d80f7040a01d43b387690ede4a5c3ba87dd20560d8c26b8231013e3bc29fcd02d243f121c811400d804a005c90f400b8016003423b4f6ba626027a457c88b0a4a147c48594130b1e22ba051c1e101453b3e7678f6b03be3b62767c1e103b63b3a457c491092a038c06f807127f241342f385bf004a005c45794218cea118aa0fc5bf282d504e4459413283b15f446d5413921601ac038888b0b1e3a9a485c52511161224a0987391215506e13593e2a827222ca09806b0906122c244858f1d415066213849ea24f0824893541781be00842e381d0a82b15442b35413804a005ca08c67508c9503e1468644a81b037c068818104ca4fba051c09f0146052a41ac06b010a022c41a8e6509b63a4aa00c8370eb5223619d83331d361bc4742488b91162244038806b004a005ca008e91111a4ff2a00c06b004a005c24584832801502e9fe8e90a51b004c001928ca8130e1c4545407807a01dc22b87b90ed150161bc841ea80716fc2f35401911a3a3a9ffc06b1d1d4fbe036806b27dd4ff62458491203d4fee947809ea7f301c40358eb10916417a935c42324d54fde38e93f58d4e1d0a9f9ce97031639aa9f7c90327de39a4036806b27e3060c73553ef80da240c0358e749207240c0c4818f1e05240e78581851e9122fe0c28f58913f034407190c70a89222e44580e301be01bc2f68fe11116227c06f80e30bda01c481f93e72062194c823489f9116038c06f85ed01c603440128017207e152c3368673113e22fc4818465089a409a3c6c78d00e94fb62e38460a7d701c4036806b1eaa3a440c48f98a7d30aa496ad2d5076521162fd88449117)))) (q (q (ReplayFast.packedGroup 6 0x222e275888a9087086c421406184360182470c03f11c1065e1088196a36308748d853e1825a4f82914c221245107de08281f6a2bb01948ae482981de20a247dc21b11f54fe60ab90eca1af1a3c86b507f868641fa9a5d34b27ce02da9f7c055055d4f9e00e801f27b30c1407484b88eab194c3aa53c58dfe16a29a5c0d501ae0c1401884b8a6930d1c075533f8c421a22988c28d06314c2e07c8754a51b1c441e8525782fa48340d9523f821202e290ec50b068e1a4436c4755a51a1d52909c51104421d3c2f551fd80b20592869c44f2649413e22788e8a093247448d857712553e064818e969ec3240c7358903031639d26b9d2ed0c8218746b94f479d0234ac3508d309d031a9c3518d2492172d046728145141d24066d9844f1ae9211601b884491f704d49e2462380d6040c31148f583424f5a479c103247d22fe02681250332057a44fc9bb1382113c4de488d8c6a00ca445c4250986127a43fc3e5082121ce32e93d2909709e4869484581de4c4403a47a9881a1ea420348438a1216dc2f548358c6e12ac34a483183de21cc0e8481f80724c2a36bc21d081d1b5636a80e90dad1e2617c83268d6f123c264804301ea13b421193dd0fe21fcc3dc880708aa15d429645db80a2020a28ec01f08f10efe38c873485670e1c38240e18ca64f6206fc1e11e8d03460f680b480e300fc3c4406f8f7e0ada030c5b703a10036102800c8047183c2a240178abe1c4a006c0fd0eb5002e005806b0046003400b8185030e3a5a00bc00d0a3a01b40358e6b091a3d6a006c00b0272008c9f7806b0a3a01b40068e6b090e122c7a98061117d00360058023030a0034035800b0272008c9f781810a3a4ffc2418e950c2a227a006c023001604e40069257281900360128017001a01bc230400d8046002c09c93ef001a094c09c83bb109501be011800b02724fbc0c080df01a2171c12f406181c603447c040238a3a002c036806b0d6e39ac08d80231d2a13b4038820d077e3a14070881f0bb601ac35b800b00da39ac08d80231d2a14742418e8f05661e640378e7d00c2003473b826b0eae109c26c8e92903f01ac35b80231d2a147424191fd1d1d176e35b806b0a3a008c74a84831d1e20d426091fc877f01ac0368e6b00de39f41998101280101c640f86b700d614740118e95209e15bc0378e7d00e201b474c860b1216222c47d83bf10fe43cc480874f0e9a3a6c1e886530e1e199447a43bf911623ec035806d1cd601bc1df8e7c8567207c35b806b0a3a008c74a84831d1e413c005806d1cd6046c0378e7d00e23fbc74c860b1216222c47d90f312021d3c3a68e9b0ca623d4479866481c3011416a8e76804701ac03686b71cd601bc73e851d001604e4070943d1d1e3a5c21180230f4219643fc82b3035639d44188205108617c430485db1d31210e035806d1cd6081428e806f1cfa038c068807100c2152c9f3888d0dea21f474284fb01fa1e12159c51d00d63a3c211943d1d2e01bc73e80710c2a4f9c43e84fb2691008e03586b70a3a0384a1e8e9701c6034415986150a8a01ac35b84e31cca135401142b380d61adc005806d1cd6046c73a820502d5008e28e806b0d6e3a4c279808b0982002c0708e8f008e108ca1e8e9700da39ac08d806f1cfa038c06880610566008c73a86150a96223437a941f1d0a39c407982090f01038626f884280470214037806b1cfa038403080230ffa1dd43ab9049094209ac740867d1cee0c14186831d014203cc74242b3807e021408d820511c203c43bb87730f361d6441082b302d1210e005813901c60344036806b0a8a207c30a921c903f01ac036800b027206ac42146b78d6e03dc07c80ef0a3a122c40f90091dd63d847c9481f8d6e03dc077851d090e123407180d1103e1bd42a3854b108a1384a219024908b3b5c30a8ef6903f1adc077851d091601c49fc8ef5004a005c27284608d6f002c01c80750d6e207c4228025002e1364230484580161474245806d1eb2046c0378fdd0ece00e481a808b084e4d2c0068fc4903f1adc40f80e301a221147c0c61528512116035800b027201b490e481f8ece44ec3b4800b00721474246813900de01b40358061035620c490988451f3e3d6c7ef8f8122ba081408d903709e6109c40f5213801601b43b3913b0a3a122c7ce8f5922b30814427c11b02d5207e40f8756908b01ac005813900da06ac3b487750a3a122c01c848d01c603443078545098213848ac884f0b9621128accf4911c23afa427c00b0ece44ec08d884f1f423fbe106816a909f002c08d9212903f0acc41046b78ece44ec28e848b090e1234005806d204a408c7a9811b0d6e18544168f968d6f1474243806f1fae122c811876f0fba1d9c40f913301c60384068807100d6008c2a593e70dc21bd443e900309f6194c19a836122b21adc186933f1fdd147600580e301a201c4037806d286214747ec8f55030a504ca1093fd205a18542a2854b27ce1b8437a9033200a0cd407c91e90ede1f741b18413109d508628e94130c22504c012801708ca19dc2c75413a862002c03680711eaa06140358139243b06bc42151fd804a005c2304f81804a005c7b1c4d308c13d86068801703ed3d1e18a809c915f08340b4485786ae106a427c0df01a2171c8fe451d80e23e6442b943101ee002c01c807100da213c457851d1ea9) (q (ReplayFast.packedGroup 6 0x361264dcd2d0b860b7424c94551936517c34386890d421be433592cd14a9517e7918a58a8af1c0c2b454559a5a0b7424c8c9b14ee1a1c350866b14d9326e24c82dd1a5a326c0a286890c321bfc3809451875a15ac142843d0c95513e089854a993734b416e8499289e326c5b586870d4219ac5b34c9b8b86326c38a92cd16e5513e34486210cd62ea2696cd870b8634b45398f2314ad34b62e18b791be205141fe8d2d2712307a696cd2d0aa251aa64dc7510a16487425f8629086e326aa18c3fd271230ba48cc32105ea16fc16e8499123251d46f88fb9881637ca7dad29b2586299a7a1c6890dfe15a248cc5c312313cfe94d86891a262992791c5730e71385ea0e87349a5b38649ad8c169a271be4966491985ba12641f68d131a5a385c48c945d253643745184e179a5a344c1fe82dd093251bc37f86889a5b344c16e849922c1344e1f6947107da344c285874b097e10dc21c8c9a9a271d4438a8c9d993a375265fc61b056532769669468973f4d6c58c4a71828a29a24aec23103d10c865cf850b09fe039c06b85bf06420bd424c85c309b23cfc33b82dd12ba5154a2f929b197e513c7288a6714e2348a4aec2631be625746db8d9f1b2628d464e85cf04623ed47dc86e30831257616e8f231be6098c4ae8d131c4a295c6ff844d198f0514659c5510ad525764ae8f43239e32cc6838a71846215c4a25495d94e2331c7248d2d12ba385a791d4311e823c8c5d84f3f89ba16fc17a94511e7d385699f8e14a8a30dc4a284f3f86420b7424c94751e7d513e961929b239e382a5d3d44f174e1a1aa27d4571769419e2a8861b20a70e1c8fa4f3f8ce23cfa7a1ca4d14c2284c2e78525089a414a79fc4990642170c79c8f3f1c5a38946cf8a571bfe38e430d871d028a15443828387183e15a42b790e69e7f0c8426e8371065a107c1428223293e361ca3992d31b913ceea4b8db69e732e4c5d88b691e47473c5c34b9f8b7e0bd42e184dd09aa12fc017801f02ca10ac190942105ba126433b8671173e419c791834f1e72344c7168e251b3e295c71c8e35089a1a9c0a28f3a9e73513ca108f3e9e47126416e8321284212fc017801f02ca19dc3388b9f065a0a1416b8f22973f2e7ca40945f253651549618e0b1c86298c2e786ad028a3d0a791c4bf005e007c0b2842b064250848619067293e52647918f38a933344c806ce252652367a791cf2329320514530932914253ce67248d2d1b6e385c8068f38a93f36ec69893291c9952763898727081d3c8e791949b9e6a1b8c797549999d236bc353887ca92f1a9c6d7500d94e205146db4f93a0123e4c2fb900c9a4f1a8c3568d269c5f1a8c3568e2ea92b1a8c3568db0a887173c6bf4f27828a050c4964f258aea510a5d3c6a30d5a2e9a791cf211e4e3c9479184831d01419e5d68bb1174a2e1c5c98b450d4e173c292906686431c8c3a8850b097e10dc21c832085eb0bd429b850b29270dd437b53358afa337a8e7c55111c541b685387129f4f1c8c7a5495d8b9e08c42268fa685eb0dd417a43218e46326a17ac5bf097e007c33c802f02ca0bd44ae92910642098426a906d0dee0b5c33791cf0b1e06bc1fe817e99370f7c3894321864212fc01282f10126326c075906d89aa1bdc3378401239d326e29f82d7022d257626e832c9233246464e4959a66a3a5a48cd29b19350d0e0d5859720da3e044ac89190686257279cc5cf089a3ce28b0d29b16e90bd617a8379292212fc21b843909aa1bdc1ef91610e26196c8e754918a6e523e28586f698e34a6c3438c730d4231c2a46c5730ad9522e92b81b0a9130ddc196548781ca0992a42c6a11b69520e16e84990d3e1a1aa40d29b1ca2391c3508686a8ff09cc3254b9fa5362e7c343547d86e20cb2a3dc57325753a067408d2c9e7f29146f78dd51be6379c67c81450d4e149479f5479828a2142a3bc40b1b7151d694d8de125863792a39c57119f151c66cf8a3521ba3272a37d29b28de51742b9946b0e6e27aaa37cc2914ca51b60a29388a8d715cc0a28568a8d3332486e8a72973f2e8c3518b9e88bb1174155864aa8cf051434494658e020eaaa31ca77028a36f2a30c20f01d5517e94d8e27258638aaa2ed29b0d12366c529870127093d867b089909247050c0a28922a8b705141d754598546192aa2bc8df17551a2e35686210d15515694d8dad258636a2a29c5710ae6285a661c5710ae6348265fd29b19864b0c65f545185460cb24afc22b12bd513e67492d91b6d5136118944b8a4a180279ec23103c50d0e0a28f3c84f309e41a1830aa89308c466554458ae215cc67e54438ae225a2a1ec20f04c550c65c7929b17253d065b2929b16d13cf67868f3d0bee3d02a16c7030755508e95d8a74a8430d1c36d43dd8d121c0430e83dd1649507e39b8b1ca82715c42b98b48a81b2edc5d992c3175d48ce07d923286b30cc41ac53c9810a4f228b3c0f122cd500610f817e8d530a943545227824a489a06fc0fd01bd01c60788070a7cb03ec9f253d5884a4f529e3c085278d4ffe22488eaa5f3040497c51f381ee47ca92cc33124b1453e079914ea17f03e485f4623811a188a418c20f106120e608e883891b7010446d4eff8d463bfa92ec0f524b94cf619f933ca32b04848ca52498b8a4922940c03f25014a1607a9284a32f03fc8cb44a389ee128a8c4c0372311) (ReplayFast.packedGroup 6 0x43745b1422590a2361c2e08851145616fc2e0885114e2319c5a88225193e22e42de8da0844b325c2de85c10dc212646c98224917308c4a28841b070a0d3c9e283a8844b08941c283a9050a43c41934225861a1054a2884171b4622e445d945d1b3643cc112822d0662446c27e910e96a32cbc86e85bd16c527f61ba832690a317046b183fd0b7a21444fe8b51028a29cc4f6945f0e6d2e7e1a7832696a350c4599d45f256927f65cf8bae90a317046b185bd07da4eac4288b33140627f45a88a00966716fc53885c11ac616f442883fd2756364c59993bb14ca289ca2ac61d27394eee20a834f064e0a141d49075070e15cc4f44b33a7762772428cd6314e216fc4284b31966a2cc45998b518ae643da428c3ed07fa4eac24c8d9316a205144289459285b4e246114851828a2144a164b51a8aa2d442b98b178e6e43dc58b4d638b7a16fc2e08a7118ce364c6b14c6786f24b34193832900aa02d406a810918cd364e1ba8d92a8a308c41f281b528a207926b1ca710b7e170424c946b28de389452b8d63172651ce2279471828a3ee2a37ca3f285b2d440a283af07560a141c2832b07ca02540da92aa96a32e3ca168b50a8d751ac7918df0a8d729c42df85c109323c8ca2c8a65285a289aa2cd459198250b464a5459846251540a281e928a30254a288328a8ab2e845ad942d889e133ca169324a8a30d3c20c542d850a02541955423a1a60dd49e2c285064d4eee1df89d6973f2e7c5c94a718cea29c2972c28507514b3627f948e9e871a2499f86f91b4a19b439a8daa94e30b742df85c109323d0c1fe92cd27564b949dd929b14e236e41df8dae94e34a6c5388a7328da30ba538d3ab1e724a6c95a83bf14e14eee9d592e51bbe4eec99f8da4a7774cfc52f946d18494b9670a90bd25360efc5d252cd8e461d441ef85af277542f65ce933f17353ee6a16856a9f6b35dc2b98d629e870b7424c8f431b064a6c6c34f439f6a0b742df85c109323ee42de8f430cda42f494d92c3a8e6375285ecddd267e377a7a1c2dd1e864a6c522929b028a49a46a94f439bbe0b7452081451e853ee67da82dd0b7e170424c8fb9253642f46f88f398b7a3ce285ed29b217a051495a8d7724d3113c2b650bda84629ca7dccfb50b8212642de8ddf05ba3ee479c8de29f730b7479f8fb91bc53cfe79f8a529f73051495a4fb585ba12648b08b789e7315cc6ea929b1ba138565d0929b175d364e151832698d710aca2c427d84fa13746354d1383a249a264dc69f223531de1f28c7184320742635c375065131a604a81e498cf42f49534c5f810e02149554a6b81a629aa62cc6650cf5269611882291349257e4af89fe94df039c2074a6b83a2035c01784be949b15f495d427d8b8e09f248cc3450f530864206468b805e007c0b140e38ae63742012c02501c51a1e94d8e5287bb06d494c432186ea0cb217ac71f0e89090612080ea81c7038c25f427d8b7e09f416e849907ba1ea4526868b05ea0c8448c8a4725861a1c3448a3b0d421be4537866914f2344c50c491998d24b0c5918689036e1c049c28c5886434a6c48c8fb525862c8c0db8c7685eb1a2c17a827921860b7424c832118be31ac6338a6b0d0e1a2435086f90e6a29b2535ca77077e29aa635cc6916461a1c34481b70d42186437c8b9525c931a65938c6098bf4a6c48c8b230d0e1a243508619172a31c40db8a5e923336a4531891918e51a2e16e849918be1a2c6358c69149d31ae96186891c42366437c87330aee3432634cc69164a3652345cc6b0cd21a2c9618e148d171a2c70f4c6ba536382c9618e0e98bf0bd413c90c305ba12641908c5f18d6364c64d92cd14a1364e9668d9699370e240a286890c321bfca284c6ba59a31aa62fd29b1c161a1c34486a10c322e547034a4d84fa0f745268a4505ba2c9c62f4c678e5218a43324a4d8b7e09f452683dc974f15dc95d4b27836e4a92526cc67149a364c592c14522f51ea617a8345061600c425f80e70a6e4a9c3d443dd84fa16fc16e849907ba2c845b089cf16d206dc591d3c50d110f762df827d07ba19d416e849916463ce43358ba696470f74592867504f2430c16e8499164e326c59189db0d0e1a24a4186a10c322e544eb4b2385ba3ee434486f925321ccc0db85730b862c8a7dcc9191655326e16e849917121a1c34494830d4218645c28b958e521992592c2dd09320c8459386730cd22e9a1eec2dd09323d04593929b07ba2c945c181b713a92c9e5938b8713b224660db929886431c8c3a882f5868a142c1858031097d09f617a85bf0642246464d82dd09322e546c48fb904fa4b363448d9f8df21cd213ecdbb04fa170c6cf427d8e2e09f46744fb99b724b0c6e04b95972a0bd42df83211232326c16e8499259a51547dc92c30d121be438087330aee4e1450c54698aee33e2a2fc5731ba9515624c8def1bee19aca2a4e118aee33ea345c68b1c2151563458de8a81b15cc2bb8d14a59b0b7424c8df5259a4b0c3448a790c321bfc380814528a14b367308e19239e170c71b4b958b7e0bd4190891919360b7424c8b9516d22dbc9618b6a972b126416e82f5064216fc48c8c9b281a4b342e18b949a2715dc3994b95972a4b0c3448d1317312e565da8b95239e2e22966c49919363ce62e18f389a5b085c09681d0993734b416e84991936362434386a10cd6))) (q (ReplayFast.packedGroup 6 0x2c769b6939b051a2ad2538c105016525364f185ae863b026425d84bd01d213fc2858031005e0c741828a2301ce03a40ec8d12863b026425e842b087200bc25d850b09fe039c07485af03b212649538d1305ba4a6c4a692cd069e0c743258a710cda4cfc6ee4a71a5361054660494d8932076425d84ff0a164a9c25e802f01ce03a468982dd085610e40a292cd063a192c205929b256a15dc691489f828225322d7c89f093229c45ba85af13da4e6c5a1866d169129c624c86790cce2edc4f68ba8913f026424c8b91082629c430e929b113e0b749cd8b1d0e2e307459e83dd87ba0f9258ecb8d163a154494c871b17371c140da838507c929c624c8b750cce2e6c95d89ed14e12e6e5d58b4b0aee43da5c8c09917222e6c9cd8b4b28f6170c59f4c1d870a1c142a88b3c9737076424c84bb097a03a4073802f25360b746894b918cea2dd25abcdaf17f222e46dc49cf939e36aa5a8c28d28b52cc6227911b25361ac486984cf09960a3c98180f52149297e5fe83bf17ed235e46b8a5e962f4e246144ac9a2362b22540cb1716a22e8253dcb31150229ea5a8d39b16912a065408b9717422ea470a823125da0c3c20d4a818e6a1ce438c8573172129ee5428a81117229ea599c72d07a12c0e14283ae95f315dc6794a938b721c4a548c0e504b929a60a1891a948b2c749ad8b9894470dfc37b49eba7362aca04cc5bf0131278e0a28e1693b3051495a8573271230724e1cb3f162a15dc39b48bb8702470244fc3e727362cb22d7c679176d08963918750813308942d7867501320ff444f88bb15962fe46338da691770ff424c88bb1386273e88d869f0ea21c8c5fe8c67159d270e9d584991b4a29146d548bba75622ec88d869f0ea226ee38a87349177369445c8bf4913f16bc33a809907fa4eac24c8b6916ca2d9c58788b9113e2db245cc7210e69026611285af0b824eac04c88b91176288c4e18a6914c2113c1469274917712641fe85c1275622ec9d589cf28aa278c4dd49cf94be291453248bb917651546b189ba9177297c4f586210e420e1c15987330ac20eaa45cc5c1139a2764a2a89d4813316bc1fe8225013222ec4e7814509322a4457c938911722a4a548c6791c95273e0a285bd166522ee11285af01320ff40a29389152250dc6024099893222ec9d583d3093202649d589cf28aa2b265cd8ba1148b188451ac7230ea228c634f8682939f2d6c5a9889f8e46326c3a84099913e02641df8b9a913f0efc5aa45af8b8208942d7889f1476273c51a89bd093227b45198a450cce28c2522c9c11469227e2d7889f1b7629143399476948b08942d7889f1596350c04d84991b4e133c2248ce8913f19d42d78225113d28a602a80ba913f126444f8a45145212644f68ac9138236ac3368da495932b3c3368ac8948b2dbc5b28b6d22361ab43368b66913f227c2058a2995a236b44e0c28d26d9227e5a68b650c3a4bbc59c45af8b8216bc5228675044a17042d78b5109322d5c4e0889e94430e1c8e849c1893227043dd8a6714ca27b458149c18932289c51489ed0cda288244fc9c1113e4e525abc5c1183e2d5a6b1ca1f13c7278c633c28d23f5307e60f87bb1481307e50f8b9d851a50dc39c856526492d5e2e089bb28aa27025a8c49913be26dc4ec8b510cce27b44eb4b51893227644e689d50f77113c94d84cf0626434a2d7c675044a16bc3dd8a8389322a0a57cc6791aed2bde21b93c29507051456d8a830136133c2278dde950750dc6b547bb89322d5c541809b099e111c5a245af8f7616bc0a285b1257e0f92548ca9128aa2a223ddc6750f7529c62bb8b4293db188435686828133026494d47bb893245841e98b7513da0266227911b0672133c869809b013209b43dd930293db2dd49cd8b368b5f19d42d789ed14e2170451a4a7185ba126494d85c1146127b62d782250cea0b7457b8a7105ba12644f64af789320b7433a85af1e8129c65658d43173a369a4f6d29b1e8516be112867505ba12642d78a710b822bdc57c89d91386298414683e723f627b257cc5c115f24a6c99f8b038cda297a57cd29b14c92bde2e08a71044a19d457b89d91386288c530828d089e191257bc2dd093216f42e0929b14ce51ec5294a718b5e0894538867527ce4d2c16e81d902ca2bdc5818b51028a126457c85bd07ce307c22792c30ad9307e55e8be9051a0e1c1d64b5185ba1264a334b03893222ec24c929b217a19b45d04af785ba126457b8b03028a4d2c24c8af90b7a2d44227938907ce523460f4b518e623ed495a4af995f235ac04d8eb903d213342de85f71c492c0e0a282dd25361a2437f85690ae616f46e84af7a2c222ea2d7c5af0cea1704522849905ba4a6c33c85bd1e7d16be33c867505ba12645a885af19924a6c66045af844a2d4433c867505ba126463385af160635dc5ce8e4a8b5f076416e84990b5e16f4a2e45af89320b7494d8145046216bc6b18d93267e19b40f4809b15ed364e94d938917ca1a241cc87270c321c4a6b1cafd275e35ba633ce1511764a6c33690bc973b0a3418cc09b06312d4624c82dd0cea2d440a28f3925692d4616e849922c22ec479c92ba94e300b401793d891772a0c5ce8b571173113c04d84ce90a3015405a42258cf221442e08a71044a0ff41f685bd1176325c515841511720d3c5f98327070e4b9245dcb2f139e) (q (ReplayFast.packedGroup 6 0x111c04c86671639381e6cb8da11b72351c24e88e307fa3702702c55120f537fe00e803108c1379e57c87389b5b12745914da5a57615f46678ce1166233a26c9c62925fd359e68c8e051ace15dca0a4d798aa24d826b3cd67088e34626b1c45b0c95350e6118e31193a502471b4d13984615c45ec4cd99c4238649a78e12993b380c2a88da0985715ac6d04b9798562d245cb857116d930ae61594130afa2ce2615cb3f0aee2d8a612cbf30aee2f3a57ccaf9288a4cd46c54c1f95f251145d38d8a95f3360457c8dd8983b12ec5dac5090a1608925d8c6210d421a125d6c71b16212eae5bf85cf16e12d665ac8b89175a2cc45da4ba9836a432a5d3c5810afa25a25d2c0cf01b209949be4ba39322160c6794b1d963a380a5cdc49d10492e661cf83a100652e4619e8304971f1c6c6014b5d81d2179a5abc14b224208e2598c49d11c52c7671d8d651a2e12748eb4b19893a3bfa58bc06522812c162bf92b095cf148c3724ac98d421b92541c49d14d52a0635186e494f71a9c3724a75861e1b9a471c5cf11c61bec3a34a6b8d461a0c37c874494c315f439b4a5f8a46026c2664a4586ae1b9a4ecc5230dd9274e02980b2939f173c3a349c386de0b6a31ac72d0c6a1c4a46bc5cf1bb118be1f2831d868a0c1213ec7171b9d026671f89ed1c61009633c8025013236e42058dbb27560ff45ab40998cf202620f7c62f0609026633a81ef063a009404c88d704fa0ff424c89cf07fa4eac9c68a5e91af12ec7a587418e2a1cd46c5431d8cea1d04012831d1b82126488d86ad0cde36ca18ec02506391d060128dad081636aa1a1d113082d0c7633783bf081636d20f7cb5f004b19d433c81ef0b86026418e93ab07fa00940f783430e82235c72b8c2f20ce386246bc31d07da00940f785c72756327438c8de68e83392c71294790b8e29821a1cbaf174a22e458c41ef863a009404c84bb1e961c2c38a8741097a00c4074830509320f940da873525323862012c0250b860264012831d097612f40748031005e07bc1828342883315446e643439e961c2c07385c503a20f920f7c0990e81009633a831d07fa4eac24c81ef004a1c8c2e387510d3e0d0c88d88d7028a1a0c9c4862118490d0e39187510d3e1cc49d584991591009620c8099063a07bc13e83ed06860ff49d58499004a1a7c2e3911b11ae05144ec8b16804b12fc018802501261d441ff84010e160c1407585c714d60f921a1c3fd01ae039c29b92cd069e171c16c82630b1e495c0d88161082a0d0a20cc31d07da0c740f7827d07fa4eac24c85c714f6274ca228a8083df026418e93ab07fa12ec7d383ed138612f40178031003e4b3420c83fd01ce3d2c0bf87151f4e035c07489c106ea0c1416c858f03de06bc1328a45288a3d82522c1af1f021ccc49c4419869e0ff40738f4b02fe0fb438a8fa705b2163c20c41ef87fa039c7a5817f0e1605940b181b103de0f9220cc419044606c40b18a4519863d82522c1b11f021ccc4d64419883232924e1ca812826270c5cb48238c3a0acc547431d8cf20c721d3c44f089a336218ec31d074e208c5228a750b8a2e9c5094a758b8a29ca522c5c514e9208e1d38099104619d4522462f8c5e51fa522c499148a2a0c8e78dd495073864a3d8dfe948b39345d88b051cc2291471c4823813209f43a048138ae225321d3c67901320e9c40985c3104525362268566904712ec25e80e901ce4b34018802f060a0dfc2e28d1290270e9c04c87410a76524c28592908f570174232474189760dd496646b9836a0b741f246898d5a1c743a143a78cea0e9a343c44707bb15c4a0a43a790460c7404c84990d0e0f743448551074e2e4430e911b25360b742d192990e822e6a1d3c5510e2e1ae430e8e17074e4aea35cc0e325751a2624c868915d627045c846898e2e1a2430e8e17257615841d3c7050aca0e9c9924689a8f637ea1eec6b907ba473c5cb43dd8aa21c5c8e78b8f0c3a1a2438282dd070a0f7235ccb8128f62e2a343c499129a2a0c35c8e5316121a1c14682dd23f64a6461a81b524cd1ae62a886e107a62b9c88d929b1c2e0ce409e85a3253213f410581bf0f56204c1df86b895cf38ac2b987330df21c6c94c8689185606d416e9266950738147108e0f15da29162b9828d20e925365d18b8d176e4a6c52282dd07320f72411c31d0132208c4a6827d061a0f4c24c840b150638a45988d6495070c3454191cf16623582541ce0d26d235ba4a6c823013209f44a68ba116b62e2c5cb855128264e624a6d47b16e5208e04c894d04fa126425d84e91046394c6be929b05ba508a411c6e107a6376c6f2830d0ae64a6c88d833921ee1ae4411915b05d209b483a494d863a02644ef8ba3171a2edc5cc85510ae64e642e38b5c863b19d418e8099129a2de40a2849915062c7457385c3286e2ba48e78af295cf170c5734b1d9c9a50dc582494d8cea02640ec827d097a00bc25d80e901ce13fc28592a71a260c7421c8437129a4b341a78b1d07be527258ec4151991253604c831d04fa102c4a64ae79c12473c71249eb83be133a4a6ce1b1c9a2ec46bc8551028a16be227856a863b19d44a6831d04fa16bc04c8b1d0b86051424c8ba922361ab4a1b849913d619b457891cf15cd2ea624c8b9113da19b470391cf1c452e4671491cf1c192c764a6831d04fa16bc58e86791ca5) (ReplayFast.packedGroup 6 0x7be00a85c10b8e07bc33f86b915a622a43518dc8915323f42918d4a8d731ae4576467f995e328440e8ca883df171c00a85c1115243842e385c1002a19fc0f7932315b63bfc24e8ab883df07bc569467f8cfe2b82471c5230c0122f62ba8b0c915332bc6508ca91dfe1274647487997520eca40ec5cf0d461d22382d45707551ae65c689c11c351a1e2e78dca83df0d5c0f7898e8cff215c119899c8ab31c7c58845538c3a1c1228ac5cf131d00562e3801489970a34225c3a90e02190221fc7230b221cf21eec61d0d090f1628485e6868700c42af401587da005204cc28d0751005604b80150132369c04c8015146a025c1fe8ce516ca329469f83430b82363a1a1c51f160a127447184cb099a021c225843f158e22f45fa83870cfd026600a8a3507fa02645a28b6906861124a078aca86872af46338be88133005451a83fd01320d0c2249394813328d400a80990b82338204cc3fd01320f741a1cb4d17ba319c55b409981320ff439881d907a64a84550849d0d72238c94d911b070a1a7c19c82250b96420437d85591676154c0c09195078a14542c3880f0f4a0d0c1d545158bf617f407f8515044e44ba1e2c067078a21e22a9d11b0d3e08942e5855313820eac20b81911261154e2fe823312d102661fe8c81165e02641eec51f08920a2e24e84ca81332a746338bc0802b28d404b83dd002a35ac68e84470ae250542e08e08802b0f7459183fd0e7e07641e980990d0e22a42e0857111ce304c57288e51ab60e1c8fd851f088e0eac14582870c0217ec2b384cb027a089c27a85dd0aa6207400a48a98b822e0a343c5c11a0502662a880990d0e2d4c5f28387115219c46b440999682335444e889917a212741c390810756172c04c82250df228c2591cb230b8232c21eec3fd07ba2f1c5c385c1074e503c5744b878b822e1a5e3c3fd273651545504b3796760a3455243dd966e0e9c1ee8b4597aa2abc6338b44966f2f8c2a88aa1089e127484094150be6132a550caa1178e319c59b4be38ae22f0e2269414964732443438c86963b050c9c446b9893a4a6c35c88e296270c8c2404b0d889e5052585c1390ade15a22bfc57f19bd23e647c8cf292b715d44ad40978b82025a575c0e70a892a2e34f85cb04492a262ba92b0950741dc39940978cee025c530c3932205293688f87f0946b0e4c1d983b503e707cc86548fd86ae1ba247cc579132115fe2bf898091df15c467d48ed8a46147c67548e3893a41ec2d386ff0b9628d2461c6a305e9228e1c292e49143127446f4897a5c20f9244ac71d19ed21ee3508a4486ab0d541a8878490371a8471946b18d4e1b9a333c0d70bd9189e28484b88ba3144c2e585fa8aab1a7c3a842fb84da1d643e682e8813347ec02283870566189c04c41ef8466106a04cd0810e0a41ec1058625023a2f8a04bc5c7012e2e5c04c8b5b16922db48e28b8a8133025c2e38099172e07bc17d873716250bee17d91c50e6e2c2a17dc737161907be04b8099172e1cdc58740978132171c04b41bf8b96168a04bc3d303b2025c0f782fb0e7e1ac40df8d0b1832386447688ef15d635842b884470a3e159c2b686010bf6132c2a98555028e081c24d85dd10f6206a0dfc1d90cce2be42a883d30ad2505409e8147088e11045ec88a311422acc697908120f617440df87a710f71d6414391fa8ccf15445608d7719b62fb41c388a91aea199c6bd906907da41cc64a46b18ae61ac443d87370ae62f3422392b30acd21ee35885510ae60f4ca0a873708a2111c220887b10f22f54543856920f6420409e85d1037e1e9c83a82870eb11ac62b9873715122f1c87b8be70cce2fac292907307da2f0217dc2fb1aca345c64e8e031c6e350c2239081163a17562e593aa85f729342bb945f184a334c6808aa9112a225c24e83870e36154494c83ab07524204382811d028e0a1c105862517c507be0f7809705f62ff46cb8ced1b72230456788c31a8e0e1c28f849d09961334225843f0baa15fc33fc3ab07520a1c1898b23023a45f441c45d59b2e351c6dc849d099a02545fe83870c02088c8fd83ab062604e459181b503fd0bee17d85d50afa4e345e445d58e6e2f24545851f21ee2fdc33383ed17f641cc5e142fb97ba298466741ef9b424e345f9409785f607bc47c867f1a16306470c88ed11de2bac6b08e210ae2111c28f83870ace15b426885fb09961bfc2a98555028e025c27a85d507520a1c18987590d0a1ac43c1467f9c1e19fc3438d3726d234ba33fcd771afa2fb4471871f0b9e0e1c2d0867f0e8523e62b9873711f24aec60d48f98ae61cdca0a88f9088e2f6c9b48bd491f34aec5f741ef85f607641e98a831846359468b8e3f11fa23e464e8e031c6e07bc1c384470e3e4204382849d099e30ac10586270c4a00fc09e8be3837e44dc3ae4a839ace29342bb945f19a6340424e8a8313da34543338d10949b1cdc5f18bcf238a304217dc2fb17fe36646708a4d1b2d2ffe66c8bff0afa36946774cd99b72351c5988dc097ff336439b8bf916622ffa66ccda51a910bee6d0840b1b4502662e38de707fa02620f7cd65193a380c83d8e368133381c1cc809919b2364c317801d00620bec23081ee9b2706d47078dcc99b30e641f281b51c1e35846858cd9088e15c46c9854f0acd383e6bc92991afa127473040999aca345c7018e37093a))))) (q (q (q (ReplayFast.packedGroup 6 0x23c04883e490cb3fb44328fbc9a7f3fdc80583111ded32760498c9c867b0cf41834d13867a0d0434b4cd9867a0c0a575c0d315d5334e10b8178996b010c92e4cb184e60c22657c21922012a5e6e68a971be13276215803297d72fac620857718a52fae2b98bea992703a41814c6b86f20cb2618c345061530ae34082ea984b10dc25b4c1ba4760f425e7c8d71b9915f6612857d179d2d8e3a390e316c51ae606986b88dbf0d3436f4be597ca2c2260bc71f25912ffe7589001203a42fc7f54bf99d16404c243901697ef50bc73a4bf58a6a37325e7cbc9179e15cc5ec4bf38e5a2e4c3894bef807201da5d3c38926992e8e5d38ba297d715f461d4be987a204c6098871297cf0354069840c975f2cac1718bae97cb39841718c7e97bf1a6c360830297bb054c0194bd5872a0e5c0194b9387362e4a5e3c05724212f065598af50ae22b3a5d4c21f03612e7606a80d70dbd2e4e1ce8032971b140c2a24b87a88636025c0c51f09a12da60ab83ba96cb344c5fe4b638e3a30b228ac515132115fe792857e96b304a4095871290471c5c4114b5581ae039c1324241849609025a2c5210dd92cc628f8b3096831c646f64b31888e15c48284b2f81520ca2591c74b0e252c562e085c705f218ac34d86970a1631ac25b4b1187d24992582c0a906ee0ca2579cd8d19fe15e44ce4aed9afe15ec4c74adb95b6361a574cd8b133615e467e4ae58aee160c4c04935958615ec49a4ae3a8d2361a570cd7f0aee33c256dc9970af233e2569c31510892b2e2e280148ec31b8c3b04ac78e3a37aa55ec0d501a6103a55cc2bd07a12ade7de8fcb0d023f0a550c42908f92a7629c854111352a5e24e8d56951f0cfc2074a3591ce0eca518c7171bed14f6227853c917b45fc2984879969a112459c48238e3e3032402c7fd10091ae606b85ee8d13163439e45598ce2364229ec44d19b514d62a88d8a81c714f429a80ea812f188434240158d121ae400a809701c64aec6f240e381c6360a00ac879070a0e4c00a855917260264579455994622a5c35c801510f20e642e08559158a2a3c571871b0aa2208a2acc8bd0ab128c635c861d002a21e41cc8393070a2c545b1871b0b8245cc5c04015802a21e41cc83930d7228c42b98b6917f2319c5654a3190f20e6435c80150d121cdc95d8c30903b093495c4015802a1ae443c8399138224c451a40158d121ae443c8399072600545188b5f25762072446c633111921e643c8dd510f22a7435c8d81173a2b5231ac63500652a7643c8b7325d21ae443c8ba3152d2886142864090f31ae451088790b9e43ca54bc7390d7128d639b8a8c9463504c5af4a218d7221e438b85c10e66256e2b98d7e926315cc56145558b961552473c297054a00ca43cc6b90d123c8c6c6481da83e1cdc5ce8a968d73239c00a86b91039133e04a84ce8d73005456f80151be2005434486b910f21704498895b0b8e27045ad495b9662434c1468b8a926327045db4879802a21e440ec6b90b82171c40e48798d721a241c980150b8224c41c980151b9a21e46bc49319c420ed409c8157107e26d247ec71f139d1a2634480971ba223f404b86891b060ff42b98737180923f634488e7812e00546f1481b854a0ee23ddc1010dc60cd488746b9802a362a344c7bb0d720ff43448ad48d731ae45b987bb90363c8c40d86b90b821eea45ec28d264a15941d747bb802a1eec1fe8c0d23f60a3456f47bb950a2e2c5d787bb0b8e2d6a40dc6b916be361c4e08ac28d73170435c881b0b8e370c6ea8ad50f76353240ece371c062bd43dd8d649037360435cc5c1072600542e386b910364fe40ab83b9050a20742b9935b18022c345ef481d903a355c6f887bb15bd207670c90d31ac1206e1fe881b26b630044a888bd17bd206e6e6899b117a355a35cc39325d200541fe8d8b0d721cdc5f846b98b02260233fc71f1bb5005633f8015012e374233fc0151baa005433f85c715aa2dcc6a6828d264a11246794689851a47ec601467f8b8200542e38dc3072621e46c08e051a9915666338bf283df38bc40d8e3c802b025c0f78ddf012e07bc2e080151bca371459885c71a9d07be0f785590d12170435c83e7103a173c33f481d982e319c57446b98cf218741f386b9103a3624605855114411ae6569828d0ce24bb46e346898ab200546f989c115c115660f780150d7228d42e08bab0ab2171c5bc88e70d1219b45c248e796622d3a2acc3e70ab21d0c5bc86a316f51ae600a8a3516fd1a1e2b890fc8cff438c60441ef8b82025c2e381ef002a37146f28d4f1662377a0f7c5c7002a17040f7867f0d0e1ae44738b310cf237ba473cae111ce19e472f48e793822dfa35ccd590b9e2ae46a9868913822d643368b548d0f19fc0f785c70b822b4c3438dc91afe434c1468b708d0f19e46af467f83de171c00a867f0d721a1a3ddc49d0f751ae687086b911ce23f4598899691fb08cc2e785fd0ade438c59890e71811239e33c8d54915308cc20b4687a1c20e4c0f780150b8222a434390e318021c9c1fd83b3076a054c0bc88e585960f42343c6790d0d22a633c8e1e8cff19fc2e390e103de22a464b895b161922a633c8c928cff17040f78679196907be2e380150b8219fc45481ee8b4b1bec2d248a98d7222a440e8ada91531ae41ab881d13b2354a35ccae11ab237cc24e87bb1b19) (ReplayFast.packedGroup 6 0x38247a585030ded3c867908ea109164142790c483090e3ab278ec3b321da01640af4f1586ea524a53fc61f272526f678a8f1d061e3c824dbcf9f1cea06347a4498d81ee451249bcc9f1406051459a4933926e4652497c89f1319244e489892f137a050c4db492f827e050453f49139266244c0a2892ea97306240b754b7842205e2480c9011c8952d6102816ea967177c7a5535f81de4d7aa58c05302c945fe02d816491ff23fc1954f27a2fe14ba519c01108e1277e10c83e493af091c30b4927924e28cc0a189d6913f3c9c44f89dea95f04cc0e754ad821e388a9b5c91f145615e450444d989b216ac95f4ee9803a00c423248418c422102467c23121e922de45b8573119d220e17188829d930234048936a9107024c0468091011e026c7748ec9093a06dc4414d43a716350c00a870f295123fe00c80292959211e2a885ae907f23fc42380d9019e0234047826503fe04e441f88c4a95b0dd415753d185c60f72788c31306223c4242ad2d110a93d9e049809127a13c2606e80db012602442e2824d2572107c1b894ad0b3a0054782d24b0d313ad675a8f049da33b447b381df1e114ed627993b4a95b0fb41b8859ca9570b8c43254a98126024434d54a783ba08e2968c091011e4b421d1c031005e0e8aa52c29f16d1528e18f833f07ca086407554a18c5600bc17c83a1255211bc1f2850b039a12daa4fc091012611baa4ec2f90f1252661959497820e02d2a49c29f064d523e1c6813b07555236103918aa913142c9115187a30e20a2a3dd47b16d924ee085932a922b24ec4a781451229520e2538694a9034e2c2ce547f96f6149459d547b889e2d6aa3cc5b7214551de8cf836282db046c0b654758e020ea2a37c7ef101951ae03d91bda37a4062a34c4d7021213fc2a35137a26e2972a33c2d9083d517e3ba88e0a8bb081c03854598fde1f8aa28c4e125254fee07a9019098a4feaa22c2c505b50ae607d82b8a887096495c5437828a285aa18ca5b028a3682661cd0f19863392a11ca3902862772a0fc24d0365504e5be8143133550264a0891f028a26027f5c0471fd5145628a899ca7e70e249b953f18c621a5a9f3c6310d921a5a9f2c12700c14f668388415173f0b745cf53cb893249e29e2c40502f14f0e21b85b3097d4ef61e8821d17d205e28dfc28d237d4eee07c919aa6fb014c05d53698216097a6f9c5111be539b60318e6ca6c30e2c1d54e6d80ca01a4736533fa39208925abc11b040a2d5a981c5bd2779363e0258d8e95272a4c1f24ecb8a224be26a5c6311a95187e99f93031d950a4e18a8013000a1efc3ba876311b60a4c30f84430c7d4d2e35d9278a67f0784765475589f61d5299cc0ef00f14cd61a3830aa617140423f53078b9e16943a14ecb9dae076c765530383be3da297fc90510d60a3443b52f9869a1b6a3edc7b50fb54b869f9819503123d6a96ec03701394b2613f8302a57f14249e552b58b360742958c64923a14ab613f90d4a523109c2798472a50300dc03b527581a6039c2a352678112021c76452658f4a1ec28c1c205230605a292ec33106c5494e3f6877ca483042c1088264a46f03fc9294cd3825a334a65ec04d02c528160858264935705f40bd80d312c7006c041492d925a32f44b1822b140924b64968a5d045226aa496c233046224b2908d3d705b547ce3cd884ea37f46fc39a51d580ba475415751d180ba0aba8e2cbd5006605441da51c18e6646fe37c8640a2fb142425b4937a2fa24dc2b98932a32b2b3c57a8575127145f62c0857b158924d649a8adea2e7175c0e087a51031458696686bf0d29456635f8696a28f0dc43c45141854e155a89bc40b14b619c452a86792866296275cc61d1d721902897c05d193944ae26b92dca2270ccc9855103841e023c0899146a1fb083c0e750bd820246fa852c21322551f7e08083610a5e202c3ef5075807204740ed80f7038235ac03b5067841a213a82cc4f927b9407627693dca03313cc2138470a02f047410181c085030c1c18182810d29404e2fa820723e5400609680609fdb00e49834feb884612142b284549f87042427f84d7016a007c25b4fbd8c561a5a7dad0f10ded3e9e35e86969f0318c49544f618b263e027a1c4990d293d0634884b89e7f0a3497641238246046c2b448918016224279cc1450ad93c96387870707a13bfe73e86531d213ae61ee828505ba0c9a06fc03f01bd3a2e19a92f89cbf060c8ac46238442188a46dc0f311b538f60789280832f04940cb46898e4e1a2271cc187248120b627590588573124401e8076800701d400182b8800306249f2848b0cb220b40088001203138ce04391269c5f016c867815e9c571c8c91b4e23809a020a710c34f0dd9387e39186889c37016c2304e1982fe38561cb83b49c1f096c6e44e098d8a4ab2703c5511bef05042b44df386824ce26e4c3f707ea03aa6d3cf311d2e06147ad4369865a0cac1b4830a9b4b02a4a444da381aa035c36d4d998d2e41fc3324d93a0163f1c77b91f91fbd36460b983d09b1f040c05b4d7984a64ae26b5c7a50ed1359e0ff92f703552b1e38b8ac696cb13fc2a2457d8afa2d926afc0d5290d356e02d81629ab3084c44b4d5387224c0269ec5811a79353e3608d130ded353664b85771905240e4818e7527e239a24f6c49d13d9352e35d86969a93084c5f382649a87)) (q (ReplayFast.packedGroup 6 0x3b2a933c0ef250149061bc8326a44f00dc99c51a9833a4902852c33f214944ae27f912aa34f061c833501783b6405a0f5c1eb2a35449e042926683af085c0eb51178212514271cc11b1c7143ce27c912696c743cc5b14be9873a2fa23ddc4f10f7520b6274882c86b313ec1ac4b418036489a574c717168123e647c8ae8804b19f401250e5a88e213a745c6950d36143c9a448d3820a4a4a068c10501a10f162db83c490570164872480581e2529a3e3c4f5098617dc445880523411efe18892dc800b1efc0028ef68f7f09ac07091330ece0104a728e9705220b64805400584d603843e387f90ca648d481287c10fb20cec14282b10f7e40dc26d800520160b6c08086e329d2363a3dfc26b01c21f1c3fc8653246a409402b88d30f821f6440587bf067613ec0348427234e20ac74b900b02064f5c0808e8b23524a3488b82271f3d234e13580e10f8e1fe432980850116234c77b90370cd619bca34903d246a4094a73c0570856136c231528da16e06747988f5b008a046c3ab40058ca64f6c899876710560014a72928c9057194c9ed87c70ff220ac946c2d91d2d454e27f94e6a09708649874f21868e1a449514ea58676454a74fc70925193a7674e8f21091a12242428e9e9d3b541474e8493091e3a9274ed04b092a3a72a82d5052099502ea05902caaeb1c1c3879516aae70d4c35586e6aae30504786556f8a4a55b637285550bf555ae1be8251083d3d2e2f18f4aa30308548c0556982823cdaab3c1790d1205fa710ce21083d5596392873caac7141499d556182824ebaa82d50520b5557e0a281e2aabb170c22f51399ff63bec188900e8ec71d8c72c86ad1cb91d8e35186a71cad1bce72d8e630d42398215ac5050de50a4e077803700ea1d9c89d87ef010a018c10684f91fde44e4008816f056a11da148c26b00ce0c5402080850f7e0a4c3ba87630eae4764a478290a2a713ec3299152aab74714aacc15921d9555e10390f2aaab026c18d55538d9249e29e2c72b278a0f42572c69b0d2a0d1c36e48f995ca25a42bd8cde8aff15fc47c8d80aaa318548f8554f80b61192aa6c11104c9552e1808282aa930e241d655479f123d3c0c48e7caa8b0b6caa1c3490589550610c840eaa7f08a487a553d87664fde385873c956b186c9ce4aadaa7e15cca9e8adf0ce22ab42b79091156a1a9c37285f327ed54fe551953d8ae22b0aa9dc4ed0a5d494e021845524a6027aa9cd1ef0d3500062768000aa6f081411c55358b8217149094efd83123bf291bc191246d54ce0c887d0a0eb063c83a46d38e52177c3698750a63313dc98c553180b61a2c232552f812a0c444324e79806e01040218e78aa5b0c8c23c552b803a00b40af4a91869249b24c3c0d51521251e02d90a8924f249c4c38141028a251a4c3c987027e2d9a065c585101a20443f787b308e2032c0628238aa5313e42fa847128de1612a93c7f10ed211c40628076aa4b08741a48406aa4713fc25b45d789ea17d42eb5121832248dc89087d09fdb04747f6531b89ea4c6a9dac08b2769548603183332271547e1718bb098ef0be4a508b1518ed18d61c88d530c69547609381d0aa37049c10781d0aa33014c05a5517864611f2496c92d04c23e7aa3fd47f16e5544634d832b0a164f32a87c03106060c241a38834a8570f8c47d541d85f20caa803d0df0e7a04e42b7856c86430a841904a218d82401a465cbd5077109f66e1827d16e21c6c60087191b8e19ac6e286fb0df2232c6bf8ae10ad1232e09c88c794424b1a13ec27d131e33c42c1873884fb09f4a15871b18021c543a885e11196231c2ef840301d6095c040941d0272180c0d9542b8e2e373ca8886c32a1e50ac6e15515853e155aa15d42b19e1544e2898616a857170c34f86e50a4250ac69d55118e32371aa87d3b91c012d865b081410286276a5b0ca37027e2daa4e8c9d1145a04fc5b049d18282050c4e8550d960e2bd42918ac0aa1713fc26b84baa66f024c2849336aa133d6479781851d290f1610d83c49b4f369ca848f03032639aaa84c18d030e39a2a83c97512f215cc4bf55059e4212447535503810a0cc4188910ea7270cdc9c952e1822a42324dbd2e1136d54063c7814a91031a7c44054ff844217b2a7ec2f90d3553ee256869aa6770d3499d54f98302058448154e381fa538aa7bcf4503ba3afa943c0ff250d4c662129318a9eb1b5436e850b0d3553ce60f8f30a9e3182ca3c54ef807a1244a4954ed8cba4cc2a75c19f02f153a61868360a8730cc4a1c54e789a6151aa72c48b2925538e19a8782a46b13b42419234a9c318ac32551e582261bbc28291e4a9bf10a443954dd8a8e170c2a55347840e4d1a8b8c11522e151e62849478a9b7140ca6cc6090bcd535e3a786b8a453104c914468d8d1a534aa6ac7f32031534e25f85bf097111ce27d865308e545c61a09170a9a303dc0ca8076a2cb067c8b24c2b867230aaa67c01f01055336405852ca997120c91546f38de6152aa64c27f0615531e10e817ea98b13aca61c425094153061a688730a1e00ac0754131825e04c2a5fc6e306c101ae035810d01d552f6282874f0c1217b2a5dc43121054c162179304a92703ec03c5439861e0d8223ac4fb08e94f0e28493c2a7270224a1c4827861e209a9bac5b7218546a608084f10dc614c48d48360a32b196c9ba514581d6) (q (ReplayFast.packedGroup 6 0x2a446d285c8abe323ac682558d948a2a2c2d1535b95f21cca5e8cbd126b6343a548c891274a1b4cac68a90abdf113caf09414abdb1b3c11255eb828a15aa622c8eb188957a631886c90d39579e66d83bf19ad579667695e3877e339a452c0bb114a0154a7055e18ade4242aefcced0a7a3482aeec71323df22448f75437a86e33b2aedc151146957663648f80946b224451a55d791220a5c47386370ab95756131948aaba718dc8be55d18d924e92ae7d3ab1889573639487510d3e0f5c3808684ab971cb42404bdd9122056c5ee4131826205e2ae4c1f9136d571e3088da6a5bb0cec96e55c588461152ae1c2230c0157065748732ab7f40bc7ef865320893e167c28fc90bee3f1211fce751d3217dc74a423b847e030411d55bd89da11c2addc59b038156e63508b78ab6f02c419655b5818201daad9c61b089a18faad8c28525d956be18083e498b30b2c62c54e58d2a1a6c1a392c89d8f0d14a724bb981d2569a56ac737177124c63508f110dc91aa64988ad4804300bc01090ed0d52155a75acec71d6951862e188f2a79310949e44ed1811e5182763ced103c2076c7634bab97562dcaad6c69506d156aead58ef502023baaad5c0f301ea4022554caa9178156a604d8eb6a0c713c427e84f720c53b8e1878ee2ab4f1d442084b17810e2c5a2d9c5b30a123092ad2c08f04321574a8e48038bee200a7d0cfa11df207747be55a381b24b4420655a18d4635f2879c08721e5354e0498d532ab51576389855b8aba156c019559fa08a1b8c8054d53886e354a8c1c21304c504860909182ab3b044420e8382ab3718aca118ae4ab3347f48bf864aab2b13949495593a9fa142c95455918102095c08b535d8a821bda68acc8b142a08c468a4d6ba02e35ac13a532f8c720bdc34b528f85f20ca271ac1ef1c693d062858f409e5b157409b4d69a6724a3c796480389d603fc9a3880287c308641f094ae9a83335c6a0844d1ad1444e2459112a5bb03bc3aa521b81a6039c2a551e9883e095499d51238b9e33fa788c4c30d052aa62bb8573155125262bb8ac292530f2caa14753a1be43b420443d58c6e12d434e417796c224a40a2894882673c4475b406d85ae3a52005cf2f0016437c09991ab1ef201b41d290ed07760ed49ae839702ee40248af932f058e3bd47fa8fdd007e077c138806707aa108447343d5823a021c3ae8791029206040bd417787760a7c87683b5072e04cc10e817703021c2c38883bb1e5e002c86f91ab1ef204741d28753255a3bd47fa803f03be03cc18883d4826704cc1dd829f0ea504ce1dd829f2246437c0999009058e084c20e833f214a101c1c8914b8e560f42099d0df026609cc86a41339dea3cbc891800b21be0e947fa914b03be3de487e81330769452e18880f31e5e00fc7ac811b013a1ddc3c78149030224eca844753801601543a980b2a2473cbc7ac8f9d0016437c1d283bb076a1c4438591231dea01543a9829f0165448e1028183023600fc0f080f10292448c3c78777013a0c34ac98414995f56540ff478d83fe17046574753801604147ce8f2f02063a540c78039020e402407690df074a1d4c7ac91ab1ef204740ed82030292448c3c884130eda47a496e8fdc8ea704147ce8f2f02063a540c7803901da034c06a82051e5e046c86f83a521da0ed48a58f7903b6486c8914275807203dc0c7807480170eec16b83b5072e0eec0ec90df1e5e0e9474a8063007209d47ac9509023605243c587910eda01d403d881f017a03bc00590091dea4cbc163808d1fea3f743a988e684eb43b497b83b5072e43b479782750302564213ad0ed21be4d740368f2f1ef20474043803900c60ed41cb83bb04ea07641d281490f161e3407780f91dea402402a82c7265e00cc7ee8ff50ea710843a9478d9e5e0e9401c81d91ef204743c68148ab2f0b5c1dd55958b82075aac9c11b01e600fc0a4878f0eee027418892ad1fe956460c7817704223e72ac7c08906621e0a3b1c1150a9500168228fc7207a40bc0028fde8de71d8c37951b7a83246dc80c558d9c1e107aac5c2f91f795626a968664ab0f1c744e7558581e61d6aac1c5751c0d560610d81d2aaff15440db93270ad217d487a557d82864d5a8a6c8db229a44faabdc5050a9555e624c9552aaef18a4325556384264802aafc08d064924be1a6840c913f227c4978a3b027e2dbaa92c02f003e0592a8dc1b72abd508e366927893a327443d9434986923a7a3bfc05d0efd2c8614a82a1006527463cd922c9287433c8bf493d93a2260c0a28942922f2c8448b893c964304fc0a08b20a72306dc09f81e29297252ca118141027e2db24a5c98b125605144a550db888e147c2b8856d0c0207842684d3d87124e420e7d4af21b6073a4f9c57b1a79254e2268f38922f254c4f98143122d254e0a2813f12a52ca662a89f5028a2ca2a82c2cf04f20c92a24ce3b289229daa75c91b13f208cc506434b8f7a0b141a58fbca9d3076c20b54e58e161c44a6454cb825e531aa5ec66b1c511c5e38d8717181d52e607380e901ba2e645c98406900b080c40254b58226558a83ac20320e9529e11094bca8a3062ca5a5447840a52e24c6c205131942f627890bca83313cca0c53498986531215ac11505694ce627694caa5bb0f2ca92528d834e388a8b2c21122c94a0610894ea9a8717146a14ecb8e9e) (ReplayFast.packedGroup 6 0x154c9d986bd0b9643dc44748999a422acc5a49437051a5522361c90b26ad174662583f315a90f6e2ea80b10376171c4fc88cf07b6338461d8ce519da281c959855287b706ec05885d5119e171c1bc83db1132342c2e18d0121ee341436193ab0ba21bda44cc96f142e22642e189712b06345a4b7c96f13e215444fc855387e6154a4f8c3f313e127e6448938b06f21af437b853f0a6e37222a9d3b30b9643dc9d58bd31a4a0e3c38d855293e31cdc4f0496f941e170c687958312d62266448938b06f250141fb82551b92382429b86f687b706ec05885d518960f6c2e18bea87b7312c2e18c4107b6088ca0245d5837602c42ea8c810b8e281c44c88cf8b862be244ccced0b86338c11885fd0b9643dc9d58ce6911f4eac3a8872b17a521b62e381ba8bab1a0c61e80b1037617546858c851a0222642b982310bfa172c87b93ab1a09175657c85510b8e17546468a171a2e06dca1a94150a2610f42d4888f03c917562e385d513f206dc99385cb275643dc64445d58aa2171ca0a843d21ee21b428985d5276650d42e593ab1a2117565068a110baa17ea436c5c710da06dc9d985a90b9612649d584e718d23442436ca110d863ed2401c6311b311a0e2e181ba87b717f42e590f72b9d02c60dd80b1187a0fcc2e38cf107b64dc450443db93c24dc45e543d986e2195c0d2841e816306ec0588ce118760f6459c83db0b8e281a1edc38926c50f6664081bb187633842e385c3140e338c0db88cf22ee04e48768bc8816302c40dd89f107b2171c1ed8b3d164a282a1edc5c707b20f6c6458b47142a0514341938912de2f5c3448d1521e90f6e1ec84c1142606dc2a893b30b964a64112869f0dca1b9c8ba83db06622cb44368803082d284e2e38a088d0708a4a8d43d995320f646848c8526462a9a1eccaa307b21a0c5eb85c726e22852341d0e70ade15442b4813921d90f661ec937107b215442e3838f137227e4522958d269a41c434f849914260b7434c43d98aa21a0c0db93b30b96089434f86e707b20f6c3808641061e2b8454346838aa22b843414aa39a3e321c9918aaa9533170c54c8c85113243746804a998aa22a8a4f8cc3f189230dc2a88a99163e2c2c0a285c713e12c2eaf0856895331544551932315312a8e14f8aa295c3439c58590ec94fb1bfc32040b199fa02c41f9938d179522662e38a0a8d07171c4f045cd87e6170c5e840b199be06ec2e680b11a06342c683938d179a2abc9b68b3d050a1a0a447c0950932139a341c3910b860ee49c78d00816306ec2e68c3d19ea1a0c6998d2f26da0a1464680b1111e2f62058c38f20e245dc9a682dd036e2acc50b80b106551a0e3418d4d0e711a0e34187350e724ee4a064683987a06ec2e68cf50d062262476c2850aad1a0e476872b0aa21a0a476caaf0d3e2914373834f11da2de475c8a7c955f2274554d2af0e6923b634f86e7069e1ce4476936d07ba0a1416e83270b862aa2476d515155d22669c68898913b385c2b287389133170c2be87388b9b173468588991e4609f244ccae10e6517360dd8cf5187a173444e88ed1a521b2444c48ed8b8623b439c8b971c2e1cd42b292ae91db1ce42b98c1f1a224fe462281b71419227661e85cd25da0a141df8d33191a223e44788998e5615443a885c70b964ecc50b488f8d3e29143738ab3069e56dc1968a17012a54540db92ab16911a0e3a885cb0b8e4ecc50445cd8aa21734341907105ba4e349f38d288d072f4caa986c9093218962d185cb274917362a8861b17960e3c8fa41bd868a0a0483992ac837706f433c81ba88a349ecae98fa6837b334467881bb19ea06f42288ce919da12741df8ce72756172c2d186fb0e69114622794551a5e2b8ca0a42e7893a446a0decc3d037606f467683bf19ce4eac9a58d4b0b96126416e85a30e060f5a0dec1bb0cde36920ddccd1037606f4a2a8cde83c723b467141bd8376078c4478ce9074e23ac3388d248377078c4478c4319ca3474681849d0aa2347c44e889920f642040db81bb037a172c46f8a0f044a346c34f95cd0b8a1a0c17382e51a1e189441285cd253a276422880f32259310e6238c4328aa30ea447ccd119be078c6cf9359089e4e544478d2ea6b334749ac8d20abcb42dc20f53599a3e340c24e855120f606d40db8a0f0b8a343c2b9935911c64a7409c822324ff02540ff4d9f988e51546214c598b8a1642622d3270b965742447cd9f2739078e44790732aa63344447927f20e61c3462286950d361b3c04895e503c6316464041e399ce33940f18ceaabcb49fc67a844f2bde57c21a1c02d068531166218c45187549fe447927f0d92554c3868709184a42142d980e901ce2e5416195a6a4ff579c6d295e4a0e71c2461285b324fd369667a844f152323ac67b488f952219c44478cd095470eec585953c911f2a446d28ceb19ca339c4478c3b0e46078c6408c590d9e2ed434c95f32559078e4488ce125da0a140f185c919c6148c57389d920e61a7c1a78aa3044a0cb411080a92be60c9c284930eabe71a6434a82dd0e1e49349738b3883c7171470f8a0712ce06dc114917703c62f2409c813f21da2ce26d2ccf5089e57c454895ef19e931162278c4498b322446e4837d083e383c12885c89523224433d87290c621b247b395532ba21a5c842850904424c3c1a292ad172a316416182cf080e)))) (q (q (ReplayFast.packedGroup 6 0xf4410e8d1d2ab24fe469288e7111a30ec219862f125e1992476c8ed19fd2eee38b894987221cb416183d1043a372238bc6ed19d2102c38b873311db15dc6c646ed97760fcc1fe86ed11da4702376c0b10aee35344a48ae31b060d5c9ca848f0dd94cee2a584e6a383470439986fd18ba2b5c9a68ddea66f0a9402d83ba97771ca45dd92d10726100499b92af25d242cc018801f0c66432c389855d20f11c6e399871b181230149cd8bf0a66f02c439c8583271a25426aec5bd0b863572959c5130dd92e3e54392b28b031cd438d8581171d2eee39a86fd0e362a34604934d17754c162e39304a61f0a745705305849a359c87d80b6a5672a8c0168a3495571b4c55552afabb6437a955c259253b522c94ac21d0361498e28185052749253e15293448b0315cc2c0894ea3eb300c2b98bf0a3d30d5caaa51e384b206ca8e4c371273d43be38d8c0a9c8f1a8c7234bbd870e2ef236dc5050db535ae2cf8d6aa09726dc8774e25a09649024a2ca5315de38944a28dfaa38f1ccc8e1c71923850f866e385cf1ba5059e1f0821902ce0ed25eed1c7054a0a5c5ee51c787660eec0ad8a8697bb2f7454383b4a38b0e4c859954121952b861ca8ae0a3871c6c6035149813645228dad04b064d46ce0828328a2e30a9c5b44851821221428a4c1411d6d2aae5578aab21f1451619383290b8a2142897c5771b0535c62238d7096bb03945ae510381ae0e0a7decfbd08de1b3c25b41c996b2057a0a7c173029e072287bc0d501d215226d1cda32af543be28a9042a11706b40d78081287941ce57590eea097214419450079d2e3cc40c78f9e8a7f14fc29b80ea9f6b035c07382629e5b43645ac4f239b0a15ec4ca4ef380620c0a768c2810d313ae66e483d08ccf034c3334e8b833e0f42707c40301d538261fc83fb01d537ce1e883f9251537261c88179024a0ed20c4cf5903123a526d2c21901d5367e11080ea9b3305049b34d91a77228c26a9c2571659349639682c31a3a556431a4d1d873a36420e4c1c91e590a661c890ed05320eca68ac25b21f134461c983b3054a432c86f8d0f824e057a685d59f2079078e0f18cce9a1312d4a7e4b5783062d5a683cce919f934169a68ab29a0312d434a4cf399e2173c6794ce9881602c49c68bda99c31b2c36680ea8aa7154c93c4c9d84fe0c22645c231275d06f635e81bc991332149d54c878bce48020dec1bd08a132161108b5d080d320e1b3837301d531a606a908a988f035c073825c988b311462384c509863bba623d02109923bca622cef5206a131c811459d87e6167455741e98e46089471581e924010e8e1d1952c98871c34388958883d3039c36c40b181620fb40f44a69919e29a2570d52b07710f6e1be8ae083d307a433c83db03d233b433795e29883041c05c4c3f81363b7a1edc3db0cf207a2448c8911da130ee44895a48abb22442ae455b9122156a61bc8911aa52fce44891e8905722444154b2191222c825f5c89129712f564488e8a97a72244a5a4bd19122412a5e6c8912ab522ee44888ba97332244a9c48cb9122232a5c9c891266d2236448888c8c6b224431a4a21912228825a3c89129812d0e4489148967b22449824b3b912244ba59bc89122e12cb6448933a963f22448a24b119122528a585c89117e518b6448862c95c322448e14ad591224cfa557c8911b912aae4488e0e954f22448814aa39122471254ec8911c112a664488df2848322441204a9191223272545c89116212a1e4488bd481c722440714a7d91222a72509c8911725239e44888e6942322445cc4a0f9122478a505c891236927e6448930e9137224444d49f191224cf24dcc891236525be448929492cb22448e346839122498a2e8c89123910a66448829881d722440754033912200ca2e6c6bd25520be4387870724f60f941e2875087b7173457c80b107b633f22e6c1e90cf21742252c2d50ded0f6e39b83fd179507a666f8c8319f60f6c4b286830b9a02c45048cf3046225bc2898523167605149c48cd12bc207a404a856d26ae10f41fe84e7179a12b425284a929a525be2ff8a8b0dc925962e680b119ea437c09c9091216615bc1428a7d0ad11a0e1ed85cd12ca170c67a86831c3e3344227896f0dfe2cdc321496f8ace15ac9b588cf828a050449f468381621a0c70f8cd1156a233a4b2c5c319a217340588cf50e46113c80343db87b633ea467d5d907fa2f4c4b68b1d16850f6e2e685c50b8e33d42e090910ade334422783db282a340244cc44f12c921b61c992e68bab47bc95445cd8b9a174605885c319ea334434185d5089e1742361c23111c506ee6998cdb2bbe06ec68b468399a2515467c45d599fa2abc59d45d195220e4c39486d30d9218c4a968665059642ca058c0b10cf217422a9d06f0cc902c605885bf0ba2154c391873d0ade334467d83db19e517462a985cd9bce33f22a9c5bd01610f6e9d48a8b15cd06ee2919050816306ec33c80b08377337c0dd88cf0baa0f6c68583f30e6e2f321edc86d0d0606ec05885d507b617442e68899037602c42ea83db0ba221b434185cd0aa21b0c2a989b9270e272a2e6c3f30b9a2acc50b8d1717b206dcac1838f12e225bc9b98d2e92df22441f9859d0d7a20d448583b3076a05640a891c523de09cc7d345cd8b9a27c42a885538e6e154a485c70f072a223e86a8fa68aa7) (q (ReplayFast.packedGroup 6 0x19a43b289e113d2297433f92e293c327842928a81141127864f088c31431282651d939b14cd1d9651b8a148a57002c51f82e50daa002c2958555148e187c3b290410a4a28223b2c6a10ec9187e3b1944f083d002e338800a87b30174907400b85ca0f6436a852b03de155423f90331806002c17a8d1880171cec005841f201a1d8c0d3904109163a6a005c245034a06a412a8bb91d36122c00543d987b214ae86f90b30a53069488543d98c3e155423f81670a521b540c0894f10aa0f6487d8b8f222a02cc2a58031005e42acaa194c70a4a14ac7a38f5f1fc63dfc8198ffb208e0cdc879461f8cee187a4a2d3fd09063a3a30fc3d9128a253c87d80b30a52059c2aa847f0a96187c855494597ae31244338ab08c3f0f6496181a507760a149b68c2718e6219c57d455581d2458a294c22129fe03a420842e585ca066c83b83b485cb0b9451f87230cee02c451b855514550b9633883ed0e46060430f8dd7156e38ac3a881670d3e4cc436c850501ae2ed433b80b1129e0f6488a80b3224e42ac2948aef034a069c20f8fa11cda2fdc16a8207076608f438883850f5e316c2dd868d128a0b941ee4aef876a1c441c285bb15de4e6c4a28c6c95df2b146cd93d118a52ade338861f1bae19dc28b83ed030202c44a7885507b243ec5c7911501662abc846868302ce449c85584e9176a178c2948aef083e403416c82d51b0e39b455b94f7040a08f43d987af0ed62084352919b1d352bbe2b781a5083a0ed438883850e1e10ec21e8d9d15de50546324aefa69a4e6c5774d9d9b3a2b1435091388c3f19dc95792d90a2e0fb44a7885521f62e3c5578167176a178c30f81a5076a1c44387843b087a4e546138c7326e2382a30fd0fb129e0f64059856f083e187c16a83b30e221c3c21d843d0ada4e546d452d987da1c8c715875102ce4cc436c850501ae19dc058894f07b202cc85592c3034a0eec142936d1bc14b0e20f8fa105b217dc5fb52af8cee4aba1b4c3ed27d20aa41dc8dff2b2a0da2957c3ed0e4602c4292894f10aa0f6487d80b3155e0fdc0b390ab1772141456a841ea157002c85581a51f3928de531939b146d42ae7bc81dd1de940366ae841e9b0f06940d3841f1cea4b84a178f9d245e12447cb431d863a2de2133c3b3076a01641334d2f86821b62534c6f314d10c766548d2f063a37c42b7873d21ce54f438583b51caa4aac9618d869abb437c1dd816722be29fa18ecdf11aba0c726f7d0251bde256272ac1a326c937be16b930b1b6f3a5c243902e863b1cf438583b502b254f40c090fb25ce0b5416582d7052e02cc8058fdf1d2e3bdc855831d1fed357667c86770b1a1cec33890fb1baa437c87683bb050a0b5420f82451772002c6ae8db6977342342a591e517713756338858d034a107c1a78dd51b6f395472495b31b6d375696c8dd49abb14948064d2f95b632a41d38df098f7016caa7802f02bd0ab66dc8d2f055a34c472542ad94e636e44d881410e360ab463d856d26e2111c6ae43a7874e37ba740d0b9289d0e9e1d38cf89c431c9c1c8855707e20b2c75c43a7874e37542928e210446512a38dd3e905521a1e38d83ba8aab4ec42aa8686925f0dc432b886d053e24bc92d4d31889a265e2b386ff0c7d0e9e1d3953d21221cf43858725076a1b5482289551d0234c24aac05902be00bc23e902f0cee0b5c2328954874f361c2e192a10af619dc22f8ddf0c220e9c20f82d91d1e50944cb52a18aae47d687683910e4e353409288e496974c044468b0a93cf02c45a54861a2ea53a48bd445b88b647d439a445ba71a218422d873490c317146b1445b8dfa279c5d6938517e10ee61dc886105524fa41d9815908b54a6e8e18734a3eb06648e14d63a71a47d439c48cb8b1e3f7a1dcc2a90772232c3878d6291970aa443083b911961c3c22e48ff8122023447f832885f74a8488d929b06720bea943c0fb00ed44be8978cf49e5b22ec37b4b6187ca277ca8e445b88b62a1a156d30f072642cc86f862f055a343a4c4cf2d02bd05de0bb8b61131129a636a904492bf0dd44af48cf919e29a44e55211816233ba8e0c199238d32e607f8b56934b2b5c4338c5c92bf0c9c19687bd2421249649289a512be32e28b9c393255d16761f6859c8f7f03bc3df400181ee0002877c33f2b39348e0588d229d8f0f7c76350778792532a7f6c1a51e4707e40b04f1daa221a5a70ac0692769372607995029b2303e4a904d4d87223c72588c08d162131869688a8a9783082c8b94bbb869e54ba2ebc2070bad2a0e0c98fec8d1b081c943443988721a324ffcf231bd51d5619d87548d531aa45e0492593fe24941198a5292ab50ec74b4573947e15cc515471b80b6496a2bdd1ed1c2a05ea2bbcc510af625520ccc1992a2a19ac674871b0aee4e345f84a3193be103a497c053009a541416d48ed865a0cac1b3830a903710bc233c05b08cd1c5e226844912e90666335866f03311bb64a3881b2151066637688ed0e2e06641f98557125e0b549cf492f94622a0a0ccc6ed11da1c5c0cc892f1b221ccc6f080b115c64e6c6c4492f83320ff483b87330dfa2b74630934d1bdd23b64a487178dda43bc39a46ed8dda1c5c5dd81990aae0f9c14291c1081623b20ccc3910e5a0b0c1e8821d125e42cc963918503320b6a497c92f1877036cad1492fa1da0a5c1c8872d0586) (ReplayFast.packedGroup 6 0x19e4a21858f15f219bc33a837f03021b842098293011e059c0f588e707da0f9c63084af0e5e1bb45588b0d1d3a0d8c37785031d1a39bc7538eab1d663a0c758820d06b10a4e00592b9032e0ec44a790fb053e02cc86482cb0cf2510c2c78af9048a19bc33a837f03021b842098a0905ca4cc41a68adb1d3a42a422f874b0b7e21fc8b783bd17fe3a5c7ad902f05263bda172c37f0dc2104c1724a098302104c5044c2f89be117a0d7d0ed035d282637086ef05c90d8e80a833306c600dc5044c279f763b941898fd297ef01ac2aa847e961b2fdc73f4ae38526410a56dce7f1fce122c7f4436381f20d8c8cf8074874f4cc421d400b874e002c4f4c2d713d10e9e00582d705b20eec0d1841e863b36e42238d76855b2b8c6f8400b80160c742ab8c2715b61a1c62483a725aa2c341568c2e874f309c0058adb074d312618e8c270d0e002c2c8953d25aa3142613c31d0aae312c955856f189219ac8e38c2698970c742ab83bb07660e540058c4b2a7a31443359545083a4a72628cb0d1be1312e005858f0cee375467c4c49961a309a18ec413074a002c153831c835f38640d7431d961a0c7261ec3b102a22ada613c3a50016104c18e4c03805e007c0af4bb9a4b60eea005c00b0e622ee447c8b0d033245048e34bf79fca121c7f34bb99772002c3988bf70aae066416c91c3273e4d6a5fbc2d717712f6669f8ef7205e40f46b4902497af4e7c5eb4bb99772155c005873117b2096457c91c097b3002c5dc855717b24aac2b791c097b3155c3988bd78b1e4a722aed2d1072615725dcc2a7161a002a001c0f906660d743ec876b0f82000a586c731033219ea005c413001515ee2bd839104cd2bee59b90830cc92bce23c8e9c95df0fc456bc3910e5a3ae255bc66115630c8c858952c853b2cec215829d08c92ab66798cf122463462540c0b119de348c66e8b0d1a1929a61da90770355299e272832894bb18442c84a3b807200dc75b4a37a1ce0e443938e8a942b3a1c2418e8893d30eec026925a8c3f19c4985838f129e27a42a1861f0e7a037427f87090e0e2e3c26f843a941300f478049e9a1f6486c30f908d0a0a08944f482d50aae42cc97849e9a4361cec20f81a521be43b45dc49e185b257941dd4945a816251490f8e9492ab410481a86811fe924be4978e9509123a42497c48d1d451bae2a18e9c8a573d1c67d43698e1e10ea035c51726620892005c00b00d615bc47c90e72a7a15ec39e90910e4a2bcc36a82d706d2349c7af8e9b031a25a21b4c3690a563a6a1b4c6a30d5a37a2035c36919fa01ac1b485950dd629a2477d0ed1a9a1cb45ac46eb8cd61baa035c06b06d223bc55583f310a923be2ca867b054e4b2c92d801f00b6013423e87659b6e40921b4c6710eca23bc1b48f470cee24bc6888cf5187a4f44552476591de0da433886770eca4e6c6ee934f1bc91d964978d110ec923be15488ef07da0da43388677125e4e6c6ee8ad72a3e3172477c3ed06d21d966288671125e3614a8f8ac286d333ec6c4867727363782154c677016101ae03582a90eca15fc2c883691f3e107420f90b925f2187c68547658afe164439e953d0e161c941da86d512aa3d1c82242a980d637d42bf85910e7a54f43858725076a1b544aa90451a4e34d2035c57f0b2201ac15485910afe424420e83b99f3e0da64cd8dd904562922154c41f20160fd41fb90b904be187c085903d1a163a5c76586d92086193432f865d09de3f7c889902e80d742446fa400b80160e3c1b48cfd04b24e7c19f806b06ee0e3c1dc86eb11ba37e452486a31aba05440ac85c3292e18b46ab8efb0552026c56f46eb9b164e6c6f143779d961b6c30b406ba73e0cfc12c83f307ee4aac16983b30e162154555806b0bbe185c902875086d3002c1b483b90ade0e3c9cf82590dd50aa6a4b93e905520ddc6ff90b3266a0caa375cd8b1492357409c85690df64b8c6fc4369871e4e7c12c83ed0dd602c450b8c4b0b860da46ae8cdb156644540ac82e30136525c77346eb87da0e3c9cf87650b861bac3698369222a167456f810718c629249d38d568dd70e3c9cf83b90b860d3c6f58d570d42148437547658cf62374555452985c62b3a1dcc38f1be90dde9f482a907720ddc230842b2b2a37fc85995ac86d30ddc1b4438fa73e1a242c6953d05a64aaa005c00b0a520e3c67e87651b424e6ca5e47659bea163c57c8525207a368c82286a30cd637049cd8e52871f163c57c83ed0eca40f41c78d1714b631bc71d906902ce3dec2df81b71c050e3e1f983ed1bea149429180b118962f6466d838f077234123b2d2630c3d19fe28f8d7a8a53163c57c867b14d20fb4294903d1bb237d42928cfc8a53150c30f83b901d213fc2828281206e41143408ff68017002c39e953d2122559438587150daa0ed472a852903de411474d8dd70a564b8c68c452b892612348148aa1206514a6005953d0e7a1c2c1da8e552122559436a87150a5214ac7a3904502b243ec14f82d501662ab486491388a5754f484885250a5615c46c28d8d0d4241043a185430b7e2e1a295cdef207a137c2a14529aa7a1cf438583b51caa0564ab290910a5234d46758d2711de4112294c1810a5243ec14f82d5059602cc17245298ae23622172d0451d2e402c7ef8ef7067603e4a3b92728017002c2ab852921d9002e172800b0a56))) (q (ReplayFast.packedGroup 6 0x171c33a845e8af7002c33185c50b2215ea331c24d02ae29a22bdc6750af6002c2e2881d0afe4ae433c866f03f243b46f78d068af7002c1dd81f925710f664978ae283d707ac4d3852112f10f5683783d8871f456425b4363956239f212ac67b05962bba122c5e51d3a21fa0f5c51f0a4a25f2005c00b13c20b5c00541af812612ac5c7400b801606bc2bd81eb048a4ae45868213054e0a9414b829f06c629742ce86f70cf219bc35f86c10d7a4cc447c896f1d3a095414e8da702be049c09580271442345433385c90b763c845ec429d92e64aec4b84255848a4ae40f5800b035e2c3414f82a514ba0a9c14b859d04260d8c33786f726623a7433c88f90d7a170c2df918110fd09160f581af00160f54122855715c21a1c14e94e10cf509161ea81af0af6002c14282a7054a0a5c14f86ed0b3a0e3c05882550cc623bc05d896d14323884aa18245188a52244498a371d2a3a4474786b71cc928de7508e6709923ab250cc3d5054e19ea4b6c96d25da25aa477c663054e0a7c00581af054a0a5c2ce838f0162170c2df857f0bca21fa331c1af03d61644308841e84ab06bc0f58663054e0a9414f83d504aa02ec2a18d150a8e141433d82a7001606bc1528297053e16741c783d50dda15ec710954312d2224c73e8e911d36194c67b489390aa224c0c68f551d7e4b747af48939dee40bc96e904490ab3f7c0c68f4e84ab170c12a46638b22185420f459d88be11942158835005e18dc34d83470b390e3e00583d50dda0e3c3318e9c8ddb41bc99895750d29198e0d785951c421cec4a28bf708fa0e4c191438f871e07ac20f861507aa4c2c32fd43f0ec90f560f581af00160f541d990b307760b6c385925b0cc6197c029947d10050f560d78671001618c4477866b054a0a5c14f86ed07aa341a376c63108ca10ac34d802f28461676181815f21bd0f561ea81af0ce216540058e9d20de197493c43d5853e06bc005863111de19ac33888f90b2a144c1c785c31a2a117c2a385010eca33a46908a1719da2acc8278cda871f06bc0f582559d02107a0f5c1af00160dfc1be837106da0b542ab8ae10d0e0ecc85983bb29c21c2c3878cd924b6007c1c782550cf654f42c881eb0b3a1b3c1fb85df2b4d095642a836d06fa0dfc33885951a0e3a74167825515f6170c93a438fa0de21cc34e42c199d225c212ad21b056a2d0c93c424599ae4bb466a41eb99b215549118696835f06bc2ab83b3072a1bb44a781af0aae21541d98a87072a002c0f582db053a2f5c12a824505820d2c33d429d8ce255120f5c00b129e06bc1d9870f072e0e54859837119b2187c1ea855710aa2a1c0f58d070cf60e3c955829d1d3a41bc32e869c871f002c4a781af07660e5c1ca90b306e2336430f81eb0cf61c3c38587110aae0e3c2c7461fa9c22a44237438f86e233642e188550cd62aac68383d525e249d4a72906f128907ae0d78371129e0df405990b307660e5466c855710aa2a1c1cb870f0e22002c30f86710cee0e3c5fb81eb07aa10ec4a284b10162488a1eaca910d3507ae41a869d07aa117c2588aaf29fe25145528aad1df23f241898ff8835f002c0f592b9048a43eca21837f053e0a5c4a786790596163c0d781510762065c4498855171e28848f78a23106a45848f8489387ce0f4486a870702ce52a48b08bf2858333841609279096203aa1ecd3310d390a762a182b5106907ae14b82a7129e002c16582d5273e07ac33d858f053a107c12a8245035e0ec40cb8c3d166621545c78ce1106a117c74e8d06853b0b549cf81eb054e19ec4a7800b0a86486c20f889304aa2e3c670883483d70b549cf82cb053e0a9c4a78181001619f430f8671083e28dc87d824510aa02cc5c7802f084218dca638a810e7a42440d78a1907b2117c14e84c10b7e2b9485681eb09d22b6c4978aad16ca1d9c3fd84a120712b6e43f8adb17962ffc7398ea71cce3a347378eb101e60ccc8794bff891640ba5e5d01b1d5a3d9482d8f8320ca0ccc77690f29433424431b8245143241bc5ea4b659d323bb48ce4a198e2a1c2431b8e9d087612d42588aad17962a2c3a38c4d14324dc46864a818016253c16a841f059628dc42a8b8f0c6e00bc14f90fb0ce2187c9cf82970ade06941da90df0e222fdc86a8a81053a1a6a540c00b0c6e2154153843b096a12ac2588aaf128a2a0455688950e8d2cc68348d7b1b7a2cc471d4b0d8aae0ecc859870f04260d8c37b8d4f0d7a1042571d02f20aa3a5a558cfd909163f72504d4f50d2d21fe556904285cb0d1c18141678d2e1a6404991ee8017002c1728167257242dc1dd416782ce0b94570855700161bb61bf866f2a8912be02d81c886b339ec7e8848b1f9d0b960b3800b05ca24ec95c42e586b2059c005829f0cf20b9410983630cde0a94165800b02ce344433a82130af623e4511834d266212bc8768da71a0e104474e8adb0e9e117c2728e971eb640bc5718ef6895f1a7c109815f227a00bc86c846503923a743a58b9d0dbe097c863850b0b7a2a048838c4519b50d8e309920286b3059c00586790b290b9695c800a852713545b241678016059c16b83bb03464ae20b3c00b28864ae41bf866f0cf2163c12281af02ce155c1d983952a89059e00586790cea510c57c866f02ce02c4ae08cfc82cf002c95c8197076205444a790fb053e02cc86482cb052e) (q (ReplayFast.packedGroup 6 0x31b496882c122e600bc4368393129e002c0d784a9238a0394626457d8afa1cdc636839325a20b048b98323005e002c33088972616275c2de8c4c912f16343974737858215f439b867918da298485992d122e600bc86f8393001619bc16b88b91566225c4ebc22113ad2ace2de8613252a313245cc45f027215bc3078d108e6f0b046368a6108be15f4859828525a245cc16b87370b1a19c439e87090e0e10ec45c8e9d24ea13fc8ee948a9173338c6868cea8e6f31b485982d70582298422f857d10da253c14292d122e600bc01890df0726002c33d8737117233e493a8897a606225a45ccce91566285c66d8c8d23d234ca39bc1390ade183c22f8737128a33a46828d368afb2b9c33c8c6d25a20b048b9839315ce19bc530800b21be42cc14282d70afa1cbc191457d827215f422f858f19023a722bec8b917b634142be8cc3271a4bb469448b999ce33b445c8bc89a231cdc4a28bdb1a0b4aec690853d0ad91cde22f89450e6d32068398aeb29151cde676873717912b9e1608c6d1a0a32045734d0d9a221912640c00b21662984968917307260b5c64083230e7611fc06b80e72ba932062a1845f21be04e4859828519023a746718d0d0dfe15ac67a8d11a5da113c6a04d0d8c8233ae68d8d1f2866348a671cce719d650cc9084c81a1be04e485982850ade150c22f8c81128a15a437f864119e932062a1845f128a078c6408a07286a338a573cd05058231b4530894f21660a149689173005e0e4c2e4872f2bae116c5734d0b8c8a393a682c67118da4b44160917314c2253c017803121660e4c22f85430b1e2be44498cf985ae2adc74e489388be224a679c2d704264a720f2c1b703c90e9e22f92e70e1e1c442e484b5074e1a52678cdbd0d463702637d499064d31866308c6f1b5533be9928df099bb393c72994331c892e3e388870b171d335e29e8cd5883215aa4f4c3bb07660564388870b0e1e27a2649cc6118e74bb49928e5692d30a941538297035e31cc38787070c6e0ed44a38969154531ce34d82e50d2931be223844d1add3186224844d1a8d312e4338e4a971f539404984b5171d21fe834887e9893538454894e493d306bca724693845608a465d45ef81ca034c624459d8bde185a160c9e90b3a002c63683932166437c15282c10d2619e40af8127112e034c07382210426537430b469398da0e4c00590df21660a942ce82c102be049c44b92e722120f948658671180611f4153954f0e762d64349860f0b8631144a28cd0858331b41c990df23da42cc15282a7001616540af8c032a9e049c44b80e7042626dc23c88f90eca0b025a0c60f12892b6e622875395b6289a2cec00b1876002c3a9859d1a2231b2579c6790b2d2b6e6278d612a7e32524b6c0e922051676005859d0ea74b9c1c984088b3b167433c859118960a943a9896d076a057c09385bf04ce002c1308c1f0bca102444b80d32656412a2cecc4b054a1d4c4b683b502be049c2df802f04ce0a5c00582610b2216743388c6d112e550c06980e70442486c6289109265612042bf89b715b516760058c4b052e0a9c152859d0ea625b41da82670b22057c093802f04c231b444b80d301ce486c99589b715e60b024b6c393150e543c5eb47538ea619e43a98c4b054e0a9414b859d050a002c13085430b2219c45a08c61150e00cc23e83b5024e31b444b80d3265626dc74e896c98db002c2044c6585ae3a72630c02f02be4fdc1da4c5d89024f4c96d80e91da11d4e62582a501760a9c14b859d001609842cc8c1f0ea62a1c01983b5024e317477b8f9f1ef60774a754c5d8b32102444b80d301ce2bac9958af298a752b43b24753805e057c3a94b41968205ea5edcd371a5622e45ed4bdf97be1a52628c0e501a60e0a626c1d1112d312e00590b3081131261c19444987b11fc64983d49347150c4a249579362268c4ab89ad12fe4e0c49c4bff883215a2258c6cf09621a525f9cbf31b552d965838b6513652fde6f18bf3a5da37aa5ebc70f15562a1a573c6f317ae2f3c7148ae71add2f5e72e936d1c9d2f3e9b686451ae64bb42278dae916f22dc46e4bcb860628225b2cd7b1b7a558453b4b0d8a0e1a7257dc20d1ef92bbe2b68d8a95c739846be8dc121a6394a570cc1f0b2627862f289e0956318dc0b390b10db92aae255869a95031a847234a699b4235947148ab51c6128de97689ac94330b5c4db49e192f2410a4d3c44f1b790f861f08dec92fb29dc6de8e1d1366560c71d4979979e37e20fcc1f921bd25ce255846e92d302344b44971811a024c06780dd267525a604980cf01ba5374273492f94ca23be7068c7526e230a2331c62b17a915ee82485790b0628e21acc4910916404212ac02f08c9002e1ac825500160eec169841f049a24ea1acc2550016055c0ad90b721f2020a12ac00b0b8a002c33185910016095439e870b076a54f416a81f9083d095600585c7001623bc2e28c1f04aa4cdc2bd85430d0e192486784610aae0eec0bd8429125e25a40ec841306b207ac7568f6500763bf40fc8fb2925f095400588ef0aae433c0bd95c90775095612a82a725a923be0ab941e912733a40dd42558016171c12a41bb8a8606ea12ac57b001617142a1866311f2256400585c50a8617040588aad0bca419443f8ce904aa155a43fcd3319b6148c68b46878b8e117a2bdc57b0016) (ReplayFast.packedGroup 6 0x164251bca3714524b9c4d483b315d20b2c133914a93534b9c0b9800b050626a41d982670b7a098460f85931336334458089b706ae0b4c7ca4bc39ae6378a51bc2a7117238bc1db4a29876a300c6368467027205cc00589b3212201ac2c880b107660b5c5a049b39bc626bc6c58c8b0ea526a65b289b292fb28a41538285001605cc4be8d69135126be4bf89af156a262a4d4ca37135d25f64d489608aa7154c4be457b94722944532857b1785361e53482331bea33a45344d7597fe365c6dc8d47114236ca6b9cd5724d2362a6b8c97f135e262c55a89ac925724ac4b04c8b883216ba62ec9a91aae29246688edf1e1a026c62e4b6594ee08a45b249a9953e280c64a9149193d24ae49c897f1256322c4d44d69882e08a45244d5d9b5615d47144d4faa1a180457a4ab79352437449549319be218749ca89011262289c6a38d99156d353685195629a6f05ec60f8f609a6b1af437b8fc30d2933166628a9e96032b045808acf156a2bf2674c60110ae54322a9d3230aa6105a636ce1b11710a0e6368cc0833322e41418e1b1bfe10ac0cc4cc59406325434993ae98db331464a8ab5193d2a1e34b86990c6e12da2a9cc6d127105ce0b9951508b607e469a86310e521b2454382cf0aa52a1e0b9829f2a2a116c69a866b1d9207e43378ce90766195c36495530c621ca4196946929ce014c54384310cca0b444a24d3582e6545494d4d2ba4da1d420b9c1730cd605cc8a0929a9a4f151c4a24d1f82663c3a00bc42f002d346e388870b29ca10ac2de84b7257e039c9004d199522066618186d1258105ce0cc866f02e5345e2df861e9a031cac9e290d9277933ae31d906c97d3288434b46b98d721a0a5ccc033096a2e6257bc167012247bc680803295d30a5c0fc86bd21aa3e9c93d8707154716ac3a849ff821e0b6a468c1f90d7a129414b88d1111e1af429d853721aa3e9c38392210ea1234614b88d1096a1982468c2a5052e4dbc551488f837a1c1c44746cb8596306a0ccc73919d60e440b9872d0586066431893bd00160664161872d0c622fa41c88b33043a15bc39893f92ab227fc61d8ae911ce575c1918af911a2199434f86cb19c2535c6a995130dc92ba61c8800b258e42cc8c28af693ff18c4161872d0d922e5419184790da62be2468ce111b1105ce0b9873911a20a1445b85c3179e44ba468c55719d505ce0b98ceb07fa23420b9c17311a32ba439a48b78e622be20b9c1730e721cc41df89fe82e733ac39c95590e6205cc2ab829721da0544142872b072222dc015855f0e26186432088d0916f1cac45b4d15a3de22dc3898031214d2bde1e888bf05b522de8f7803315ee1a5434d86d1060505ceaac93f90e5615bc1c8800b0b7a22dc2ab82972bae156c0a881732116474a689c61b0ca934462888ae49a1b1a9c5224ceb83f2116c68692d1072642cc6758d1117b933ae686839303f2116c6b185bd21be344c6018ceb2535344e0fc845b1a1a0e4c968917321663446671929a9a1b002c0fc845b1ac64a6c67cc7290d9218c49d28cf90bc21994203906f068a57a2682c1f90e521b243188f6719f22f7433284312aa533e683f93e699e71ca43648cf324f106f635e81bd0ea133ce837880299d71ca4318906c98a707e420092d107fe1af485984a50162437c29f866f0726002c67592e90b22307c9858c5299d702c435e84a520e6163c9858af918a60b5ca454c5388be314a671c6370e521b2419182cb17293346119822914b5330e8388c0c93db392c6b78e451ca627b47064c8d999229cc79e8e368c5f35c4691461f8c5e187ca8e469392c21a4c50145638ac65054706461f81ca0c144ef42838c560a0c30f4a89935e38c46628e591aea148c5444c819b722b3c62b886717f931b611489c698bb050456743d5aaea0f52626c0e90589312ead08d76936b26b46d58e0d1c0e29924d8c9b113661a8c4da4bdb966231848284bc98e8a33fa5d4d2db18ba00c4330489992ce22644b5468f8c721a3a589cd1307052b9e30c8640958b2ea4a454ab78e66355a559cc7505c62bf2537cfb5289d224e2278cd08d1f47bc347809102cd1cbe0bf81aa85830d2c624807f05b507e616085c503f10a7619190b116250916630902483f30b0463692d107262f7497380150c6e07e4122869515ee19bc33c872e848b31b4160839325ce00549688bdd03f220d497490b3054e002c16b829d0ce2117c2a185910afe1bac23f85c104891bae0748a6e853b31b485982d705820e4c973801525a22f740fc883521be054c15282a7052e4ba433d8ab708be150c2cc8c1f1d3a224a0fcc1f90cf2002c3389223069a29ba0fcc2c118da0e4c9748c1f0b32437c8f690b3054e4b445ee82d70dd61bbc2e381f908be26dc4ac829c8dd719ec32e91950b8e10b4375889293af19bc4eb4ab18a4a2b12294cdb90a52315a254c4a9292a3cea384c7090e0e10ea1b4c71106d1275e14f94a512bd22e615394e0912f31d46148c4b15f9158e2b685630acd20fe06a80d70db91a3e36a91ef0d1e036c55847378c8a3372330c63717bd0d061a083828afb20fc47842c18afa170c16044a99b7e52146dd42c18afa31b496882c122e642cc0058661095233ca330c02f072616fc62644a989521cec2c744a998da4b44160917310da15f4254839321be442421784e70b1e19e490d44a98afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec85982a702e616f42c7845f11660e9e57c9024855b002c0b9817b21660a9c656839325ce437c09c8c1f12562d945348cd119d107260bd839321be0ab40e481f90e4e0e9c85984bd21cd0e9e0e4817b21660ab40fc87270596221a0e4c17b21be42cc152839325ce0ab45b082a70cf201ac16b845f0162268c39190911c3e072486b860304490e3e2b1890125da378a156c17b21660a5c1c992e721be187c5b082ff05ba04e4153828525a205cc005845f0b920e9c0fc82ad071e45cc1db83fb14fa129435f8d530b39158e4688d6f14ca0c6457e43b78c6e183c0cd84a526623c8421d82cb1d3d0e9e2e4817b21660a5c1c992e721be187c5b082ff054e19ec35e84a5080229f21c7c8b305062344685906b15f90ab645988f90ac623446d5417b82f607e41c783b70e6e0ab21c7c17b02e607e4a8a9141071e0e9c14288b319de220a1c7c8b9076e05440b9817b03f254541c791412ab20e9c14282970e362bdc360932d11ba2e622adcc3b0ab522e60b988f9117222cc1db813915dd22e60bd914103f1221e0fc839104ce0f421c7c17b03f20e3c87383a702f607e41c783b725420e4439384bd833623921c7c17b074e0a9c0b9838f13da0a1425e888691673184aef488798e627b21c7c3b702f607e41d3838f0e6f47d416584378e4e0e441e8819b21cd0e3e0bd81f9072205cca8a9141074e0a1438d829711ba0edc1c78bcd0cc210dc152815123de1c4c38a813921aa059c34f8cfd18c21d144688de4871f07e4a8a82970722300c13382cb07a21c1c86a838f17bd1c6e39b890125da33721dbc17b03c90e9e0bd82ad8aae07e2122c2bd057e2f2a0f2d0ed03f1066664980b082f705ec0f281992122069c03586770162117c70f8679134506660cc817b03ca0564122829f25ce3b1c6374245855a0e9c0b98af90b1e19d4058845f04890e9e15681e526fa06640bd81730cea0e9c20185bd095e1c6a1d3c0b1027216f46308cd519010ab615681730332079409c8af909020a9c96a82c1887a15b46dc8db30a522ec46de42ad82e606640f281390b7a37d40058173195a35d415683b70d4237aa0ccc17b03ca05440ac819925ce0e547648033058219dc70f83a686971af469542c182f607940b98199053e056463782dd2a2a330c6314199833219dc05890910cf205ec70f854300d6079422f81a7128906660bd81e5110e06643959141072205440ac81730582575c2ab419982f622cc443817b03ca05440ac81730b7a1204153862b117231b46ff842d069631243858198910f05ec0f2817302a2056444388bb07221cac1608d14921731e45368e1326e230b2482c9a71af523c670e8a771af62c1c63e809b036e3b32468c6430dfe186c2b58db2917705ec0f2815902a2221c33d88b3921623441d9488791722fdc6ff8d1883cb43b40f248839ade299457e85ef06311d4e0db8dac8e371cac20294b3117603ac2a0959083cb079432b92cb07760a145e78ddf134a30122f7cab31c9515ee6f88c0d15be219c6314467990a08921dbca4515bd079687681e48583231448388b3156a24120f2c1e5058202c422f8679076e150c233453d8a4a148450e41e58cae05ec0f283bb076a0a943878b8e83cb05cc16083b70016195c14181e507760a1432284bda5da2402240c45f01622be42c7854317b50ede0bd8e1f06420b0433d43218cae242c46883b68583195c0bd800b0cee0a9c315867511724b3c68d8dff219e1c44385858f05822c4c16c8111036507966b78c7514ca38a47068afd013607920bdc3210b7a10fc240817b064212f41c8872b2a56545409c800b0b7a09840b9892b0b2614f433a8d011312013449489b68a7b0c840bd84bd0b7a0e442408593183e002c0b981392a2a4df44958261222a26a41538cc519a23e4476f8f870626353a240c17b097a0e4424044bd86422ba429e817b02e6002c25e8c1f0b2617bc2bd829f12bd17be2c98c1f02e6002c6fa857b0e3635c44988de28af7098409c937d1256331456f8a491aae334461f453d86422ba4005865702e612f41308c1f0b26266c62e87c50176006c69b44bd8b7a0c82257c90910ba221c43588b3110623c2240d2c7054e12ba190c321087e05cc60f899b1492362c20c8df686430c843919091090202c422f817b00d6183c25e8989009a251225ec3212122183c24080b108be119e035959712890c86240817b06420e443958d01057a119c6018cea88cf0c841c8817b090225f2190c173090205ec005853d0272300c25e84670af60a7c9738bb91d8e014c1908325069e17ba2bdcde312ae1d4c6458c808a7b05cc2408de302f6195c4ab8c810b2a23e422f80b10a7a55a42bd497da58e12be1658d00890319d40bd92cb027205cc33b8df511f235d20bdca29072225f41d8839702be0134029817b065a0dcc1b38321180631b4387870b095e002c20380e70902349c05845ef9bc637d44d792b315b505ee4be8a29072e057c026839102f605cc00585ef0b7a098421f8593136e266a2f7ca2912fa002c1c883b1072a0e5c0af804d121617bc6018c6d0e1e1c2c257813902e626cc848806b0162164490085df29b225124bec65716820eec21f897c97ef22e47de842b08dd2d0632b83bb054e25f4848806b05ae117c5a080b09603034c06b8c86946f0a145fb4a29945228dc574d0910b7a) (ReplayFast.packedGroup 6 0x378c66b8d8a82f705cc005801703f233e42bd4159a73602c20abc6e5272a14846bb41538cd6005e00b8159072642cc86f817b02ae43840a981cc82af0564859829707264b9c86f81571a2e005c0ac817b07fa1c9c33c90b3054a0e4c97390df25a2055c0e49173035e18dc41a909f15ca20fc28291ad09cd072600b817b02b247d4859417b82b2437c859839325ce055c0fc83ff02f64a8c2e385bf16c105ee00b815921be07e4848856f0cee02c4391867902720e4c97392d102ae002c2e1859122e618dc41a87130d3e153c0bd8569192d05ee2b48d89148a2ac4372415982ae171c0ac81e902f6072421b801682f705640bd8369002d07a6876815882f705ec00b81590e4e0e4484890ed0b22066c0e483d082f7005c0ac8689254105660ac801702ae002c0fc867902f616fc64281e882b30d640ab81592a2a005c33c832106d31c9c0e4888686b3055c0ac9515002e19e4848817b07650a7e5fc8359142905660ab8017001607e433c909100d615bc20c829f25ce3b242df86570b860e541cb8591027205640d39543035e2f5c01982db06d20b741a7843d08ce1a7c373856d17f641c462a4419802e07e4848867902ae170c1d9c591064325a44f4431d8b7e278214ec2f916c1079660f8150802f055c2df8157002e0e4c1d98285076a04e40b981e50b862be425e41e594c2005e0ab85c702e6055c00b81390b862be42df815197fe362a00bc1e502ae005c0a8829f25ce3c541ba85bf0e1e0e546188d35065907ce35e936f0a7e3cb20a8c1570b7e005c0f9872b0642055c18e8391080605cc20c84a502a205642ab8297053a170c57c8405215202c42c78c651bc614fc69888c4894b300ca958cea883319d400b431d8806101418e8556864343b40f9431d8d7a4dbc29f84a483e70c740f9813902f605cc29541f382f607cc00b81730cea0c841c0cc8102e610644978af9129a02c20f9c17b002e19d40b9800b03e50a0e1c0935c802f055c00b85c302ae195c09c951502e616fc295401782ae16fc294872b050605cc2a98151002e28dc2ab8528802f05ccaac839100160a9c00b862b0c5a24244358907111221ec4864017802e192a2a9d0ed0a53055c2df85288a57318c5248d8b1b9a55fc0db9177184514a60b98529121602c452488ef11d6113462b8bfd26e2365a294c1570b7e4b2c09c800b02e605ec57c8bff1bea327c51c8da1289a33b21dbc9ad1aba26d218ec5bf02ad0a0e0ab817b0b7e002c0b9831c82b704e4141815a871f44541a2834a863b154c5018c390d2632dc0ad90f48507307c2c98ab71b163344ab88a4883e7098460f8de30b2602c46568ab71b163344524844d02823e9463d8f0c82f7170c0ab415b940625840a08c9e82af05ec0ab83932166437c974815302b607cc0e681f883e7056c0bd815721660a9c1c992e902e619e42e283b682b7056c0bd815702e60e4c97485c10b8a2b820adc15707264b9c85990df02f607cc0bd815707264ba497390b307fa05cc153800b02b60a0c18e8d710b8a361a18ec93503334c8c6fa415ba1660a9c2e28c5282af05ec0ab81f907224fe4876855702a607340bd817302b6055c0fc951522824fe42ab828519620e3a0abc17b02ae195c9738395053e056c0fe88ec82af05ec0b981990cee19e42e2852b02ad0b0671586d884cf033c0414157833219dc0bd815b0d0e170460e85c50e464244005859100d62c049748b6902ae253c05b8395072e0da416b8d67216235320ccc17b0582155c142826702e643b40ad83910e5644548a0881b27f222cc60f85991ffa06642f742c185820a9c142817302b622cc67788968583099c0b9817b077604e45b48c1f178619d4005817302f62da46fa85930776307c0ad83b30e221c2c64e81390a8633f41608b3120a23ffc372831d0a521a84544438f88be23e445985951ffa31cc2f741bb88be02c42a18c1f0b322f6a0adc17b02e6002c133838f03f254541c8914127f243b42ab813902b6054c1428297187647bc5ee81bb0cf2198460f84b5097b2ffc5f941bb88be150c2bf8591187a31940e681ba871f05ec1c7936f0b822f74018888f2a2a275a1c7c26702f605cc1c784bd294a0eda25ec38f04ce05ec0b984bd0a574fe41db44bd82f612f4974870f0e161c444a7815716d20e3c13381730016120416b85c129ca2c042338093176a02dc36882411acd12f61c7826702e60ede21f8480871f099c0bd81730cee45c460f8597055b37d42a18cfd20d240f2133c5c502f5073639386ca83930b2c2ab417b876e05ec86f813921660a9c142839325ce05cc0058267219606d42b181c90cf22b8c646934f1bd507262b1817b21660e4c973826721960a9486f8d0f25a207240e688e7076e07e4153828502e60ab4393881b064612f42a1828518ca14ac5e48bcf112a348a156cae30de62b1c3a2426782f6072485982a5054e0a5c86f839325a20ab4133917302a212d4aeb8af70d7e117c23f870884cf0ab433c800b02f607242de90b302e60e4c97390df0272099c2c98261143224aa156c3b703f205ec85982a525a2072486f8393055a1c9caeb815123e90ab62b181c902f6437c09c90b3054e0a141c992e725a205cc15691730b3a0b741c7459d896a18dc34d45638b7a07221dbc1c902f642cc15383b70cf201ac16b845f016216f44d143b78392)) (q (ReplayFast.packedGroup 6 0x17a122c679123624fc4b58967028a158a02fc5c50b86117c1f881610ce20f9c39381d31202251491f805f048a23b2480d0e70ade19e433888f191de1f7e3ef856291df339443893571a0523b609b95dc91cf164487348e5a56e461419442c18582089246ec96f065914f6506853d14b123568d991b486930d24206489d8c562274a7048d1942e29b453b8a79144e1a9c46a48c7850a5382462ce6117ca025c72d48bb80aa29c245cc03d231522766ff8bca91331a9c726429d8c6e342414e489794e605146dc4893959e05144e348798a7e524427341339d6e04cc18a8f1884a30fc420f825107de2232436c63119c203ac586866490d7472c6574029811a00640488029011e4bfc43582af1d6a3c3c20e81328d6318dc0e391ef164202b4a0e46458c224baa320c9c7027e24e22b1d0e70ade158c2e18d31112615b22b1d0e70ade19c41f980170c820d3c2e1856315860a344368b6b0d622d9a320c3e7002e058439387090ce2170c2b18ac321aa18f422f8285051a21e44de45638c8a190430d85628457262c6d0822b147104c609890d902f1223e194832d04e60a9a446c0eb14424b3476842458cf21c3412288898e4e1c3438893bc829f0e740a7487f9afa113c6e04341907e0d022b1c63d1a82113c2b1467f90fe38ec33f8d32910f4e5432288eb16f20a3457f48838a4a29ea43dc4a71da121b631e8b6f1a62279a40dd4592b891f7e44f81772866249a3b0c4050a7d1cde165827924811c6e35e93550ea2088429f47178122557a384c02d07360af460d46e7a3464672368c05108c91b3e02086cd81e24632365c1c707c91b2668886948d7f4a3c16a941c8aa7005c2a946b986e20c8a34dc69b15f63d1234dc20904163d72349c10101f23a522bacb051515154e39c85750aa5160639889f32a0d15d632b8371064617142c045538aea154a1fbc3f707ea2abc58f870722c11a1e0bd94828cc70a142be466185f228c232bcd630b860e5a325c69f24f118d617c959325fa2a2a319c2f91f021b34518462da7164a9ca02861f8d7e096c59645ef87122ef21cbc01707020e5c5208b751c2e05146c1452b873e14aa1cbc017072e2aa42f78b4f1c2e051469c45ef939a227450d457da1e21e221cbc3970af916763188b0a8afb2aa4227840b1b190e5e39f8397155115ee072834517d115d68df938d1519158e2248ce68abb25ec4c2844712d5156e38b88988aaf1b8c3ef4553975a1cd21cbc63d072d14ae31c954a8a53527c33144b18c6e12c221cc50b087112f631b8aaa895f034c8a244a5802e48f2240c3791c49119e1048b16886f03a4acd443383b2245a20cc1d912790eee0838b10876f102c44f43b385f24aa44ef8ce114110e5e227844924210e5619a8760870319ac1b4c3690b8a0e021c8c8d523ae0e3e34f8f428703005c39a871916ee290c4f18d8486d31cc46f3435981d243fa191c24d083d0c865ac9598854f0f9c61842a5a6a6364a14bc2f91e3909fe8c3927284af527402b941c848f091c12b8a2083f309ac14880e083d3126434f92c0817702e45ce80ba83cb083487241cd8dde3a720e4c4051c1d06ee35e8aa324f506be459902482f71b4436780ea82e709fc618415b9aca351c2ba897e82b30b740abc49908dd054606a836b068a46d419484e30ded02ee620923f0ded008635e927b0d2a1c1c1c74017801605cc00b802125a20e4c05d95150e5a0b0c59990ed0aae0ff48a08125043a04e41428297054a0fe460d8a350c6a22340cb93f9186e066c191855b0c3e4d2c33886650d3e1ae40a88af912f22ffc3a48dc082a3185c28980e30dca22cc68540bb802e19c40fc81510175054e6d0844f1ac9054600b872900420e4c968886d22e64ba44a790b321be00c43198ce30aba187a05dc01703f202ec0b9866b0b8e171433784808177005c33781f90176005c2de866b02e6054205dc021072602eca95801703f21ca460190a70e2618c4973861e8177437c010c0170ce2005c005802103f20e4439682c31666087461d840d01d20d3405d8c431a4902ee1c881af1665008600b8021017605cc335866f02a316fc2404021802e002c010815103f20e4439682c3166605d461d840d1a4a03a41a68c4282a305cc05d815302722be40a84153a1da00840b9801702a65294682917116d20a1444b81571901054e05d817302a6195c09c852a82af4ca4683415382e602ec0ab81530701055e67980168043005c010894903f100860b980bb002e1ca40ab839105862ccc9e2866b277a009c0108125076e18644634157801605cc05d80171912055c2be8bdd02b637c46c581e502720eec15381591bc5056e00b81730cd61b2441a81ba82af002c0b980bb04c2056c0f240bb8b7a002c00b817b0e5a0e441618b33043a0724aac8d1d0176155c61d840d11ce22341a683230cc902ee00b81570cde02ea0abc01702f60b0c1c88b330e5a002c0e48d1d039a19aca8a8173153e330461c8cb71992170c9c18c94817705eca8a80170e5a0e441618b33039234740e6955927f2075c33581730b860b0c39684af01762d2c446855f085a10cc33288b301621a7c4788a4502ae2bf20e6c6310d921f2c5ca84330abd072600b817b0e5a0e441618b33043a19ac0b993bd23964b1c1428ae71bc506be10e8ad682f7170c00b817302f6195c33581390b7a) (q (ReplayFast.packedGroup 6 0x3e5c7a980ff024118d62b783cf0336200c53f873911a111764498a84852f18ac22e85bf05f24aa4a7e897314225224962863513be18cc83c859c84af18ac58a82f929c20a5ca7d8256877f1cdc67b8765077e33f21e6c3fd07991d963b2867719e91d9639b863d016233fc44a87650e6a33f23b2c67919f61cdc67b863d016250cc67f47378ce233f433580b1081633fa133c01904cd1c2608d88ae8d3b28ec03b45738ae62922332c65309f64f8a330c069011613cc3c1464586665102183c015060d11be749843f9d32167c738443784e6005c1574433a58a1c3ca7e44198d4629ac3a4859f22e90f56237843726590f362df862b2b160be422e84bd14220d3496289df0cc241e459143a3874611e21dbc5c110a10e76079958e86ef13ac26191a086bb120ca9d431da2761fbc27c8a331fdd0b0e5aa883f290e1b7215ad0bb1719095600d8254855b0354937424588fe11f406b94ce83fb13f427d903082f3526c78f40798666091202fc00300f202c402f866f0ce2165c60f81790b8e0ab20bcc2611f3e2494698822a80bf01e4395870900be0ff40bc843f0b2e307c33d8fdf0dc2019c1dc902f03fa4f5ca56804d216e020c0868ef7207a3e7c805935509da0d746188dc91fed07f639583b9183e165c05895310ec906be15a8ad482f301e42c89091183e0e7479840798b22000c4738c1f076d017e15f82c3035e1cc45d185970cf60b4474b805f0e5602c41dc8765205e122c81e84050a7e117a02fc1af0e62165c5d182d11d2e0b2c7e3803b059e402c07c82c300be07640bc95310d1611f43b280790ed21dd48ec81fd1ded05e679885c102f1017e398859717460b3c168800304c224b47cf955702c2402c1e5805e835f000c18e86790b2e307c1bb85c7035d0ee628b93310ea10ede4f085c106ed06be22f81ae873b504c6c54377983e165c13083b8863b0b0c473867a854f141436e400380060e0400183f3054e19dc2ca88f90b8a05844a58f30854f19dc2cb8c1f054b19d418e82ac848b0a44a2041cd8b8a05820bcc5e5208614545d58143170e363205dc7391295017e7ad8e97077a369c798881f02364492001c3f300be0b64001841e80bf02ec396870907ce05e400192eb21aa19bc16183f107de017c20f837d07b621b40e68f25048a16541bb8617105e1992122c5112399073605d817900064bac33782c307e20fbc396870907ce435402f841f06fa21b48e581cd06ee23e48228739200e26c20e6c05f0b29000e05d82c307ce05e402f841304a6096c20e800327ae24ec85b8083003643f42ca88f90549000e0bc841d04a602ec39687090586193402f841305b60734186839d048a2ccc8628da711f23a5c80580031fbd09161f38cd3032e16f447c8f7b1e620a9c21981b70831073612983e711760abc00d805921fa165447c9353054d02ee02f824507e20fbc0bc805f04a6096c20e80eb0cf602ec9eb808300a221e41cb859511f206ba05dc17907e20fbc12d80eb00be107405d867b0a72094c16d8611039a18b415093eb111d073620e82db07e20fbc12d80eb0cf614e412983e7265a22ec2e18a2311f2117c5a381cd1a7e2a9205dc3f107de05e412d80eb07ce017c33d8539017618b439b40bb82f20fc41f7825b01d6017c129841d073a19ec29c83e7079a0f1c83f888d0b86545c47c845f01762f621cec61102f10d96016801b055d09467ec84f91fc105e602f8597183e05e40ec83f107ce094433d864d0e5a0b0c38482a706ca4f5c4358b33073a32f43c643659f3e0d747ef8e97083e03dc1b88cd907b63fdc274939286bb08141018f5b19a63dea153cfdf07ce0fbc20983bd083a402c19982bb0f821f6415393d71276364a153cfdf20160ccc74b82db01f20d74186932d27de34fa128c3f107de0764209837f257255ac80580eb054e3a5c9eb893b1dee3f1c63591f704a20cc47fb42a789d2402c37083e7082603e41538ff704a20c342e3836508be07ec96687d7204a3bdc81b877524ed09461f3825122290a9e07c806303b20ef404490bf066249747ef87d70faa46c43ba88211eb61efc1048ef703da3dea122d2b90cf5073e199911082f3017c2cb8c1f02c23cc41db894a80fb0584798405fa1ce239c322805f0e4e19c41f88709054e19e436a88e70b8a05841f390e7082601f49eb82d905ae0b4444481cf02f23c7c78b8f071e263adc3088f0b03ba47e20bcc9130ac644e2098cf2f1e52120c795407d91ce171402f87270ce20fc4098816102f2240c03e417982f2239a03ec07d132505e630890e680bf19e447385c502c21c9c384867107ce439c1f7864521aa0f5402f93d705a205e45048f2519a629fc03e8a4082f3439c32285c308be05842b786150b7a01f44388f2f1e523cac24188ee80fb19e433887de80bf239c2de90e70c8a19e42e285c307de0fc4393870907ce435402f867107aa23b40bc8c4105aa0f6c1be845f0cfa05840e98a7f048a251403e8b3709fe3c9434e407d90d2019c4a281612ace00bc08c87a32a4621f403e85631e523c6c75b93c91e25158e0bb889f0d4e249a122c67921ce19142b788ef048a281c4e581430ac505e639387090cf219c416d82af1412006c0bc8f2491db19e487386450b86117c2b786710c2a16f44a288f080bf19c4393870907ce439c32290d507aa0f1c8d882cb0b7a) (ReplayFast.packedGroup 6 0x4247728037010a044c7c480ed01a613f410393c70ed611cc43491990b5b043c08980d701a60604903954688e739f47c49267079f0604aa3818f08e5038e3b487750ece09dc7eb81151faa0cd40878e7d00c604247728037010a044c7c480ed01c620841028f4f025a0f3c2638fdb0b6e40040eb81d90f7e0f6e1f18fd2879f028404f831103b24d047e940e381a6035406784fb09ee3f647ed93bf0b6e038c85d4277822a3f5419a810f1cfa018c0848ee5006e02140898f8901da497c7ec84fb07b63f7c24694d10ece1da43b788210eea1f741038203040a3f847b78f4f04ee3eec8ec83151d9d09de096810f0226034c067925720ee0f3c59e82770b6a0d0a1edd25f1fb213ec08a8fd5066a043c73e806302123b9401b808502263e2407680d307b64f1c3b5919904ea0604aa38473a3963c5a1edc1131f12034c10382031fc23dbc2d694da87b3118caa784c111c23c5a1c7c8cf12ce281c09f8b3886fb318c6c58b2516f90db6a318bb2852f2c5414b4369a2da0a149ec4355a2da0a1420a8b9f24990bc61788328867b173c8e7838f0e85055e16e81570b510c5ea328684860f03dc92142df8e421c7461a42bb802e091a143c64908bd091e2e185c5072e19e42de85c50b860aec31e88b305be091c5138d61198e351a123c2df0b860aec31e88b3050e0a142e28617062e252c183814521a621741238896862f0c1c9d185ae860f33b499293ff1b721aec6d942df857616f42e18b8b16b62db416f884685770a1c2e285c30c2e088c15d8ba113ba2d6c16f93af05462a1216fc5c316b62db45a484470b7a2e2c2a885c513ba21dc30b894b048e2de424e89eb20f50aee14385c50c2e088c581894b04b2105c49b42878cea1bc42e1845f0b8a185c33c866f11660a1c16f82bb1f9a53b474e88f3216e0cb4866845d1e6d0b7e33c88b308be408a15dc5c30cf219bc14388b308be1224a76901e850f348466d8ced156a34a2140c48520b21fd43f28588847716dc8be41b18ef213d404580f11c7a1e1411b828705be0d5418b41558a06367a09bc70d0e1e04da099c1331a3d02260449270818b0b640d8837f06fa03140aa83d9128a171c22f86770b8a163a062c37d06fe03140aac5d10b8a0da2062c155018a093416c8e7482ab03140aa82d91d2206c6286823b01b2171478483f30b8217aa0aac0c52a6a055416c8e9b0ca60b3c73e415584420554a9a8427018a06040ec837108264a443fa87f70f6a447414082bb2232081416c81b11cd50aee74a9041059a0b4c7ee93db1f890a060c083bd0502446474a9041059a3a947ee4281877a032410282bb05b239ac1e58e7c8477143439b4155818a1d9493e40c58eca09340c081d906e20df41b6841300e60884062878d233a1db43da8155046e080c11d8f77011e4a2c341850d207640ac3aa81b107963f6a11dc181049a08843c6919d0eda1ed420981d902aa08ec11b82030ece44cc3f780c506e240642f8807303620ef41f983e70bda14347ba83cb079e23ec9568fd922a23fc20aac24d0eca3e6c0c0824d04421e348ce87690eea07640aa931f05020c1c28883db011a3b5a183c24d1f450a060ec8181049a08843c6919d0ed21dd40aa931f05023e6476b850d011a0f6a140c24d0eaa0b3c7c441b182fe483400d930482ab09347ce40c5844201cc3b2824d03b20dc41be81ab02aa06c406280f701de03ec31a8fad1dba02340f880b707b63db4260850d0a223eac7db842705021fc43d287fd262e12841e9867d0d020cf47c7428188e60b3c7c541b1849a01cc0d582210eca06040ec837d233a1da43ba88030362023c0f883db0d061f542868f9b05024c7c7ce42819db21d541678ed28363200c0c0919d0ed21dd43b38765049a07641b8836d036254d4183881f05021f7a40fcf6d263e3b12140c7d523b6018c1049317252e0f4c19c82811f1e4c7c76a4307849a3e6a0d8c803030246743b8880b049a01cc0d8856f0356055411087650b960dc41be808d016e0f6c34184c109d214341838fad0bfa14b2183c37100e609340d5815506fa02dc0c0919d0ee2202c3b387fb0fde0db47cc8fa30982109c94884a10cfa1a84340852f1f1e170c1834803830246743b687b503b2104c11b898d04063d140c0919d0eda1ed40ec8413131a1da43ba824d00e606ac110876506fa023c0f883db0d0614347ab88031d863b043aa82cf1d79200e01b809f098a3d623efcf4d263e3aea3eacfb11dc200dc98e8fb68f1b03dc07d8f9c8ecb024c284873784420f6a31ac0f701f63d32259c59b0bc90da606e85c70a910a9633583f30cee00a42c7836915f20a921f7c73913c10f560198a13157105762cc94f2824304742cf8bc08053005c09080030242005c1f38019004e1714a4f815d07aa4de41f786790b860e5c42e883d00510fbe1f383ef07e60374049809124963b421eac08d011e0fcc00b8371214a29fc42c884d1092217c146840b25da2174338885a82430fbc1f983e7239209640908093083e0dfc76880dd01260244925412184b2107c1f8837d06fe04848e4868907de0fcc1f38ed119c2170c33d83d5113904869cf825923921a240c083f107de0fcc2f883e708260dfc1be83db168612cc2838509094e142c30b85c503a602e42b78635024219ac16a889c8243117c0908739116504861de90231ee6)))) (q (q (ReplayFast.packedGroup 6 0x483c39b8743154218a45ac872515f2232a3a1c01722fd1cde02d842927d91c3601386d985721dc4405837701a51aee99c80430992206a348c04109224a3473e4515890a0efa1e7c0270bca14547f0439da8de161a0c2c48d237a499a081c66d2615009e1e78f89073a39f4081839d1cfa0f3c7c480410302009c7ee86150d22097c1088f4f030a3c5c130800b1fd91ade00b800302f91a461e78f89004e3f740c086358c2a18d21cec0271fba0f3c7c4818100820e7430a85b58b6a18d62cc86150cf2171c2a145b58c2a097c579921a873b3f7c0138fdd079e3e240c08041295a020c78b801b030e52dc7a740e39f5e020a013c3cf1f1206040208027073a038c73e90c711e5038e1ce8027079e3e240c080410b6a097c30885c31fbe546407145b5879e084c7c4439d804e0f3c027c1fb1f11009e0138fd7009e039c923839d0a2614be1b183be873b009c1ce8fd6809f01040c083cf1f12013c20e825d0b8a55321cec1810082176a1a3c4c108bd09de0928d5a809f009c7eb81810082176c027416381ea3c9c04f41039fbe21540c981971e2d013e0138fd705b6192402e8e7d009e005c77283cf1f12060402095311e2e06147a78211241e3f6427681030982131413b8462820700dca4987690eea03d404f923303b217c412f404f8a26060402085db06c61dfc16d40279dca03d40c080410992009c24184911fb239f416b808305b23eec00f8fd5062a236c439877b1fc61f7419a94be804f3b942648043087a144c0278103068e0e740498fdb09ce109422a8017004e00640c0886f02c6050c78b439d9cfa132407a83cf1f1212fca7787690ee21dd440588290a5e0c3437090ee868f013c73e8ee50fda0e72081c04f1cfa3f54772810309921ddc3ff88071052236c85e830d06223eec7f18fd304e63c841a383051fb619f4a62404f9dca16d400f804f0c6a3eea32dd2811e9d18d626480f503020b647ea88db0efa202c85e8fe310e63f6427686b70a5a3f7c2f885908b6b06040208082897f13c42778fe315323f821e7c18100820f3c73e84bf1e9e060c7118f168b5b132492944bf879e39f40c084378082258c91d43cf80e6088caa3821d079d0f6600b8160879f01cc11183ce873b1dc4913427788563f6a0b2c01702c908dea768fe283bb201c3f9901c821b1d9c3f79338808301041df41038ed6489a071c1931e2d034e8378fda8083038c7ee80d700823f7c24784891fae491c7ec4041808253b402080d71fc6034c9238fd681db07848948e5e81a7034c7f080e31fba13c407684911cfa0434081810b1faa3b947c486e3099208dc2fb88bc81a7038c7ee84f1008203b406b80d3245e41bc7eb8fdb08f2124404584c3005e007c73e909b021a040c9ef8f891faa3b947a78237066a019410291548083038c7ee80ed06c63f640868103021601a427684831faa3b947c48fd7010a09dc3ba80411fc60cd43c080df840608147b793e11e9d01060868fd500d2038c7ee84ed02063b9413b87730efa202c3fd916b00a203b41ce80df1fc201047ed8427283212842cd867d24263b2c2f886e1214101060868fd502163e240818ee508560f647e9804103b9037e0868fd502063b9402880e31fba042c7c482770ee645ac1ce877d101613b407685f7040e14c437080de87b31a4476393c3232a4f3a020c04122d602140718fdd01ae0cc497d91570d1a19f47b78fe10b6e12fa1cec0e31fba035c26084c51fb610ac7a084b908c63f4c33e864925f63eea13bc051046e130426292d71fb508de46d81dd85ae3eea06fc05102063b940858f89021a3f540718fdd09da01a407682771fb610ac0ee8181034e068478b8f4f03c2046c06f87770ef21e6c3da915d1fde08dc1de92291fc1037e1ec80df0c923eea0eec05102063b94042810b1f1204347ea80ed05ae3eec020831503ba1dcc0508e3d23b2130478b81d91c5d0776076882106623f4c348921d1d8e196c0ee427780a2040c772810d1faa038c7ee84ed00d203b406b80d5098a109c16b8fbb0082236c18a8773234a1fec19884a11fa619f4a1086d91d8e1d2c0eec66b2151038e084810f1dca39f413b927304ee038c7f1810f1cfa044c7c481091dca04547ea851301da035c06a87670ed21dac3fd8775077e16b431a85b51e2e1aec7f081dd24be3f5c377865d10e64b6c36c84211fb619f426384f50941077673e8063006e21a4128805b073a3f4c21b8fbb11b6476426081d903ba433c9a08f6e886f0a1c32484c1086e0c3405046bb9cfa18d47ef80370c1253b4434805b0dde150c26088db01423eec18683110c921a1621b8fd28c6b124c2468fd729be3f622d6c2070b5a3f847ef8493091a17b67eb922f1fb117ae9af88db061a0c447dd8f211fa516d63b687b50ed21dd43b3806303c2037c71e8239046e1efc7dd830d06a23f4c79085fb268e3f6a2d6c207294e3f82239c19b239509de0878e7d02263e2406983ce81c7043c73e81091dca00dc0898f8901da09dc2398fe10b5a21a407180770302551c0c791911e2d038e2d68fd909f611cc7f081151faa0cd40878e7d00c60424772808502263e24076876701c620841018f6e8b5b11cc7f082771fae04547ea8335021e39f403181091dca00dc0898f890b5a41bc7ed84f7098e455c7b780e324e511ce13b81151faa0cd40878e7d00c6) (q (ReplayFast.packedGroup 6 0x13247eb842b098203d40008f171ede077c08e803f004e01042f8851f0ef239f403b87670ed2476c88f883902920f3c0cf8fdf0ac217cc7f085a31726189c0e1832f0cfa0e248b6920907ad0f3e10880412376097c13283f30b820f3a3bcc2110ebb067435b91a88dcf171c69641b19e9e03b610280011e2e046c03281e101e200fc04580270082397c07687990f3619642f88775223e1ecc47081490982131c7eb805108c22e342108fe103621d722f5c4d70bd63b943bb87790eea0214078879b0f6a1e347b794bb0dcd1e3607880011e2e07843528027245a3d3c3c2c1a10b211b9e373821b0b6e536a3b2ce5f1e9d1b9e7ec806900023c5c01380411fc209441038781109e0cbc7a7821716851b6677286d38b8a23ca352c0270be2182411c82071fc119a600082751e2d008e27f8041004511ee0008f1703b604740138fdf08f61f4473e84bf1fad17ae0008f170982135c4708ee48a5301045a18529067e3f52294c0011e2e047410187a70382166c0208b43069a3f8c1a285291fb210c4861930d0c623ea2294c203010e01a427d94e2897f10ac0288f6288f7000478b8203246e3f7407b901315063f847eb922f0bd23f642cd848d20e90f6610180011e2e04747a783d91cfa03dc71c8a830f4e3f5c0e084378b3617a21ecc223000215bc0d68f4f1e2e047401390871fae1f443c5913b1cbd0ddea5d8fd88533046ca0b8fee83bb416452687d0834b010404886831fc2000478b802717a614147c48bd101fa081c7b781db0b3e08e493290168257419c7a7404d809a10a4095805108ca057e3358aa082573f74026842920de3f6c0958e7d01f6000478b80390be2009c0af90a1242a201a0afc04d1fba10a48378fdb025621cc7f18aa108f21b4c07380410b86117c29483810cd2312a095c4c1098a118402b8ee4820712541df404d8be23f740138fd7009a04ac081820101ce3f5c2f88fdd00023c5c013906f08f23f6c00f84c321363e240388ee50b8a5182095c04d1fae17c47ee812b0e1a39f40d485950ce20912095c04d1fae17c47ee80271f12040c837812b1e9e068421b412b9fae3f747ed84c309d6022c07f85f100023c5c013804100ca08140388ee5011a51840ec953724861ec43db832f0ffa202c07593490a62143c3528fe282071b6473e40d38342481a03dc2b923460dda026cfd71fba3f7c24780011e2e159466f400180821d9406984bf1fae07747ec80011e9e04940d28fdd020622fc73e847b0f1a3b9427784eb011a014c4e994b11fc23f6c849815f08620a645624001897e3f5c013804d024e3dbc09580011cfa00f492a807a800301340d281dd1fb20004069876507b2068c30b850d23250696026802f03ba420c7ec412b825604a401781dd1fb212fc7eb80d31fbe123c0d2404d897e3f5c0698fdf0eca0efc249804d1cf905963038fe0809b01340b2446b807a53420eec1dd0b8600020eec0d31fbe1d9401380412a323b940ee8fdb08d63d3c45f81851cf911ae0ee8fdb09e601043b295191dca12fc7eb84c701a63f7c24280010be2009c91591b70fea166c32c87e5245a16247b78657024e54741fd81d483bb01043b295191dca07747ee846b000217c401386e71e9e17ac128860d1f121e149f28f6e8f0b274440246e781a63f7c25f8fd7090a1d9401388bf1cfa499c3b387ef20b23f8480086e68bd71d940698fdf097e3f5c24280010be2009c91587f50fca0e5c2c441dd81a63f7c25f8fd7090a1d9400085f109da040c07a81dd0a5912fe00085c30eca005c4a1447b804e034c7ef849524ce1dc4405876d0f6a1da43ba80ef0eca00042f8852d09de13c42758fe11fc63f6c03080930bd63dbc7ea8805097e3e220d2cfdd0a0211ea069c001034a034c7eb84290b86386a069c0010f8e06943b287851cfa1e3427580d28f8f183c7ee41a580021d943c28e7d0be23f643e38fdd06c613b407d87d5098214b40d288068fab1e347eb80fb0eca00042f8802700824a4c70d8ee50856499c7ed8771098a53323e3c60f00011e363b280010be2009c08182b9234646823c2c1a707b11d962e280008eab3f4c3df8fd48e873f8c19a8fd48dcf3dbc00085f1004e124c933876d0f6a20140cb8f888d23499c07792828ce71b8437a86ef1faa3f8c19a913e88e30cbc075407b9cfa009c03d416b8fde44ec238801102d50a0607f80270dcd069673e80272431040e02084c109925464772400180820694946867300023f5c1df869110d20a040818fdc8ce7163c0d243b1876247f2140c1a500023f5c020869110d242247ee41a5834a2be47ef41a59fbe00047eb80410502069433942819fc242443988fdf00023f5c3a18f890cf20a023a1d0b71cfa1c9624983be850300047eb8027008217d41408fd920de3f6c21284f50e4a39f401e849301ee01dc55687670b361fec3e3849f1fba1cde260924e8e4b00047eb90af0ce73f7402dc48f077d000602d8fd900023f7c57c90910ce63f841df848d091239f485b8f890ce219e42fa8dd71ba629ec6ed467380023f7c57c805b1fb201040d28fdd03c712241df400183c6137c00041a58cf24232000c591034a3e240cd8f4f00821c9473e805b1fb200047ee41e380821c942c7856f00b610f409c845f0e6e3f741b186730ada078a39bc6730a851c960d385da8c53191c5ac405b80b6) (ReplayFast.packedGroup 6 0x201c3f9879b0fce204482c91a708aa162c7ec8f4f0842195c28391ab2b96284c6f940bd83863f747ef81651dca076424c829911e6136c7eb848f00023c5c02384c10f8a17cc27781b5004e02fc05e80ff02023e247ea876f063e457c7a78fd31f7609b40f2854d0b510a6673e80fb0621070e2d881c28477012c6c78033069a4cba065c5f500023c5c0138421085610c47eb8fd90aca121406541c38082059477281c31fc2135c27f8fdf00023c5c0138fc3279a421425b81ed1fae3f642108f890aca1214a9441c389ae024c2db821b0476542c017801f0c6e440405b92a90c0a05ec8b741659fbe000478b8041007e05947c480f103c20ddc0388fe103863dbc2db821b0bd22d0c7eb856505323d3c5ab85f107890a662db84ff20021b9c0eb84bb05fe1714421845121ed070e0b28f8906ee3f840008f1703c201c47ef811d04060f6410f85290f1e54cc23d8fd70f6217a43d295ba82cb3f7c04980011e2e009c14c8e7d01de41bc7ec848d24ce05947b781df1506070c03884371fad059614c84990d0a3f842db879709320a643428fe10b6e39f47ef906f1fb212342848fdd00e2076480090a302ca3d3a14cd06f1fbe3f6427d8fd7097e3f74244829889f73f647ef80e31e9e000478b8223004e1594242840b0d76162414c8fe127ba423c27d86ef1fc5038e0208211033a038a2c4c5650fea1f942ff85848817469c85a905885333f647ef80011e2e009c7ee807103b2077c7b7876f1e9e0594a3c8fe10be60a620b2c0011e2e009c2f88165053313b4106831d0532203420585888edf083c84e8755825a4c0a1bbc4990d0a000478b8fdf004e03c410381e10bea01c411c84bf0f663f5c3f9905906ed1a1673e80ef06233f7c7ed80011e2e39f401c802706223f7424a85f300ee1db43f2868526123f5a23ac7ef0be63f6c01385070a163f647f184750ca21cd42c446859fbe0c447ee85f31cfa1254277802700023c5c01c80770ee2202c29684c10eda1f9422f83810b110c4602084ff062213542a243119fbe000478b8e7d0072009c03a87670fde0c447eb905903d50c46188804122a516b60008f170072009c27f85011fb63f642468461a37a01da188ce7d06223eec01380410dc21bd429d86ef1faa3f8c07c833527761dbc3ee913f06c23b9418693508623192422f80011e2e13042708ee5062207843098f88862303bc0008f170072009c7b54149a4be3f62064c0ef1ed501c62308fd5019239f40a4807100ba009c32485ad23120c3418886848b5b1dfc1b1446185aa01c2064c2d700e316b47dd80011e2e01c408e8f6f011e046c7a781491fba03d401f802700820b642ed8fd50342067418a91d91fbe3e243bd85f922ce1f74064820706c23f8434184608b5b16b473e8027108916b62b08e7d00023c5c038811b1e9e04747b78217002205247ee80f5007e02540138041184e282c03a87670ed21fbc3ba931f1fb61d5428395bd1fb1058e2f9858480e33f740388fdf02c614ce1df852f891207ae8378fd882c701c47ef81491fba03d40008f17007e009c7ed84c5013e1ddc3be878f1016052c0b18e7d03d612242b88fd921420b64a6f8fd508c31b8c7f141eb8292009c0008f17007e3f747ef8fdb098a058c73e805101ea027c3be880b09d614b42f98fe127f63f64214878708c219c42e3945282c7125434840719fba03d40008f17007e009c0388e7d02c63f6c989931e82c701c4837852e80e305247ee80011e2e009c02080510f92176c7c481a11e9e058c7ec84ed03d63f6c2158533040a01c426084608a67024c7ee85f10bee3f8428483c51ede14cc28fc51f077d14ce03280011e2e00fc0209157065e367a0f5c0f5007e131404f87770f36397a0b1c1490f923e2402085db03423d3c1028fdd00023c5c013922f1fc241bc2fb8fdb098a01c20a4c1491fba000478b8095004e3f5c9428cb51cfa1ddc3cd83bf0906123c7ec8fdf20de139c02681eb035206843b28f8882933f7407a80011e2e00fc01381491fbe058c7eb848f0aca32d42d68777002254020b1c1491fbe1b847ee80f500023c5c01f8163085214cc7ed84c509d6027c3be880b0a6219bc2f987871fc114ce0b1866f25b5058e0a48fdd1fb2078c7ef414982921b847ee80f500023c5c01f809502c63f648378fdb098a13ac04f87730efa1fec40585310a661f249178f890bee3f82299c5f120de3f6c7ee80271fae139c445859b0a663f842fb8f89035225da299c50d2441058e3708fdd00023c5c01f84ed0a663f5c264848302c514ce7ee814900023c5c01380410f92176c7c481a11e9e08142998fdb098a01c42f886790b1d14ce0a48051085650420a4c6e11fba03d40008f17007e009c73e92851fae1de493386910ece1dc426084c523b6202c7ed809320de3f6427685330be205247f083c5257e3dbc2cd901703863e220a4c0f509da14cc0139197063a3e247a79281025a05223bccfdd004e39f49428fd70dc203d41b1906f08523f6c416931f098a1df440585310be22a84336c66d0b1d1d56020906f06c61bd48a945619cfa3eec0138ad31fa9134e26980228387000478b81df023a1d9c3b491db0eea070c0e043cf80023c5c7b781df1cfa03bc0138fd7250a2a0c7ee8fdf09fe55420e1c0011e2e077c020820b1fc2142450789f10ea905262628fdb0126))) (q (ReplayFast.packedGroup 6 0x49643e98ee510024c6426086d30a89003e7f080c1001e39f411080410a0627e47e9800705ae0b647dd8fd5019a3f8c377834d0e9e1b6c92287ce819b03f413680071fb6000478b80410d0206e492c86e123d63b92007c0c100123f7c007848d0291003e07b80011e2e00e47f082210082030428189f91fa600247ef94d10ed21dd40078ee503c202743df8c2705aa3f52007c769223e1d9c8b580011e2e00e411080410a0627e47e980071fb6009c0468bc7222e1a0c0aa85d1061a07647f18863065e3f5461582ed25f6003c91240c180123f847ee83bf1fbe123c24485ec80133f840038fdb0116000478b802700123f6427983bf018201841b18ee527ae0b640d08fd51e9e046c3118fe3066a0032060c3bf1fc2001c7ed80091fb213cc034808b00023c5c02085030c1215142a584c1018221a406f86f50dde3f547f180fd066a1e043ba88e10197138c77240c19fc2140c3048041285101860008f1703c201c2027c7b90ffa130c44584570b3618f405885e48013145c0208009009a008e338858e80131434304854b0cde145a003d06f00c23b940278f8900023c5c0f0807100123f5c0238007004e008c26085eb1cfa21a434840bf804e0194031883b1e9e068473e406189ba013c7c480091fae000478b8027008201847ee80ff0182039c27485070a12142c7ec8fe1017e3f8c24182070bee08e40ec81db11e602d47b78e7d00360ae4935828103a21d9c8cb859b102e1a9c2ec40c183d603040038603019639f447980c10b824882065c0611fba00247eb8027021a0ae2060c04f1f1201847ee80ff00123f5c01380411fc213bc10385f7017e08e40ec88f3016a39f400f849105720a0425b91970ece166c3f788170bb203047ec9433246903067ee80090e1a3f5a05fc1eb00123f5c3d987f3267101860118006809f001c0308ee5009e13fc26b9550809f3f740f5802700123f5c05f8e7d05721dc440587670fde1dac07d806300c23b940038041246a03047a79281033e013c108817d00363dbc04380cb04163f842848b9308064782065c4ed00123f5c04980410f060cbc075850b1fc6022435583351fa60d747ea84c12685030627680070182009c0048fd7017e39f415c876722761dac07d806300823fbc7f0860b078a2e4c7b7832f010e08243c140c180023c5c08c811b0cb502fe0308ee5000e0104025909880c3002400380011e2e01040308f6f03be01c404280bf20de21a205fc0410002001c0048f1700c23dbc0ef8071010a39f47eb8047004e1a4426083ce810b18540d485b480c3021400380011e2e009c0278f4f023653c47f0820d00c22a9c197906f04a21d6c07780f3017b39f4059c2d91fa90186003804f1e9e53c47f080011e2e046c0048fd7004e3f740f5848309da004e7f787a10ff248aa004c00700023c5c01380091dca41bc7ec80131fba01c407a81e103be3e247b787c91cfa0d8c34e8767009e3d3c18e94f11fc1013e09692808027134c003400980ae0022003c1651dca004c02580071fae002626d92d6800f01840ec804f0862141c0038f6f00123f8410580011e2e04740b28ee51fbe009c2b287d10f161e548ed88150382166c25b84d71fba123c0b1406182ca3b94009804b00123f840038f6f1fbe000478b8027008202d426b84db1fba3f5c24785f30aca16142f984ef091e012c02080b50982000478b811d004e203c4068811223e44ec40387d1234e14b40ed8f4f02023e240668fd4809f0594772801300963f7c0008f1700823f6402780b50982135c26d8fdd1fae4ce4a2c8fea809f00247f08fdf1fb2004c0008f17000e3dbc08e802703b207747eb84bf0a663f72009c0091fc205947728fdf093239f4188829901ee3f747c484d720de3f6424681fb00023c5c0139117072e3f5c2b2839d20b100260b28ee509ba14240008f17000e3dbc08e81651dca3f7c013804109b23f5c00480b9016e363c0ec801f1cfa1f4454184b70f1603042cd92608013000478b84d91fae011c28480071ede047404381651dca3f7c020830d0012007c0258055096e189c73e8fbb0b3619f4031849320ea3e245c9832f05e63f4c13682eb0f9a1d6421181ea801313647eb81651dca010405a81d9009e000478b8fdf000e3dbc08e80270fa21e3c10191211fba14a410f83d8800f05947728fdf012601040e18fdd000e3f8428485b7043603ac9e6832f1fae123c00481d900c2006c05a80b309820c34341833f1fc63f5427885568013070c7ee8fdf02ca3b940038fe10a1216dc9e68fd7091e000478b8565008e086c020809301d6009c0048f4f02361f443c5879522d61fbc3f6901d1fb242149ba84c108aa004c05e958103da3e242fc8cb8817b19f419783d305fe0bbc7e94009800e3f842db85090126010409681d71c125002003c1c31fba05947728fdf0932000478b80270be60a6405e80bf03da3e2410380cb01fe08e43d987af0f3620448d38f4f042e04b40038fd709b614bc23a8093008203ac11d84b8800f03fc2f98027040e08e43d988110f1e1ebc049849900023c5c020848f2a66001c004847508e21a3205fc0bd02ca3b9424c81c31fba0a647ef80011e2e23cc26d8fd70aca123c50340bd82ca3b9424c81c31fba0a640258fdf0be613bc04980011e2e009c02081d911e6130426d8fd7008e159424780bd0a5a) (q (ReplayFast.packedGroup 6 0x2fc1b1848901ea4f5a05fc0071fb6109c3f9800f2b7a3f7205ec00f00c23b940448fd700123f742fb80ff040e009c02087b304720764aca40a3801e00247ee85f701fe081c01380a3017a1e6c3d98415047902f60008f17023600240138fee816b003c0308ee501123f5c02b83391fa613949a140a380023c5c08d8009001e3f742fb80ff000e3f6c27a8027016a14c40518806816b000478b811b0012003c7ee85f701fe081c0138353047a1ecc051c79b1fdd022600780611dca00247ee85f701fe001c7ed84f5040e022c0008f17004e1094261807b1cfa4f5c044848f09063f7c7ec81a105b23d3c7ea8065072a08da044c017008e03fc296880710121f9c3da8455047205140ec9461167d003e00780c3019a3f5c00480071fb6000478b808901463b9407884c711c21ddc3b987750f364d1c05f8e5f00c63f647a78e7d0a02085c06940a3801e030c0668009040e001c7ed80011e2e02d47ec80a30cc203043cd80bd10d103060618009040e001c7ed80a329aa198205ac0412106007c271924f0b8a02d205fc0c3000e3f6c00484f5040e022c03480a30f010226044800f000e3f6c0668fd7084a00240008f17004e3dbc2cf90170f4e1eb43cd88012636131c2238ee520ea39f447a922d1e9d02260008f17019a3f5c0238009000e3f6c01380891ede04740ed859f018e052a044c00f0c1e003c06180071fb603347eb842500023c5c023800909ea081c04580410112150c2a584c10a023f6403480a30f061e043cd87e70eea115447088691dca02f647a8764814703dc07e80bc811303347eb80071fb6000478b80270112085c5758f4f0236028c0654089811e003c06180011e2e03347eb8047000e3f6c00484f5040e022c01380c1017e03b40448e7d00c61e0c3b5807710d21404336847e8113022477286e1001e030c0038fdb001213d4103808b11e623d43e2853f1e9e0c341b38065221e3f52076c0fd045a08bc7ea837f193102fe0608a2f017e03f411a8fd506fe27ea05fc027019a247400780bf140e030c0038fdb1fae10940008f17008e002427a8207011601043c187810f1e1ff40a58119023607447a7859b0342127c39b88688113003c06180cd1fae001c7ed800909ea081c04580011e2e03c40f084c7017e0222060c0c10186000478b80cd1fae011c0038fdb001213d4103808b004e39f407b91988183003c0668fd7000e3f6c01380c10a6e07d477284c7036206844ba40c180822332007c0c3000e3f6c0668fd7001213d4103808b00023c5c0208fdf001e39f40768f6f011e04342cd80c1042e0efc2428fd90a0203ac09086e7055904867ef80cd1fae001c7ed80011e2e00240768f6f011613d410380c3001e39f406082170ea904367ef8121101a000478b80071fb600240668fd7011613d410380c3001e39f42b285f5084a009c02085d70b0a206424287fd1fb2127c26084c7021904860038fdb0012205c2eb410d8db2493a076c11d03b6167ca9980c7906e405a061c0c300023c5c0668fd7008e001c7ed8027018e3d3c0768e7d021a3f644348460821b0cbc0208501210600ac94540f583423f7a076c0c71e9e02cc0208331066a3f4c7f180910f45031e063832f000e3f6c0668fd7084a000478b8047001213d4103808b004e046c72f92510f321ff407a8e7d01da3b940908fd501be0432090c04b04d2001c7ed82d31f7609b47e9831f26860c14260867d094104360038fdb00820cc419a8fd31fc6069428285f10a9503d632c876d0cd1037e37a86ef0e8503360008f1701be3d3c72f86590eda033413a8e7c819b037c7a780011e2e397c3cd87b3019a009c07a80c32a6e17c40038fdb008203b477284e1178e150c2a283750a0a1d0a07ac00901be3d3c0008f170236001c7ed84f5040e022c013875b001a03dc05e40df819a001c7ed800909ea081c04580011e2e009c06f8e7d007203dc07a8f6f011e085c0908fdf021a166c0eb91990293023c020832f01d614147f1833907b5048607b8063000e3f6c00484f5040e022c01380410bea16b42388306821b497c7ec80df1cfa03d47b78217011e03dc0008f17007203340038fdb001213d4103808b004e010413a91990ece1db419787fb0f6a03aca0c86a50a0a13047f18543066a1bd47ea40f59cfa000478b80071fb635ac00440df819a001c7ed800909ea000478b908703423f7c2fa80df02423dba06fc08f0292002484381a11fbe17d406680071fb613d4103808b004e010403482d91faa03f492183350f463f8a066c0011e2e07640f091171dc900260038fdb001213cc7ec84f7046d03060008f171fbe159411180071fb6009c7a781ad02364f5c77280a3898e028a044d45f0f01003e031849301ee4434235400980123f7c7f08223000e3f6c0008f1700820884060850313f23f4c0078fd7008e159421280cd1cfa06cc031849301ee11ac3b387690ed61fec3dc8455098e3b9404686831fc602242518203040a166c7b78f4f03ae04b4704920a819b000478b80091fbe003c7eb85651fc2001c7ed8027008203347f186230d063b9404784c7014604747b740cd80023c5c0078fd7008e3f8411080410182140c4fc8fd30446001c7ed8339019a1744047808d1ede07fc53f8ee51066131c8ab40cd800e3f6c7e986811fae000478b80411faa0b5c7dd826d25f6) (ReplayFast.packedGroup 6 0x222c8918fe0808f006c7eb80131cfa003c2808fdd004712441df401b808e006c7ee800f002639f455083bf092a008c7ef404780360134007401ba4be003a009c00f003600247c4804100a2020c0ce8f4f00023c5c08d80071fb6004c7ee84eb0116009ca6f82d705b23f8c7dd8fd5066a0404371875b037208347e98fe10a1a283a00dc0011e2e3f5c02380071fb610940098fdd0986006c7ef8565091e11543f487910fc644ec9ea859b001e00247c4802712ce333c0ce84e71e9e046c8d387d11fc2076410a850d28c2179a00dc01300123e240008f17008206a484d93d700363b9403881df10623dba009c0091f120104042800f24be003c28080091f12004c7a78211033a481a009cfdf1fae00247c482d71f76004c772804b03ed004e0008f17023601940038fdb084a011c0048f89011601843af87570fba1e640094061800e3f6c21284c700023c5c2b2804700ee116408d80091f12009c144814d0f1601843c9407780023c5c0048f890fd61f8c030c7dd2276004e8d38fe10ce6423a007c0091f12000478b8027001e004c0308077033a421c7eb80a31fbe15944c040a3833a18d203bc0611cfa01dc43484df00123e2400980611cfa01dc4348fd9091a3f7c30a81fb1dca07642a186f5050e158203bc0011e2e00e40038fdb1fb2009ca3540619fb2001c7ed80011e2e009c7ee807720321fe43b880611cfa00e49434061802607640388ee500123e2403b8061049e4f5a03bc0091f12003c071836280c3004c0048f8903b201c4772808d1fba003c108807701f6018203bc0071fb63f6480c87f90ee2004c0048f8903b201c4772808d001e08440008f17004e2fbc030c75d1cf9004e0078fd900123e240038fdb00023c5c01380131fba018484e8e7d06c600e407d846080c300247c4800f0be2038c0098fdd000e3f6c7ec84f31cfa0d8c030401380123e2403b8615001e004c0048f8900ee18547ef800f1fb2067473e8089891a0efa03bc0091f12003c10880071fb63f6421380011e2e009c020909d04be39f40cf80391fbe06142468ee52032549c88b87f50f723f5c3f28feb0aca13041cb858680c300247c480071fb6000478b8027007203ec03d80771fae1dc4405852d098213144698ee4802700047ef80091f12084478b8027008209740be8cd307ce439c8768f6f0b7a252c48f8aed036e15da007c013001e000478b8f4f0236001c7ed8fd9084e13cc03480091f12022c044901900c21e643fe8775283212842cd867d01463f842cf8f6f016607640f68ee5007e027c07980a50eae3f54186826905c22e447e940b380123e24107820d00023c5c08d80071fb613cc045802703a2074c00d909b1fbe102c2448fd71fba0b6488b81491faa561477240a39fb2001c7ed842709e63d3c007808908ee01843cc87fd094219f432680a30a221d3c36f40a39fb2001c7ed842709e63d3c007808908ee01843cc87fd09421884a0c801300023c5c08d806901163f8c431865105ae3eec022875704de028c2d08f6e814701a40038fdb0116000478b811b084e01143ab826909e61ff4250867d07c630c2030c0071fb63f647a7800f084e13cc00980011e2e046c03480091f12022c0138041109e05b47f7922d04020ef47f08f6f05ae3eec022806109421ffc3ac826904da3f4c97a8a0f22f20f8c979841d0bc6074c0fd832c80c301040478683000e19f4030408980023c5c08d80071fb6109c279802700821fc43fa87fd0cb212840b68fef245a19f41de8fe11ede023c341806190c650ac8bc83e30e9a05ca009cf4f1fb2001c7ed80011e2e009c73e80390026028c80c40138026000478b8e7d0072003c7a7811b000e3f6c7ec842709e601a40048f890116009c1b1848d1fbe47947f180611fc208347f792510f321e8413487fd0ff2128423b867d10c61abc3ad80f901de3f54772831f172101860048f890082137c05a401380023c5c73e8f4f000e3f6c7ec84f3004e3f5c43480b2801f000478b8f4f0236001c7ed8fd909e600247c48027008213040078fdd00c23f5c2638ee5011a022443480131fc2140c30689650a92428c1db89c28167011c91580a38fea1fe432c87712b6a213a044c0011e2e046c0038fdb09e600247c48027009623cc068909703b23dbc7ef8209090a1f440b5878a80c33d3c0078fdd09823f640048f890082018477280891cfa02d47f0820d014603cc05940b58c1a2e32051c0891cfa000478b811b000e3f6c27980690116009c020884f0eb61e6c16c80df1faa151c9e385051fc502260038fdb004e02240c28fde811303bc0008f170236001c7ed84f300123e240458027008218542a18b8d1fc2083406f875a80c3003c7ee80091f1207ec88b400f8982001c7ed80091f1213142618ee51fae07ec469400980023c5c01380410012081c0078fdd00c203fc2fb8ee501123f5c05184c12526076411c87b30f3602d405f812a816b003c0308ee501123f5c05184c100ae10a40af84628147003c0308ee501123f5c0048fdd0bee172c11180a300ca018c0348f4f1cfa3f649eb81a10c2e0b64a6f8fd51fc61b8c47b866f1541028e004800f1fba17dc07f80071fb613d4103808b004e028c92181d9001e018477280891fae0104aca40a381123f5c0518f4f017a02fca6f8fe3066a02d47ea40bf801e01847728fdd1fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc15a875082b7056c39c410da7623602037c21f00dd0186030810c819b0184066424780c21992121c0611b2108f603094e2847701848cc423780c244b2118c0610f750036030800c845f01843ad421f80c21d5a10dc0610f01085e0308782842b01843ac421180c2450a0b8c06102e1083e48181ab133504ae0958b728417177c4fc4157836e055c95242098b8608246ab419983322b7a104c6751bc619bc0718dea83ef4fc46f541f58dd653fa0f7d4c906860c2a0f6c73f038507ae1148a3c83d319dc4d041e58cee37120efc5711a61070e0e18d7e83bb11347dc41c38386373caf08d3083b719c46fe41d78ce22e120e8ce1f1b9d070e0e181d103a709f439a41d192b61ce20e1cdcf055237320e0c01716e106e64328bbb06263efa0b1c43d196502eea8f80ba82bb0e2497281338a46538421e882503d21b92071d3ff077d037e331945a817719ac6f5409b96b6277404d8a848083010463b40b985f24b142d893970d3102ce4a283be814b4b141d084010109022e06f94fc810f564c17c857480c30184464808701164a6445a4061802e01842e0885280c321d462f88b4805303a443d4003830200a433c85970cf20604001802907ce06e433c80610cea0f9c1bf841303b2171c0b1845f183e40944ac88b30aa633d2030c3eb07d24ae41f3837f0826044c12f81d91a8619d4545853f0b22117c2808165183e4094459855319ea058c32f4029a5720dfc030400386fe038c00180bb005202cc33c85390a7615040529405141e1202059d4810dee187c20f40a581c602ec33a80291a0e19bc0c0800306fe14ec2a0815d05ae0e5c6f58083003a0e5c71180b91a0e43540528133016505761bf80e30cde02ec33a8ba90dde14e429d815d05b6475432f95512571057601487bd0d2e18e4aa140bb8302000c33c8161183e02ec0ae41b982c202940ae40038cf2000a0b1c2d705a2164460f93d71b25000e95c82432ad635e4071837f000652041fb8a210aaa1bdc50782930d31000e95c80e31af2076433e837f082606042c88c1f03f6402c77b914f1fee024400140e386fe104c37081810cf2038c95c8f2302c60ef40dc8d7915f216646d3900b1d2e0f2c00082db217e3fdc1398c308373060433c92b91e4606e447c81810b2a3cc20dcc66f0cf206044a58927071e1c642c1873282c752040c080e325723c8c0b182490d6e571a0b1d4810302038c95c8f2302c6369c10886b682c7060457940e3a572060408590c705ae06049eb8c6b0216020c00e8309003e176c85b81630cf219d40dc8d0705a20dfc25c80e3072e07040e18a8515822bf432084491e51070e4328133027e2eba0e0ca73138e52ac4fb40e3a7ae31ac1bf841303b235e48f880e282c7060433c82d727ae0b441bf841301ae176c95c816303b235e42cc8c1f1b25058e11180e901ce4f5c133837f10f24da429c92cd0b7a31140b140e38b32038a0dcc2670005058e1cb8162829b05345b941b38122024c06d80dd1e0906c6a168b72835b289c64a82311ac906961bc88d52809058e0b18a2681c7363c62280e31b2506164118df881ab03548c7404d922a01344f28143139105f632488ac82cb19e400b816482d719dc5ba416582d642445bf818502c905ae33c817d02cb05940b583bf1b1219dc6f0844d0c3632cc6e5939d0b7e35520bed09121ce05f46078185a86605aa0bec165271105ce23e847f006231320b5d56502d6439c0b29389180d018630980610ded05aeab2801716ed05960b595651b0a1cf43858139076a55940b58b77028a050c5218165132905ae33c816b21223634a198d8882d705ac0b98145028642445258165133905ce0b5873d0e1604e41da909116fd05ae0be81730b8a1cf43858139076a439c33b81850282250412c91e32742472497b816a830b272cad989d482fb05cc2e2873d0e1604e41da814328120964a3391e282e71cf43858139076a05cc5b9867916f6220c1df4173828a050c33c83bf02e6059451f8883148d05ce4c88883133105ae3e28a7e82cb439c12694672539058e4bf8b5b1ac24e44627415f85b225120adc15b072e170c45b415b8b8a22da0a8c01716f505368bd8c5a82970174252414982863ee2095d16d18b504a62df85e4824307bc716411d866209b4990405f8e62017a038c61100e1030e14b83ed018504662e78748821b105420b835b01990106a4f8040820310b423240f582520ec2076c34d02a1038e2c0815a81bf18c434740d38c9e0f02066c38705ea438c8fd90d109fa081ca0d40cba5de112430c8390818f10144dc40c38b8e0f3202fc67700bd03061b582f0817f0a341ab831b075e078442b40418082095a05ed4490836332a05ac56f1a6102ce56093ff15f902c649c8a8502862b3a052c6571295028eadc8bb2810b05ec2ea407b950a2b3c22e8fb880ef111c1df40718c26181c15d86f680c318443038246809f066c13b404d828204fc587404b8b7241e2023c2a304ad010631594fd05360aaca5084b50065009e20187610ded006e018801f055d004e8f7857a801f02b419440099dfe3a6a003c71905bd00061df80011fba003c023847f00363f5c0098e7d00123e2402084931fbe1854336854a8003001c7ed801b1fae10940008f17002639f401c802701f6124415c807b0986501c3b387690be218f43fd804f0162) (ReplayFast.packedGroup 6 0x99c1df806b002e53b433886790b8a170c0b0845f128a4f5c16c82d70262075c489921d0371075e0b08131188a075c0a0420b844a53b413383bf0cee0a4c168820a85270a4c38784052122163439183d1278a11cc12a82a285270a4c33b955c8527005c39190910b1a099c1128293054742442c68267077e1c8c11294ed128a4f5c03583fd002e04c416b82d9054606e42e28912854741fc44492ac85270efc3458b5910e6356c65e894484cf183c848406b80d642420fbce9d077d01ae03582d70c1e076c1df81f7041755744a241f7854601ae0358373212201ac30182250b86183c105850f0cee07da105c01726ee0efc19f872301d6072420083a30cee117c0af41f785b207b622f80b280d701ac19641df8bc2082a035d091077e180c112860f0b8a170c479867708be251432e806a83b719c403541d790e2013463389128197032c655867903ad032e1df80cb1946076c65281df192d079653d82488197032c2e18c8e8197076c65283bf08924e540658ca883b719dc0ebc15b195907462de800c83870e64020401d803a007c31d4123882a0c3c1eb410d8d7a1d4205ac5bf001902a63ba8292801b02d40068ca080fb02a4947400d801a005c03e81f7170501f600b800d03b6075c00681db0cf2070c5c4400d801a076c0f281ed015a373a006c1db0cf2372c0068c0103ca076c0f68dcf0d120efc086807d0c7e1bfc09188131b85048e2ac81da80fb01f4224844d0b8e34ea086c6a711d61134086400d83a2104c1d2807d174a076c02f81d104ce048c0068c1084cf22a44c7412383ee076c6e781ed1b8900361c382671152260c60b90d1082a105c87183330ba617d4091800c84cf360458e899e83cb07940ed41f78cee076a0f5d4750c8507462e2807c83831a7c35381f680fb056c03e8a51038207446b08d9703d301dca3841d38a420efa0e8c5c303a501f603e81d30d12074433b8c130ce20efc60a93ff0b862f820e8c1c103d20e1c0e88a4f270a36520e8c2b503a201840e041d183a6074403e41e982b619e46e6407d80fa056c4cd81e900fa260c490801704ce250203ec3bf147a005c6bf8579038204fc0c0807d055202d40f58ca0855307041548181002e058405a8f0b188e479c15c8e690f92426c28e8130857301cc9999247284d070ea1981c2815b02b406641d383b619e40e941db82b637320e9c0b51942074c86e8a3c83a70ae46fd81db03a6380a0edce01038650cc0ed42b98cee0e0470142b5816a3282157c69f0dd10aae2c88164855304fc0a18a2c816b056c6e681e51afe0efc05a8164814b18e40168301014a53ec638410f821e1824846429b9b02248c5b94299821e14149d641f183e2549214bccf11b710a4e26088e0823f047c35686a11ca1071e7208a811c85047e44c8e48815b1c7430d82b305ea4e2460b8417082a047c35a86b303060032054c0a9015a0e6470492c52b26071c8f74281a0de2f54318957480c350cc0304171841a05c20e2c6bd06961d4419f834526aa49ec15684ad16b902961cf95ae810b0be40e2832b251e0dcc15080850866024c052408585f2071419582a1251e0dcc0478084838b023405480ad014a02160e381c5010909f61ba8b1e84130dd45978b1e814726ec00b872316fa26ec10480a304fa538421e872304e616f45fa82810b8a57ac524427d84e61c8c142828128b6171452442098e461ca46f5828104e61cac1048c29156a0a5a104c28104e616f43918bf50e5237ac38a85c3070e082455a93850535082665f8d6e81471cac22d827d04e616f43918bf50e5237ac00b871504121b841498ba117162de405185c305ce2d6a149c45b1bd60a4c14c82b318510a6622d8deb197e16f422d8298841309cc2e182088537171453242098e56116c391827d0412397472789052729082613987230e56116c104427d8cea1c8c3948deb04fa3974310872304e619d42de801716f61ca46f58bf50e56414c619427d84fa09cc39182810e56005c14d8c0916f20e1c2e2938514e50a6e39182730b7a2fd43948deb0e561c542de829b055230644508bec85531884159429b8d4216f400b8b8b10822d6a14ccc091832228414bc5c317d90a06391874084fb170c139c27d04e64a7a13ec2810b7e09f213bc70704ed09f613e82810e4609cc6c58d5700ee1c8c79c85c114910a06391827317ea0a046c58d5723720efa149c61b0c42392a140c7231b161c8c13e872b181a171ca368a4884fb1c8c00b8b7c84ef1d2c95442738e462be20dcc86503723b8c775426d81ce1a1a062c0c5064505064a089cd02822d32134c213151d08be106822e84a331a47da889104c60fec6ac40278e2e009a063c0c70ded0926124826d1bb9092613782491b0a439c05a83be849309a46e98251148617041248dc684a309a41288dd284d3171432b8deb148609a46f6801716ee301c1c383ab027e387c4ca426984d2329c603801716ee033620a841701fa0332136c67704dd09a613782690cee3772134c01716ee09a42658ad884d309a4137867925d637a41118dd304de09b40b2856f11c617f46a885bf07c109a6134826f82b637aa136c1650e4615bc1df82691ba619e4ab78de884d305942b7801716ee16f42c68dc7132a55f46c24267a8e2097e22683be84a30efc1248dc70b7e361486d8d5084930efc5f18d84843f)) (q (ReplayFast.packedGroup 6 0xbc41b3415587c20fa4433830a820b0c2c060d389068500962e1806b004a111a05cd2ed04dd009601280a300d616f400682ef093a12ec05c81bf0ea102e603585bd001a0bbc24e8675193613ea012c6bd098216f4051810d08a20a0c0ef401388aa0a3422b400b804a27f400b80c1004a002c0038285017210041ff82730b9a0bbc33a801311fe082205cc0c1004a002c08286751a9609bc27d861b050a02e426e8642817313ec6a5826f0e3a186c14286430e8a054c34f95872552003438780b8820b002c0038285002e030401282ef0cea004c337826f02aa06d40e5800d020a381421883970d5a4c1a0aac2ef07ca0e149a7814f87520d4a082cd81056a0dda038c3a10d95004e27d801321a601c207cc39907ca10540da831d0946079a076c67509f501f631e863f089a01f46c040dba73601c60388d80804b0be40608675004a13ea060c00b077e171c00b85bf001a001c33a84fb00fa2dcc6c0815b03b901f627d8be300e3325c86e8300802706b420b843680170dd403885c50b7a170c005801306520c9c479807d07320e8407a817f041d01f61f28b611a5a083a009c37500e21714076867509f60b7417c83df05de29f4009407186ea19d427d85c3095e0be4012c4bf272a0bba009c6f70d3e0f72005c3750cea004c01280710426001c005840d256e229c634400b800e084c005802500fa01c49aa85c70806098c082832d22620ca2009c4fb000e084c005802500fa01c4009801901b64d54139840305de2c7c08280c081b7084c20692b7001e31a2009c07109f6001c109800b004a01f407c8d49081a4adc5f3835901b631a4193828526da0bbc009814f05c103e627d80070426002c012807d26aa100c37b82ef0d8a25bc060d36d050a0cb203ec409080e1b1c37b402580e2084c0039379004a31a41318fb500f90096060937900e2084c003802504ca2d5403ec10505724a3c14282ef0cea4db427d4025a6f201c41098007049609040d286eb00fa01c4005937921c2084c12581a50cea09042e380f905de00940aa85c10972125481c41558a1a07b2012cb93004903e62e3821300e2001c5028675035212fc22f83a6801701c4109800702260994131800b034a03e40d485c115f20fba07cc213000e01c40898263001603e4060c1fb018103e610980710226001c00581a50cea4de45e9853f02aa03ac20784e9077a044c92783bf097e117c8019029204e197c747833522ca425407c8f531e52046c0b841a5a6f20ffc1398b1e8017084c00380710226098c9bc800b03f609cc1948345163d002e003821300e2044c13181fb11c9001e00385c3000e0de4005825b083d002e1bc800b0dee1a7c33a80070b8a13ec8da82dd07ba18b4177400b86f2001c2e28541236a14e45079404800f002c26583bf0cea13ec9c58379103a4bac87d866f042609bc28381a50dee1a7c1a68b4714422a74177800708220f4c68983dd06f2104c370830d05ba09c419b924106520ba416b959522b60a7c3eb835e834b141c337826f25d6084c87d881d271619d45e980ed01d614fc28081a5097e117c3de8af90b1e41347f2865320ad141e33a83f315f2163c1f785bf097e117c81244cb800613da09bc13723dd0ace5a283be81a719d426584fa819b1c7c17a82b3019a0e1c06944ff8cd609ba0adc15b28610a5e0ad82968547056c15144fb82b6378a105c15b041507060ad81c08177056c05d409b82b6026a0ccc15b0331083e0ad820e89ef056c4cd418582b606120d6c15b035906c60ad81b08163056c05840bd82b602f203dc15b00f511760ad845c86db056c1b6437d82b60df2276c15b118913760ad887e89b3056c449422b82b608aa26bc15b28c5134e0ad947a82a7056c0a944c782b619fa262c15b120912fe0ad88b28977056c5fa44b982b625e225ac15b19e112b60ad894a894b056c37944a382b624da24ac15b152d124e0ad85348923056c46b448f82b62362246c15b122112260ad890e890b056c6c5448182b637d223dc15b181911de0ad8c6288eb056c6ec447182b62df2235c15b1871118e0ad8cba88c3056c665445b82b6351a22cc15b17d9115e0ad8ac088ab056c5ad444782b6355a21bc15b192910ce0ad8d7a8863056c6b2442d82b6289a214c15b14b5102e0ad8a7687ef056c4e343eb82b62cd21f4c15b16550f860ad8b1a87b7056c5b643d982b62f121e7c15b17f90f360ad8ace878b056c58343c182b62bd21dbc15b153d0ed60ad8b088763056c71d43a382b6308a1cfc15b19990e760ad8e62872f056c6be439582b631fa1c8c15b1bf10e3e0ad8e3e8703056c61a437782b637021b9c15b189d0dae0ad8a9a86cf056c5df436382b6315a1aec15b11090d4e0ad8bb68687056c54a431f82b630ca18ec15b14050c6e0ad89f68627056c53c431182b62b7a185c15b15090c260ad89dc860f056c524430582b627ba180c15b14710bfe0ad88c085e711245c042f182b60e1c04c8de2855f0c8c062834f055e1d42177c15b1be1071e1f18918823f047c0e342ed87321c4a170c2f30d822a1a16fc7132b2653f461294fd05f22a4a15dd3010b390ae610989f111b90ad62e785a5139d0aa635894fc8547005c5d042938b820032133c15b1b79082e9ca89971b71075e81390210b3e3dca098c67108f901ae84886030cee42442c6820b044a) (q (ReplayFast.packedGroup 6 0xb82178c1df0e250ba60078310827b003c05683108233186437c833c815b0a34209800f05720a4c8fd813d0702171400a8119015904f6149828d0732105c20a81eb075e0ea411180fd06a2114c2228139027a0e2c17483e5036a4c9c94c820709ea123c11b42e985ba0f8c93f9310858319d42404099813209bc2e282c08133026413382b906ee1c742e282e88133005c1ed85c50cea360404c84fa8583003c00a863105720ddc1498d810b9e003c00a82c109321a5434f874885830ae414983771b02173c16042e99b020a4c15c83770b9e4fd2173c3e705260ae423a82e706ee23f41e742e788ea171c1708293001e0ae400a83e726fe13dc191834f02320e744ec83968233173c8e7811916c612643254099801e0a4c15c83cd06ee026437e89ce85c30a4c2e3801716e60ae41a985cf05c22dec22a93a9002e2e5a170c67509f6005c1ed82930aa2171c22a801707b62e5c9cc42c18926168a15cc00f07da023e01080858332032a007c5c70b8a003c042802105720a4c04784fa855307bca0a408f8902111c23a8485089e2e6a042c00f010a0bba043c481118611ea007c5c50526002c24085c7001e0ae427d808705de1a8c04782e70861023e1778b19088d021e00782b909f61b8404782f9258a06cc0e0870f07260e640438471023202b2047c47505c206d4047800f257a0b0424c82a905dd0b862e384468583127495e8474801f0a4c17082ef0016171c1cb838f091a0e7416082f900e21b944ec869f069e003c2ea42e185c2171c1cb42e186ee1544125908085830e74291838e857319d41498b1505de171c335826f0572111a136c26d20690ae642086a1090102b61c78463015a0e8a15ac25922f50ab60e7801704b217140b0859511f23cc2151d029041640ca0b8c1710ab9073e33b85c5039d09ee734820b1e55073e0b28671002e096420981612aba3ca413d8f2f0c1218549858f3325d63c2c79584f9040e01a41058e690f8a0b6416b82d11d6e3c7c78981cf000109ee11980231e56091473442598b8a005c13d8259095a19e42e2801704f609642568671124e01ac44f8563220909ee2e2827b0ce201ac1398017113e249c38e92b90ac61d1214fc145060d0a0e00b847084fb0d4c0a2831284f7005c2e284ad273e0d3ca21836d04f611c40a285c3056610b213dc5c5002e09ec1bf836d069e170c159845a84f7005c2e2939f095909ce2c6816484e33d640c18f9c84db40fc2cf8f78817b0d3c1ba8371017909a655e86eb0a95096e2819238849712441c84241892e0efa11ac46d077d08ce24183be844f149c1df42218a320efa10fc51b077d082e24383be8413122c1df41f38a4a0efa0f7c571077d079e2cd85c883bf166c2af41dd8b3644020eac59b03a900362dd800c8397178c00641c58b5600320ded5d90c6506eea54826c8363008416041ad883a09a20d2c7271a39000e00b800282e318f42ad40c3a93e030a0afc6a10b7a21040064155ab6213ea086d34f09fd041627f84fa818f06c40ad8b7281370e9486e84a280fb10f423483be804f3434137402586aa0c6a010c6790cde09bc01086750b8e13ec01280e308b5009601085c70cea13ec337826f156a111a010c0210b7e01f4013809b004a0efa04dc6790cea0a8a013c0170cf21152012c017004a01f45b980210b7e009c1798679013501f633a8027018e00842df867909f601f4071845718ce116203ec66f0cf209ba010c6790cea19bc1df826f09f6186c012800d004201f2076c449077d036e27d828d0621008606383ed0041031e33c83f3077e031c33a802505de036c27d40c7804e100c39586bd07fa043476882210a1216ac0f981bc812f10545004027804e055404b936f0d7a19bc012815f1e96041407680c702124c2c19682cb0cf209bc57c858f2b7d057e01381550806025c086822126de009485d827c82ab009c01285cd0041025e39582770041009e0128273004e008433c800a804f009c33a86790b7e13ec0128af9097e082a013c67507fa19e427d815526da0a1401386f1080607bc1934027812e19d433c84fb02aa4db41428375004d025e01286750cf213ec337826f11d610f410f866f012e0ee405940978cf2055433783b911e619d427d936d050a0efc337826f02be0c9437b82dd0d3e025a0aac67905dd04161bd80ed8e563d2c0e4403184f6550a010c67901da0bbc082802100621c1c31c90d5037500c62df80251f4e00c466c8303055a4d52018cfa705fa1af434a85bf00621d342d992c880630094139810c8043041407682ef0d7a00840de87071f4e1a540aa90d50062548c25b86f701ce4c520aaca2307ea3bcca91402181da0bbc9b7802500420dfc1fa82730e35008607682ef0d7a009401086f706de09cc1a54021820a03b417784d50041041607682ef004a001c13981c481db005c23880ed0cea13ec9c3817081db0694076867509f60f3412f8025002e04141e68025103a0efc354895307ed04161e680b1126615b2076c1a501da19d427d81550712041404c8342820b03b40aa80170cea0694337826f004a1b8417883b707821c841c4810522da105420b82350466089c1e19071287247cc3ec4155802e06940aa40ed834a005c1f4836b138203b20d2c3bf0cea13ec0d2939b06c5069627d81a5000e005c2388369019506969cd83ce82e3) (ReplayFast.packedGroup 6 0x11c4055809b009502ae00b8471271211ea045c08b001e079a053c017018d022e1fe82ef01161274052869f2236210408240a581461d4424981be8117008421980ad08b1021e1868021002e11dc23883ed010e17c409940878572005c2388157002e0ff423884fb08960a143c4834f017a021c9c4845913b20e8a043c15b13b209da037c26d08de082402ed0311eea167c81540598ce2192402e872700b21c3c85440598c920b2c00081a50982005c393818100b252a4045830d052a1afc0378b3d16761ae41f983f122fe52bc57286c920ee02d4274846f0d36021a045c05d0e4e04040a5406f80b2005ca5482cb0002069414284c10d121c9c0c0830d052a1afc5908b3b106a171c05a84df0e7a45fc0ea806f080a05ec258811724724a04136869b025608842378087947609fc1218eea80df0d64572405980b219241cd87270e22052c1cc8c3106510166324805d0e4e42a202ac54309821d8c08a80e907060c3413f405384f63ca2025c00f060d0106005804100964e7c156404b86e2002a020c0170082002c00384808083002c020914705de002c97183e703090106005914708e2002c1f3800b000e0e74177800f06260e3c0e281f30dca4e1414b400b801600ce007806f00820e649628033283a014c09380590095014e0378033251e01041fc941d05a60e640d98053041e04441d982c71e49014e0378033283a01041cc92c5001e04b4150804a806701bc02082f9001e025401990ed00a602bc05391b5069e03e2029c00f00de01040198399258a0be41fc83fb0366012c09a812d05762824792805301560154107924904a1015616682c90f11014e47980d1041d012e1cc92c505f20fe41fd81b323de022c504804b057500ce1cc92c505f20fe40d98127053a014c01991ef014a282439682de808306140438abd001e010403782f9036613ec0618789236a0a1402a84bd142206f405c40c3810e1bac007806f05f2005c1dd84710e1e1a5c34f828f0e8a0b841bb4087801e01bc17c941d251e06b454789df043a0b4c07a820e80df003c183848105de005c02084fb001e11c4037837703d2097c7dc406f88e24b8c37e938509090106141800f00820bbc037810d062501be33a804105de021c06181c3077a05149c2945b28e2523c9b087010dfa0a14024843d25c655dc1cf848904de129446f86552ae6109403741c3801e102c1ce945b28e24d3c142843d2aee09ba061c04105de04341bb408780820bbc1d2867505d2099a020c3a50cea030c0e1839108e2021c06180410e16095a043c08705dd0b860a282e084cf099c1bb88c3079d0ba60078471051e05149c483ab063e0f640e280df05dd0b869c48380851f0a3c20542b385de4d3c137407d875a0a1403e94e085530ebc53a8316851f0c4c1828061063902b62e180ac8517538427d428980ee23a213bc45b028a10b20f4c27d06ed071637e838725c60e020e0d1c9055906661e281f3078106367ac903d031a062c74a90b71f39058e8118e95041640b20a9d38709f504ee83882f505ba0702056c01708e2074409d80ad09f504ee1c380850276054c9c2842c82a704ec2f891fb051a04cca2a82ee82770e1c0e885f1002e02141808c9705fe116c05f91fb075604cc22e8285051e04ec17793d90c3a12749c082fb05ba110c267832a815b054c0429389015a0bbc0b1845b093a237c27f4163828a10b40e980770515054e133801716f6021420581e9086504ce06580ad09f6021409984d704ce13147dc4133810a04cc216845b08ae2c9406f8372826702140ac813302a602e20acc3f728e60f320a9c289051e0a14042867d026609bc4758ab52ae6110c0a9830105fe0744a4782150f9a0bac593857d06c504ceaa995d12bb212642e581c505523b6c1b140ad810a005c02380ad063a10dc1f5846308c204cc0ac83b702ae4dec235415982660a1452f8159063102b61418199008e02140b1838905664e14056416388ee055e13b8256808f055c0b180170c5602140518321063a128c21b846b008e2294ad483b682c70a0c0ab80a303a20b84042816304ae0b9e18d814506c5095e31582df1146095a0b1c62b07560ebc1c2828505be53840b1836285c30a0c0ab80170c5602140518321114a0b84219840b09ae56a41e242e1a64602141fb83cd06d651b41fe834282af005c2388085060e07442498156856710a4216815d08150aa676d85a7036e0c02056cd8108b605741334085802e021405640cd813211da056c3910526033405681518b8e005c22a809906e610dc8b6838907ae10541aa830f08ad02b63a38ac70e8e1bec05640cd82a20332125c0770551054600b80858042021404c847108ee04f61aa80ca82334c8c18840cd8b8a092c14940ada102168c3a4869f27960bba04cc14f013217141734099815a0464315813d0526026415980cd07b21c7c19e85c508c5033614980990566053c09e855105c20c7c066815085c302b417480278cd6009a159c14f05720ba41cf839d06ae171c1598396829f19d4056413d801e02b433a83e7010904660078aca815b003c00b82930572171400a82e909f60264056813d0232190c14682e082331c0408c814e827b026400b85c705e613ec269844f027a10da0a7c353051a053a056c5c505e613ec1748463015a2dca179c3e708f613ec1748c670b8a)))) (q (q (ReplayFast.packedGroup 6 0x50cc6eb40338b9e2642013c6710005009682e906501123aba009c6790005002e1b882f7052a0c9a003c0e521d1000e1418013000e002c00183ed090a0c1c0a28b030081000e1888013004a0a1414684fb004e121400183910cd60aca001c003000e538421e8af91e720c1a012c0250909009e1f6800a804b001ca2d83068007002c0e0800b00060f9c009c01308ed000e00582590182121401280030b86111c0e98288804b001c1834013800e0e242429385060d003e0f986e4800f000c00580070146012c062832311021d42003c007001e11dc9bd800700160dc419382dd2499001e2e280070132004c012801305de033400186e1000e02ec0cc40258cd6000c370826f094a29ec2764013819a0e24001800703b2002c20982a5004a07cc013807d03de34f40a380130bf6180414282072316538421e8240804f000c1bb813b079d00961c7813b0745004e8b680cc800f036c0134003890219bc160826f02aa002c240800309ee510c00584810cea13ec00b801307b6001c1e6828d15f2163c7e34013804a2be400940258902002c001944309ed004e2408675013a13ea005c09b0902002c00983b70506021418e8c97008e51c45a8945b087a231c27d401385060e94042800b0946026c8bd846b00660ff4045400b810a0a0c00980250092002c0474049810a0094141848528b64c8c1fb4027889613ea012c283050a009406d8085008e0a0c2428013050a00941d294e1087a3ee403d802704f900960098283010a002c01282830026002c0238485009205149c28b251f721c0c1b9843d0b5e0a2a024c5c3010a0252009c013010a0c1a009c047002613041418485010a0e940a2947122f610f41d79385050a01241c6838b015e538427d80bf088a0c4406f835d042a1ddc050895d010d011e00b8471090a011c38183ab010a0a7a052c1ef013b097c4cb4047810a0a7c04e80850ad202940238572814b0274065804721ba11d2043c5c3010d02760658085013a0294053828305de02ac05886a3015902c65928394815f0d6c116841a815b1d1437e938481570bbc189831b085a106405a40a7810a0c1c00b809b0066029c27d8471017e0c42053c017014a0bbc04d80a708e2026c019814505520c42053c66b09490296177809b096a02940198c97148a0f3204ec09d090902961b18017192e0214180886107b5027604d82ef010a027435180a501560d7418d801707d24e14173945b28e2523c381838b014e0c5c0248441042a1ba43e6811c8157032c04d80330231029e2b583ab0e023c42052c08507a60c1c00b837c813b0c4c04e8395164a0a0a04ec39f00664c8c1da409b802e11c4065809b013a45b41c481230621026e04d814f08ed026e04d848528e20c1a04ec09d0136029409e80210016316c33a81ef132e13ea052c0210016029c065409d8196005c010809d07b602941e6800b014f0d541b140a5813a005c1ed867509f6026ca07409d802e11c4065809d07a617c404d86e1015605240568145014a029a056ccb303a102ae33a84fb0be21b840ec917b22da050c14680a78712105c20a917507ae03f4101833106c21f6c11c409d8cea13ec042809b002e0084a3881eb06360a34005807a8137027404d8c96813b005c04e814f01360d8c1ed8355079a19d40a940a58636023c1c48122813b026c04e8017079a034c1ed409d802e0084005847101360d8c4308300813719d412f84fa812b11d418390dd0195023e8b682e7075d021e0ad814c8097011c27b804b0286307c382404b808e164c0258017010e12b40b0822b22f63c341b183ed04c1021e2e380128097004c2e18c1e808f170c009c04b002e028c00980470042121423884470902148c592830707e611ec58e82af09ed011e141804b002617c439f80870042131c02382ef011e025457c8c970d8602141804095849607bc03b88e3275215b479c882509a2159c10380f10b96051c24c849b0bba153c40c800d0eea06d49f9809c811f116c0f7808f159213fa023c04b0712011c1d5815104ed023e27d84bf132d011e0098087009605740098021010e12fc41295790cf5004e0238021002617141d840478026008400b804b16f60db48bd4013811e004c0e080468027004c02382ef012a13ec04d81d1093a446c34f80a48137021400b84550136012a04ac04b002e171404a8455013709dc8bd409585de057c27f40478862004c1778021008e03b49ca404789f619ac13786a1008d023e00982ef0096005c04780950782029c05d84fa812b012c17780ab015a115c8bd813903a2127400b84930162136483d824f036a07fc04a809a815b02ac1778ba7009502ae00b83eb26460c2a047c0ab0026023c025801716e645ec149815a8157004c04783c108620bbc24e804b05c6547c9c0907d04de1bfc34f8624811f012c00b82ef03a202ac171808f08aa17143a9830881570964025801722f60c2a053cb7313820f02023c4c70dc9004e00b84710026011c18680210265011e00981c108e9004e009804708ea023e15a804a808f012c00b8b7303a20fcc1f09177036e17141844013850602140258017011e011c27d916d00260a340ac40478042011a047c15b22f5021e01084808097021c025808e8137074c266408787da11da025c08708ee0fb4025408ba7120f62025c3fd0116003c0e880a7002e) (q (ReplayFast.packedGroup 6 0x252044c0031f8a00c413582b1003e024c83780890cee2ed40548e9505b602cc4f894e708563e7477a954f01063cba054c07900a241bc8168093003e06840d381a901020b647ac8f2f1f3a402408d820501fa0ccc12390410d0640fc27c822e811301e4028906f205a3f14018826b0562009c044900905b606840d48f591f3a081407e824729124102044c003001641bc816801f0cee0b6474a80b329ce117c77a84c104fe49cc1868767068244cc07090408063000416880031f8a014400f8e950e760b3c338867720124eec3b48775011202cc22f84c111b63bd402b810121520f1c018408982e60f1ca8b4051800619c481e8051011202a474a40898006002c028909105a2000416b8fc501120ef4375847e8113000c02890910cf2022405890410676510423f80e71542408c33b82d900ba402405782911de902c628786dc815f023403c808105010226074847e80bb047c12f84a880a3000c81e902d0112145474a902305b24024057867705a20b5ca7380011f8a40d4028834d068a41047fa89550ca6209a028c0030016424402883bd00ba000c0058051077a13cc81e80891d2a0b6480480010666424400f8f9d01fa02c47ac8e33081e08647bc40b180161b5a028c00b000640f40448e950a2a408c16c900900020ccc028909100f219143e187c10cb202c47ce80fd28a219847ac82010dae10343938399215102c600f819d03463d640b68f2e815f000c81e80891d2a424433c82d91dea402416b8fc505a20004199826b052251040709041069a002c1de86eb0db901e60018079212240f401380af205a022428a8e9520464f5c2ed82d91dea19e416882d7107e40240008fc503f24102057c027015e091474a40af804e01e481e80a98e4a2a8481140a780061f2474a81d9003e19dc22f84c103f6032477a40798b22171403c8f2f003e005ca044083800603dc01c867700ea117c054876880f3000c00b80792046007c33b81610b8e05c203ccd5b2a62000c39d8628803f005c03c8f9d0106007ca848fed0319020e03c8f9d003e3a540cb8f2f032640f403c8f9d0302297203cc017003e3a540c08195031e062481e8f2f009e02cc23980e70d1611e200fc017003e01e41388f2f030207340c08591010501e600180170302020c03c8f2f19a6007c9eb859103fe01ac33c889f02ee19c453d89268107005c00f8f9d030240f40c581911eb23cbc03cc1251979007e00f83bd030224ec9eb82d105b23f1477a800100f2402200fc0030216060405391bb1276388c9eb80830bb63d647e28f2f003e00d48118065030e046c81e860b207e08340578131205902be21184f905a20b6400090092b5609ac199823681570b4400040a7801606041098a0481473e6473a820b1f2d026e001800b00d608a409f8f0b130e311c30a86dd08fe3cbc0bc82d9013101ee00b800b0006325c03d8d8116be026c873868902c2260409f82290c223c2a04dc00300d6363433c806080f7002c86e8c9680c3002c64b8d8917e201845af400b8006026c03d8223001636040b2856f0146004c6c4800b800619dc001800b00f6088c009809b004e05942b780a70492375c6f092d301c602d46aa40a78156029a005c0870136002c6ed80a51bc902ae001807b044605942b780a383e6180203dc01300f6028c12f80ab010e3782055c07b0146097c05580b70016021c6f240a3800602ac975800b016202dc56880af004e002c6da8f3f014502de0f9802703c902c600992eb004e02dc051407ba5d6004c01380a300f602c405bcdb1159a021c79f8da8816301ec0558027001607cc1248a7b1b1902be33b8d8280f702ac00180a302ca15bc79c80030cee01ec0528a408157000c33b80a78006026c6c080a702ca15bc2b6825f1ba1023e04789c4814f0964005807b014636040a291368017000c33b80a7004202ac1f68c5500162b3405193871b0502b63238320814f000c05180a702ca15bc0a2945701464e14053400b801602bc28f80ac815f02ac051802107da0fcc2f783ab0156028c05383ed004201ec00b8b29028a35141f980b526e22fea056c00b25d6000c0b2856f2b85029e04380a68157002c0f980030e4605942b7956c814f002c03d8a41014a28aa005c0030cee19c405680a300d60fb462d807b1b0205942b78017015629545298f3f014e097c97683f325d60dc4005856d050a55140d4829a8157000c03580aa815b000c035807b015e02b452b40af815a000c0358d8100f619dc529825f272902b6001806b07da316c055c0a3164a3602053c0031b0219c457880a184be23aa03dc00300f6094c12682aa80f7107c16a841f06e2107c16c80030cee000c05080c50302029c2e3809b0a8619c420f807b03b2104c22f80b325b6311405680ab1dde3e5c8138e79291902ae01180aa815b3a6473b8e75047e399410386ce81573a5481f80ab1f3901ee0018107016e4d4400f86710136150c03d40ab840e22e2053c81d000631640b240a38006005c050827316e62d7c052816a8143000c0b282ad0b21026e0018273039d026673482091e55025695a806e811f298c4ed938713e9022e5b98c2118ce389a043c677000502160d78002808f011c0eb407da11a145c059407b88fa02ca02ec213081d00ce019899c80973ba40594049a43629bc397404788de082c02e40419bb6) (ReplayFast.packedGroup 6 0xbc90d80d500921f84097871321b24b14036402f8046021c013802f008202cc12a94c6805b008c0028045004e00bc05480410a8607b200dc0870076021c0118005008a009c017802d0152010400b805105b605fc00d921b0f5602ca01dc00500460114013802f008202a4063803b02fe1d8c12a80b2805b009c0118005008a05cc0548041010e00b40bf80e52436012c162402d810e00140228173015201040168255058a03540594051802e021c1b282da801b01bc0064045a35e008a020c02300820012017c47d08fe00bc073817e804b009423f4041834226aa012c0d701ce0a02011c087004a009c022802300261cfc124804100a237840f980f7003d014605082488047004c022873f002e008a021c06704663d547cc8ef1200a3f0410284c900860ccc18a914d043e4692022c025000a16440228017004a0144010800500be007c2a1921b00b6171c12d80d1016e06ac34f81390dca302c9c48b7a80bf00142b7805f00e101862c88004808b0094028802100c2011400f4061804a00142b7806100e3360404e8dd080c30144012805f8a3e07cc01080050ade005ca3f8d891bc2355412f8f39276d016e010810f053202da028c0051bca15bc04e8d8c809b0084022c0b50a8500fe55d81f3157d00f60228dda804b009c035803d000a02a400b85c500a20094a048017000a02a42e2806b29f202ec0704025800a02a400b85c500a20134035889f007e000402d85c5000a02a403585f1004a3d5201fd3d7002e1ef416482cd03720c944894025a7ae01cc77880bb007e03840128f9903060784102891d00ee1b3202dc9270ca60bd2028c017000a02a42e2816100d63c0c06280bb08fe03847958f0b040a01449eb82d705b20b4475b80131e263c7c00080f3244609ac1238f3480a3005c00280a90b8a058403580bb01c2240c4a0938912a1011609086a71c69008e0308d8c800b02c4002801f002602fc05d80c529b90056819805d203d001e00392de800b02c400a8087004e004c05f8017008a55745508111000a078c08185f91d220b6416890050002019c06d9031040e008c06292232065008e371808b046100160138045154202c42898013017e40bc01182d705a2001491180bf018901160588027017e01148128233007a40ba022c0b1004e02fc02d81e3203e00f6062847e802b02c400a403380ee147c6c04025a03e176c7484015817e031400a402383c6082474b401580260454013801f00460b5c168801508fe009c00980bf2446001200ac027003e021c02d81e3002a11fcaae901e802b009c00980bf2446009c01182d705b2009403f810b016202fc03d8a0f001601c419381670029008e0198e97004608248129217205d00ce02d810303c63a3c90b8e90804b009c00980bf002e11fc08b8045019a034c8ef857f004a036402f8105058a56fc1244025807a021c05f801700a2030406781f7004a017ca9891bb1b4e00cc149404584261714013847f022e021c022810b2aba07da08bc013022b044ca6e4105820a07dc16b808705a20454295807a822b07dc00f82d100261b5408a800503c6407a08ac6d50466016c02e906082233e7c0f18f98821b14f428f81f3144904160438ee881f339d41048f98804b009407c8ea903c63ac207cc1030412417a056c54b0ec627fa044d525015a553a02cc25f00ee0222005c00b2305012600580488007016400140f7801609a202ac00b00a9025e005809680d701ac00140f583b6000a076d5ed0005038e005835881c3002c21a40df8016071a06dc00b03e9034e0058d5e80bf017c00140d1801629ba066c00b0585032e0d880028193002c1a440c780163142062c00b0dd5030e0058bea8183002c50240bfa122000a05ec00b0f5102ee0058abc81732ed400140b7844a000a058d0e7000502be00590ea8153163400140a78e76000a04ac727000502260058c9080f7002c20440798016098a036c00b080d01460058264808b002c12e403d8016098201dc00b12d900c60ec807a803f000c03c8031012a007c33c80a70076058c14384e500b100ee16b8030803f00c40368003014e4024022803b00020ccc018801f0ce21dfc23f8517204613a481f803d0476014403c820d040e022204ac03105ae000c05380950062007c00b8e950ce219dc23f80b3050e3ba48e884c1061a09fc2728ef4814f0b5401840958016000c07380e90062005c37584070e4619dc33882d7077202cc1438ee9256205f41ef8a6681133d640cf8f9c808b014403c869301fa06a47ce403b859600c600186790006029c3388677006253b423f8aa12082037406b80a88063000c00580310562011433b867100a23f1474a803b05b6022413580790b1a0254059404585b20112054c0e720460a0402e40458006014403c81a11eb2069c797811b1f8a01140d48f9d040a022481a803104d6019c804833301fa19c470a902d2662145c23e904120c6108411b40a78006022481a8fc5006209ac03c80510e4619c41dc902d014e06840d381a905b23d647978f9d20120814022811b01fa0ccc70a40a78006002c391807900a219c41dc867701123f14018826b0562163474a82db016600ec04ac45f04aa02547ce81110426029c131409589823a5481a902d084e13cc00f80f700ea1d9c89987fb01c2506425090410cfa34bc07385110b8e))) (q (ReplayFast.packedGroup 6 0x2e4274800f00360ef4002806f0bb606840d482d10302010c34d8001003203fc0118ff31ff2167c7b84023866e45a200cc01b077a3d247c6879d1ed10056007825508be02d410c85c72569004e003801b01020722008c00f003200ac0438464801f001c0358021001e023404980cf01ba25c42a5801f188a22ac0f988b0801f001c07a801b000e1014009806b0042005405980850022035c08981090046009412d80ad07960af40d58139065a006c00383fd005e02dc34f82e50372001c010800f15b900be003806b000a15bc9ab8d80804b0054059800700d60132011c01b002a02cc00880d7000e01ac0108543080a500c00d80150166004404a8013004e001c1658d1d0226035c03580210a860ff420280b7019601340ee8047095610e401181df10550046013801b002a02cc003806b0042072403e80108047006c0d587cb03be02d200ac013000a0684003801b012a01fc04082d103923c9474f83d1017210ec0614013800e01ac03040118a0a02da003c013000e17140088015000e021c00280a9002e058444f802308be3ca412f862e8047170c0034011800e00442e18017000a001c0548161002a021c013802302e2097c03b80591ada287c04d8b5280470014003808708be005c0548161002a009c794892702ee29ec0e981410286502200ac031145600462e28007804e006c1de80610302004c0128087002a008c00f820901f600bc550845f1eaa130401a9033000e1b5481880330cfa13bc106807504761d9c197913b0ff61b740b4850b00221284815403580c200940438015004600bc22f8aa10252007c278801b04123d5407d8181077a40c4106803323fe08ec7ba833901be3fc2019c2551dd2007c1048073002e00d401c803708ca040454880991de207c4006402f803601cc04a80b308fe545c1cc80e2804700540308025010e004c0c0930b0a86035490d9231054e30bc151802f09c6008a017c1fd0a861304031807300aa00dc07792730ece1da43b5913b0eea027c0ec80d1014600bc7aa9031200a083411e402f80360ef410594471ea5008e777820b1de100560438023185e0052016cf2b1f32020c77840158046006c009800500c203541538543098205d4918930b033e066c0128073010e028c02982750ece1da43fd877511c200b40178015203e3bc433e9469298640aa017c20b09c63bba016c4e903fa152c0848efa80470094039801b012a008c05990772a2d008e012800500c2007c104819f0336006c039808703020254550845f01f20264260827501061d9c77887fb00ae136c2328101215240ac210839909d6127c2598022804b004c01284b30cce00b403e8087016a117a016c02500c2001400d8095034200fc0574025802600140308025005e3a640438033033639a4002819f2662006c04a922320ee1414059845f2152130402b802c80674cc400d8e9109f2021c00986d50cfa06041de8e6b041a05bc1248799046a1ff491194890a0a3a4c0598347094100be00d80950026018400281a105a23c9474f82ed01c6488a012c02505ae00940308e991d36021c16582d51d0a00bc00d80010666019c04a8d1d1d363a6427e8005077a05d40cf8e7501fa081c10d82110ffa00248378aa108fa545c9858e931d1e10841cc801f0986127c0ee843e804b006c009800500c206041de802505b239dc74c8e9b059e13f4000806704d60cec15b87c30f821964019819f1cea081c10b80ff01e2007c73284e30a8500ce00d8095077a39ac7928e9f226a0bb419f80bd1ce1009600d800500c206041de80251d36403c8238fcb0342069c7af8f350e121e7c88e864501550096043801b004a3a6416d8e85079600be0098061030239ac0178e8f00ba19f4376801b1d1e083403284fd077a02cc7488543084613040b787990f361ff49e384a11cca51a4749402f841a019419a84fd00360ef422f816f0f364f1c10b8e6509c21a4a012c087003602540028061034200bc019803b007e0c340468061000a0684009803d004a0b44020404380ca01a47aa40418036000479280670d2a037c89594e70d36007c11890030466401201ec01b012a09e476383d0807700bc019830d00c2020400281a90342006c04a8013077a0b440008f251d3e0cec34b82ed01c600f42a58f85003e3e4ca20822703e64302019cd8f0b8e1f12017c061000a06a40d381a1010e004c017830d037200ec00f80330086037c0ff40338122020403f80050342006c04a8040805f0184043802f065a00ca021c10d01be29fa019c091010200140d481a700fe068400d8095002600cc01d8041808241fca878d1d07a9010600d809507320fec85483d109ce0fe444d84a7109500ee00d80950026035490d803b007f0e6416883d08077006c04a80c9259100be03080050352069c0d0808700260c94017803388be150c01d801f006600fa017c017064a018400281a90342021c00d8013005e03a415f80d508fe0004792801f2b561a5c0218887023d00be0308081000a06a40d3807f0342004c0178971007601745048699026e129c6d2403b80360ef47a98f291dde4a247cb402f80261b4425e811f007a0294254402d803e03e40c0802d04123a6411f945d1cc900b68188ef10bee5172011c00d0b8e46aa00dc013000a029c0118045004e0104054819b25ee021c00d802d0b8e) (q (ReplayFast.packedGroup 4 0x6c00083cb05b5001e00d80950006003c12a8ee900220f2459e40058006001c035878500090006003801b000608740078017000a013c0008015002210f4035802113e20cfc0428c8301d6007c1fe810703fe29fc04781f316e6294ca0789be8007006c0048007080a003c0138aa10002005422f801100d6008400285910026002c05a923900de138404280030159002e008800100260024003801b0392003c12a8ee916764f0416d89f103550026003801b080a0004007845f00d60024a0180b68013001c3a7800f08be006c01380b5012a0f1c4a3842f05a22a8412a806b000a16440ef81ab0e2610e40008015000e01ac01080050352513c0064001800a001c03580250b220604281801f0a22003c917801b07fa035c00a825508be004404a8017004e000401481bb106a47bc2e38b2101121b4402b800b03560cb453f83cb069e025c004820900590006003801b004e001403580250b220604281801f0a22003c1fe84e901ce035c00a8ee908be30c400e83c720ee000401180190b8e01e2011c0ff0045007600380250396003c12a801b012a42a4217801d05e1008e033801b077a00ac0118203040a3d12015c01b077a3d447b88ffb0676119a012c01b000e0ff400a800f1dd2117c05b80ed266a02d400380b70a0a007c07380d7168e) (ReplayFast.packedGroup 0 0x21c00380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38386 : (runProg 6 (evenMask 217) (s38386,get4 s38386 0) p38386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h92 h94 h95 h100 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38386 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7682,(R u1 Z5 1)⟩,⟨Z705,Z4986,Z705,Z705⟩,⟨(R u95 Z1595 95),(R (R Z5473 u43 43) u107 107),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z5820,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4388 u43 43) u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z856 65),Z5203,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),(R (R Z5588 u100 100) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,(R (R Z6819 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4670,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1067,Z5305,Z1067,Z1067⟩,⟨(R u71 Z2010 71),(R Z5680 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z7012,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z546,(R (R (R Z4859 u43 43) u106 106) u107 107),Z546,Z546⟩,⟨(R u84 Z1227 84),Z5390,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2261,(R (R (R Z5754 u43 43) u106 106) u107 107),Z2261,Z2261⟩,⟨Z3384,Z7370,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R (R Z7742 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R u95 (R u71 Z751 71) 95),Z5007,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z5837,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,(R Z4505 u100 100),Z270,Z270⟩,⟨(R u84 Z902 84),(R Z5247 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,(R (R Z5617 u43 43) u107 107),Z1894,Z1894⟩,⟨Z2826,Z6859,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),Z4743,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1108,(R Z5330 u106 106),Z1108,Z1108⟩,⟨Z2042,(R Z5696 u100 100),Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z7120,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z581,Z4877,Z581,Z581⟩,⟨(R u121 Z1280 121),Z5406,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,(R Z5772 u106 106),Z2313,Z2313⟩,⟨Z3430,(R (R Z7450 u28 28) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u106 106),(R (R Z7762 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z785,(R (R Z5023 u43 43) u107 107),Z785,Z785⟩,⟨Z1717,(R Z5525 u100 100),Z1717,Z1717⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z5853,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4581 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z950 84),Z5266,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,Z5641,Z1924,Z1924⟩,⟨Z2855,Z6910,Z2855,Z2855⟩⟩,⟨⟨Z453,(R (R Z4790 u43 43) u107 107),Z453,Z453⟩,⟨(R u71 Z1165 71),(R Z5357 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,(R Z5712 u106 106),Z2076,Z2076⟩,⟨Z3228,Z7167,Z3228,Z3228⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z5432,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5788 u106 106),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3501,(R (R Z7524 u28 28) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z4212,Z7829,Z88⟩,⟨Z807,Z5043,Z807,Z807⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5556 u43 43) u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 Z2647 116),Z5871,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4622,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1030,(R (R Z5284 u43 43) u107 107),Z1030,Z1030⟩,⟨Z1963,(R (R Z5664 u100 100) u106 106),Z1963,Z1963⟩,⟨Z2878,Z6945,Z2878,Z2878⟩⟩,⟨⟨(R Z489 u106 106),Z4836,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R Z1205 u20 20),(R Z5374 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2140,Z5730,Z2140,Z2140⟩,⟨Z3326,Z7265,Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4954 u100 100),Z663,Z663⟩,⟨(R u95 Z1485 95),Z5456,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2437,(R (R Z5804 u43 43) u107 107),Z2437,Z2437⟩,⟨Z3613,(R (R Z7594 u28 28) u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R (R Z7692 u28 28) u92 92),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1601 95),(R (R Z5477 u43 43) u107 107),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨Z2485,Z5824,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4464,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z873,Z5211,Z873,Z873⟩,⟨Z1823,(R Z5593 u100 100),Z1823,Z1823⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6832,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z364 71),Z4716,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1074,Z5312,Z1074,Z1074⟩,⟨(R u71 Z2018 71),(R Z5684 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7068,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R Z4865 u106 106),Z551,Z551⟩,⟨(R u57 Z1242 57),Z5394,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u43 43),(R (R (R Z5758 u43 43) u106 106) u107 107),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3390,(R (R Z7413 u28 28) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R (R Z7747 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z770,Z5011,Z770,Z770⟩,⟨(R u65 Z1689 65),Z5497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,Z4524,Z287,Z287⟩,⟨Z908,(R Z5251 u100 100),Z908,Z908⟩,⟨Z1902,(R (R Z5621 u43 43) u107 107),Z1902,Z1902⟩,⟨Z2831,Z6866,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z421 65),Z4748,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5337,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2049,(R Z5700 u100 100),Z2049,Z2049⟩,⟨(R u121 Z3055 121),(R (R Z7129 u28 28) u92 92),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z590,Z4887,Z590,Z590⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5410,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5776 u106 106),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3446,Z7468,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,Z7797,(R u1 Z45 1)⟩,⟨Z794,(R (R Z5027 u43 43) u107 107),Z794,Z794⟩,⟨Z1724,(R Z5529 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2602 116),Z5857,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4591 u43 43) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),(R Z5272 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,Z5648,Z1937,Z1937⟩,⟨Z2862,Z6920,Z2862,Z2862⟩⟩,⟨⟨Z461,Z4796,Z461,Z461⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5361 u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2080,(R Z5716 u106 106),Z2080,Z2080⟩,⟨(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191),(R (R Z7192 u28 28) u92 92),(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z632,Z4937,Z632,Z632⟩,⟨(R u95 Z1379 95),(R (R Z5444 u100 100) u106 106),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u110 (R Z2396 u106 106) 110),(R (R Z5792 u43 43) u107 107),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3517,(R (R Z7528 u28 28) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4244,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,Z5047,Z811,Z811⟩,⟨(R (R Z1764 u100 100) u106 106),Z5563,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u116 Z2694 116),(R (R Z6738 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4636,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,Z5288,Z1044,Z1044⟩,⟨Z1977,(R (R Z5668 u100 100) u106 106),Z1977,Z1977⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6976,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z514,(R (R (R Z4840 u43 43) u100 100) u107 107),Z514,Z514⟩,⟨Z1210,(R Z5378 u106 106),Z1210,Z1210⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5738,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R (R Z7297 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4959,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1581 95),Z5460,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2450 u107 107),(R (R Z5808 u43 43) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3637,Z7623,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,Z7705,(R u1 Z16 1)⟩,⟨(R u71 Z736 71),(R Z4997 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1605 95),Z5481,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u110 Z2493 110),Z5829,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4478 u43 43) u100 100) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z885 u20 20),Z5216,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,Z5602,Z1831,Z1831⟩,⟨Z2761,(R (R Z6841 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),Z4732,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1079,(R (R Z5318 u43 43) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z5688 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7084,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z559,(R (R Z4869 u43 43) u107 107),Z559,Z559⟩,⟨(R u121 Z1265 121),Z5398,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5763 u106 106),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3417,Z7430,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3895,(R (R Z7751 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z774,(R Z5015 u106 106),Z774,Z774⟩,⟨(R u65 Z1698 65),Z5505,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z5845,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z293,Z4544,Z293,Z293⟩,⟨Z917,(R Z5255 u100 100),Z917,Z917⟩,⟨Z1909,Z5626,Z1909,Z1909⟩,⟨Z2840,Z6878,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z428 65),(R Z4772 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),Z5345,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R Z5704 u100 100),Z2054,Z2054⟩,⟨Z3071,(R (R Z7133 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z597 u92 92),Z4899,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1322,Z5414,Z1322,Z1322⟩,⟨(R u110 Z2330 110),(R Z5780 u106 106),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3470,Z7478,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u106 106),Z7808,(R u65 Z65 65)⟩,⟨Z798,Z5034,Z798,Z798⟩,⟨Z1730,(R (R (R Z5542 u43 43) u106 106) u107 107),Z1730,Z1730⟩,⟨Z2630,Z5861,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4600 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5276 u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z5654 u43 43) u100 100) u107 107),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2866,Z6932,Z2866,Z2866⟩⟩,⟨⟨Z469,(R (R Z4804 u43 43) u107 107),Z469,Z469⟩,⟨Z1184,Z5366,Z1184,Z1184⟩,⟨(R u57 Z2089 57),(R (R Z5720 u43 43) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7228 u28 28) u92 92),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z647,Z4944,Z647,Z647⟩,⟨(R Z1391 u92 92),(R Z5448 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2405,(R (R Z5796 u43 43) u107 107),Z2405,Z2405⟩,⟨Z3524,Z7557,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4274 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),Z5051,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),Z5572,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6769 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1051,Z5293,Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2911 116),(R (R Z6994 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4847 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1219 84),(R (R Z5382 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2253,Z5742,Z2253,Z2253⟩,⟨Z3359,(R (R Z7333 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4967 u100 100),Z683,Z683⟩,⟨(R u95 Z1585 95),(R (R (R Z5464 u43 43) u106 106) u107 107),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2454,(R (R Z5812 u43 43) u107 107),Z2454,Z2454⟩,⟨Z3644,(R (R Z7645 u28 28) u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,Z7714,(R u65 Z20 65)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z5001 u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5486,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2507,Z5833,Z2507,Z2507⟩⟩,⟨⟨Z265,(R Z4489 u100 100),Z265,Z265⟩,⟨Z895,(R Z5223 u100 100),Z895,Z895⟩,⟨Z1871,(R Z5610 u106 106),Z1871,Z1871⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6845 u28 28) u92 92),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4738,Z387,Z387⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5323,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2035,(R Z5692 u100 100),Z2035,Z2035⟩,⟨(R u57 Z3020 57),Z7107,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,(R (R Z4873 u43 43) u107 107),Z574,Z574⟩,⟨(R u121 Z1274 121),Z5402,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5767 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3424,(R (R Z7446 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3947,(R (R Z7756 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z780,(R Z5019 u106 106),Z780,Z780⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z5849,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,(R Z4561 u106 106),Z297,Z297⟩,⟨(R Z940 u20 20),(R (R Z5259 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1920,Z5632,Z1920,Z1920⟩,⟨Z2850,Z6898,Z2850,Z2850⟩⟩,⟨⟨Z440,Z4782,Z440,Z440⟩,⟨(R u7 Z1145 7),(R (R Z5353 u100 100) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,(R (R (R Z5708 u43 43) u106 106) u107 107),Z2064,Z2064⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7149,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z611,(R Z4925 u100 100),Z611,Z611⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5419 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2339,(R Z5784 u106 106),Z2339,Z2339⟩,⟨Z3489,Z7487,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,Z7818,(R u65 Z69 65)⟩,⟨Z803,Z5039,Z803,Z803⟩,⟨Z1737,(R Z5550 u106 106),Z1737,Z1737⟩,⟨(R u116 Z2642 116),Z5866,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4613 u43 43) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5280 u43 43) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u110 Z1955 110),(R Z5659 u100 100),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2874,Z6939,Z2874,Z2874⟩⟩,⟨⟨Z480,(R Z4828 u106 106),Z480,Z480⟩,⟨Z1198,Z5370,Z1198,Z1198⟩,⟨(R u57 Z2102 57),(R (R Z5724 u43 43) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,(R (R Z7252 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z652,Z4948,Z652,Z652⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z5452 u100 100),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2425,(R (R Z5800 u43 43) u107 107),Z2425,Z2425⟩,⟨Z3547,(R (R Z7590 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4321 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z849 65),Z5056,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5579,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6798,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4665,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1058,Z5299,Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R (R (R Z5676 u43 43) u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R (R Z6998 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4852,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1223,(R (R Z5386 u43 43) u107 107),Z1223,Z1223⟩,⟨Z2257,Z5749,Z2257,Z2257⟩,⟨Z3376,(R (R Z7357 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u110 Z691 110),(R Z4979 u100 100),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u95 Z1590 95),(R Z5469 u106 106),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2472,(R (R Z5816 u43 43) u107 107),Z2472,Z2472⟩,⟨Z3651,(R (R Z7649 u28 28) u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R (R Z7689 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R u7 Z707 7),Z4989,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1597 95),(R (R Z5474 u43 43) u107 107),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u110 Z2481 110),Z5821,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R Z189 u100 100),Z4408,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z859,Z5204,Z859,Z859⟩,⟨Z1819,(R (R (R Z5589 u43 43) u100 100) u107 107),Z1819,Z1819⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6825,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),Z4674,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1070,Z5308,Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z5681 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),(R (R Z7043 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,(R Z4860 u106 106),Z547,Z547⟩,⟨Z1232,Z5391,Z1232,Z1232⟩,⟨Z2262,(R (R (R Z5755 u43 43) u106 106) u107 107),Z2262,Z2262⟩,⟨Z3385,Z7388,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R (R Z7743 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z758,Z5008,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z5838,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z271,(R Z4507 u100 100),Z271,Z271⟩,⟨(R u84 Z903 84),(R (R Z5248 u100 100) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,(R (R Z5618 u43 43) u107 107),Z1897,Z1897⟩,⟨Z2827,Z6860,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z402 1),Z4744,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1114,Z5333,Z1114,Z1114⟩,⟨Z2044,(R Z5697 u100 100),Z2044,Z2044⟩,⟨(R u121 Z3045 121),Z7121,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z583,Z4881,Z583,Z583⟩,⟨Z1282,Z5407,Z1282,Z1282⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5773 u106 106),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3441,(R (R Z7452 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4014 u43 43) u107 107),(R (R Z7763 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z787,(R (R Z5024 u43 43) u107 107),Z787,Z787⟩,⟨Z1718,(R Z5526 u100 100),Z1718,Z1718⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z5854,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4583 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z952 84),(R (R (R Z5268 u43 43) u106 106) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,Z5642,Z1925,Z1925⟩,⟨Z2856,Z6916,Z2856,Z2856⟩⟩,⟨⟨Z456,Z4791,Z456,Z456⟩,⟨(R u71 Z1167 71),(R Z5358 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),(R Z5713 u106 106),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7171,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z624,Z4933,Z624,Z624⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z5433 u106 106),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5789 u43 43) u107 107),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3503,(R (R Z7525 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4220 u43 43) u107 107),Z7834,(R u7 (R u1 Z89 1) 7)⟩,⟨Z808,Z5044,Z808,Z808⟩,⟨(R Z1761 u100 100),(R (R Z5557 u43 43) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2649 116),Z5872,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4624,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1032,Z5285,Z1032,Z1032⟩,⟨(R u110 Z1965 110),(R (R Z5665 u100 100) u106 106),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2888,(R (R Z6949 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R Z490 u106 106),Z4837,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1207 u20 20),(R Z5375 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2145,Z5734,Z2145,Z2145⟩,⟨Z3327,Z7275,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4955,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1487 95),Z5457,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2441,(R (R Z5805 u43 43) u107 107),Z2441,Z2441⟩,⟨Z3632,(R (R Z7596 u28 28) u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R (R Z7693 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R Z4994 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1602 95),(R (R Z5478 u43 43) u107 107),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨Z2487,Z5825,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4470 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z881,(R Z5212 u106 106),Z881,Z881⟩,⟨Z1825,(R Z5595 u100 100),Z1825,Z1825⟩,⟨(R (R Z2745 u61 61) u181 181),Z6834,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z365 71),Z4722,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1075,(R Z5315 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z5685 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,(R Z4866 u106 106),Z553,Z553⟩,⟨(R u57 Z1244 57),Z5395,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2268,(R (R (R Z5759 u43 43) u106 106) u107 107),Z2268,Z2268⟩,⟨Z3412,Z7418,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7748 u28 28) u92 92),(R u65 Z30 65)⟩,⟨Z771,(R (R (R Z5012 u43 43) u106 106) u107 107),Z771,Z771⟩,⟨(R u65 Z1692 65),Z5498,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z5842,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z289,Z4528,Z289,Z289⟩,⟨Z909,(R Z5252 u100 100),Z909,Z909⟩,⟨Z1903,(R (R Z5622 u43 43) u107 107),Z1903,Z1903⟩,⟨Z2832,Z6870,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z422 65),Z4749,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5338,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2050,(R Z5701 u100 100),Z2050,Z2050⟩,⟨(R u121 Z3057 121),(R (R Z7130 u28 28) u92 92),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z593 u92 92),Z4888,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5411,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2323 110),(R Z5777 u106 106),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3447,Z7469,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,Z7798,(R u65 Z62 65)⟩,⟨Z795,(R (R Z5028 u43 43) u107 107),Z795,Z795⟩,⟨Z1725,(R Z5530 u100 100),Z1725,Z1725⟩,⟨(R (R Z2611 u118 118) u122 122),Z5858,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4592 u43 43) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5273 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5650,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2863,(R (R Z6922 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨Z462,Z4797,Z462,Z462⟩,⟨(R u71 Z1174 71),(R Z5362 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u100 100),(R (R Z5717 u43 43) u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u95 Z3255 95),Z7196,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z635,(R Z4940 u100 100),Z635,Z635⟩,⟨(R u95 Z1384 95),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2401,(R (R Z5793 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3519,(R (R Z7530 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6754 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4640,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1046,Z5290,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R Z5669 u100 100) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R Z6982 u28 28) u92 92),(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R (R Z2903 u52 52) u64 64) u184 184)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4843 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1212,(R Z5379 u106 106),Z1212,Z1212⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5739,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7300,Z3353,Z3353⟩⟩,⟨⟨Z679,Z4960,Z679,Z679⟩,⟨(R u95 Z1582 95),Z5461,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2451,(R (R Z5809 u43 43) u107 107),Z2451,Z2451⟩,⟨Z3639,Z7627,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,Z7707,(R u1 Z17 1)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z4998 u100 100),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1606,Z5482,Z1606,Z1606⟩,⟨(R u110 Z2495 110),Z5830,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4480 u43 43) u100 100) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z887 u20 20),Z5218,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,Z5605,Z1833,Z1833⟩,⟨Z2764,(R (R Z6842 u28 28) u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),Z4734,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,Z5319,Z1082,Z1082⟩,⟨Z2030,(R Z5689 u100 100),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7085 u28 28) u92 92),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z561,(R (R Z4870 u43 43) u107 107),Z561,Z561⟩,⟨(R u121 Z1268 121),Z5399,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5764 u106 106),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3418,(R (R Z7434 u28 28) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3898,(R (R Z7753 u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z777,(R Z5016 u106 106),Z777,Z777⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z5846,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨Z928,(R Z5256 u100 100),Z928,Z928⟩,⟨Z1911,Z5628,Z1911,Z1911⟩,⟨Z2842,Z6880,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z430 65),(R Z4774 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),Z5347,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z5705 u100 100),Z2055,Z2055⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z7134 u28 28) u92 92),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z598 u92 92),Z4901,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5415,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2332,(R Z5781 u106 106),Z2332,Z2332⟩,⟨Z3471,Z7479,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4087 u43 43) u107 107),Z7809,(R u65 Z66 65)⟩,⟨Z800,Z5036,Z800,Z800⟩,⟨Z1732,(R Z5544 u106 106),Z1732,Z1732⟩,⟨Z2632,Z5862,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4603 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R (R Z5277 u43 43) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,(R Z5656 u100 100),Z1951,Z1951⟩,⟨Z2868,Z6933,Z2868,Z2868⟩⟩,⟨⟨Z472,(R Z4816 u106 106),Z472,Z472⟩,⟨Z1191,Z5367,Z1191,Z1191⟩,⟨(R u57 Z2091 57),(R (R Z5721 u43 43) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,(R (R Z7249 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z649,Z4945,Z649,Z649⟩,⟨Z1447,(R Z5449 u100 100),Z1447,Z1447⟩,⟨Z2409,(R (R Z5797 u43 43) u107 107),Z2409,Z2409⟩,⟨Z3525,(R (R Z7568 u28 28) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,(R Z4276 u106 106),Z141,Z141⟩,⟨(R u65 Z843 65),Z5052,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5574,Z1788,Z1788⟩,⟨(R u116 Z2703 116),Z6775,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4650,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1053,Z5294,Z1053,Z1053⟩,⟨(R u7 Z1990 7),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,(R (R Z6995 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨Z522,(R Z4848 u100 100),Z522,Z522⟩,⟨(R u84 Z1220 84),(R (R Z5383 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2254,Z5743,Z2254,Z2254⟩,⟨Z3372,(R (R Z7354 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u110 Z685 110),(R Z4969 u106 106),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u95 Z1586 95),(R Z5466 u106 106),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2459,(R (R Z5813 u43 43) u107 107),Z2459,Z2459⟩,⟨Z3645,(R (R Z7646 u28 28) u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,Z7723,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R Z5002 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5487,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),Z5834,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,(R Z4490 u100 100),Z267,Z267⟩,⟨Z897,Z5233,Z897,Z897⟩,⟨Z1874,(R Z5611 u106 106),Z1874,Z1874⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6847 u28 28) u92 92),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4739 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5325,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2036,(R Z5693 u100 100),Z2036,Z2036⟩,⟨(R u57 Z3022 57),(R (R Z7108 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z576,(R (R Z4874 u43 43) u107 107),Z576,Z576⟩,⟨(R u121 Z1276 121),Z5403,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5768 u106 106),Z2295,Z2295⟩,⟨Z3425,(R (R Z7447 u28 28) u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3973,(R (R Z7758 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z781,(R Z5020 u106 106),Z781,Z781⟩,⟨Z1706,(R (R Z5522 u100 100) u106 106),Z1706,Z1706⟩,⟨Z2556,Z5850,Z2556,Z2556⟩⟩,⟨⟨Z298,(R Z4563 u106 106),Z298,Z298⟩,⟨(R Z942 u20 20),Z5261,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1921,Z5636,Z1921,Z1921⟩,⟨Z2852,Z6902,Z2852,Z2852⟩⟩,⟨⟨Z446,Z4784,Z446,Z446⟩,⟨(R u7 Z1148 7),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R Z5709 u106 106),Z2070,Z2070⟩,⟨(R u116 Z3105 116),Z7151,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5422 u43 43) u107 107),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),(R Z5785 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3491,(R (R Z7491 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,Z7823,(R u65 Z70 65)⟩,⟨Z804,Z5040,Z804,Z804⟩,⟨Z1744,(R (R Z5552 u43 43) u107 107),Z1744,Z1744⟩,⟨(R u116 Z2644 116),Z5868,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4614 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5281 u43 43) u107 107),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1957,(R Z5661 u100 100),Z1957,Z1957⟩,⟨Z2875,Z6940,Z2875,Z2875⟩⟩,⟨⟨Z483,(R (R Z4829 u43 43) u107 107),Z483,Z483⟩,⟨Z1202,Z5371,Z1202,Z1202⟩,⟨(R u121 Z2126 121),Z5726,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R (R Z7253 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z653,Z4949,Z653,Z653⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5453 u100 100),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2426 u43 43),(R (R Z5801 u43 43) u107 107),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3548,(R (R Z7591 u28 28) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4323 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u65 Z851 65),Z5193,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),Z5582,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6802,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1060,Z5300,Z1060,Z1060⟩,⟨(R u7 Z1996 7),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R (R Z7000 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4853,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1224,(R (R Z5387 u43 43) u107 107),Z1224,Z1224⟩,⟨Z2258,Z5750,Z2258,Z2258⟩,⟨Z3378,(R (R Z7358 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z693 110),(R Z4981 u106 106),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u95 Z1591 95),(R Z5470 u106 106),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z5817,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3661,(R (R Z7651 u28 28) u92 92),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R (R Z7690 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),Z4990,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1598 95),(R (R Z5475 u43 43) u107 107),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u110 Z2482 110),Z5822,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4413,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z864,Z5206,Z864,Z864⟩,⟨Z1820,(R Z5590 u100 100),Z1820,Z1820⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z6829 u28 28) u92 92),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),Z4688,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1072,Z5309,Z1072,Z1072⟩,⟨(R u71 Z2013 71),(R Z5682 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7054,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z548,(R Z4862 u106 106),Z548,Z548⟩,⟨Z1235,Z5392,Z1235,Z1235⟩,⟨(R Z2264 u43 43),(R (R (R Z5756 u43 43) u106 106) u107 107),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3386,(R (R Z7401 u28 28) u92 92),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R (R Z7744 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z761,Z5009,Z761,Z761⟩,⟨(R u1 Z1666 1),Z5494,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z5839,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z272,(R Z4508 u100 100),Z272,Z272⟩,⟨(R u84 Z904 84),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1899,(R (R Z5619 u43 43) u107 107),Z1899,Z1899⟩,⟨Z2829,Z6864,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z415 65),Z4745,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1123 u94 94),Z5334,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2047,(R Z5698 u100 100),Z2047,Z2047⟩,⟨(R u121 Z3046 121),Z7123,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z585,Z4883,Z585,Z585⟩,⟨Z1288,Z5408,Z1288,Z1288⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5774 u106 106),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3443,Z7464,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R (R Z7765 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z790,(R (R Z5025 u43 43) u107 107),Z790,Z790⟩,⟨Z1720,(R Z5527 u100 100),Z1720,Z1720⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z5855,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4584 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,(R Z5270 u106 106),Z969,Z969⟩,⟨Z1928,Z5645,Z1928,Z1928⟩,⟨Z2859,Z6917,Z2859,Z2859⟩⟩,⟨⟨Z459,Z4793,Z459,Z459⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5359 u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2078 u100 100),(R Z5714 u106 106),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191),(R (R Z7178 u28 28) u92 92),(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191),(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z628,Z4934,Z628,Z628⟩,⟨(R (R Z1367 u31 31) u155 155),Z5441,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z5790 u43 43) u107 107),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3505,(R (R Z7526 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,Z7843,(R u7 (R u1 Z99 1) 7)⟩,⟨Z809,Z5045,Z809,Z809⟩,⟨(R (R Z1762 u100 100) u106 106),Z5559,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2665,(R (R Z6721 u28 28) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4625,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1038,Z5286,Z1038,Z1038⟩,⟨(R u110 Z1968 110),(R (R Z5666 u100 100) u106 106),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z6961 u28 28) u92 92),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4838 u100 100),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1208 u20 20),(R Z5376 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨Z3328,Z7283,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4956 u106 106),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5458,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R (R Z5806 u43 43) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3633,Z7608,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R (R Z7694 u28 28) u92 92),(R u1 Z14 1)⟩,⟨(R u7 Z723 7),(R Z4995 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1603 95),(R (R Z5479 u43 43) u107 107),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2489,Z5826,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4474 u100 100) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z882,(R (R Z5213 u43 43) u107 107),Z882,Z882⟩,⟨Z1827,(R Z5596 u100 100),Z1827,Z1827⟩,⟨Z2757,Z6835,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),Z4724,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1076,Z5316,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5686 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7078,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,(R Z4867 u106 106),Z555,Z555⟩,⟨(R u57 Z1245 57),Z5396,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2287,(R (R (R Z5760 u43 43) u106 106) u107 107),Z2287,Z2287⟩,⟨Z3413,(R (R Z7424 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R (R Z7749 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z772,(R Z5013 u106 106),Z772,Z772⟩,⟨(R u65 Z1694 65),Z5501,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z5843,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z290,Z4530,Z290,Z290⟩,⟨Z910,(R Z5253 u100 100),Z910,Z910⟩,⟨Z1905,(R (R Z5623 u43 43) u107 107),Z1905,Z1905⟩,⟨Z2836,Z6874,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),Z4750,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5340 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2052,(R Z5702 u100 100),Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R (R Z7131 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4892,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5412,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u110 Z2325 110),(R Z5778 u106 106),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3449,Z7474,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,Z7799,(R u65 Z63 65)⟩,⟨Z796,Z5032,Z796,Z796⟩,⟨Z1726,(R Z5531 u100 100),Z1726,Z1726⟩,⟨Z2613,Z5859,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4594 u43 43) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),(R Z5274 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5652,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2864,Z6924,Z2864,Z2864⟩⟩,⟨⟨Z464,Z4798,Z464,Z464⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5363 u106 106),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2082 u100 100),(R (R Z5718 u43 43) u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u95 Z3256 95),Z7197,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z644,Z4941,Z644,Z644⟩,⟨(R u95 Z1385 95),(R Z5446 u100 100),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2403,(R (R Z5794 u43 43) u107 107),Z2403,Z2403⟩,⟨Z3521,Z7542,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4265 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),Z5049,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,Z5566,Z1768,Z1768⟩,⟨(R u116 Z2697 116),Z6757,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z334,Z4641,Z334,Z334⟩,⟨Z1047,Z5291,Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R (R Z5670 u100 100) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6987,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4844 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1213 84),(R Z5380 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5740,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7302,Z3355,Z3355⟩⟩,⟨⟨Z680,Z4962,Z680,Z680⟩,⟨(R u95 Z1583 95),Z5462,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R Z2452 u107 107),(R (R Z5810 u43 43) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3641,(R (R Z7633 u28 28) u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,Z7708,(R u1 Z18 1)⟩,⟨(R u71 Z740 71),(R Z4999 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5483,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2498,Z5831,Z2498,Z2498⟩⟩,⟨⟨Z247,(R Z4485 u100 100),Z247,Z247⟩,⟨(R u84 Z891 84),Z5220,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,Z5606,Z1836,Z1836⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6843 u28 28) u92 92),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4736,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,Z5320,Z1088,Z1088⟩,⟨Z2032,(R Z5690 u100 100),Z2032,Z2032⟩,⟨Z3018,Z7087,Z3018,Z3018⟩⟩,⟨⟨Z564,(R (R Z4871 u43 43) u107 107),Z564,Z564⟩,⟨(R u121 Z1270 121),Z5400,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z5765 u106 106),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3420,Z7440,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3931,(R (R Z7754 u28 28) u92 92),Z35⟩,⟨Z778,(R Z5017 u106 106),Z778,Z778⟩,⟨(R u65 Z1701 65),Z5508,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z5847,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,(R (R (R Z4555 u43 43) u106 106) u107 107),Z295,Z295⟩,⟨Z935,(R Z5257 u100 100),Z935,Z935⟩,⟨Z1914,Z5629,Z1914,Z1914⟩,⟨Z2843,Z6887,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4775 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5350,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z5706 u100 100),Z2058,Z2058⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7136 u28 28) u92 92),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,Z4903,Z599,Z599⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5416,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2334,(R Z5782 u106 106),Z2334,Z2334⟩,⟨Z3472,Z7480,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4088 u43 43) u107 107),Z7812,(R u65 Z67 65)⟩,⟨Z801,Z5037,Z801,Z801⟩,⟨Z1734,(R Z5548 u106 106),Z1734,Z1734⟩,⟨(R (R Z2635 u52 52) u179 179),Z5863,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4604 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5278 u43 43) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u110 Z1952 110),(R Z5657 u100 100),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2872,Z6934,Z2872,Z2872⟩⟩,⟨⟨Z477,(R (R Z4817 u43 43) u107 107),Z477,Z477⟩,⟨Z1196,Z5368,Z1196,Z1196⟩,⟨(R u57 Z2093 57),(R (R Z5722 u43 43) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,(R (R Z7250 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z650,Z4946,Z650,Z650⟩,⟨Z1464,(R Z5450 u100 100),Z1464,Z1464⟩,⟨Z2411,(R (R Z5798 u43 43) u107 107),Z2411,Z2411⟩,⟨Z3545,(R (R Z7578 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4279 u43 43) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z845 65),Z5053,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),Z5575,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6783 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4654,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1054,Z5296,Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2923 116),(R (R Z6996 u28 28) u92 92),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z525,(R Z4849 u106 106),Z525,Z525⟩,⟨(R u84 Z1221 84),(R (R Z5384 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2255,Z5745,Z2255,Z2255⟩,⟨Z3373,(R (R Z7355 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u110 Z687 110),Z4976,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u95 Z1588 95),(R Z5467 u106 106),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2461,(R (R Z5814 u43 43) u107 107),Z2461,Z2461⟩,⟨Z3647,(R (R Z7647 u28 28) u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7727,(R u65 Z22 65)⟩,⟨(R u95 (R u71 Z748 71) 95),Z5005,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1640 95),Z5488,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2512 57),Z5835,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,(R Z4491 u100 100),Z268,Z268⟩,⟨Z899,Z5236,Z899,Z899⟩,⟨Z1879,(R Z5613 u106 106),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z6856,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4741 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,Z5326,Z1103,Z1103⟩,⟨Z2038,(R Z5694 u100 100),Z2038,Z2038⟩,⟨(R u57 Z3029 57),Z7110,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z577,(R (R Z4875 u43 43) u107 107),Z577,Z577⟩,⟨(R u121 Z1277 121),Z5404,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2306,(R Z5769 u106 106),Z2306,Z2306⟩,⟨Z3427,(R (R Z7448 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,(R (R Z7759 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z783,(R (R Z5021 u43 43) u107 107),Z783,Z783⟩,⟨Z1712,(R (R (R Z5523 u43 43) u100 100) u107 107),Z1712,Z1712⟩,⟨Z2560,Z5851,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),(R Z4565 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z945 84),Z5264,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1922,Z5637,Z1922,Z1922⟩,⟨Z2853,Z6904,Z2853,Z2853⟩⟩,⟨⟨Z450,Z4785,Z450,Z450⟩,⟨(R u71 Z1158 71),(R Z5355 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R Z5710 u106 106),Z2071,Z2071⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7163,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z618,(R Z4927 u106 106),Z618,Z618⟩,⟨Z1341,Z5428,Z1341,Z1341⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5786 u106 106),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3498,(R (R Z7502 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,Z7824,(R u65 Z71 65)⟩,⟨Z805,Z5041,Z805,Z805⟩,⟨Z1757,(R (R Z5553 u43 43) u107 107),Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z5869,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4616 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1023,(R (R Z5282 u43 43) u107 107),Z1023,Z1023⟩,⟨(R u110 Z1959 110),(R Z5662 u100 100),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2876,Z6941,Z2876,Z2876⟩⟩,⟨⟨Z487,Z4831,Z487,Z487⟩,⟨(R Z1203 u20 20),Z5372,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z5728,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R (R Z7254 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z654,Z4950,Z654,Z654⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5454 u106 106),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2427 u43 43),(R (R Z5802 u43 43) u107 107),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3550,(R (R Z7592 u28 28) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4336 u43 43) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z853 65),(R Z5196 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5584,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2719,(R (R Z6808 u28 28) u92 92),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4667,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1062,Z5301,Z1062,Z1062⟩,⟨(R u7 Z1997 7),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4856,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1225 84),(R (R Z5388 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2259,Z5752,Z2259,Z2259⟩,⟨Z3380,(R (R Z7359 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u110 Z696 110),Z4984,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u95 Z1592 95),(R Z5471 u106 106),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z5818,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3663,Z7663,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R (R Z7691 u28 28) u92 92),(R u1 Z9 1)⟩,⟨(R u7 Z714 7),(R (R Z4992 u100 100) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1600 95),(R (R Z5476 u43 43) u107 107),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u110 Z2484 110),Z5823,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4416,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z869,(R Z5210 u100 100),Z869,Z869⟩,⟨Z1822,(R Z5592 u100 100),Z1822,Z1822⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6831,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z363 71),Z4704,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1073,Z5310,Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R Z5683 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,(R Z4863 u106 106),Z550,Z550⟩,⟨(R u57 Z1239 57),Z5393,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u43 43),(R (R (R Z5757 u43 43) u106 106) u107 107),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3388,Z7407,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R (R Z7745 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z768,Z5010,Z768,Z768⟩,⟨(R u1 Z1672 1),Z5496,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),Z5840,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z285,(R (R Z4520 u43 43) u107 107),Z285,Z285⟩,⟨(R u84 Z905 84),(R Z5250 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1900,(R (R Z5620 u43 43) u107 107),Z1900,Z1900⟩,⟨Z2830,Z6865,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z418 65),Z4746,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5336,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2048,(R Z5699 u100 100),Z2048,Z2048⟩,⟨(R u121 Z3048 121),Z7127,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z587,Z4886,Z587,Z587⟩,⟨Z1296,Z5409,Z1296,Z1296⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z5775 u106 106),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3445,Z7465,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R (R Z7767 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z791,(R (R Z5026 u43 43) u107 107),Z791,Z791⟩,⟨Z1723,(R Z5528 u100 100),Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z5856,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4590 u43 43) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z997 84),(R Z5271 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z5647,Z1931,Z1931⟩,⟨Z2860,Z6918,Z2860,Z2860⟩⟩,⟨⟨Z460,Z4794,Z460,Z460⟩,⟨(R u71 Z1171 71),(R Z5360 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u100 100),(R Z5715 u106 106),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191),Z7181,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z631,Z4935,Z631,Z631⟩,⟨(R u95 Z1378 95),(R Z5443 u100 100),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z5791 u43 43) u107 107),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3506,(R (R Z7527 u28 28) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4228,Z7847,(R u7 (R u1 Z100 1) 7)⟩,⟨Z810,Z5046,Z810,Z810⟩,⟨(R Z1763 u106 106),Z5562,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2693 116),Z6727,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4627,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1041,Z5287,Z1041,Z1041⟩,⟨(R Z1973 u118 118),(R (R Z5667 u100 100) u106 106),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z6972 u28 28) u92 92),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4839 u100 100) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1209 84),(R Z5377 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5737,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7293,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4957 u43 43) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1580 95),Z5459,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2449 u107 107),(R (R Z5807 u43 43) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3635,Z7614,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R (R Z7696 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),(R Z4996 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1604 95),(R (R Z5480 u43 43) u107 107),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u110 Z2491 110),Z5827,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4476 u100 100) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z884,Z5215,Z884,Z884⟩,⟨Z1829,(R (R Z5599 u43 43) u107 107),Z1829,Z1829⟩,⟨Z2758,(R (R Z6840 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4729,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1077,(R Z5317 u106 106),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5687 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7083,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,(R (R Z4868 u43 43) u107 107),Z557,Z557⟩,⟨(R u57 Z1248 57),Z5397,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z5762 u106 106),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3415,Z7429,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7750 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z773,(R Z5014 u106 106),Z773,Z773⟩,⟨(R u65 Z1695 65),Z5504,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z5844,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,Z4542,Z292,Z292⟩,⟨Z915,(R Z5254 u100 100),Z915,Z915⟩,⟨Z1908,(R (R Z5624 u43 43) u107 107),Z1908,Z1908⟩,⟨Z2838,Z6875,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),Z4768,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1129,(R Z5342 u106 106),Z1129,Z1129⟩,⟨Z2053,(R Z5703 u100 100),Z2053,Z2053⟩,⟨(R Z3069 u107 107),(R (R Z7132 u28 28) u92 92),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z596 u92 92),Z4896,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5413,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2326 110),(R Z5779 u106 106),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3469,Z7476,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4082 u106 106),Z7800,(R u65 Z64 65)⟩,⟨Z797,Z5033,Z797,Z797⟩,⟨Z1729,Z5540,Z1729,Z1729⟩,⟨Z2626,Z5860,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4596 u43 43) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5275 u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5653 u100 100) u106 106),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2865,Z6925,Z2865,Z2865⟩⟩,⟨⟨Z467,(R Z4803 u106 106),Z467,Z467⟩,⟨Z1182,(R (R Z5364 u43 43) u107 107),Z1182,Z1182⟩,⟨Z2083,(R (R Z5719 u43 43) u107 107),Z2083,Z2083⟩,⟨(R u95 Z3257 95),(R (R Z7217 u28 28) u92 92),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z646,(R Z4942 u106 106),Z646,Z646⟩,⟨(R u95 Z1386 95),(R Z5447 u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2404,(R (R Z5795 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3522,Z7548,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4272,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z819 1),Z5050,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1771,Z5570,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6760,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4643,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1049,Z5292,Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R (R Z5671 u100 100) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2910 116),(R (R Z6993 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4846 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1215 84),(R Z5381 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2242,Z5741,Z2242,Z2242⟩,⟨Z3357,(R (R Z7322 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u110 Z682 110),Z4964,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u95 Z1584 95),Z5463,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R Z2453 u107 107),(R (R Z5811 u43 43) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3642,(R (R Z7644 u28 28) u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,Z7713,(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z5000 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5484,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2505 u128 128),Z5832,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z263,(R Z4487 u100 100),Z263,Z263⟩,⟨(R u84 Z892 84),Z5221,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1844 u52 52) u164 164),(R (R (R Z5608 u43 43) u106 106) u107 107),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6844 u28 28) u92 92),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z386,Z4737,Z386,Z386⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5322,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2033,(R Z5691 u100 100),Z2033,Z2033⟩,⟨(R u57 Z3019 57),(R (R Z7097 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z573,(R (R Z4872 u43 43) u107 107),Z573,Z573⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5766 u106 106),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3422,(R (R Z7445 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3939 u43 43) u107 107),(R (R Z7755 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z779,(R Z5018 u106 106),Z779,Z779⟩,⟨(R u65 Z1703 65),(R Z5509 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z5848,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,(R (R (R Z4556 u43 43) u106 106) u107 107),Z296,Z296⟩,⟨(R Z938 u20 20),(R Z5258 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,Z5630,Z1919,Z1919⟩,⟨Z2848,(R (R Z6891 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨Z436,Z4777,Z436,Z436⟩,⟨(R u7 Z1141 7),(R Z5352 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,(R Z5707 u100 100),Z2059,Z2059⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7148,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z609,Z4921,Z609,Z609⟩,⟨(R (R Z1338 u92 92) u122 122),Z5417,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2336,(R Z5783 u106 106),Z2336,Z2336⟩,⟨Z3475,Z7482,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4098,Z7814,(R u65 Z68 65)⟩,⟨Z802,Z5038,Z802,Z802⟩,⟨Z1735,(R Z5549 u106 106),Z1735,Z1735⟩,⟨(R u116 Z2640 116),Z5864,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4608 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5279 u43 43) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1954,(R Z5658 u100 100),Z1954,Z1954⟩,⟨Z2873,(R (R Z6936 u28 28) u92 92),Z2873,Z2873⟩⟩,⟨⟨Z478,Z4824,Z478,Z478⟩,⟨Z1197,Z5369,Z1197,Z1197⟩,⟨(R u57 Z2100 57),(R (R Z5723 u43 43) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,(R (R Z7251 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z651,Z4947,Z651,Z651⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z5451 u100 100),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2423 u43 43),(R (R Z5799 u43 43) u107 107),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3546,(R (R Z7589 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z163,Z4308,Z163,Z163⟩,⟨(R u65 Z847 65),Z5054,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),Z5576,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6796 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4661,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1056,Z5298,Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6997 u28 28) u92 92),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z540,(R (R Z4850 u43 43) u107 107),Z540,Z540⟩,⟨Z1222,(R (R Z5385 u43 43) u107 107),Z1222,Z1222⟩,⟨Z2256,Z5748,Z2256,Z2256⟩,⟨Z3375,(R (R Z7356 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z689,Z4977,Z689,Z689⟩,⟨(R u95 Z1589 95),(R Z5468 u106 106),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2463,(R (R Z5815 u43 43) u107 107),Z2463,Z2463⟩,⟨Z3649,(R (R Z7648 u28 28) u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R (R Z7741 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z5006,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5490,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z5836,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z269,(R Z4494 u100 100),Z269,Z269⟩,⟨(R u84 Z901 84),Z5245,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z5615 u106 106),Z1893,Z1893⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4742 u43 43) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1105,(R Z5328 u100 100),Z1105,Z1105⟩,⟨Z2041,(R Z5695 u100 100),Z2041,Z2041⟩,⟨(R u57 Z3031 57),(R (R Z7118 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z579,Z4876,Z579,Z579⟩,⟨(R u121 Z1279 121),Z5405,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z5770 u106 106),Z2310,Z2310⟩,⟨Z3428,(R (R Z7449 u28 28) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3988,(R (R Z7760 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z784,(R (R Z5022 u43 43) u107 107),Z784,Z784⟩,⟨Z1713,(R Z5524 u100 100),Z1713,Z1713⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z5852,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4570 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z948 84),Z5265,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,Z5640,Z1923,Z1923⟩,⟨Z2854,(R (R Z6907 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨Z452,(R Z4787 u100 100),Z452,Z452⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5356 u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2072,(R Z5711 u106 106),Z2072,Z2072⟩,⟨Z3211,Z7166,Z3211,Z3211⟩⟩,⟨⟨Z620,Z4930,Z620,Z620⟩,⟨Z1361,Z5429,Z1361,Z1361⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5787 u106 106),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3500,(R (R Z7512 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z4120,Z7827,Z87⟩,⟨Z806,Z5042,Z806,Z806⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5555 u43 43) u107 107),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 Z2646 116),Z5870,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4620 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1024,(R (R Z5283 u43 43) u107 107),Z1024,Z1024⟩,⟨(R u110 Z1961 110),(R (R (R (R Z5663 u43 43) u100 100) u106 106) u107 107),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2877,Z6942,Z2877,Z2877⟩⟩,⟨⟨(R Z488 u106 106),Z4832,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1204 u20 20),(R (R (R Z5373 u43 43) u106 106) u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5729,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3325,(R (R Z7256 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z657,Z4951,Z657,Z657⟩,⟨(R u95 Z1484 95),(R (R Z5455 u43 43) u107 107),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2435,(R (R Z5803 u43 43) u107 107),Z2435,Z2435⟩,⟨Z3551,(R (R Z7593 u28 28) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4342,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z854 65),(R Z5198 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5586,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2731,Z6814,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z343 7),Z4668,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1064,Z5303,Z1064,Z1064⟩,⟨(R u71 Z2007 71),(R (R (R Z5679 u43 43) u100 100) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z7011,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4857,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1226 84),(R (R Z5389 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2260,(R (R (R Z5753 u43 43) u106 106) u107 107),Z2260,Z2260⟩,⟨Z3382,(R (R Z7361 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z699 u94 94),Z4985,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1594 95),(R Z5472 u106 106),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z5819,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3665,Z7678,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38386 ok38386)
