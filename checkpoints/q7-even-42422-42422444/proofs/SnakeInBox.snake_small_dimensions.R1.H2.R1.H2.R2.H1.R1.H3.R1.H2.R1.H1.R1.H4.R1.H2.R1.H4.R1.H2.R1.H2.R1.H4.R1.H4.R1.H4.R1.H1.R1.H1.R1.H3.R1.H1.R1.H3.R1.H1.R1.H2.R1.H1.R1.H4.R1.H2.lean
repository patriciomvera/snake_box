import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s12764 : Store4 := (node (node (node (node (node (lf 548899) (lf 12953575599) (lf 69826908110910) (lf 981901275053113428)) (node (lf 1812111379) (lf 114912455598217) (lf 126452897726564) (lf 936823496263729160)) (node (lf 10805829787) (lf 14295793812) (lf 123153356161068) (lf 122058139484248)) (node (lf 4228243499) (lf 57181383196708) (lf 102262635364410) (lf 4228243499))) (node (node (lf 13221601413) (lf 4765294659) (lf 3227943) (lf 1035947767908565082)) (node (lf 117108525670547) (lf 42336164282380) (lf 810733702350274588) (lf 828755799856988180)) (node (lf 123708011454623) (lf 6510288969) (lf 8043681235024925491252) (lf 123708011454623)) (node (lf 12953460881) (lf 66528037642341) (lf 105561170247744) (lf 12953460881))) (node (node (lf 106507) (lf 55530505183301) (lf 105557411594251) (lf 1144040757645852772)) (node (lf 5972959241) (lf 53331750395977) (lf 954848890426392604) (lf 792716003695263766)) (node (lf 8338730055520019054755) (lf 140202833862875) (lf 9371900851529957670964) (lf 8338730055520019054755)) (node (lf 3557179428) (lf 17114718439) (lf 981894676641169480) (lf 3557179428))) (node (node (lf 1433759) (lf 15503843527) (lf 98964099989511) (lf 6125039683181291503624)) (node (lf 981886983952621714) (lf 14295916691) (lf 954862082686615596) (lf 882798992432857130)) (node (lf 11879637129) (lf 123710025113761) (lf 1144013269855240244) (lf 11879637129)) (node (lf 104465551376534) (lf 811059) (lf 1144024264971583560) (lf 104465551376534)))) (node (node (node (lf 1335429) (lf 9371810785588751483038) (lf 17114710206) (lf 1008922872817385556)) (node (lf 14161191059) (lf 114362699776136) (lf 126452897808486) (lf 6272586616372495335436)) (node (lf 10671579287) (lf 14899888326) (lf 126451891093548) (lf 882809987549134910)) (node (lf 12819243183) (lf 131407143526599) (lf 900825485301841984) (lf 12819243183))) (node (node (lf 73735) (lf 14161584323) (lf 3244351) (lf 1035947769116541018)) (node (lf 117110136283269) (lf 6375989319) (lf 837755300651417628) (lf 936849887495585812)) (node (lf 123708011454609) (lf 51683154083914) (lf 900818889574252596) (lf 123708011454609)) (node (lf 3557187619) (lf 1958091) (lf 1008916274136842312) (lf 3557187619))) (node (node (lf 1155085) (lf 117111478853827) (lf 123151745122315) (lf 126451891175526)) (node (lf 50031738707987) (lf 62128917192777) (lf 1008892085954936860) (lf 101165405372442)) (node (lf 55528894275589) (lf 14967070927) (lf 8486511179185817124916) (lf 55528894275589)) (node (lf 101167217918116) (lf 140203773452495) (lf 1008916274405441608) (lf 101167217918116))) (node (node (lf 3288473613) (lf 48933703852103) (lf 1035933476472012864) (lf 7674566185375712411656)) (node (lf 18143888187405) (lf 14698569923) (lf 1035933474257109036) (lf 104465953390654)) (node (lf 101166882259080) (lf 15101198496) (lf 900822186766958650) (lf 101166882259080)) (node (lf 12953526453) (lf 1728691) (lf 116556286296140) (lf 12953526453)))) (node (node (node (lf 1597587) (lf 4362584096) (lf 3326211) (lf 116556286427220)) (node (lf 12013756563) (lf 14698504387) (lf 810733698323677212) (lf 909828289194442764)) (node (lf 14966841503) (lf 122059885166742) (lf 7822257255745224917044) (lf 936857580050448454)) (node (lf 12819226791) (lf 127008761233574) (lf 954868682172563520) (lf 12819226791))) (node (node (lf 1122439) (lf 15235342531) (lf 3211591) (lf 123152819322976)) (node (lf 954862087049461892) (lf 16040730831) (lf 8265042150715703230492) (lf 6051252714582900473878)) (node (lf 2886000675) (lf 122610245066955) (lf 1035926877187440692) (lf 2886000675)) (node (lf 12148170915) (lf 16040878283) (lf 109959216463944) (lf 12148170915))) (node (node (lf 9664831620) (lf 116561454579844) (lf 9060679724) (lf 5903633718300100444168)) (node (lf 102814874558611) (lf 114912791167120) (lf 85769423978524) (lf 792721501253402656)) (node (lf 1324083581831888902) (lf 17114587295) (lf 1035926877187637300) (lf 1324083581831888902)) (node (lf 12819308711) (lf 62129789796432) (lf 1035937872303915080) (lf 12819308711))) (node (node (lf 5436219409) (lf 48933166964745) (lf 1035937874518523976) (lf 792708307113869320)) (node (lf 88521223397517) (lf 48384216547396) (lf 109957874253868) (lf 999906881764573252)) (node (lf 12550758563) (lf 15504007363) (lf 102262635069498) (lf 12550758563)) (node (lf 104466155454618) (lf 8523800679) (lf 126450683117644) (lf 104466155454618)))) (node (node (node (lf 2483134469) (lf 106115624272048) (lf 3211535) (lf 9371981933915436531796)) (node (lf 5704491029) (lf 42336231399437) (lf 1144000075715149852) (lf 1071957875780075532)) (node (lf 53330676293661) (lf 66526426865737) (lf 7822284277342989189172) (lf 53330676293661)) (node (lf 62126769446957) (lf 57731273498697) (lf 105561170149440) (lf 62126769446957))) (node (node (lf 9740205138888510980100) (lf 1613893) (lf 3252619) (lf 123153356292192)) (node (lf 1302679) (lf 16040714439) (lf 954848888547278876) (lf 7010483406417541988374)) (node (lf 12013854883) (lf 120410617757850) (lf 954862083760619572) (lf 12013854883)) (node (lf 1466515) (lf 1957999) (lf 8486457146985404858440) (lf 1466515))) (node (node (lf 1302673) (lf 127007083520195) (lf 981883680853491723) (lf 7010438362724686807048)) (node (lf 837756402579759250) (lf 6107603027) (lf 1035913684256079900) (lf 1071944679627096096)) (node (lf 1892519) (lf 53332622901328) (lf 1035926877858742324) (lf 1892519)) (node (lf 104465954128038) (lf 974947) (lf 1035937872975020104) (lf 104465954128038))) (node (node (lf 14026940553) (lf 57729796874249) (lf 1035944471588290644) (lf 7674737322161552801800)) (node (lf 86321998758028) (lf 14295908548) (lf 116556286296108) (lf 999910180299456586)) (node (lf 26391299309580) (lf 57731139018789) (lf 102262098395194) (lf 26391299309580)) (node (lf 69823350956091) (lf 8121024600) (lf 126451354222668) (lf 69823350956091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12953575583) (lf 69826907979838) (lf 1008922871475208276)) (node (lf 1812127763) (lf 114362699792580) (lf 9060614244) (lf 74773770731528)) (node (lf 10805829783) (lf 14967005383) (lf 126450683117612) (lf 12348883032)) (node (lf 4228243495) (lf 1892455) (lf 1144016568390123578) (lf 4228243495))) (node (node (lf 11074183301) (lf 5033746499) (lf 3195179) (lf 119854284439642)) (node (lf 117110136283283) (lf 43985633050636) (lf 810733702887145500) (lf 855785094202769428)) (node (lf 106113677893777) (lf 8120967257) (lf 8265042163909842763828) (lf 106113677893777)) (node (lf 105564995960976) (lf 62129454227529) (lf 1144019866925072448) (lf 105564995960976))) (node (node (lf 221195) (lf 55531042054213) (lf 5100634123) (lf 8053981284)) (node (lf 1269787) (lf 62127843418185) (lf 954848890963263516) (lf 101165136805910)) (node (lf 1351717) (lf 15101321423) (lf 8486484157588052852788) (lf 1351717)) (node (lf 3557179412) (lf 16040911055) (lf 8486484168583169130568) (lf 3557179412))) (node (node (lf 1695903) (lf 8486430125394151096454) (lf 954868683179196480) (lf 6493974564656153624584)) (node (lf 1286173) (lf 1794259) (lf 98964099989548) (lf 101166881767472)) (node (lf 101166882275492) (lf 15101313232) (lf 1144013269855305780) (lf 101166882275492)) (node (lf 12953526453) (lf 679987) (lf 1008922871206674508) (lf 12953526453)))) (node (node (node (lf 1597573) (lf 1581121) (lf 17114579134) (lf 9371954912317672259668)) (node (lf 10403111059) (lf 1663051) (lf 126452897874022) (lf 7453178237092054122508)) (node (lf 12819095707) (lf 14899888278) (lf 8053981228) (lf 909834883848290372)) (node (lf 16040468655) (lf 127008828350631) (lf 900825486107148352) (lf 16040468655))) (node (node (lf 188423) (lf 15235326147) (lf 3309887) (lf 119854821408858)) (node (lf 810733704834072708) (lf 14027448523) (lf 864776897073512476) (lf 999900282278887444)) (node (lf 1008894837821505680) (lf 51683154083866) (lf 9371846808334429126708) (lf 1008894837821505680)) (node (lf 3557187603) (lf 1958059) (lf 109957874286664) (lf 3557187603))) (node (node (lf 42334217805837) (lf 117111478853765) (lf 6711246859) (lf 1144040757645934694)) (node (lf 85231410240267290920763402) (lf 123709085573321) (lf 1008892086491807772) (lf 882790196339834906)) (node (lf 12148056227) (lf 17114587355) (lf 1008905280094470196) (lf 12148056227)) (node (lf 101167217918100) (lf 1144045712428351662) (lf 8486511190180933402696) (lf 101167217918100))) (node (node (lf 3288473609) (lf 57729796874311) (lf 105562176880704) (lf 720650714149552136)) (node (lf 17594132414484) (lf 14698569875) (lf 105561169854508) (lf 104465953521726)) (node (lf 1400875) (lf 1859683) (lf 8486403096093294919738) (lf 1400875)) (node (lf 34638576050203) (lf 15168323762) (lf 1144030862041055308) (lf 34638576050203)))) (node (node (node (lf 1597603) (lf 4362469408) (lf 3178761) (lf 1144030862041186388)) (node (lf 14161240211) (lf 119860593516738) (lf 954848888547016732) (lf 936849886958714892)) (node (lf 1318945) (lf 53332287332425) (lf 8264979113515059462196) (lf 936857581124190278)) (node (lf 16040583343) (lf 1071983720075411622) (lf 1008911877701107776) (lf 16040583343))) (node (node (lf 1237127) (lf 14161633475) (lf 3342663) (lf 123153356193888)) (node (lf 954862087519248516) (lf 13893198023) (lf 900805694092541980) (lf 6125039690877872898070)) (node (lf 12013838499) (lf 122610245066907) (lf 98964100186164) (lf 12013838499)) (node (lf 12148170899) (lf 16040878251) (lf 8043735289215570313288) (lf 12148170899))) (node (node (lf 10470162573) (lf 116561655931012) (lf 900818886352863243) (lf 6051207670890045292552)) (node (lf 120407060603027) (lf 123159329751184) (lf 85769960849436) (lf 101165807894560)) (node (lf 1368227) (lf 9371954918371161129118) (lf 98963563511860) (lf 1368227)) (node (lf 12819308695) (lf 62129789796400) (lf 109958679789640) (lf 12819308695))) (node (node (lf 10805715085) (lf 57729259986953) (lf 109960223457352) (lf 101164197281800)) (node (lf 88521223348365) (lf 48384216547348) (lf 109959216431148) (lf 1071964475802632260)) (node (lf 102266259726498) (lf 15504007331) (lf 954865383637680186) (lf 102266259726498)) (node (lf 104466155389082) (lf 66528373178456) (lf 7517012044) (lf 104466155389082)))) (node (node (node (lf 4630814725) (lf 106115624272032) (lf 3326223) (lf 116556286525524)) (node (lf 5704687637) (lf 44535388872717) (lf 810733699934355484) (lf 828747003763834900)) (node (lf 6510092321) (lf 5973385289) (lf 8486367063997741006900) (lf 6510092321)) (node (lf 11215908654132681342992) (lf 66528037642343) (lf 1144019866924908608) (lf 11215908654132681342992))) (node (node (lf 13490004101) (lf 55530505150531) (lf 3187075) (lf 1144037459111116896)) (node (lf 2214780937) (lf 16040845519) (lf 85768618475548) (lf 720658410730946582)) (node (lf 15235080355) (lf 1826911) (lf 8486457135990288580660) (lf 15235080355)) (node (lf 12550824099) (lf 69826572574823) (lf 954873079682203720) (lf 12550824099))) (node (node (lf 1695889) (lf 13893181639) (lf 1008905281637974068) (lf 675614717875765256)) (node (lf 981871590655615122) (lf 1745107) (lf 85769960947740) (lf 101166076461092)) (node (lf 11879637157) (lf 53332622901280) (lf 1035926878395613236) (lf 11879637157)) (node (lf 104465954128022) (lf 974931) (lf 1035937873511891016) (lf 104465954128022))) (node (node (lf 11879587985) (lf 57730333745161) (lf 1008926172358901850) (lf 891787498916200456)) (node (lf 87971467526284) (lf 14295908500) (lf 1144030862041055276) (lf 111063023288394)) (node (lf 24741830492172) (lf 57181383442500) (lf 102262635266106) (lf 24741830492172)) (node (lf 11732417495893935505438) (lf 2089087) (lf 126451891093580) (lf 11732417495893935505438))))) (node (node (node (node (lf 1106053) (lf 17114341567) (lf 140203773386943) (lf 8486511196778003169364)) (node (lf 10134659219) (lf 110514207752328) (lf 7517011979) (lf 6272559594774731063308)) (node (lf 12819112095) (lf 14967005335) (lf 7517012012) (lf 130854232637528)) (node (lf 7449600047) (lf 61029942616103) (lf 900825483691229248) (lf 7449600047))) (node (node (lf 13221666949) (lf 13356277955) (lf 3211569) (lf 119854821310554)) (node (lf 117108525670533) (lf 1695823) (lf 9371756723147742019612) (lf 891813891221798932)) (node (lf 123705863938193) (lf 8120901705) (lf 900818888232075316) (lf 123705863938193)) (node (lf 1466419) (lf 66527500738633) (lf 954873077803089992) (lf 1466419))) (node (node (lf 352267) (lf 55531042086981) (lf 116553870049291) (lf 139646433362020)) (node (lf 50031738724379) (lf 62128917192781) (lf 9371900838335818137628) (lf 855766398478565398)) (node (lf 55528357404707) (lf 17114603743) (lf 981883682867068980) (lf 55528357404707)) (node (lf 3557064724) (lf 16040911023) (lf 981894677446475848) (lf 3557064724))) (node (node (lf 927837191354318982) (lf 1646665) (lf 105562176782400) (lf 828750301493461000)) (node (lf 18143888236565) (lf 1728707) (lf 102262634922028) (lf 882809992917844030)) (node (lf 96768164659336) (lf 15101313184) (lf 864793391090106426) (lf 96768164659336)) (node (lf 1515701) (lf 1859795) (lf 1035944469373550668) (lf 1515701)))) (node (node (node (lf 1335431) (lf 35738356162593) (lf 140203706269886) (lf 1035944469373681748)) (node (lf 12013723795) (lf 12175256455500754599946) (lf 1144040758250029158) (lf 855785093665898508)) (node (lf 14966579355) (lf 14094483606) (lf 139646433427500) (lf 936856480538820676)) (node (lf 11745452199) (lf 130857387704518) (lf 900825486644019264) (lf 11745452199))) (node (node (lf 319495) (lf 13624729795) (lf 3350935) (lf 1144034160576168026)) (node (lf 954848892909928580) (lf 14027448519) (lf 864776898415689756) (lf 101165002719252)) (node (lf 1008911880453079196) (lf 51683154018330) (lf 954862082686812212) (lf 1008911880453079196)) (node (lf 1482931) (lf 1859755) (lf 1035937872303718472) (lf 1482931))) (node (node (lf 80999653353768227677749252) (lf 116561655931074) (lf 7516553227) (lf 1144040757646000230)) (node (lf 102815008792731) (lf 123709085524113) (lf 9371954881531346681884) (lf 738678305724858400)) (node (lf 12148056197) (lf 14967070879) (lf 1008905280631341108) (lf 12148056197)) (node (lf 101167217803412) (lf 62129856913489) (lf 1008916275210747976) (lf 101167217803412))) (node (node (lf 3288604689) (lf 44535120453641) (lf 105562176946240) (lf 8781370829800298774536)) (node (lf 17594132365324) (lf 1744981) (lf 1144019866924613676) (lf 909834889216999492)) (node (lf 10994520702000933650442) (lf 6913040483) (lf 900822187572265018) (lf 10994520702000933650442)) (node (lf 34088820293658) (lf 8523817079) (lf 119854821228620) (lf 34088820293658)))) (node (node (node (lf 873787397950718084) (lf 106115691323553) (lf 3227913) (lf 1035944470044786772)) (node (lf 1220629) (lf 44535388921925) (lf 85768618213404) (lf 999900281742016524)) (node (lf 4362346525) (lf 66526963769429) (lf 8486340042399976734772) (lf 108858631192646)) (node (lf 1450033) (lf 62129454243941) (lf 1035933474257403968) (lf 1450033))) (node (node (lf 1368199) (lf 15235375299) (lf 3195211) (lf 1035951067114553440)) (node (lf 1252017190627065862) (lf 14966972619) (lf 900805694897848348) (lf 6493974572352735019030)) (node (lf 15235063971) (lf 122060489244874) (lf 1144013269854945332) (lf 15235063971)) (node (lf 1532083) (lf 15235375275) (lf 8265096218100487585864) (lf 1532083))) (node (node (lf 81605370723245044590002182) (lf 12027628456416746422278) (lf 98961147199499) (lf 6493929528659879837704)) (node (lf 120409073885339) (lf 123159329702032) (lf 1144000075715608604) (lf 855771896036704288)) (node (lf 15503515811) (lf 1843297) (lf 98964100382772) (lf 15503515811)) (node (lf 12819259543) (lf 62129789599792) (lf 109959216660552) (lf 12819259543))) (node (node (lf 14026940557) (lf 57730333810761) (lf 6711509003) (lf 101164197412872)) (node (lf 87971467575444) (lf 46734747664404) (lf 8053686316) (lf 108864000032838)) (node (lf 26941055082509) (lf 1859779) (lf 1008908579166224442) (lf 26941055082509)) (node (lf 102816283967642) (lf 8121139304) (lf 8053882956) (lf 102816283967642)))) (node (node (node (lf 13221568645) (lf 106115624206496) (lf 3227927) (lf 1144030862041284692)) (node (lf 46732801187861) (lf 43985633099844) (lf 810733701544968220) (lf 828750302298767380)) (node (lf 106113677910173) (lf 8120901717) (lf 864790092555223092) (lf 106113677910173)) (node (lf 11216124826914795126800) (lf 62129454243913) (lf 1035933474928508992) (lf 11216124826914795126800))) (node (node (lf 13490069641) (lf 55531042021443) (lf 3219847) (lf 126451354222692)) (node (lf 5972959255) (lf 8781650092566125297862) (lf 954848889621086236) (lf 8781370837496880168982)) (node (lf 12013887651) (lf 69825498701915) (lf 954862084565925940) (lf 12013887651)) (node (lf 12550824083) (lf 62129856897103) (lf 954873080219074632) (lf 12550824083))) (node (node (lf 1433735) (lf 15503794375) (lf 1008905279020367883) (lf 5903651732698609958920)) (node (lf 981886983952629915) (lf 14698586323) (lf 1144000075715706908) (lf 101166210678822)) (node (lf 11208532105) (lf 53332622835744) (lf 9371981916323250487348) (lf 11208532105)) (node (lf 101167016493206) (lf 974899) (lf 109959216758856) (lf 101167016493206))) (node (node (lf 14027071633) (lf 114912455614661) (lf 123152013983755) (lf 891787499989942280)) (node (lf 2080595991) (lf 117112082825364) (lf 119854821228588) (lf 1071967774337515594)) (node (lf 26391299260428) (lf 57181383442468) (lf 1035930176393625658) (lf 26391299260428)) (node (lf 12953575611) (lf 69826438225983) (lf 8053981260) (lf 12953575611))))) (node (node (node (node (lf 1204357) (lf 17114325179) (lf 17114710238) (lf 1008922872280514644)) (node (lf 10403094675) (lf 114362699792520) (lf 9060679780) (lf 7453151215494289850380)) (node (lf 14966595743) (lf 14161600663) (lf 8053882924) (lf 130854232637544)) (node (lf 11879702699) (lf 4353927054535982596166) (lf 8265042170506912530496) (lf 11879702699))) (node (node (lf 13221798021) (lf 13624713411) (lf 3244337) (lf 1035947768579670106)) (node (lf 117110136348821) (lf 5302214727) (lf 837755299309240348) (lf 909828289731313684)) (node (lf 123708011454621) (lf 52232909840411) (lf 900818889037381684) (lf 123708011454621)) (node (lf 3959857203) (lf 66528037642313) (lf 981894675969966152) (lf 3959857203))) (node (node (lf 614411) (lf 55530505150469) (lf 119852807585803) (lf 139646433427556)) (node (lf 50031738740763) (lf 62127843418129) (lf 1008892085149630492) (lf 82470352125974)) (node (lf 55528894341157) (lf 15101321375) (lf 1008905279289163828) (lf 55528894341157)) (node (lf 99517816152213) (lf 17114718415) (lf 981894677983346760) (lf 99517816152213))) (node (node (lf 1140957193) (lf 48933166964805) (lf 105559827677195) (lf 7010483398720960593928)) (node (lf 18143888236557) (lf 1728659) (lf 954868679756480556) (lf 909831590682116158)) (node (lf 101166211170440) (lf 123709957996704) (lf 8265042167208377647162) (lf 101166211170440)) (node (lf 1581241) (lf 1859763) (lf 116555749425228) (lf 1581241)))) (node (node (node (lf 1335443) (lf 4362584112) (lf 3195139) (lf 116555749556308)) (node (lf 14161207443) (lf 14698537163) (lf 9060679792) (lf 882806691430170636)) (node (lf 14966579351) (lf 14899789974) (lf 7379535397975390371892) (lf 999906876395864132)) (node (lf 12819226795) (lf 130857387704486) (lf 105561169952832) (lf 12819226795))) (node (node (lf 581639) (lf 14161600707) (lf 3162439) (lf 1035951066443448416)) (node (lf 954862087519248530) (lf 14966989007) (lf 7822320292945868685340) (lf 1071957876316946452)) (node (lf 1008911880453062800) (lf 50033282596890) (lf 1008905279020564532) (lf 1008911880453062800)) (node (lf 12550840499) (lf 1663147) (lf 109958679593032) (lf 12550840499))) (node (node (lf 85771571798148) (lf 109964384813188) (lf 8053424135) (lf 139646433427568)) (node (lf 120407194837147) (lf 123159329751240) (lf 1035913683048103964) (lf 747685504979615776)) (node (lf 98967120789636) (lf 17114587343) (lf 9371954894725486215220) (lf 98967120789636)) (node (lf 12416606359) (lf 62129454063665) (lf 1008916275747618888) (lf 12416606359))) (node (node (lf 5436088337) (lf 57730333745223) (lf 1144019867529101376) (lf 738665111585325064)) (node (lf 88521223397525) (lf 48933972254741) (lf 1008916274136809516) (lf 936856486981271620)) (node (lf 12550791339) (lf 1892579) (lf 900822188109135930) (lf 12550791339)) (node (lf 104466155454634) (lf 8121147495) (lf 123153356161100) (lf 104466155454634)))) (node (node (node (lf 1409392645) (lf 869299194036617376) (lf 3195149) (lf 1035944470581657684)) (node (lf 3557007381) (lf 44535388921869) (lf 85769960390684) (lf 101164465848332)) (node (lf 6509830173) (lf 6510288981) (lf 837768494790950964) (lf 114356189331536)) (node (lf 62126769446959) (lf 66527500755045) (lf 105560633278528) (lf 62126769446959))) (node (node (lf 1630343) (lf 8338874188302428700867) (lf 3318163) (lf 1035951067651424352)) (node (lf 1237139) (lf 14966972615) (lf 900805695434719260) (lf 828750302432985110)) (node (lf 11476983971) (lf 122060489244826) (lf 8265096207105371308084) (lf 11476983971)) (node (lf 1466531) (lf 130857051963562) (lf 954873078876897352) (lf 1466531))) (node (node (lf 1187975) (lf 13490512067) (lf 954862082686615563) (lf 828744803935240200)) (node (lf 120409073868947) (lf 1728595) (lf 1035913683719208988) (lf 87967910264864)) (node (lf 1433767) (lf 53332287299617) (lf 1144013269855141940) (lf 1433767)) (node (lf 12013854871) (lf 62129386946608) (lf 1144024264971419720) (lf 12013854871))) (node (node (lf 11879456905) (lf 48933703852041) (lf 1008922873824018516) (lf 855758701897170952)) (node (lf 87971467575436) (lf 48384216432660) (lf 1008922871206674476) (lf 936859785516154954)) (node (lf 26391299309604) (lf 1859747) (lf 1035930175722520634) (lf 26391299309604)) (node (lf 1564735) (lf 8121139288) (lf 139646433263692) (lf 1564735)))) (node (node (node (lf 10000375941) (lf 106115221553312) (lf 3293467) (lf 1144030862041350228)) (node (lf 99516339626131) (lf 43985633099788) (lf 8486313007608072929308) (lf 828753600833699860)) (node (lf 123705863954589) (lf 66526963769417) (lf 9371810779537410097204) (lf 123705863954589)) (node (lf 12953460911) (lf 66527500755017) (lf 1035933475465379904) (lf 12953460911))) (node (node (lf 900799099506311300) (lf 46734412161093) (lf 954848888546885643) (lf 126451891093604)) (node (lf 5972877321) (lf 1712209) (lf 8486457122796149047324) (lf 738672808166719510)) (node (lf 15235113123) (lf 15101321435) (lf 954862085102796852) (lf 15235113123)) (node (lf 1482805) (lf 62129856897071) (lf 9371900862525073948744) (lf 1482805))) (node (node (lf 1695879) (lf 15503777987) (lf 98963563118603) (lf 6051252706886319079432)) (node (lf 981886983818403986) (lf 14295916739) (lf 1144000075715772444) (lf 101166479114282)) (node (lf 12416589991) (lf 53332220182560) (lf 98964100481076) (lf 12416589991)) (node (lf 104465954029718) (lf 811091) (lf 1144024264971518024) (lf 104465954029718))) (node (node (lf 14027202705) (lf 110514274869385) (lf 123154362990688) (lf 936823495189987336)) (node (lf 4228112411) (lf 117112082825364) (lf 1035951066443415596) (lf 114361558171728)) (node (lf 4228259887) (lf 55531914428452) (lf 1035930176930496570) (lf 4228259887)) (node (lf 140200686117051) (lf 69826908110942) (lf 139646433427532) (lf 140200686117051))))))
set_option maxRecDepth 524288 in
private def p12764 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x110c14f82bf054208e433f8449008601141b4830105f2041c02782dd05c21a2c1d78688865b110419d84430086011c020872508960a841968239048a111c3cc84448883010402284410e8e119a22bc32f0886115c33f844888af0cbc221804700820d8c15f829e88ab011c02080450d0a0ebc343444980820114224874708f9110e23a87490885114e0da81d8865f11540238041065e114c22f82c3053d0cbe197845488730e841fc432f808e010414f845f08aa0b1422e82bf065e0cfc1b1432f88b21e6c22e843908ae010c023832f065a0b5c19d82f906c609f4184479b88be19fc22a479985ba0be23cbc20508111e561f481dc8ebf0aec088840506a51d6e171834b06111c5e1a581248aef0e841cd8576873b0e8c1ce83a70c7d1c561ca83a30742176a389c5d50ebe174207ec09301f91c4608680b28d030fac026867d86e60052247c31507e50b8607782e0870f0fbc1fa43618eb60c3213dc199042509de1b0830e84e700dc01a839084e30eec1c3426d82320d7a09ac13504ee09ec138827304da1c5a13bc135006e09ec13b4269891e06642364135806e00c413d81350cfa00dc01881350d0600dc018813504d21a0213dc26500be015c168427987ba070a13bc27b04ee09e438a427b8e2209ec389479387ca0c323b3c2d905e1103e207819c8ce700dc01982db0619195e1f883bb07fd099e33980bd0cad08760ff821c8443088413380b485730ae40fd433386de0e3207ec33301c100ae07e802a846b0b9411a83ea823f0fbc2148039023e1d9a3c8c20708511d9e10383c10af908be1b1830f0595047e214803903260d141f7878f09120f1c117811f09ad08be21483ef0f1e08bc31381f70ecd1e3e1e08038823f047c1b2476787ba1d9a3c6c07d06c91e2e04c82f28eeb0454108422f885207dc1a283dd024a030c0f641d5868a00e4214877506c6075416d830905f208bc16644bd868a1e0224ec49d012e026c25e449d893a026429c4789809603b23c3c3ef07e51e1616d83ea87bf0f7c1bf478387b60bca3c0c20508151dfe1d0877d86fa1dee1ec83f48ef30db41bd442d800e10b23bbc25d07211dd616d834506151dce1d083f48ee309141bd476f83ee10a23b6c3150e5d1dae18b87628ed30b6418b809b05e51d9e06281ec8ecb0d141b2476385b20bca03dc07b020e019200bc697002e1ab23b0c3a5074217623afc39b073e0e5c2e9475d84ae0052187c033061d10f616d843c8eb70f941c847598332083a3abc293076d0c3e01b830e8eab02440704753820a0192116c2b304591d460fe874d836a07ba10fc74d043d1c8615d87208e9f0a541ac474d88220da23a5c36d06f902ce04380d8815f02cc00380ae845b08b40fd4749808201143a3c14702f5094e1f0837e849b0934005825280eb01d4028474585ba0bea392c041008a1c9218fc31f07ed1d0e16d82fc8e830c741fb473f85b60bea39ec0d50e7706d40f84739824e086a39bc1f703e11cd618a87308e670fb409fc32307ed04f609e813f07d510e6021804708711cc61f683f68e5f0bcc1ed83f68e5b046c1af472b87b20dea394c2d7065d1c9e06a812585c60cda08fc125023e0192392c19902f11c8e15f83628e3f07dc108467f808e0104162829e887b029c17d443985b20cba209c41300510d261a4843785c60cd21c4c10901160362118c2e3067e0cd20c1c377030508be1c483ea82db0d141b14055846208bc1f54001808a06040b680550002107c05a416d808a06040f5816c886b0b6c17c4433835a0722214c345081510861b6837e88230624088842a84530aec202822884ab004c127422983260f2a046c09f02960052041c00f011a072c0a7404d845608a41f54039868a101a00cc069003205d401c402b810600aa01cc041009900a60148038816b00bc12a402b805602d2146c2c50539098e023828c8007104400141fb806e098a01fc031007d060e1ba801482630b8c19c402d830600b407f81fb0262108421c8428885b0044128441d84ba0c320b6c41d02d901e600e8078821f043c0f0442b80fe0abc0324419833e0192209c4190825106e21e8434882b01ec0954055883601520fdc1eb03f5103e20a8426842b000c02a8215081d032e07f80430195107e2168432819707ec065842b086e107a33dc1f9041d10ee16c831d05e510be0d381c282bf057c0f0442583ce076a027c073009d108e1588064883b015410a8422882b10e420a4417834e07020cdc127043d0136026819b082e10f421242ab85560192079c4390839013e079804e832306440ee4419887610ba10ac43d0831054610a8208826304c40a8467981160382027c01f009d10061f8840082770fb41fa4139827204ec1f545fb8342087a2fcc0c501d517ce1f6840285ab06b40e5412f825e0052167c2d9065509d6093836880b70b3c02d82d484df08b438f426b84d609bc1ca83a10bf509be2fe83970bf109ae2fa85f3073617c209ac1350cfe09ac33d4135826a1a041378678826b09d4134867c826706bc0e4412f826604d41f5412d825e0164096472183160f2a38fc2b305250b36156803704fa08941314281820e0d84157835280f300c403c8281007d04de09b817285970b2c166806485c3024c06d42df85be0b8400a471d87ee0f740e0471b83320f5a38cc19902ed0b2616182c90bdd) (ReplayFast.packedGroup 6 0x4dc38a85dc80ff01fc0c5438b87160faa0c5c18b08451ade198875686370c6c190c325064107260e482d5004602b2332c31d0d811116222859888f71b4c33280bf0d6d11de23b847a892716d40ed4491905a124c04d8490905b025c04c84e08cbf060432f482b897e026c24f44a5813602642524829823217e23b6c76d104f02544104825809602740764823822a03aa410c1e505a9207e04b82788f4b0cec3c0438d86de0e323bec77d0a7d1e362ac85510736154a3bec2450a650d9609383648ee70d3436147118b6e0e842dd46c381720c2a117c343045d1b0619186028d7f0c8c30246718986026c25144158136156a080c101082919be1b7815900d919a638883348cab051c3be438f86de09741c6c3c107190956004825481e70f043cb407b81e60052038c2bb00f501b61e0838e80d701ac03680710cd1194e39f802505f110ce0f2843289ef1e341b1426784ce030405d86c28993132406080bb0d81132627b865483031324060818089ef02f433844c98cde02f4329413d827a05ca207c62f0c1a0c5431f402980d6103c014414f84ba1e92013c027029d0dc61b8825f072111fe05382d485270d2c15a829288f713e418b850088ef0c8c18e84f688b7131c26583ed0ee6132221bc15906de0e3a1ffc2df05f10f36173830c8553078c16a42a783c610ca110c359079a0ffa0a8c34b086d0416082815083db0aa411040b5854e088c05a418181761afa07fc14701f900360d381ec800b11fc01b8035006600140068793061a19cc1f482e308ee060423d81e50d5e116a000c0ff0001060604781dd0fd206023e2c7c5042520760d380970385205e16c878a80f7062c03d41fb816e0c340fd830a8e0b02dc0ee46f387d2076a079c5b5089500ae079802a84130f9c0ed411182220822086c33506720d2408680648de304040704451802a034422845e38646178a092c33f02491b9637286f107fa1bca069c0d3102d061e0c381728e0306bc0e542b782160382119c233052506060198014810306040f5808083f70adc0fd46e9835a0faa19bc6e90e020ff438240cf819e0cda40dc573082e14fa40cc5b507d506ce2c881f90ae5023e0ee808f07d506c60d881b3002916d60db81b900290c8618e83230b690c6e18d83210c111d7e17381b907d50d4e16f801501420bea087c75f021e0d4a40bc2eb066d1be61fa813b0df115661cb83a10ab1205628481470ab5204e2af83a30a510e661cc864890231ffc0e44807848a201a407c1ff0851203619f87269017142c0a3855e80eb01d41b4480982860dfa403c2430b61201612282430b4d032e399859a81030204065468b8d161cfa401c3eb0cfb0dc433e48018f7e1cfa3f7c1470fdd0d6e19d835a8fdf07140e0809507c21fbc17f47ff8296053400a47fd81aa1ea238ec3150e3a1d9c1bc83f88ff71d6430d47f9848a090c2d747f7818603d23fac3db06550cce12e833286bf0b141af423780aa08d4172804d06e208da3f9c317013609d23f8c09b03891f6e0cc87da8fdf08e41bf473787d21cda3f6c14703811fae185830d056e0d4a190c3210b791cb618b872c88a705640f284528fd30b941f547e780e6008601080f88fcb06641e947e387760f4a3f0c09b03851f7e17183ea8fbb0c7439747db8236084a039c0f501f201cc02847d983fa114a3ebc3f707b60bc23eac34b0e4d0c6e18b831b0b9d182e191860a84c309841c946f987de15720dec1bd03dd11460f881bd837606f400a426984d2114234ac6f90de20a6434a47b38f6607023e9c3e1038103a60cc80e88fa3030c3e7c1b5040e07c23e6c1b5040e07ba3e5c2ef07f11f261fe83d48f5b06643d647c7858a09b23e2c17503891f0e19e865688070cf420147c1812a1cfa1b9c37307d51e763ce808703e91efe04a82788f7b06d43c247bb804a093a13cc27907ed1ee60aa83730281094e12981c08f6f0fbc1fb47b582b2114a3d9c1a503dd1cbe04d872e8f63091417a479d836a1e723d7c3150a9103a610980e902f90c7e1f6831e81d303a40e247ad8232084a3d5c147065d1ea60da81fd03e11e9e0ac83928f4b05641c847a385c60c22138c27105e91e8604e872e8f3f0a0c00e82868f3b07d40f7810b01b51e6e16d83088f0f0e841d2852680a7005405580528eff0214185476183ce077a3adc31507f11d261f687408e8f0b9400a4725832a084a357c09b08751a2e04a81c28d13030c07c4687813a10ba342c39b07e919fe1cd878686330c5418c85cc890b076c23ec1090116036a23ac1ff0815119e06d81f088bf09e41fa445d840e103222cc11901d9115e1c6845587ca0c22226c36d072a0dea225c2e707d50c4617380b70621112604c843a888f09743ad444583f215ea221c6a30d5e0ff4355443f89b6027430d4401877610021f8c10100c90cbe04e81c4865b0464170c1f904210a8625b83a109690a7e18983150ba909d6179827187c6070a113c32307f102360a6808c81070214041418d872e0e1a0bdc3f104e104de1cb876081fb0e543a54047821a03f2022c18d026d01060238485065e11340a38041008a05ec2264053844e0bfa023c32f08ae0cb42218047008219fc14f8449057e09d4197844308ae0cb40208047054219fc224829f057e0b8405783690252014c22a849d048a025c21f4441828e1dfa170c0470082)) (q (ReplayFast.packedGroup 6 0xb7a01cc047007216dc2dd80c90b7909b604b845e82db0014232409384f613c2023c2d1008e024c0b6804705a2024c14685dd0b6212dc2e782c504d90a36064828c81270a7c181404785a2011c3ea830f05d217742d882690b9e171c16282d9089a0a8c2ed804905ea0254344809285d30c6c02387d5087216bc2e685c505d21c7409b8527040e114a187c0470faa17542e9829f0b9216ac2e080470cfe0efc2e8833b07821172168c791008d00e601c834505a10c0e2e985890517172425987c70b5504d60cc84ee808f04d4023828b0b7616f41d0816506360fe2145c13506060a2c2ee828d8bce0c643eb428b808e03242d882690b9e0a34145815084db0c6c136416d8b0a16340b682e90b0d0c0e0b28046826b174c2db80470b5604d42c483030b920a7c1ac41358b56174c09a85c9053e046c1af41358ba60d0409a8037026d04d609a83b90fca13c2181c3410f010ba6122872b091d03163d280c4853f0a7c2e442b7828e0df2115c005040a08aa137c569074215b210ac2ef0385063e39583f482db162c1d0858c81930c6c21c4071800a01c2063c0c701920852023c29d008d024e167833b006d011e09b80470b6216942d683ef02d9011e09b82e9031e04dc2038047012507ae3bd8770812709141b04047805e091406181eb008e024c15b840a83d711342e182cf06760c2a0c7c18f07ca07ac1e0826f03160e4c181803684df0f9413787a6853b0e34036826f031507ae09b81eb08c505b6002848f053a16a41a2816c83d704dc174818f026e0b5c235824506c21134178831d0bb5063e0c7826f051607ac2d385b10b5e16942d583a1061e0fbc1c685ac861f0b642478329053a16a419d82d1878e0b4214ec48f007216a20f5c18f04de0e340c7830f026e0ba409b81eb05b20a2c2358245051a11342e5829d065107ae2ec85d30bce1de20c7c18f04e604dc2318273049a07ac187427386de0f041db41eb826e11ac17482450dc209cc365846d03d61c2420283b706d60dea236c56f0ad60fbc24783450acd11ae00281370b6e17542e883ef091e1724232c34502da00e2231c5b1070e16b2203c1370baa0e1c2e8418f831e0eae1d5840886c31de42ec430f8b8216cc2e285c3100a1132174c5bd070e16e213bc2450899063e0c7813c84e71c3c38583270d9509a62de88070ba9068e1f58183800a060a0b2c005068205b409ac341080d017e002881080bb00140a587ff06ea0ba202bc16b02f100de1e08406806b1bc407d40338426045417c84ae800b00140f382728063198c35a80bf0da1001601b803500660d840028031091a015c398848a80af19cc23c831d091500c62458031063a0172018c0570062044c3b2403180ae04d42388031006e0a1c13b84890dae0c3c2404057806200dc09a8471050e017c02b82d280bb19cc23c400588c6017402b8033006200140d1826909910016243836d0062001401a84650e4a0592232c487006200dc09a8473050a08e4404446387de06343428482861f0e841ca848a84e700dc01a80330f2a0c32002c46b04e611bc187846d08ca0d1400286730eb6118a234c36f07820e4a232c3a108c909ce235803700660c3c3c9833b04e6195c23446c182e207d2010c02500410cc62e783a30c710bae312833d0c6508ce19882b5046507be36081ef01c10a8e12282a280f71fa403d42e987d60bac17480148d87162c25a81190b991a0605f86d88cf302fc367464d85c60c2a31dc1370e051446326864f072a191a0f1c61f062e18ea038c781040a078c038429d86761c8c14e44c5862e205a252c5b5002a0ddc3c24347868e1b0a249c4a5098a025c2a041918b6a06442494189812e0264288416d881605b40c487648ce319c404c80970a7d18b63c388128bc7069c3f04423863a178a1b9c74505c60c34042862c81cb039417042bb89a2154c30787a10c85037e0fc800c8123024406f418b86de108a0c4c07d0315022e0dc808a80db0dbc036410583120412084c2db0ca500be0848678800300bc000408f8372023a087c2bb021d020e0038082825f06dc1b94023804604ba316c0ab015e00943cc43d3814a028433e42fd87ea0f641ee837b038608e404a82fc877f0c5416c87670e9e0ca20cbc197077e0f4a115c1e704550d6616287a506b1087e10f8738818b031419544f7812a1fda22bc25d08ad0d8e12e879a83170ac40c542d189ee0b441b144dd813a03aa1a6c1470e95043631680c509b9033e086828f00ca0d340674423878201141db422d8776108a092c2dd0e7e0cfc09282310ca6021c187830b07120c240da8681045905060b881408ebb0db43b8422b80e2102a0e7c2db0e7e0be4012824f0456089418681cf0f091d1e16283d686fb1f4c1be45e187460e842f045e78ff216ec12085e68cd30c2c18480b70eb901c610d821900e21022212c009001e02b2209c82b0132025c29d401f81ee007c07a439f882602d21cec0890e8d0e66334813081b7021c06d4137826e0e741cc83a5073e18f21ccc39d0c860e741cc43d1858a0f42045c1fd0f52022c2124755854e008c15447538dd61b7c0f586c88983004400580aa8943130404c809b0941130626080970a791c4e2858501058a13d20c2c31d0d7d00660c280188d8306d43aa447b86ea1fa2211c39507a1064e133847a8317064c3a941378e26) (q (ReplayFast.packedGroup 6 0xae4268815903aa10a41028597022a0c7c15d408382b2008c01c80830252154c307809b0876178c311880d0af1008e01c80d3004604dc04c813f086a1cfc0848249044208d6051836084430254071839b0aa202ac0e1808b034e15da09fc39b097a04fc320421783ee17ca09fc7490c1902661cd80230072034c2ca8115013219041f687410c1a1cfc04a8823018604fa04cc1150736075421481650c1a081c31080990bf215da09fc2e10aee06d4049c71f03e1008e06983a704b205641b880930b12079c065818100460e72087c2cb0e0a02aa049c259074e034c08a809281a704fc1cd8039026e133c0698621021e1834109c4350e7e0424124818b81420d62087c6af0876209c2a840d387360cfc0b2810f01a6190412b8731063a18340a8c10906b104fe01c83a704b212cc0ac80830a4a04a438886af0bc61704406856882530dc416d873f02120d4c181410f867e1e8a038c0a3002901b609481e70342085a02ac1fd043500e601c806d0c62062c1cd862f0106151c02a87dd0c0501b601c806d00e206b44108433012a0234053860f0e6a10ec3228623046a0542041c821086605641b8808c80e301b42a983230e5e2004307406d807201b40d6839b104210cc04a808d014e020c281860d030a043c038864107da0b9417982d90442188419d82350669043e3ed8594810705641b8406d81060e6c115806d0655031639881668107020c1cd80c50aee1544217809501361cfc30640c58cde0c8c39883230b36046c1af85f68107020c1cd80c481070e6c03685950646046c1af826a80ab01540a7406d874e0964399816680ab0d4c39f403980da00e4318818b073618bc02a8082819707f40f387b48107151c1cd862f02b206d404186650f0a0b6c12e833306e60c3422a847d0f9e043a041c81f098d00e604184d100da04fc01c855300ab079402a408380da020c1cd84cf0196079c1b284aa81971ed4103873309a9020e036839b0106079402a80cb00e20caa065c32d0a05020e036839b010603160fe81e704561ed419540838736020c01c8550810701b41d380c502b206d4041820703c2081c0da80b70172111c23340c5818a1492041c0cb0232084c1e7835d029e097419d845480ab04cc0a681b502b20774041805f065201541c843658646046c1af84ba865b1eb42ca431f835a079438f81d885731cc43224181835a0aa41b0808503b901b6036813703160ae41d3816703021cc215cc66f0ba60c7c322418b8b920e9c318406d80da0ae40c5825907360cae3998640831701b419582b9065a062c1a7c2a70eaa0aa40a580a3008e060c374432d865a0d3c25384d509560bf424a432d8af2165c322832d09a10d8615182a6869f0e6c12c86410b2a0cb42bb432b80da0ae419582590736190420787308657191439a860e85fb066433d42b98c620e6c317825982b20dbc3bb406d84560ae4036866f04b2062a036c1ad00da04fc12cc39b0b2a133c3d68502827f18f41f7813e831715e4268881d0aa501b6036838d07820dbc0c5804504b20acc1c586b7006d0ae6318839b0cde18ba14dc2e506310a2e09485fa84df0dbc3c2421f867e19320e9c127043e0d920b3c01d0bae17842ef413587860f1403240ed8d8a19dc05d86d4818b060440f40778f8a03b201cc097064609e2011c81d0a4900760b3801d0072008c2ee84b5026a149c04b881f08be07540b1402382ce008c01c81d3026a0314294809700ee0712062c3a107ea0f641ed837b04721e6414580c504de11d419d87d106550a2e136852084df0e84019850e83a7059c00e8039096e0a840ea81d307f1059e00e84b30baa04d42928023012e207c22f842f0302203c137413580e2008a019c2db05f9008e011858b0b1200e42c681d50b0e0c8c21c4023803a0e4c09680230bba1b0c2e684b506461b4c0f2881f0a4d008e1c9801d0072059c16d818103a600cc08a80228067058c17683f507b20dec11c8323026a00ca0e9c4b7064612c20c0c5d5064617220b3c393003a0a2c0b381150872008a0b3c01d06c212ca09cc34f00c904be0c0865f0d9a02fc35840f981f204bc14b82950d1d04be376829b0d2103e634986f705321bba01ac03501f10076115801d00720b6c39f82f9014202940da804d06b100761c98039003a0efc097839d027218b40d3868a82c70e8419185cc827317242c4811b0b921754191835a825f00e416d83bf00720bec04a816700720e4c1df812f07f20c8c17e8522825f0efc01c85d502c61492011c27b09e5007601c873f05b60c2418580a1014a0be411282d1004604bc09c82b9081a074c00e41678ade10bc29441638f82117a03bc37d0a5100fe0b3803f02c500760b38163003a00fe03b803e877f10f401c439d84de15ba1c9c1d500710df60a384f2807308ac01c42f583420bd21b5c12906d10d8625b84390969001600283f080f7001403d4359800a1292011c00500450646002819086a700141e940cf800a033a10fc005043d0d06002839c8653001433e4319800a200a187c0050cd10aae00282aa80ff001403f4303800a206217ac00508310ba600283fe837b00140de42df800a1142168c00506a506c600281b0859700142da42a3800a1ffa029c00500a50236002808c853f0014208428d800a10aa032c00500c9032600282ca802b001400a4047800a) (ReplayFast.packedGroup 6 0x96413c40b3827602cc0c7408580ce008c09d808501ae008c0c783f5047209041f7801d0212195433784e88213146c0ea803c81af147c32a84ec810b019c01180850a3219542734085804607aa033c0850cde019c084808500461e5c1dc838701ad0426042866f004608841918067021219540c684fe8213019c02e83870a91031e1918546810b008c09d80670442017419184cd04da153a041c13b018d019e25e808303ce0a9c0338015802a04a2033c02300cd020e08881e7054e049400ac435021e042439f82490156003c042801503220d0c041412582220a9c0944111897a008c15381110249019e09d8066824b04ec2a081eb0a69044632a813b08be13ec04e849881cb127422f8539063a0392063c49308bd014e008800b00a5010e02180c681530d8c05440d78c5e18f41e885f081a70fd41f78550816709142a040ad8a62091429d406789aa155c011861302ce019a047c2450482095a046c0b705ce1faa044c153028101c639f810905b613040fd80aa80cf0274072405f86de0fac01b823304e5017602e81ad03ca017a02ec05d035a2084046843280bb019c0d781e5026605340a5807b00e2017406b81f5076a04c2038c1e500ce04cc0a58701029a0d040d7879d075a0faa033c07110420794033842508660534047407d83ba09a2039c4450c8d019e044806700e2208404a807d035a02b403980b30fbd01ce11282cd00e604941ca836d0e36034c0f483170ee217ba038c1ad08f607943c281c706ee01c2069c217022207a438d408983aa07941a281ad05aa072406980890615042e0e685fc81670b8c1a58717073202cc08583b1081902b605684ea822313d40888508824b13d4088c4f904ee141a056c4ad0b1e04943c44015802a0d043bf408f815a0b540d6807b06ea01f4088406783ca019c219814b029a06b415d80110361019e0d681e500ce017e0ac836f011e08dc02f40678046088403383870276058a088c007011202dc0fd830f03b606440884067835a10cc23d8221029605340d6807b05460f9405b830b068a06141f7806682370eec3f240a38146049408d84ca842f1d8c17b82450bd9049605184ac80e70b2c160406787ee04941fa405980b2030405e865880b3199c05f86b880a3019c1cf403580e600d4028805901c107a6304861b058a17a20eec1dd0c2208fc12185f483bb090412185e883970b2415741c783960fa417d409f813e1442051c117022a164a04fc21707360e84320407d855207a403e81d303d20d3c0e4823500fa10cc0e380d30146080410180c905160194216809e814708640ad81de813f096c141407d85520a9c0a5814d00fa027c0e3818300f501f615381c7029a08d40f480a30392034c00881dd03b605741018193025601f4128828881470a9c0a580a285a718cc18b8610859b1894319876b0c210b2e30b83170c6d0a3e14783488583136430b88170c510736122861a8303195c32340a383d208d405181810399089626d861b0c56131431c4093886a08940494235846a06b43aa82a7029601ec1ba83e503f6060a11ac235054d0aee0c1878485730dbc14dc44b05360052157c5dd0b620b142e741b183620aba05dc6d70d0602ec36342af80e2072a150c2c10bf909e600e852a81cb1e0c1f940df81be0394217425d804604ea09cc3510271095e00e85be849f00742eb41c9835a0722067c2e3019d08d60d681e502b2077405b82370545073603882a3039900f612e8285050600f416983c9055e115a110c02307f1087e01183f4842f19141cb864a831702541804181849210d20b3c31d0c25058e18e8618827f1ebc29d41298e7e1304049410d821a160a092c1850736047618e83230c0d043e16d834681b709241ac408d829a052c046837500f5034e05b81c8818b092416840a985b610d416683088133047410d4071815201c2049c109049e10d2045c11500ed008e01183970742024c09b8099018a16740f381d301a6185439f8109086a025412482350ab202ac0e1808b034e15f2069c3a1072e079c0e984d705da0c7440f8559035a072405b878b043e0b6431340c5872e0e84062861503aa1cfc08484350c96025412482cb01a6135c3ba882303ee07e406181f10af9034e084818b0e7d03161d0839702da1d243254099812604dc01183a1072e18d406281e701320c8c30a82db01a6135c08b881f0ab20a9c3aa814b06b60c3a069c47f0e7e1efc2ac409980460e5c1d08093013103161cb83a10c6a167406286150646046c06984d7025a207c36981e50ab1034e39f8095014e09e42ac40c587420e5c04cc635062a1cbc3b685588127024c01183a5074205640f380cb04b20dc41ce81810c5a178c2dd873f021204a4087409380460e9404c83a102b20dc412c81670b161d242dd82db0e7e04240948435012a0b2c1a382a1022a04942e280db074a17e4049839c8133008c1d2825902c6008c1d280c4810703241b58064807306d40fe84850f51008e01c8023010604dc04c84d101a6191409f82db086a1cfc0848249059608842cb81e7046a02ac00780b7061e076c19d82168443134404a81150442028c2a980770a0908862688115015600540a9831e827f18f41f787410c1d034e0ea81650c1e11243114099810604dc011863d0132084c3074099863a1eda041c023007209642e98083064a)))) (q (q (ReplayFast.packedGroup 6 0x19627184f902a609c2031c05d0a510186272850d03f213aa02ac055004604ec1fa811f0ac1015601182270a9500863c6802080a7182401183f507f20fbc30282590635014633c8660806b07dc061873a805f00d42bf802f0b3e192428481990c7e01742ad88150106083c022c16b03ee1eca006c00d042100ee0fb840b08120cec1dc835d041a0f5201ac05d006900e63b78758801b044c00640358ab6105c40a863e805f00bc01a8005085e15fa01ac0950552105439f8616805f01742ad402d87be1ec200cc05d0032008608785548033008c00c805d03a2034c0c6805d044e10a42a4401980ba09742ae801787de087a000c1a101ae000400b82f504b6084c0d080cf002a001404680e1003200ec01082848033005c0d080cf000a0054046805d016200d200bc1e701310006002800105b604f400b82f504b60c3418480b70e420ad405983b6802f0b6c0f380050ee6014a000c1e700ba02bc016800100c6080c1e586ad013e086c083844280030bd412d82a50342079c00a812b00ba02bc00282650d3a1a9400b81f7051e037434d80190d5201bc00086a102e601140db81d88033037434d8195057e01fc1468443013e0f5c086401780ba079c00a80af05ea096c35282a5034204ac13280050d46005c14f82ab06221aac35380d9044602d434d8431064e023a00bc1e700ba02bc00a869d0d52005c110806105e60f8c0e185630abe10042ad401780ba02fc23b835704ba116c2a686090f5618ca00ac1e700ba001400b82050402080c00c81a1020a0bd40e9834300a20054057802d007203241b34019802e080c100801900ca00bc028c36f02b20442017c1e7002e0814100820300ba066c00a801900ca02bc016822f007100b604286708033079c145401780da079c00c802f0242005c3b086f3061a055c1598064802f00bc09081e70032017439c8015015e12f4036800504160e241d783a90432067c17a8129002e0494016813702661c1a01cc1370d5900be0f3821a803308c40f3806d0e720174002820b002a02bc00c83e7036e024410c821b033e061c09083b700ca04a409a8017026e1b7409c86ea803301740f38739002a02bc118806d000a082c0ed81d9005e02e40ab804500ca086400bc15702b201740b08017026e1ab43a981890101005e0648018800b07f40f3814d000a1ce41188038800b07f40f3821b0f52015406887fd01c605340f381b50456032c02e875102de05c40b581fd024603bc07887d9000a076c0548017013e09ac09b873f04b60144013806900f20c243cf82e505bd01e6182879f034501a602e8141050201e419b816908ee03b40ca808305a5014607c814105021b9434a805105321a341fe869880a31b9c1fe86fc802f005c10c81610dfe039400cc25b050d005e0a0805b055a0994034801902c21bec34b80170dea014433a406982b6057437d8697002e1b8c37a867500d20e7a054c05500ba1ff4115802302020a0402d80a902c60fe2080c02303ce1bfc0da80550ea207f406581e7029a1ea407780f102de048c00281db0046057c1d987850201058e05686650caa11da0afc15f057a096c183863b05f60c820afc30505f6040200cc20b0dd61c1c34b86e300321b6a080c10108461c0a02ac1e703fa015410c41018df60a5c34b40558f52040402a4153813a138a02ac1e700a905361d78750803b05340a9801d0bbd054e09d85dc829b008c2ee40c787ce057c10440bf818e078a05ec0bd017e19aa0a5c147084103b62a683170a7d016602c80ec82830ac41e5402d8d3e1a8c34d802d0d41020637586df0d5a020436441398d9200b436f41338942124c1dd8412825308bc032403788d200dc139825f0525027627c809d092d040e18d807d049a039402d870c80c3182408b84c280a7018c03083cb0406017410d81030de6077c1048153008a1d5c02983b6818b04a40624131814a008417f4129814a092c17f412586de068417a8111826a098200ac05d002902661018098821f157c1ca855a821317fc122861e81cb072c31c82a10bb9035e09c8780811306d404440c5818a0ba2063c31d0c1502ce3298182815b0c741918536801b10bc27b800c811f106c131406780ce0b7a041c14702ed019e0b881bc807b0954013403380ba00cc01e80670046117c04b8023044e131a033c03d004600cc06383f8807b019c39f809503aa00f4019825d0aad019e011803301c900f6011845e8067017401e808300ce008c0198023044e14ba041c03d00ce0974011803303aa14d2033c05d010600f4011818f00ce09b4296875b0a5d020e01e825d0046063c033808308be02742f5818d0f1e1792041c535031a1e3c2984067893612e43e5845e807b0174011818f047210d401e80230caa008c047403d807a020c0118067031e091428c80230a7a02b43a387910a6d02b60cc84e0810700f40da80230106042409d83f507de09bc2ae4083804602cc0118082807b02b401e8023031e091406b8109804600ca06bc02308be063404b866f097d02b601e8023031e117c11c80950e860216011813b092500f604280d7004600f4056818f07ea08e43cc81d5053a1e641f7849f0a92150c3a18095105102b6011818f048200741fa83ef04b21452047c49108bd00f61fd818f07ea08e404783ef015a1e3c01e40d7804604ec0c782410df2) (q (ReplayFast.packedGroup 6 0xdd40da807a803302ec00c80a3003e01b405580cd012a03d43f3811305fe1cdc10840cd80ba01a400f80a900da02ac0e181a50f9e07c404f81f708020422036c05d05da0b6403687b1001d007e02e80690176007c00780ab048a01b41384019802a02ec08580cd0031042e3e682070755006604f80a7015206d400c801f0f860426137802e8033027c00780a901560914116802f06de006416b847705e103e603687b081ab028c02280ff0161016604d80a701fe005a00fc0d5003e0164019813101f20b42083c0750fc60152028c05500a202e2082c10101c1040e00f82fa802301a402a875900d201540cc801102f205ac0fb840b00ea07e43a680ae803b0c4c00e41018746007202cc33900b103e6148805881ef0cfc02c40d581aa0162012c2e300b10006012800081e30b1405c40ef80821d1c00b40ed80ba00d2075c05d00e903a605981190145039605c834d017502de120801c810702e40a380ba80a7014c041808c804702f405c87f3016d003e011800e8063008c01840078046001a008c023002100a6011802880db008c036406580460192030c02300c100be011802e81c7008c08440e18046202a04ec0230139037e011810281bb008c21f40d980461df206bc0230215034e0118330819f008c33840cd80461c4a065c023036503260118460818f008c22740c18046159205fc0230b2502f601185e88177008c27a40b9804614ca05bc0230bdd02d601184da8167008c24b40b180461472057c0230a2d02b6011853e8157008c27c40a98046142a053c0230a01028e01184ea813f008c286409b804618e204cc0230b45025e011864e811f008c2ff408d8046187a044c0230ae1021e01184e48103008c2c0407d804615ca03ac0230ac501ce01184ac80e3008c254406b8046137a034c02309c500d601184a2804f008c261401f85ba016200cc1b507d5003e00f800f0031007e31980270af601f4035801f004f003c0028598801f01ac00784d30a0e0454034400f804e003c32380710c86141c0cc820b041e07dc0da808103e1009e007820b00e615ec006800f0c8e037c269400f80ba155400784d3012e021c2cc8115006a003c02e8555003f134c04b8074801f009c00f83fb03aa003a013c0270af5021e04384d3004e15ec03e84bd0c65021e02e8555012e01742aa800500e900d601a821080ff07e4006401f80fa18ca00cc0150b31003e323861106aa006403f859900b21e0419d8127059e030c07a80f7003e003a03fc64704161dbc02e8555001a166203ec07d00fe1cfc03e407180e2141c3ac864280e307dc10583fb00e606d40f880d100e20b6c0d180a50e7d01c60fb820b07f601cc0da81f101861cf402c863300e20b3c3084083867a1fd42014081901a01643218599019a034406185070eb2066401381f70c8e09ec08981ef075a1ef43088369059e0afc3e4407f812a029c217855480fb184402e87f30aa901d6217857a80e30d5419d872705d501ae02e8554804f01ac407847503fe18cc204833b0c860ee401385f480d7190c2cc806b0fb6141a035c633085207dc3ac850680c7008c30d404d809a1eea02dc16500b3008c02e85450bda189427e8147038207141f0809506fe08e412287430c010146161801c809f090c00e4035806a03aa016c2450059012e011807c808b008c2d04041872a023a00ec02300c6010400e807f09e602040a3801d0082163420b875902ee01142b7404189e608d4294804100fe08d4294801d09e60adc0658714808302242b7403383761b02018c57b028e145a015c591004700ac018843504721cfc04a81d5043e0f741ec8023027601740e1837b0aad00c6015805d05b60bec04a809a805700c401183f9063a00ac011813b00ba1502018c023043e0f740e1802b07b20fe409d803102ce11041bd82ef09f500c6015802307f204ec18e861c805700c43c7802a8063017410f83ef00460fe41ee83d902da103c09f86bf042a0dea015c02307f2047402e80ad0cca110423b4007800e00ac30d85910fb6014a015c0070b2210a40fb87fa800f017429f80051036051c3084003800e000a014c05b049a039403e86ee804f0b141ae811307aa065410e40198c8e059431940118a66128c02584e2801f013c03a400780ba0102000c0ab016e0004038805d05ce0c2c1a2800f083a0cec04a8239004e00cc017800700aa190c40581c4800f11340c04001801e000402e80268003000403880b7079a09fc01980a303ce02dc133400180e202dc1e6827f04fa001c173841d0616021c04a80110032079c0c8800102d1006605b82e7083a04b400c8033005e08a40c981d1013201441c2808c80331d7c05b82e7083a09940dc81e103b6031c019812d0032134c2cc8633025e00c40418506803300cc0178059025e0264018817f00320e5403581470292067401484270cba00ac328407183720174057826f00e1026605d80bd0131026e011845f07f20c8c00b40998cb6030435d409180ba0152047c3a1005d014602886b2811b19b434086bc8113105c0a3807e810b0ddc044405580aa157a041c17508b102062c6819909e501fe2ea825d049d005e2a6807f002e152203fc0230cde04ec2a74079828e03a203bc575004601dc02e85130f821f74029407780ba117c289406f813609c2036c4e3013613e2034c09700ed) (ReplayFast.packedGroup 5 0x18a004c00900ba015400e81a70036070a004c017000200240314017802e05b404d40178066005c00a80a7001e03fc079802e802f017400a8016806700cc00cc01d00ba02c400c800e806700cc05380bf001e051c07f8719005e05ac0ac80368067007402e800f0f1e00bc02080ff01ca113421782770472025418080aa804b01e4007401d802208ac00e8081010e01dc3ed80c0803b021c04080150072030200dc095020500460038003802206fc00080cf000600140548003002202d40458044800700440df801b0022071400180210021006e00080ce8007001400080ab016600440018791014e03a400e40038002004404e80ab018e06fc04f80650386071413a801b07c206a40d5800f06f2013c11e8259000600bc20f865703da05ea010c147001d004602e8005000202c4008833b015a00d403480550f5a06643ac827b002e07dc07b82cf0186039c02b81f2803f0db41bf844d01c1000602e80010e7e0294050801f01b610d200fc1cf0e7e000405282db086a024c01e830d009a075c01f40018e7e000421a40198172015403480c9033200640178021016e1d7422680fd0fca0f5c0cb8017015a08e411d8247052a05141de82c700b60be402187288033015403481990f1e00641ea83b9086d00763e884dc803301d400b400980ba1da405880750e59001e02e8019003a0024002800f0016009400f8007006600bc1c780de806702ec13b808301f9007e005800f000a00740048025017a0dbc0a7800f0096007c1f0837f020a0dea00fc01f0179009616d8050803b0064007804706de016402f806d00ce07dc14d844b063209bc019817102aa0b5c01280c30f721ddc029814300960bc41c0801d01a501b602c8237008d017e02c804700be05c415c4059800a069402e80470016003c00fc01f00d9011e0238143001e00bc1b680fd00f60dfa023c085000a017401780190016003c062804701aa016406680fd016e020a066c7ef00a9031602e800f005e0db406280e101ae0dfa062c005005e0064007800b00820d3405880b9033203ba05ec02f01aa02ec0cc80fd0082051c08340bb80aa035c0a540b7833201043a3407581e2015200cc01500ba01d4005800f003200bc1b7801f017209643de804b00de02f200fc36f016e01540588259003d02de0a38253029e02da00cc00f0706035400c814704a603f403dc239086a035a03ac05d021601d4007800b028e094c0e282390316038a028c0c500a101b605c8083038101463f780550162007e028819902020f5a00cc055005e008408d401380ba02c2005c00b0032034400f80bb001e054402e80ab05b203e2005c0130016))) (q (ReplayFast.packedGroup 3 0x3b4009805d00d2045413d400b803a00240058099011a023c04f819904f6044c006817d009203ec04a802d001d0036004800b013e0084075400b80ba006c00c800b0012021c03480610019006e00c800b0056030402e85e30161006600880190026030401084168033001c00e801b0332083c0fc80cb01120064037401b803a001c17e801a803b00740048096803b0244022800700fe020200dc05d015d005e01580730d0e0044060400984560004004801706aa01740114019848a003a004c01b003a005c00c81a703860024162800f0fda00ec006809c8037007400c8417001e051c0514009802e017402a80090fe6) (q (ReplayFast.packedGroup 2 0x6fc067842e800f001c00587f1082e01f2005c007001e051c04385e30155002600a80038016000c04880dd085e004404040038006003400580168007002c004800d082e004c197800300e1002600480130016003400881bf00321a1c0188086803301ac03882fd0165004e006800b004e0094055400d8016) (ReplayFast.packedGroup 1 0x805d000a000c00780d9003e00bc0f3801504b200a2002c0070016021c0028002800f0044005800900ee01f400380710112045c412400b800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12764 : (runProg 6 (evenMask 217) (s12764,get4 s12764 0) p12764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h107 h108 h116 h117 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s12764 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R u91 Z1584 91),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5766 u124 124)⟩,⟨(R u1 Z392 1),Z1857,(R Z4674 u114 114),(R Z6876 u116 116)⟩,⟨(R u71 Z733 71),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5296 u86 86) u124 124),(R (R Z7763 u28 28) u108 108)⟩,⟨(R u7 Z1143 7),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z5584 u120 120) u124 124),(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z68 65),(R u1 Z1663 1),Z3501,(R Z5823 u114 114)⟩,⟨Z473,(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z4949 u120 120),(R Z7108 u28 28)⟩,⟨Z794,(R u12 Z2260 12),Z5355,Z794⟩,⟨(R u84 Z1225 84),Z2677,(R (R Z5650 u120 120) u124 124),(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1724,(R Z4203 u86 86),(R Z5856 u114 114)⟩,⟨(R u12 Z564 12),Z2041,(R Z5018 u120 120),(R Z7244 u108 108)⟩,⟨Z859,Z2430,Z5381,Z859⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u117 Z2862 117),(R Z5681 u114 114),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z330 71),(R u107 Z1808 107),(R Z4305 u124 124),Z6780⟩,⟨(R Z651 u69 69),(R u121 Z2119 121),(R Z5198 u86 86),(R Z7665 u116 116)⟩,⟨(R u84 Z1002 84),Z2489,(R Z5416 u120 120),(R u84 Z1002 84)⟩,⟨(R (R u91 Z1393 91) u123 123),(R u57 Z2946 57),(R Z5707 u124 124),(R (R u91 Z1393 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1603,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z5772 u124 124)⟩,⟨(R u65 Z422 65),(R (R Z1870 u108 108) u116 116),(R Z4698 u120 120),Z6920⟩,⟨(R u71 Z742 71),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z5305 u86 86) u124 124),(R Z7774 u116 116)⟩,⟨(R u71 Z1163 71),Z2651,(R Z5592 u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u65 Z1694 65),Z3609,(R Z5830 u124 124)⟩,⟨Z486,(R u7 Z1995 7),(R Z4977 u124 124),(R Z7132 u28 28)⟩,⟨Z804,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5361 u124 124),Z804⟩,⟨(R u57 Z1244 57),(R u118 (R u117 Z2748 117) 118),(R Z5656 u102 102),(R u57 Z1244 57)⟩⟩,⟨⟨Z247,Z1740,(R Z4227 u86 86),(R (R Z5866 u120 120) u124 124)⟩,⟨Z618,Z2047,(R Z5039 u120 120),(R (R Z7360 u28 28) u116 116)⟩,⟨Z884,(R u107 Z2438 107),Z5398,Z884⟩,⟨(R (R Z1336 u94 94) u122 122),Z2868,(R Z5687 u114 114),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z1823,Z4450,Z6788⟩,⟨Z663,(R u121 Z2126 121),(R Z5242 u86 86),(R (R Z7737 u28 28) u108 108)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z5526 u114 114),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u84 Z1431 84),(R u121 Z2963 121),(R (R Z5715 u102 102) u124 124),(R u84 Z1431 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3327,(R (R Z5777 u114 114) u124 124)⟩,⟨(R u65 Z430 65),(R u117 Z1914 117),(R Z4921 u86 86),(R Z6995 u28 28)⟩,⟨(R u71 Z751 71),(R (R u107 Z2241 107) u123 123),Z5330,(R Z7823 u108 108)⟩,⟨(R u71 Z1172 71),(R (R Z2663 u116 116) u123 123),(R Z5615 u124 124),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u65 Z1701 65),Z3644,(R (R Z5840 u114 114) u120 120)⟩,⟨(R Z490 u76 76),(R u71 Z2013 71),Z4995,Z7188⟩,⟨(R u1 Z823 1),Z2332,(R Z5368 u102 102),(R u1 Z823 1)⟩,⟨(R u121 Z1270 121),(R u117 Z2757 117),(R (R Z5661 u102 102) u124 124),(R u121 Z1270 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z4246 u86 86) u124 124),Z6749⟩,⟨Z631,(R (R Z2079 u102 102) u120 120),(R (R Z5044 u114 114) u120 120),(R Z7440 u108 108)⟩,⟨(R (R Z938 u20 20) u27 27),(R u107 Z2446 107),(R Z5403 u114 114),(R (R Z938 u20 20) u27 27)⟩,⟨(R u91 Z1372 91),(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5693 u114 114),(R u91 Z1372 91)⟩⟩,⟨⟨(R u7 Z344 7),Z1827,Z4494,(R Z6835 u108 108)⟩,⟨Z680,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5252 u86 86) u114 114),(R Z7745 u28 28)⟩,⟨(R u117 Z1067 117),(R u121 Z2547 121),(R (R Z5540 u102 102) u124 124),(R u117 Z1067 117)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u57 Z3029 57),(R (R Z5738 u102 102) u114 114),(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1654 u94 94) u128 128),Z3384,Z5782⟩,⟨(R u12 Z453 12),Z1931,(R Z4936 u86 86),(R Z7000 u28 28)⟩,⟨Z774,Z2256,Z5342,Z774⟩,⟨Z1197,Z2669,(R (R Z5641 u114 114) u124 124),Z1197⟩⟩,⟨⟨(R Z164 u20 20),Z1712,Z3854,(R (R Z5850 u120 120) u124 124)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u71 Z2022 71),(R Z5002 u102 102),Z7193⟩,⟨(R u65 Z851 65),(R (R Z2346 u110 110) u125 125),(R Z5376 u114 114),(R u65 Z851 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2825,Z5667,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z1794,Z4283,Z6755⟩,⟨(R Z646 u69 69),(R u57 Z2089 57),(R Z5049 u124 124),(R Z7485 u108 108)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z5409 u120 120),(R u91 (R u84 Z952 84) 91)⟩,⟨(R (R u91 Z1389 91) u123 123),(R u57 Z2939 57),(R Z5699 u120 120),(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u71 Z367 71),Z1837,Z4570,Z6864⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5275 u86 86) u124 124),(R Z7756 u28 28)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z2576,(R (R Z5574 u114 114) u120 120),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1557,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5744 u102 102) u120 120),Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u91 Z1585 91),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5768 u114 114)⟩,⟨(R u1 Z398 1),(R (R Z1865 u108 108) u116 116),(R (R Z4682 u114 114) u120 120),(R (R Z6879 u108 108) u116 116)⟩,⟨(R u71 Z736 71),(R u107 Z2226 107),(R (R Z5298 u86 86) u114 114),(R (R (R Z7764 u28 28) u108 108) u116 116)⟩,⟨(R u7 Z1146 7),Z2613,(R Z5585 u120 120),(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z69 65),(R u1 Z1672 1),Z3519,(R (R Z5825 u114 114) u120 120)⟩,⟨Z476,(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z4950 u124 124),(R Z7128 u28 28)⟩,⟨Z798,(R u12 Z2261 12),Z5356,Z798⟩,⟨(R (R Z1232 u86 86) u120 120),Z2678,(R Z5652 u124 124),(R (R Z1232 u86 86) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1726,(R (R Z4211 u86 86) u102 102),(R (R (R Z5860 u114 114) u120 120) u124 124)⟩,⟨Z599,Z2042,(R Z5019 u124 124),(R (R Z7253 u28 28) u108 108)⟩,⟨Z864,(R u107 Z2432 107),Z5392,Z864⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u117 Z2863 117),Z5682,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z331 71),Z1814,Z4430,Z6782⟩,⟨Z652,(R u121 (R u107 Z2121 107) 121),(R (R Z5206 u86 86) u124 124),(R (R Z7695 u28 28) u116 116)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5417 u124 124),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u91 Z1421 91),(R u57 Z2947 57),(R Z5710 u102 102),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1606,(R (R (R Z3260 u123 123) u125 125) u128 128),Z5773⟩,⟨(R u65 Z424 65),Z1871,(R Z4702 u124 124),Z6926⟩,⟨(R u71 Z745 71),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R Z5310 u86 86) u120 120) u124 124),(R Z7806 u116 116)⟩,⟨(R u71 Z1165 71),Z2655,(R Z5595 u120 120),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u65 Z1695 65),Z3611,(R (R Z5835 u120 120) u124 124)⟩,⟨(R Z487 u76 76),(R u71 Z2007 71),(R Z4985 u114 114),(R Z7134 u28 28)⟩,⟨(R Z806 u76 76),(R (R (R Z2318 u46 46) u61 61) u173 173),Z5362,(R Z806 u76 76)⟩,⟨(R u57 Z1245 57),(R u118 (R u117 Z2749 117) 118),(R (R Z5657 u102 102) u114 114),(R u57 Z1245 57)⟩⟩,⟨⟨Z267,Z1753,(R (R Z4231 u86 86) u114 114),(R Z5867 u120 120)⟩,⟨Z620,Z2061,(R Z5040 u124 124),(R Z7375 u116 116)⟩,⟨(R u84 Z892 84),(R u107 Z2439 107),(R Z5400 u120 120),(R u84 Z892 84)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z2876 u120 120),Z5688,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z1824,(R Z4458 u120 120),(R Z6791 u116 116)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u121 Z2128 121),(R (R Z5245 u86 86) u124 124),(R (R Z7739 u28 28) u116 116)⟩,⟨Z1023,Z2507,Z5527,Z1023⟩,⟨Z1461,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5716 u102 102),Z1461⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3351,(R Z5778 u114 114)⟩,⟨(R u65 Z431 65),(R (R Z1919 u69 69) u102 102),(R Z4927 u86 86),(R Z6996 u28 28)⟩,⟨Z758,Z2253,Z5333,(R Z7825 u116 116)⟩,⟨(R u71 Z1175 71),(R Z2665 u123 123),(R Z5636 u124 124),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1703 65),Z3651,(R (R Z5841 u114 114) u124 124)⟩,⟨(R Z492 u76 76),(R u71 Z2016 71),(R Z4996 u114 114),Z7189⟩,⟨(R u65 Z845 65),Z2334,(R (R Z5371 u102 102) u124 124),(R u65 Z845 65)⟩,⟨(R u121 Z1271 121),(R u117 Z2758 117),Z5664,(R u121 Z1271 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R (R Z1764 u102 102) u114 114),Z4267,Z6750⟩,⟨Z632,(R (R Z2080 u102 102) u120 120),(R (R Z5045 u114 114) u124 124),(R (R Z7449 u28 28) u108 108)⟩,⟨(R u91 (R u84 Z945 84) 91),Z2451,(R (R Z5405 u114 114) u120 120),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u91 Z1373 91),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5695 u114 114) u120 120),(R u91 Z1373 91)⟩⟩,⟨⟨(R u71 Z362 71),Z1828,(R Z4506 u124 124),(R (R Z6844 u28 28) u108 108)⟩,⟨Z689,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5256 u86 86) u124 124),(R Z7747 u28 28)⟩,⟨(R (R Z1070 u69 69) u86 86),(R u121 Z2548 121),(R Z5549 u124 124),(R (R Z1070 u69 69) u86 86)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z5740 u102 102) u114 114) u120 120),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1655 u94 94) u128 128),Z3390,(R (R Z5786 u120 120) u124 124)⟩,⟨(R u12 Z456 12),Z1937,(R Z4941 u102 102),(R Z7058 u28 28)⟩,⟨(R u12 Z777 12),(R u12 Z2257 12),Z5347,(R u12 Z777 12)⟩,⟨(R Z1203 u20 20),Z2671,(R Z5642 u114 114),(R Z1203 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z1718,Z3866,(R Z5852 u124 124)⟩,⟨(R u12 Z551 12),(R u71 Z2023 71),(R (R Z5006 u102 102) u114 114),(R Z7200 u116 116)⟩,⟨(R u65 Z853 65),Z2401,Z5377,(R u65 Z853 65)⟩,⟨(R u121 Z1279 121),Z2830,(R Z5669 u120 120),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z322 71),(R u107 Z1796 107),Z4286,(R Z6762 u116 116)⟩,⟨(R Z647 u69 69),(R u121 (R u107 Z2112 107) 121),(R (R Z5054 u120 120) u124 124),(R (R Z7529 u28 28) u116 116)⟩,⟨(R u84 Z997 84),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5410 u124 124),(R u84 Z997 84)⟩,⟨(R (R u91 Z1390 91) u123 123),(R u57 Z2940 57),(R Z5700 u124 124),(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z1838,Z4622,(R Z6865 u108 108)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5276 u86 86),(R (R Z7757 u28 28) u116 116)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5575 u114 114) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1574 u27 27),Z3211,(R (R Z5745 u102 102) u124 124),(R Z1574 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1586 91),Z3257,Z5769⟩,⟨(R u65 Z415 65),(R (R Z1868 u108 108) u116 116),(R (R Z4683 u114 114) u120 120),Z6889⟩,⟨(R u71 Z739 71),(R u107 Z2228 107),(R (R (R Z5300 u86 86) u114 114) u120 120),(R (R Z7765 u28 28) u108 108)⟩,⟨(R u7 Z1149 7),Z2620,(R Z5587 u102 102),(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1689 65),Z3546,(R (R Z5826 u114 114) u124 124)⟩,⟨Z484,Z1977,Z4951,(R Z7130 u28 28)⟩,⟨Z799,(R u12 Z2262 12),(R Z5357 u114 114),Z799⟩,⟨Z1235,Z2680,(R Z5653 u102 102),Z1235⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1729,(R Z4215 u86 86),(R (R Z5861 u114 114) u120 120)⟩,⟨Z609,Z2044,Z5020,(R Z7261 u108 108)⟩,⟨Z871,(R u107 Z2433 107),(R Z5395 u124 124),Z871⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u117 Z2864 117),(R Z5684 u120 120),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1818,(R Z4446 u114 114),(R Z6783 u28 28)⟩,⟨Z653,(R u121 (R u107 Z2123 107) 121),(R (R Z5233 u86 86) u124 124),(R Z7733 u28 28)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5519 u124 124),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R u121 Z2961 121),(R Z5712 u102 102),(R u91 (R u84 Z1422 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1614,(R (R Z3263 u123 123) u125 125),(R Z5774 u114 114)⟩,⟨(R u65 Z427 65),(R Z1897 u53 53),Z4706,(R Z6992 u28 28)⟩,⟨(R u71 Z746 71),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z5312 u86 86) u124 124),(R Z7808 u108 108)⟩,⟨(R u71 Z1167 71),(R (R Z2660 u116 116) u123 123),(R Z5596 u124 124),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u65 Z1698 65),Z3613,(R Z5836 u120 120)⟩,⟨(R Z488 u76 76),(R u71 Z2010 71),(R Z4989 u124 124),(R (R Z7135 u28 28) u116 116)⟩,⟨(R Z807 u76 76),(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z5363 u102 102),(R Z807 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u118 (R u117 Z2752 117) 118),(R Z5658 u102 102),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z268,(R (R Z1759 u102 102) u114 114),(R (R Z4243 u86 86) u120 120),(R Z5868 u124 124)⟩,⟨Z628,Z2074,Z5041,(R Z7407 u108 108)⟩,⟨(R u84 Z904 84),(R u107 Z2440 107),(R Z5401 u124 124),(R u84 Z904 84)⟩,⟨(R (R Z1340 u94 94) u122 122),Z2884,(R Z5690 u120 120),(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z1825,(R Z4462 u124 124),Z6792⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z2136,(R Z5246 u86 86),(R Z7742 u28 28)⟩,⟨(R Z1049 u53 53),(R u57 Z2509 57),(R Z5529 u120 120),(R Z1049 u53 53)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 Z3019 57),(R (R Z5730 u102 102) u124 124),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1640,Z3353,(R Z5780 u120 120)⟩,⟨Z440,Z1925,(R (R Z4931 u86 86) u114 114),(R Z6998 u28 28)⟩,⟨(R u12 Z770 12),Z2254,Z5335,(R (R Z7828 u108 108) u116 116)⟩,⟨Z1182,Z2667,(R Z5638 u114 114),Z1182⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1704 65),Z3663,(R Z5844 u120 120)⟩,⟨(R (R Z519 u27 27) u43 43),(R u71 Z2018 71),(R Z4999 u120 120),Z7191⟩,⟨(R u65 Z847 65),(R (R Z2342 u110 110) u125 125),(R Z5372 u102 102),(R u65 Z847 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u117 Z2764 117),Z5665,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z1787 u43 43),(R Z4271 u102 102),Z6753⟩,⟨Z635,(R (R Z2082 u102 102) u120 120),(R Z5046 u114 114),(R Z7457 u108 108)⟩,⟨(R u84 Z947 84),Z2454,(R (R Z5406 u114 114) u124 124),(R u84 Z947 84)⟩,⟨(R u91 Z1379 91),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5696 u114 114) u124 124),(R u91 Z1379 91)⟩⟩,⟨⟨(R u71 Z364 71),Z1835,(R (R Z4531 u102 102) u114 114),(R (R Z6846 u28 28) u116 116)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z5266 u86 86) u102 102) u124 124),(R (R Z7752 u28 28) u116 116)⟩,⟨Z1088,(R u121 (R u117 Z2550 117) 121),(R Z5570 u124 124),Z1088⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R Z5741 u102 102) u114 114) u124 124),(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1656 u94 94) u128 128),Z3425,(R Z5787 u120 120)⟩,⟨Z459,(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z4946 u114 114),(R Z7072 u28 28)⟩,⟨Z787,(R u12 Z2258 12),(R Z5350 u124 124),Z787⟩,⟨(R Z1205 u20 20),Z2672,(R Z5644 u120 120),(R Z1205 u20 20)⟩⟩,⟨⟨(R u84 Z186 84),Z1720,Z3868,(R (R Z5854 u114 114) u120 120)⟩,⟨(R u12 Z553 12),Z2024,(R Z5015 u114 114),Z7201⟩,⟨(R u65 Z854 65),Z2404,(R Z5379 u120 120),(R u65 Z854 65)⟩,⟨(R u121 Z1280 121),Z2831,(R Z5670 u124 124),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z328 71),(R u107 Z1799 107),Z4287,Z6764⟩,⟨(R Z649 u69 69),(R u121 Z2115 121),(R Z5055 u120 120),(R (R Z7595 u28 28) u116 116)⟩,⟨(R u84 Z999 84),(R (R (R Z2478 u46 46) u64 64) u176 176),Z5411,(R u84 Z999 84)⟩,⟨(R (R u91 Z1391 91) u123 123),(R u57 Z2941 57),(R (R Z5705 u120 120) u124 124),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R u71 Z369 71),Z1845,(R Z4651 u114 114),(R Z6867 u116 116)⟩,⟨(R u7 Z716 7),(R (R Z2186 u108 108) u122 122),(R (R Z5290 u86 86) u124 124),(R Z7758 u28 28)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5578 u120 120),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u91 Z1580 91),Z3231,(R (R (R Z5750 u102 102) u120 120) u124 124),(R u91 Z1580 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1592 91),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5771 u120 120)⟩,⟨(R u65 Z418 65),(R (R Z1869 u108 108) u116 116),(R (R Z4686 u114 114) u124 124),Z6895⟩,⟨(R u71 Z740 71),(R u107 Z2230 107),(R (R (R Z5301 u86 86) u114 114) u124 124),(R (R Z7768 u28 28) u116 116)⟩,⟨(R u71 Z1158 71),(R Z2634 u179 179),Z5591,(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1692 65),Z3547,(R Z5829 u120 120)⟩,⟨Z485,(R u7 Z1990 7),(R Z4973 u114 114),(R Z7131 u28 28)⟩,⟨Z800,Z2310,(R Z5360 u120 120),Z800⟩,⟨(R u57 Z1242 57),Z2683,(R Z5655 u102 102),(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1731,(R Z4223 u86 86),(R (R Z5862 u114 114) u124 124)⟩,⟨Z615,Z2046,(R Z5036 u114 114),(R (R Z7288 u108 108) u116 116)⟩,⟨Z882,(R u107 Z2434 107),(R Z5397 u114 114),Z882⟩,⟨Z1322,(R u117 Z2865 117),(R Z5685 u124 124),Z1322⟩⟩,⟨⟨(R u7 Z335 7),Z1820,(R Z4447 u114 114),Z6784⟩,⟨Z654,(R u121 (R u107 Z2125 107) 121),(R Z5237 u86 86),(R Z7735 u28 28)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z2505 u108 108) u128 128),Z5525,(R (R u84 Z1020 84) u116 116)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R u121 Z2962 121),(R (R Z5714 u102 102) u120 120),(R u91 (R u84 Z1425 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3319,(R (R Z5776 u114 114) u120 120)⟩,⟨(R u65 Z428 65),(R u117 Z1911 117),(R (R Z4722 u120 120) u124 124),(R Z6993 u28 28)⟩,⟨(R u71 Z749 71),(R (R (R u107 Z2240 107) u108 108) u123 123),Z5328,(R Z7815 u116 116)⟩,⟨(R u71 Z1169 71),(R (R Z2661 u116 116) u123 123),(R (R Z5606 u102 102) u124 124),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u65 Z1700 65),Z3642,(R Z5838 u114 114)⟩,⟨(R Z489 u76 76),(R u71 Z2012 71),Z4992,(R Z7136 u28 28)⟩,⟨(R Z810 u76 76),(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5366 u102 102),(R Z810 u76 76)⟩,⟨(R u121 Z1268 121),(R u118 (R u117 Z2755 117) 118),(R (R Z5660 u102 102) u120 120),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R (R Z1761 u102 102) u114 114),(R (R Z4245 u86 86) u124 124),(R (R Z5872 u120 120) u124 124)⟩,⟨Z629,(R (R Z2077 u102 102) u120 120),(R Z5042 u114 114),(R Z7419 u108 108)⟩,⟨(R (R Z915 u86 86) u114 114),(R u107 Z2444 107),Z5402,(R (R Z915 u86 86) u114 114)⟩,⟨(R u91 Z1370 91),Z2897,(R Z5691 u124 124),(R u91 Z1370 91)⟩⟩,⟨⟨(R u7 Z343 7),Z1826,Z4466,(R Z6802 u108 108)⟩,⟨Z679,Z2151,(R Z5251 u86 86),(R Z7743 u28 28)⟩,⟨(R u117 Z1064 117),(R u121 (R u117 Z2544 117) 121),(R Z5530 u124 124),(R u117 Z1064 117)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u57 Z3020 57),(R (R Z5736 u102 102) u124 124),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1653 u94 94),Z3373,(R Z5781 u124 124)⟩,⟨(R u12 Z452 12),Z1928,(R (R Z4935 u86 86) u124 124),(R (R Z6999 u28 28) u116 116)⟩,⟨(R u12 Z771 12),(R u12 Z2255 12),(R Z5338 u124 124),(R (R Z7844 u108 108) u116 116)⟩,⟨Z1191,Z2668,(R (R Z5640 u114 114) u120 120),Z1191⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1706,Z3756,(R Z5845 u124 124)⟩,⟨(R u107 (R u91 Z535 91) 107),(R u71 Z2021 71),(R Z5000 u124 124),(R Z7192 u28 28)⟩,⟨(R u65 Z849 65),(R (R Z2344 u110 110) u125 125),Z5375,(R u65 Z849 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R u117 Z2771 117) u125 125),(R Z5666 u114 114),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u71 Z319 71),(R u107 Z1793 107),Z4275,(R Z6754 u28 28)⟩,⟨Z644,Z2083,(R Z5048 u120 120),(R (R Z7484 u108 108) u116 116)⟩,⟨(R u91 (R u84 Z948 84) 91),Z2472,(R Z5407 u114 114),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u91 Z1381 91),(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5697 u114 114),(R u91 Z1381 91)⟩⟩,⟨⟨(R u71 Z366 71),Z1836,Z4562,(R Z6852 u108 108)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5270 u86 86),(R Z7754 u28 28)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u121 (R u117 Z2551 117) 121),(R Z5572 u114 114),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1553,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5742 u102 102) u114 114),Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1658 u94 94) u128 128),Z3447,(R Z5788 u124 124)⟩,⟨Z472,(R (R (R Z1948 u46 46) u54 54) u166 166),Z4947,(R Z7097 u28 28)⟩,⟨Z788,Z2259,Z5351,Z788⟩,⟨(R u84 Z1213 84),Z2674,(R Z5645 u124 124),(R u84 Z1213 84)⟩⟩,⟨⟨(R Z189 u76 76),Z1723,Z4083,(R (R Z5855 u114 114) u124 124)⟩,⟨(R u12 Z555 12),Z2030,Z5016,(R Z7211 u108 108)⟩,⟨(R u65 Z856 65),(R u107 Z2428 107),(R Z5380 u124 124),(R u65 Z856 65)⟩,⟨Z1288,Z2832,Z5671,Z1288⟩⟩,⟨⟨(R u71 Z329 71),(R u107 Z1805 107),(R Z4303 u120 120),Z6779⟩,⟨(R Z650 u69 69),(R u121 Z2117 121),(R Z5056 u124 124),(R (R Z7650 u28 28) u116 116)⟩,⟨(R u84 Z1001 84),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z5415 u120 120) u124 124),(R u84 Z1001 84)⟩,⟨(R (R u91 Z1392 91) u123 123),(R u57 Z2945 57),(R Z5706 u120 120),(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),Z1848,(R Z4666 u124 124),(R Z6874 u108 108)⟩,⟨(R u7 Z719 7),(R (R Z2187 u110 110) u122 122),(R Z5293 u86 86),(R (R Z7761 u28 28) u116 116)⟩,⟨(R u7 Z1137 7),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5579 u124 124),(R u7 Z1137 7)⟩,⟨Z1583,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5752 u102 102) u124 124),Z1583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12764 ok12764)
