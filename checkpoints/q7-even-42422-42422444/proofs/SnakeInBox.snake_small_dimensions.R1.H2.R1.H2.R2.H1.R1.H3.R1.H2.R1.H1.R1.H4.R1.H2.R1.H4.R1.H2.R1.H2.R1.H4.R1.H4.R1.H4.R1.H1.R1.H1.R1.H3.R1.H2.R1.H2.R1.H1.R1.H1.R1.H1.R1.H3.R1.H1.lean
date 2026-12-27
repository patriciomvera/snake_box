import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38017 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424633) (lf 855785094202769428) (lf 155653)) (node (lf 15369281669) (lf 8486421093999130017820) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289221) (lf 1144037459110920250) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801067) (lf 2056376) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 614411) (lf 963869282075574283) (lf 101165405093914) (lf 614411)) (node (lf 3288702989) (lf 7822338316140471222316) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 1144037459110920264) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 1130517867491098672) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 13691314252) (lf 1044936279760633894) (lf 10403111059)) (node (lf 1482805) (lf 9371864822732938641460) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 125358956118106) (lf 14295916693) (lf 14295916693)) (node (lf 3195149) (lf 6272559592575707807752) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 16643981323) (lf 107758448328772) (lf 981871590655615114)) (node (lf 864795044384964764) (lf 8043744286519220420662) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 105785658223678075989245982) (lf 16845471756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309887) (lf 81373255860236) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 774704900767711243) (lf 1071938082557181972) (lf 1597575)) (node (lf 15503581351) (lf 9150548916650155622428) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 1144019866924679232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503584176538181550126) (lf 134702523777060) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293049477) (lf 100064618414134) (lf 12349472816) (lf 95118293049477)) (node (lf 3288719403) (lf 8486529189186280128556) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 9371927886321861476428) (lf 6375989319) (lf 6375989319)) (node (lf 17249018089) (lf 134702925660222) (lf 17249018089) (lf 17249018089))) (node (node (lf 83418980840616371454885892) (lf 981902375571374166) (lf 936849888971980842) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 16711868629) (lf 136354475212896) (lf 16711868629) (lf 16711868629)) (node (lf 3326231) (lf 90169080578056) (lf 3326231) (lf 3326231))) (node (node (lf 846763051944411276) (lf 94568469331996) (lf 8781695128555888640080) (lf 846763051944411276)) (node (lf 140200686117039) (lf 125356540198966) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 1130517865075179532) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 828752500785184780) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 1035913685262712860) (lf 114359276273686) (lf 2483200005)) (node (lf 12416491657) (lf 1144000075715657756) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 9150566950839874437184) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1130507971215212582) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 119855827861562) (lf 13153910852) (lf 1695889)) (node (lf 16040452267) (lf 8043600170231632674868) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 9371927890719907987540) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 134704133701702) (lf 2089087) (lf 2089087))) (node (node (lf 5838659603) (lf 1117012563415990362) (lf 1071961177267748926) (lf 5838659603)) (node (lf 105015642742935) (lf 963870381587251254) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1103458883646619656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178789) (lf 7231871349203642138632) (lf 3178789) (lf 3178789))) (node (node (lf 104464276209814) (lf 819740898920677404) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115691421873) (lf 1026926274868150330) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 936825693676290060) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 1026915282100977708) (lf 8560172038198548529174) (lf 188423)) (node (lf 58827831894059) (lf 819749697295401004) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 9372062987713613070400) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 1035933476472012864) (lf 828755800930730020) (lf 5435957257)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 8486529212276024311894) (lf 14295916739) (lf 14295916739)) (node (lf 1157564758855778496) (lf 1130534362313244752) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18790645768) (lf 1144039659006836836) (lf 130854232637534) (lf 18790645768)) (node (lf 16711622837) (lf 864791191127326774) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 138001058430984) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 7231979435594699227144) (lf 3375413) (lf 3375413))) (node (node (lf 29140078338053) (lf 1144000075715264540) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 1117009263874179130) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365787996326) (lf 1130496975293464602) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3514795) (lf 111060607123476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 101165002637332) (lf 286739)) (node (lf 125906229436549) (lf 8043735265026314502172) (lf 125906229436549) (lf 125906229436549)) (node (lf 954875284410613892) (lf 126450951569466) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876621) (lf 2007110) (lf 876621) (lf 876621))) (node (node (lf 1663115) (lf 1026919677798285323) (lf 12349374500) (lf 1663115)) (node (lf 103915460059301) (lf 9150503889449974857772) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769924) (lf 15435874376) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114783959) (lf 134703329247300) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 1117004865827602443) (lf 8781505954281794551846) (lf 14161240211)) (node (lf 101716973740181) (lf 8486457135990288580660) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295802005) (lf 126458467762266) (lf 14295802005) (lf 14295802005)) (node (lf 3326221) (lf 666607516339306504) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 17046790270) (lf 8560226106682844512324) (lf 15944730714125)) (node (lf 35738356244511) (lf 117659958689846) (lf 35738356244511) (lf 35738356244511)) (node (lf 23623114832) (lf 1103475376589717516) (lf 23623114832) (lf 23623114832)) (node (lf 3440961) (lf 82472767504396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 819740903148535836) (lf 8781587009179482718228) (lf 1335443)) (node (lf 12416508069) (lf 119857237147676) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017630382) (lf 134701180829732) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6346382602072256233604) (lf 12214919222) (lf 114361021104176) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 126455380754476) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 1026932872340865100) (lf 16040730831) (lf 16040730831)) (node (lf 2089211) (lf 138001460740158) (lf 2089211) (lf 2089211))) (node (node (lf 99516339626117) (lf 1035945571099918422) (lf 1044928579018211370) (lf 99516339626117)) (node (lf 11437512784544503578662) (lf 125356405981236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034138836) (lf 15301689444) (lf 15034138836) (lf 15034138836)) (node (lf 3522841) (lf 104462731952136) (lf 3522841) (lf 3522841))) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 9371981917422762115126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 16845537300) (lf 7047258149) (lf 7047258149)) (node (lf 3342667) (lf 828755799320117260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 828755799991205910) (lf 10000343173)) (node (lf 15637881009) (lf 810742495758942252) (lf 15637881009) (lf 15637881009)) (node (lf 58829979607107) (lf 8486529200181396406336) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 1130514568285077542) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 126452897726522) (lf 13556596806) (lf 1302663)) (node (lf 8781505959783715651750) (lf 819754095341912116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322190992) (lf 9371972926716181774420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 134705744511046) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 107764488323140) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1035927976698921014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 1130485978969063432) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3309861) (lf 8560036922513145774088) (lf 3309861) (lf 3309861))) (node (node (lf 2886000675) (lf 8412535038512355262492) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 1116998268757737530) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 1130500273559961622) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 828744804740546580) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 11543863340) (lf 1071939182068809750) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 981879282807029804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448843) (lf 14227767368) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 138000118562858) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 1116998270033264704) (lf 792723699068698660) (lf 14026940557)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1035945569153761366) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 1130534363923857512) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 15435874315) (lf 882809986878046270) (lf 50031738724379)) (node (lf 34638576050203) (lf 100062672257078) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 134699301781512) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522869) (lf 882780298453483528) (lf 3522869) (lf 3522869))) (node (node (lf 10773348923200854310916) (lf 8265006121918684200988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1026938369496236090) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 1130511268944838682) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 6272631656766815633428) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 7674701299961603538964) (lf 1106053)) (node (lf 56628540203047) (lf 954848890023739420) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276964839556) (lf 139646433312826) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 630829) (lf 2056286) (lf 630829) (lf 630829))) (node (node (lf 81000833945388945089052676) (lf 12080021511) (lf 12349390886) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 17046683720) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 138002266783818) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 116555346771979) (lf 8560226090190170095654) (lf 29139004465171)) (node (lf 103916265447573) (lf 9371900851529957670964) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 136354072559706) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260687) (lf 8781316786604770230280) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 774704902646890524) (lf 1044946171204288582) (lf 1279038238836817932)) (node (lf 69823350956063) (lf 8486484158687564480566) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 134702523580428) (lf 1859683) (lf 1859683)) (node (lf 3359043) (lf 91268860657676) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1089541) (lf 864776899690758172) (lf 90170020102166) (lf 1089541)) (node (lf 11879637129) (lf 8486529180390187106332) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 8412679173491640680512) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712428351662) (lf 1130517866685792292) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 253969) (lf 1116992772475125814) (lf 1507398) (lf 253969)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 1117004865827848268) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056381) (lf 138001863196740) (lf 2056381) (lf 2056381))) (node (node (lf 810733704834072708) (lf 1144031961552699403) (lf 936849889374634032) (lf 810733704834072708)) (node (lf 105015777091763) (lf 12080463924) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644833492) (lf 139653278580836) (lf 16644833492) (lf 16644833492)) (node (lf 3277083) (lf 114358336749576) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 8412526031313100505116) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588483047582) (lf 136351656640566) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108474425509) (lf 1130500273425743892) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375445) (lf 792710504929165324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 1144000076588236828) (lf 936849887629803542) (lf 11074117765)) (node (lf 1044936280432230564) (lf 810742498040643628) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99740291233317385788735498) (lf 1035933474525855808) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 1103509463195516966) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 1138746) (lf 15972810822) (lf 1695903)) (node (lf 1369129474381430828) (lf 954862082686664756) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 136353669906516) (lf 5839167571) (lf 5839167571)) (node (lf 1153061709118554302) (lf 1103496271471706186) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 819742003734659206) (lf 1035953267681312868) (lf 114361557975110) (lf 819742003734659206)) (node (lf 106115288719541) (lf 1144014369366425654) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853205) (lf 1103472077786349576) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 855785093397463048) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 9371765730346996776988) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151792) (lf 136347495497786) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407277777123) (lf 137998776188950) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211615) (lf 90169885884436) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4899086345) (lf 864790088797028363) (lf 93468823470106) (lf 4899086345)) (node (lf 95668988559498) (lf 1144008871808286764) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388872717) (lf 117654858416200) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 134702523875376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 119856096297032) (lf 936849888569327652) (lf 1204243)) (node (lf 3959873587) (lf 1026919677798449204) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 136353804124246) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 6051162634893771505672) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 1106026) (lf 1044939574134489150) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 7896125297933001785398) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909938767) (lf 1103496267042521096) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 936823494653034504) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499043) (lf 9371810766343270563868) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 1026940568519524410) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257893) (lf 137999044821018) (lf 15638257893) (lf 15638257893)) (node (lf 3482023) (lf 8560027921910960783380) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 7674728321559367811092) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8412679153700431380508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 981890277923422272) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833839) (lf 1103475378200330276) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95117487743109) (lf 1144013270727770164) (lf 127554489745446) (lf 95117487743109)) (node (lf 846773498580123788) (lf 981879283881033772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 8043744298613848326220) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 134705745166440) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704491029) (lf 14228217940) (lf 828759099868315690) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 8265123228703135580212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 1026943867457142880) (lf 14430134423) (lf 14430134423)) (node (lf 3162391) (lf 8559964864919107715080) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186381) (lf 8264916049926136627228) (lf 130849266450502) (lf 103914386186381)) (node (lf 96114251522628260181950494) (lf 8486511180285328752694) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 134699570216972) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 9395814412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 963856087935844363) (lf 104463671476246) (lf 4630585349)) (node (lf 15637733513) (lf 1035913683316555804) (lf 15637733513) (lf 15637733513)) (node (lf 12101532530700077023300) (lf 9371909865326282195008) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 811091) (lf 1130534359360454692) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 4832313355) (lf 15570763880) (lf 1187979)) (node (lf 12819243183) (lf 819754093060210740) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 117661971955796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 1103509465208782916) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957683957892) (lf 119853881704459) (lf 8781695110963702595632) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 9372062981116543303732) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 9372063008604333998182) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 6493992579054663139336) (lf 3391773) (lf 3391773))) (node (node (lf 6375858207) (lf 9150395794262824747036) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 954868679756480570) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867797004452) (lf 1130517865612050452) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490133) (lf 909828289194442764) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 918828891312324652) (lf 855766398881218582) (lf 13221798021)) (node (lf 1044936280432214152) (lf 7084369473998944649260) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410416439491) (lf 1116998268758081600) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 1103478677137915946) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 136348770959418) (lf 127557308317776) (lf 1140957193)) (node (lf 106114751783085) (lf 1116991671687921716) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151171) (lf 119861129461846) (lf 5839151171) (lf 5839151171)) (node (lf 17249067201) (lf 1130534361910591562) (lf 17249067201) (lf 17249067201))) (node (node (lf 1543675913) (lf 15301640203) (lf 936859785516154954) (lf 1543675913)) (node (lf 136902151184567) (lf 8043645207327418089526) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 1130496974085505032) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 936849886690279432) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 1008892084880883740) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1144026463994478650) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996386) (lf 1130534358420930582) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375457) (lf 12349243412) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 918833285130780683) (lf 111061009776666) (lf 1138699)) (node (lf 3288703019) (lf 105564659515436) (lf 3288703019) (lf 3288703019)) (node (lf 114912724082885) (lf 14630469704) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 134701986136112) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 139647037456456) (lf 7453250308979743342630) (lf 10134659219)) (node (lf 12148170899) (lf 1144013269854912564) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 123159932829786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 5682263782215928414216) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 136347495776267) (lf 8560226103384309628990) (lf 120407060603027)) (node (lf 12953559197) (lf 112162400469046) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418591) (lf 1130531058946473992) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506491) (lf 936823495592640520) (lf 3506491) (lf 3506491))) (node (node (lf 11611185285) (lf 1116978477548503068) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 1117012562409111610) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960523) (lf 16845684774) (lf 7449960523) (lf 7449960523)) (node (lf 3506547) (lf 828755799856988180) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 882806691967041556) (lf 286725)) (node (lf 99517413499013) (lf 918820093004709916) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1035953265466703930) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 16845881406) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 963869285632622644) (lf 936849887898239002) (lf 1155211)) (node (lf 97318390292645) (lf 8412634126500250615852) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1035953265466703944) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130775) (lf 138000521216048) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 13690830859) (lf 1071957877524906022) (lf 12013723795)) (node (lf 169328347856932) (lf 8043735278220454035508) (lf 169328347856932) (lf 169328347856932)) (node (lf 117112149942421) (lf 9150612001129799385178) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 828743704423596040) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 16644137080) (lf 1044942872669372484) (lf 981870491076804746)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1103472078054785036) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 810733698323546119) (lf 7674755343157132083220) (lf 1204363)) (node (lf 15503646887) (lf 8265123215508996046876) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768159698950) (lf 8265060184905422045248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452495) (lf 138001058660388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112710479093893) (lf 954863182198259723) (lf 104465416306736) (lf 112710479093893)) (node (lf 3288719399) (lf 1026915280154820652) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 17249018041) (lf 138001460543550) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516339626131) (lf 981902372551442443) (lf 1071957877793341482) (lf 99516339626131)) (node (lf 34638307581975) (lf 9371954894725486215220) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950551) (lf 139653010145376) (lf 16711950551) (lf 16711950551)) (node (lf 3408153) (lf 91268592222216) (lf 3408153) (lf 3408153))) (node (node (lf 990878240020267148) (lf 9150359765465805717532) (lf 1071984262045827166) (lf 990878240020267148)) (node (lf 140200686117023) (lf 9371972910223507357750) (lf 140200686117023) (lf 140200686117023)) (node (lf 1035953273856082082) (lf 137998105296908) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 738667309400621068) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 10469212167) (lf 10067099670) (lf 4630683653)) (node (lf 15637880997) (lf 136349911810076) (lf 15637880997) (lf 15637880997)) (node (lf 58829979623499) (lf 9371927879724791709760) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 1130511269750145062) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 119852807700491) (lf 114362363281476) (lf 1302667)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 123159329751244) (lf 123159530176596) (lf 123159329751244) (lf 123159329751244)) (node (lf 69826438225983) (lf 138002668585030) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3691241495) (lf 1117012563684425818) (lf 107764488126532) (lf 3691241495)) (node (lf 135802505322647) (lf 981884780365168694) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 1130480481410842632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 747672309632122888) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 1035933474257109050) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 16845553686) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490135) (lf 1044912086343794700) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 1035922481355735084) (lf 909809593067552790) (lf 319495)) (node (lf 90067113590792198824411146) (lf 100067101294636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 1026932871938015304) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 138000118366250) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 12886007872) (lf 765702101304426532) (lf 5436219409)) (node (lf 12953460881) (lf 8412580087702768582708) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1026938369899003990) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 138004279394398) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 126452897759334) (lf 1071984267011932264) (lf 1269787)) (node (lf 16711688377) (lf 105565330604086) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 1130507969201946632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 855758700689211400) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 864776895194464284) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1144030862041055290) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 1130500273828397082) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539297) (lf 114359142055956) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 1044936278552674324) (lf 548883)) (node (lf 8412526040113556504708) (lf 8265096193911231774748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 15435874362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876589) (lf 2056262) (lf 876589) (lf 876589))) (node (node (lf 1155085) (lf 1026919680415924276) (lf 107763145932836) (lf 1155085)) (node (lf 95119232770189) (lf 7896161321232462676012) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 868424) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783927) (lf 138001864130628) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 981901273039798283) (lf 8560172046994641551398) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 954862084163272756) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 9371981937213971415130) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 1144050653854679160) (lf 1044942872669569092) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 9371909859828724056118) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305041) (lf 1130496974353940492) (lf 15101305041) (lf 15101305041)) (node (lf 3506497) (lf 8559964867118130970636) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 85765799510027) (lf 1044916484390502420) (lf 1597587)) (node (lf 11208532105) (lf 9150566931048665137180) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 116561118134336) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407076245678) (lf 137999715713060) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 12214255627) (lf 127555160834096) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 11543593004) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 125358016593996) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 1130531062570352702) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 14362402902) (lf 8781695107665167712298) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 9371972909123995729972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475983060) (lf 1117018059967381604) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162395) (lf 107761266884616) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651824268) (lf 7822230220953321111580) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1144019871287656622) (lf 12214681654) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 57731139018789) (lf 1103472078591655956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457357) (lf 765688907164893196) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 1116978477548142603) (lf 7453250300183650320406) (lf 11074084997)) (node (lf 15637815433) (lf 7527082324569524437036) (lf 15637815433) (lf 15637815433)) (node (lf 99739700883462732043010058) (lf 1026926275271098432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 1103496269055787046) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 475143) (lf 13959299142) (lf 1433735)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (node (lf 123159329751184) (lf 126458065109076) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153061709118619886) (lf 138004279394374) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 100615985488019) (lf 15033171979) (lf 1044942878038360132) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 100062672142390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1130488177992351752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 8781397851398063046664) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 1144019866924613690) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214782563847118798918) (lf 138001058545686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 7674521155976508391444) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 1116987274648551468) (lf 8560226081394077073430) (lf 1368199)) (node (lf 783720904639398026) (lf 1026915279751823404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 1144030862041055304) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 1103509463463952426) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 1144019867797536832) (lf 8560081973902582349860) (lf 11879456905)) (node (lf 3959857203) (lf 9150449850652492824628) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 126458199326806) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 15436177510) (lf 8560172060188781084734) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 12214403126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690001999) (lf 137997836664840) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359031) (lf 7674728314962298044424) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 864776897476165660) (lf 11611185315) (lf 11611185315)) (node (lf 1017928978064244931) (lf 14362001466) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500755017) (lf 137999044624410) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244399) (lf 6493992585651732906004) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8560145015501272629268) (lf 1138821)) (node (lf 10846928735012479320070) (lf 116558702215196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655337027) (lf 16643981370) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 16846225512) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 12080021515) (lf 107763280150566) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 8412679162496524402732) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1144050653250650184) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 134704134553680) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122323) (lf 14227767303) (lf 1044926379995152422) (lf 46732801122323)) (node (lf 101716973625493) (lf 8412679166894570913844) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 139652607492186) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293455) (lf 82472499068936) (lf 3293455) (lf 3293455))) (node (node (lf 156132597465100) (lf 7527046286976412385308) (lf 114355518177350) (lf 156132597465100)) (node (lf 69823216705591) (lf 119858981978166) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 138001058463756) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 12349177868) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 918820090991050763) (lf 91269531746326) (lf 872488965)) (node (lf 15637815463) (lf 1026906484061798428) (lf 15637815463) (lf 15637815463)) (node (lf 44535120437257) (lf 8486466149786613104704) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 137999715909668) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 1144014370239397942) (lf 13557497930) (lf 647185)) (node (lf 7449600047) (lf 139649520484396) (lf 7449600047) (lf 7449600047)) (node (lf 44535388905489) (lf 136353133035596) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105589) (lf 1103496271069052996) (lf 2105589) (lf 2105589))) (node (node (lf 954848892909928580) (lf 1144031962425442390) (lf 1071957878195994672) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1144013269855191092) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 15435907174) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 9127575560) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 8486313007608072929308) (lf 6375596059) (lf 6375596059)) (node (lf 1144019320927797406) (lf 139650191573046) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 125909316706469) (lf 138001058529300) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 8560081960708442816524) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 101165136855062) (lf 13221601413)) (node (lf 1044931881714614408) (lf 98967589650476) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 113813212455107) (lf 126456722931776) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 1130531060959739942) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 136347495383047) (lf 114362765934666) (lf 1695919)) (node (lf 1369121227842879504) (lf 981883680853540916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107603027) (lf 139652204838996) (lf 6107603027) (lf 6107603027)) (node (lf 1148555360443678910) (lf 1130517869235929162) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 963857191810515078) (lf 1035953267949748324) (lf 12348801094) (lf 963857191810515078)) (node (lf 12416639157) (lf 864791188845625398) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 1130493675550572552) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 882806691161735176) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 864776894657544220) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231119024) (lf 139646433034298) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608643239) (lf 1130514567211335702) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277151) (lf 91269397528596) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205138888510980100) (lf 864790093830291508) (lf 12349292570) (lf 9740205138888510980100)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 14362001480) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 138001058758704) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 123154362794056) (lf 1071957877390688292) (lf 1543675923)) (node (lf 3959840803) (lf 98963160629300) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 139652339056726) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 6272523563778688778248) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 868363) (lf 1071961172301365310) (lf 85232590957989897410068490)) (node (lf 11584834533905444192282) (lf 8043699250522946633782) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364451415) (lf 1130517864806744072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 74773099495432) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 1008892084880998428) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1035947767908483130) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712016103) (lf 1130531060154433562) (lf 16712016103) (lf 16712016103)) (node (lf 3359091) (lf 7674593213570546450452) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 117656804573195) (lf 8560172037099036901396) (lf 1138823)) (node (lf 12282290339) (lf 8486466129995403804700) (lf 12282290339) (lf 12282290339)) (node (lf 56630687883331) (lf 1008911876090298432) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324303) (lf 1130496975964553252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293082253) (lf 100059450884107) (lf 107763548586026) (lf 95118293082253)) (node (lf 846771849111306380) (lf 119858310889516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 8412679180088710447180) (lf 5302214727) (lf 5302214727)) (node (lf 25233924200) (lf 138004280049768) (lf 25233924200) (lf 25233924200))) (node (node (lf 3556941829) (lf 1117009263874179083) (lf 792726997603581994) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 119858847760436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 125359358771296) (lf 16577650839) (lf 16577650839)) (node (lf 3211543) (lf 84671522357256) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230797) (lf 8412490002516081475612) (lf 1071984262045827142) (lf 121506572230797)) (node (lf 106115691372719) (lf 123157516910646) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789635) (lf 137998105100300) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 111060070252556) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 981870486713761803) (lf 107762206408726) (lf 1409392645)) (node (lf 12416589989) (lf 126454307012636) (lf 12416589989) (lf 12416589989)) (node (lf 12101532526851584983048) (lf 8265123235300205346880) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 811059) (lf 1130496976098770982) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 116553870163979) (lf 15973417070) (lf 1187975)) (node (lf 16040468655) (lf 7527091336166825705524) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 8265123246295321624660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007229) (lf 1130534361507938372) (lf 2007229) (lf 2007229))) (node (node (lf 954862087519248516) (lf 14630469639) (lf 882809992917844030) (lf 954862087519248516)) (node (lf 135802102669463) (lf 864791188308705334) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275530) (lf 16643981418) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 6272640657369000624136) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 9371756723147742019612) (lf 10671579287) (lf 10671579287)) (node (lf 21475369022) (lf 963875879145439290) (lf 21475369022) (lf 21475369022)) (node (lf 9003056068993060733092) (lf 1103509461987557396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539285) (lf 936849886958714892) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7231862348606289805445) (lf 954857688062918700) (lf 8560145016600784257046) (lf 7231862348606289805445)) (node (lf 1400875) (lf 819749695013699628) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1144019866924957760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 139647305891898) (lf 15570108510) (lf 3288473613)) (node (lf 12953460911) (lf 1144013269854797876) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 9371927891819419615318) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 138002668699728) (lf 17249018081) (lf 17249018081))) (node (node (lf 18790662164) (lf 15301959780) (lf 114361558089808) (lf 18790662164)) (node (lf 16711622839) (lf 8265006136212335362102) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1103478674856214536) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 101164197330952) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 1026906483658801180) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 981901273039798330) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 16845586458) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 104463537258516) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 918833289358835764) (lf 114359544709146) (lf 106507)) (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 1117012562409111624) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986798647) (lf 138000521019440) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 963882476215304203) (lf 855785095410728998) (lf 10403094675)) (node (lf 12282388643) (lf 8412634130898297126964) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 9150593986731289870426) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 81372987424776) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 136348770959466) (lf 1044939574134685758) (lf 120407194820755)) (node (lf 12685058221) (lf 8043735279319965663286) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424664186910) (lf 1130534357481406472) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3522875) (lf 8560226073697495678984) (lf 3522875) (lf 3522875))) (node (node (lf 15369347237) (lf 1144000075715379228) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311491) (lf 1144034160575987770) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960491) (lf 16845717546) (lf 7449960491) (lf 7449960491)) (node (lf 3252619) (lf 828759098391920660) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 101165002440724) (lf 548869)) (node (lf 125906229502117) (lf 112160655638556) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 15301640250) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164155175485482) (lf 16443277380) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 981883680853491723) (lf 855768597904474138) (lf 1269899)) (node (lf 103915728511147) (lf 918828889097732140) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 15301640264) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 13691347020) (lf 855775193363628070) (lf 14161207443)) (node (lf 169328347856916) (lf 8265096207105371308084) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832804037) (lf 9371972930014716657754) (lf 14832804037) (lf 14832804037)) (node (lf 3260685) (lf 7010429355525432049672) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 17046757502) (lf 8560199085085080240196) (lf 981871590588432522)) (node (lf 35738356244535) (lf 8486466144289054965814) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818512) (lf 1130493675819008012) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375425) (lf 7453151215494289850380) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 810733698323546123) (lf 936830092662407188) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8412697168098940895260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 1130507971080994852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 963870381587218443) (lf 107763951239216) (lf 112711552835717)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1008918473831350348) (lf 7449862223) (lf 7449862223)) (node (lf 16712016057) (lf 1130514569895690302) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108525670547) (lf 1008923970718318603) (lf 7453340383171314171946) (lf 117108525670547)) (node (lf 65425170161687) (lf 8486529193584326639668) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711950549) (lf 126459138850916) (lf 16711950549) (lf 16711950549)) (node (lf 3424537) (lf 96766150443016) (lf 3424537) (lf 3424537))) (node (node (lf 990895282651873428) (lf 6715425576528734748700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140200551833775) (lf 1035927976967716918) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 1103509461450686476) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 8560027917512914272268) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 10470088732) (lf 127553416003606) (lf 4630814725)) (node (lf 15637717129) (lf 139648446742556) (lf 15637717129) (lf 15637717129)) (node (lf 50033081278531) (lf 9150593972437638709312) (lf 50033081278531) (lf 50033081278531)) (node (lf 2007267) (lf 134701315047462) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 119856096297018) (lf 13154107460) (lf 1433739)) (node (lf 16040452263) (lf 8412535051706494795828) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1026937270387376212) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640414) (lf 16442441798) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5838725143) (lf 1144034161180262490) (lf 909834889216999492) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 1008906378532044854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241098) (lf 1103463281693196296) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227941) (lf 7453232278088559411208) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 8043600157037493141532) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 105560230330426) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616103) (lf 1130494776001740822) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 8781695091172493295628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 94567328989228) (lf 936831191234428950) (lf 581639)) (node (lf 90068884478223274941366282) (lf 9371765739143089799212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 13690830920) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 12885426187) (lf 8560054952304818077732) (lf 9731940489)) (node (lf 864788446912544912) (lf 8486367063997741006900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 125358687682646) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 138004682096734) (lf 3187075) (lf 3187075))) (node (node (lf 50029859676187) (lf 126453166194790) (lf 882809985267433534) (lf 50029859676187)) (node (lf 1116998273120780468) (lf 9150449851752004452406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690034767) (lf 1103489669972656136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 7674701293364533772296) (lf 3424565) (lf 3424565))) (node (node (lf 55528894275589) (lf 7822284264148849655836) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 981902372551442490) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 138001058578458) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 9932881940) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 1071957876316946452) (lf 548899)) (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 1144040757645852730) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827469) (lf 16845979722) (lf 827469) (lf 827469))) (node (node (lf 42334217805837) (lf 1035926879402246196) (lf 114360215797796) (lf 42334217805837)) (node (lf 103915728511141) (lf 8412670155297269645356) (lf 103915728511141) (lf 103915728511141)) (node (lf 990904631520952460) (lf 136347495776328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 16443179078) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1035944471588290644) (lf 91265773912102) (lf 1220629)) (node (lf 99517816152213) (lf 116560312827956) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 14630600794) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 666607517949919240) (lf 3211535) (lf 3211535))) (node (node (lf 156132597514260) (lf 6641602571436743295004) (lf 8781695121958818873412) (lf 156132597514260)) (node (lf 69823350956087) (lf 8265123229802647207990) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821457) (lf 1103478675124649996) (lf 17248821457) (lf 17248821457)) (node (lf 3522881) (lf 8559982881516640485388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 85771235573788) (lf 84672461881366) (lf 1597603)) (node (lf 15637733541) (lf 9371927859933582409756) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017433774) (lf 1130514568150859812) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7527046280383705464964) (lf 12214951990) (lf 12752191550) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1116987273641803820) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 126457528238156) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 1130534361105285182) (lf 2105595) (lf 2105595))) (node (node (lf 117110136348821) (lf 14362001419) (lf 882806693846089776) (lf 117110136348821)) (node (lf 11437512780695877238806) (lf 126455917625396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644751572) (lf 1144039658134257764) (lf 16644751572) (lf 16644751572)) (node (lf 3195163) (lf 9127378952) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 8043591149838238384156) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656606) (lf 1116992771199942710) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6778560549) (lf 1103473178103300116) (lf 6778560549) (lf 6778560549)) (node (lf 3178833) (lf 8560054939110678544396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 1116978478823964700) (lf 855785094336987158) (lf 13221568645)) (node (lf 15637880969) (lf 7822230229749414133804) (lf 15637880969) (lf 15637880969)) (node (lf 99740291179273090748661770) (lf 125357211287616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 1130517866820010022) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 1105978) (lf 770118) (lf 1695879)) (node (lf 35737416622125) (lf 9371765743541136310324) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159329734800) (lf 9371981933915436531796) (lf 123159329734800) (lf 123159329734800)) (node (lf 9445881521099734106302) (lf 134706147213382) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118209782145171) (lf 15033524320) (lf 1071964475802632260) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 12214288438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 16442785800) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 6494019600652427411464) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 100066027552796) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 119852807815226) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798886) (lf 1130507970141470742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 675621314274443284) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 1116987273641295883) (lf 90170288537626) (lf 1122313)) (node (lf 95669055742090) (lf 94565114003500) (lf 95669055742090) (lf 95669055742090)) (node (lf 5167996997) (lf 981902372551442504) (lf 5167996997) (lf 5167996997)) (node (lf 8121147495) (lf 1130531061228175402) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 117656804573256) (lf 882806693040783396) (lf 14026940553)) (node (lf 3557187619) (lf 9371810779537410097204) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 9371981935014948159574) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 5682227753418909384712) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 1117019160485757030) (lf 936853181466984510) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 1116992771199664182) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 1103492968507588616) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 882780300064096264) (lf 3408183) (lf 3408183))) (node (node (lf 12148056227) (lf 105563585773596) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 1144031961552699450) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 1130514567479771162) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 828752501322055700) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 882786895523250196) (lf 1204357)) (node (lf 10847144907794593103878) (lf 9150539909450900865052) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56629748359235) (lf 17046683706) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438324327) (lf 16846274670) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017453136398098442) (lf 1116991671687872523) (lf 11140644902) (lf 81000834017453136398098442)) (node (lf 846773498580123812) (lf 117659287601196) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 8412670172889455689804) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 138002669437008) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1946329093) (lf 14228185172) (lf 1071947978162028582) (lf 1946329093)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 9372063002007264231514) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326223) (lf 6124994647185017716744) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 1044949469739221062) (lf 86322065875085)) (node (lf 69823216705567) (lf 9150566945342316298294) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 104463000387596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 954848888546885643) (lf 96767089967126) (lf 1409359877)) (node (lf 12416508041) (lf 125354795368476) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 963875880487796800) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 1103509463061299236) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 105557411708939) (lf 13960151120) (lf 385055)) (node (lf 11879702699) (lf 819754092120686644) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 139651667968076) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105565) (lf 1130517868833275972) (lf 2105565) (lf 2105565))) (node (node (lf 954862087519248530) (lf 1008926169741606923) (lf 8560145030894435418160) (lf 954862087519248530)) (node (lf 105015777091751) (lf 136351522422836) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 136354877866086) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 127552476479496) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 810733701947621404) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 9372062982216054931510) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 1103489670777962516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 882806691430170636) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 819749693805658123) (lf 1044936278686892054) (lf 11074183301)) (node (lf 1044936279761125512) (lf 9150395803058917769260) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 120410416455883) (lf 9371981922920320254016) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 1103512761730449446) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 136348502523962) (lf 127556905664586) (lf 7600842271574581133446)) (node (lf 1369129474381430800) (lf 1026919677798334516) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5704933443) (lf 8412697199984778100822) (lf 5704933443) (lf 5704933443)) (node (lf 17249067257) (lf 138002266046538) (lf 17249067257) (lf 17249067257))) (node (node (lf 963870385950048390) (lf 15301640199) (lf 127555697705030) (lf 963870385950048390)) (node (lf 136901614297269) (lf 7822284278442500816950) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 1103473177297993736) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 101164197134344) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 954848888547131420) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620096901296) (lf 981896874993221690) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135805726957799) (lf 1130517865746268182) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 93468420816916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907717) (lf 98965106786356) (lf 107762474844186) (lf 9731907717)) (node (lf 26941055131685) (lf 8412580083304722071596) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 1144031961552699464) (lf 5167947789) (lf 5167947789)) (node (lf 8523800663) (lf 1130507971886301232) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 1105992) (lf 8560145024297365651492) (lf 1812111379)) (node (lf 12282405043) (lf 12080185396) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647172) (lf 9372062999808240975958) (lf 186922681647172) (lf 186922681647172)) (node (lf 3350935) (lf 6493884492663606050824) (lf 3350935) (lf 3350935))) (node (node (lf 87421711769747) (lf 1138794) (lf 8560199081786545356862) (lf 87421711769747)) (node (lf 12953559221) (lf 8412634131997808754742) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451407) (lf 137997836861448) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 1044909887320539144) (lf 3440955) (lf 3440955))) (node (node (lf 125906229436579) (lf 85769021095964) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 119853881704506) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712016101) (lf 1130534358689366042) (lf 16712016101) (lf 16712016101)) (node (lf 3391859) (lf 8560036929110215540756) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 126452897726475) (lf 936830091722801172) (lf 1204359)) (node (lf 15503515811) (lf 963856089278496796) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 12885491776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324271) (lf 1103478676735262756) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112710479126669) (lf 100064886734902) (lf 11409080362) (lf 112710479126669)) (node (lf 846773498580074636) (lf 9371927868729675431980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 117661435084876) (lf 6375989323) (lf 6375989323)) (node (lf 16712130793) (lf 138004682702958) (lf 16712130793) (lf 16712130793))) (node (node (lf 5704687637) (lf 1144030862645379156) (lf 8560081977201117233194) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 9150566944242804670516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254360342678) (lf 126458870415456) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227927) (lf 828747002958528520) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 8486276978811053899804) (lf 8560226109981379395658) (lf 103914386137229)) (node (lf 106115691372703) (lf 9371954895824997842998) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 1130514566540247052) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 114358605185036) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 981870490002604060) (lf 10066903062) (lf 2483134469)) (node (lf 11879620745) (lf 9371981903129110954012) (lf 11879620745) (lf 11879620745)) (node (lf 12101532530700077023240) (lf 8412697187890150195264) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 679987) (lf 1130500274633703462) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 117653516009483) (lf 114361960628286) (lf 1302673)) (node (lf 11745452199) (lf 7822239241346715402292) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 119860995244116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1810621) (lf 134703730999366) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 14630838362) (lf 104465953243198) (lf 1237015)) (node (lf 105015642841255) (lf 100060390441014) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 17046683754) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 6494001586253917896712) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 819740897981153308) (lf 12819095707) (lf 12819095707)) (node (lf 21475369008) (lf 981890277923356730) (lf 21475369008) (lf 21475369008)) (node (lf 1099004218327990436) (lf 1130531059751780372) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 1071957875780075532) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 963864887317676076) (lf 882787995034877974) (lf 1105927)) (node (lf 32438747504683) (lf 7527091331768779194412) (lf 32438747504683) (lf 32438747504683)) (node (lf 927853687049044106) (lf 136352327729216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 138001058709546) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 105562176553024) (lf 130857453863016) (lf 5435957261)) (node (lf 12953460909) (lf 7822284277342989189172) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 8412724221582542372950) (lf 14430150867) (lf 14430150867)) (node (lf 17249018049) (lf 1103509466014089296) (lf 17249018049) (lf 17249018049))) (node (node (lf 153933104447496) (lf 1117018059967332363) (lf 1044949475108126800) (lf 153933104447496)) (node (lf 12953526453) (lf 8412580088802280210486) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 1130500272620437512) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 1044936277747367944) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 10469457948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1008922871206674490) (lf 5033746499) (lf 5033746499)) (node (lf 1071984270166999206) (lf 1130493676758532122) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440993) (lf 107762072190996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 954862082686615563) (lf 127553684439066) (lf 221195)) (node (lf 26941055082509) (lf 963864884029227052) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1144034160575987784) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 1130514568956166192) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 981896874993221643) (lf 101166210400294) (lf 12013707411)) (node (lf 12282388627) (lf 918833287144243252) (lf 12282388627) (lf 12282388627)) (node (lf 186922681532436) (lf 8486529214475047567450) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178761) (lf 6051198663690790535176) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 139647305891946) (lf 8781695118660283990078) (lf 711654513434574986)) (node (lf 12685058205) (lf 116560447045686) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424664121374) (lf 1130485979237498892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244351) (lf 1044909887320735752) (lf 3244351) (lf 3244351))) (node (node (lf 12148056197) (lf 7896125283639350624284) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182403) (lf 15033172026) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459499) (lf 16845766704) (lf 7181459499) (lf 7181459499)) (node (lf 3375481) (lf 7674638249566820237332) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286727) (lf 3506553) (lf 936849887495585812) (lf 286727)) (node (lf 125905692565637) (lf 9150503880653881835548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839618) (lf 1144039658134208570) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 876645) (lf 16845930564) (lf 876645) (lf 876645))) (node (node (lf 1400971) (lf 981883684142137396) (lf 8560145018799807512602) (lf 1400971)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1117018059967332424) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783975) (lf 138001461477438) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 1117004866834595916) (lf 8560145025396877279270) (lf 12013756563)) (node (lf 169328347742228) (lf 8412670159695316156468) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832803989) (lf 1035947768177016922) (lf 14832803989) (lf 14832803989)) (node (lf 3293453) (lf 7231790284410349322248) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 17046683659) (lf 936856480941473860) (lf 1286173)) (node (lf 35738356244527) (lf 963870382929657910) (lf 35738356244527) (lf 35738356244527)) (node (lf 23623114846) (lf 1130494775330652172) (lf 23623114846) (lf 23623114846)) (node (lf 3408193) (lf 7674512144379207122956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 810733704162213916) (lf 8560226080294565445652) (lf 1597579)) (node (lf 11879637157) (lf 8486484144393913319452) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 8043735284817523802176) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017630414) (lf 1130511269615927332) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 11811733552) (lf 112711552966797)) (node (lf 7449485359) (lf 9150611975841031946284) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 8486529206778466173004) (lf 14027448523) (lf 14027448523)) (node (lf 9445854497302812360888) (lf 1130517868430622782) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117110136283283) (lf 1026938372113596502) (lf 8781505956480817807402) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 1026919678201331764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354475983060) (lf 9371981942711529554020) (lf 136354475983060) (lf 136354475983060)) (node (lf 3490073) (lf 12349145096) (lf 3490073) (lf 3490073))) (node (node (lf 990895282651873420) (lf 810733698726395932) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140200551833759) (lf 126456051843126) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778806309) (lf 1130534357749841932) (lf 6778806309) (lf 6778806309)) (node (lf 3293515) (lf 828753600296828940) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 747680006213517334) (lf 9463472261)) (node (lf 12416589961) (lf 9372062967922403770396) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 9371954901322555981888) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 137999849930790) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 123154631229498) (lf 127556503011396) (lf 1695883)) (node (lf 16040583343) (lf 8486322028001467220020) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199888) (lf 125358553464916) (lf 114912791199888) (lf 114912791199888)) (node (lf 1720444884563640382) (lf 16845094982) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5838921751) (lf 1144034161448697946) (lf 936856486981271620) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1026920777309962294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 1130484879457419272) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260709) (lf 7674593206973476683784) (lf 3260709) (lf 3260709))) (node (node (lf 2885984291) (lf 8264961085922410414108) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171377) (lf 12885426234) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 1130496975025029142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 82473304375316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 11543830572) (lf 1044917583901933590) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 864785690750566444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 1117004865827602504) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 1130517867088445482) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 12886040640) (lf 828759099465662500) (lf 11879456909)) (node (lf 1466419) (lf 864790091615698996) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9371972927815693402198) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 1103512766159634536) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 15436144742) (lf 7674728344649111994430) (lf 50029725442067)) (node (lf 34638576115755) (lf 981884780365283382) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 1130511267736879112) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 8560145008904202862600) (lf 3506485) (lf 3506485))) (node (node (lf 10773132750418740527108) (lf 8043645193033766928412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 1008923970718318650) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 1130507970409906202) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 127553281785876) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 855765297758978068) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 8486457122796149047324) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670172895966150788) (lf 868410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827437) (lf 16846028880) (lf 827437) (lf 827437))) (node (node (lf 80999653353768227677749252) (lf 98965375500340) (lf 127554355527716) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 954857686116761644) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 16643981384) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 16845832262) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556941843) (lf 116557293109332) (lf 1044926379994955814) (lf 3556941843)) (node (lf 103916265447589) (lf 9150539922645040398388) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1144034160576118874) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 8559955857719852957704) (lf 3244303) (lf 3244303))) (node (node (lf 156132597514252) (lf 6715389547731715719196) (lf 936859778536783942) (lf 156132597514252)) (node (lf 69823350956079) (lf 8412697182392592056374) (lf 69823350956079) (lf 69823350956079)) (node (lf 140752589652176) (lf 1130500272888872972) (lf 140752589652176) (lf 140752589652176)) (node (lf 3547567) (lf 90169349013516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 864776894657298443) (lf 7010456384819777716246) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 123155772080156) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 9371900858127027437632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712428351662) (lf 1103496268921569316) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046286980976582794) (lf 1116992772206690358) (lf 13154844740) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 1144008871808679980) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 13691076684) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056413) (lf 134703328313412) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283269) (lf 14362435670) (lf 101166881488944) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 9371981916323250487348) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16644833494) (lf 136354743648356) (lf 16644833494) (lf 16644833494)) (node (lf 3244315) (lf 111059801817096) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 8264952078723155656732) (lf 2080595991) (lf 2080595991)) (node (lf 1144019871287591070) (lf 1144014369366818870) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108474425541) (lf 1103478675661520916) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342673) (lf 828759097855049740) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 1144000075715018763) (lf 101165136658454) (lf 10000375941)) (node (lf 828759099600830600) (lf 8412526040109193527340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385855918090) (lf 9371972915721065496640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 137999850127398) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 475147) (lf 15570108486) (lf 1433759)) (node (lf 11215908654132681342992) (lf 864790088797077556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 14227947604) (lf 1728595) (lf 1728595)) (node (lf 1153061709118619838) (lf 138004682096710) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118209782210711) (lf 1117015860944044043) (lf 111063023042630) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1116992771199549494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 16845438984) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 7010528434717234380808) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620231151800) (lf 589882) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214755541699262988326) (lf 134700241305622) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539291) (lf 84672327663636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4899020805) (lf 819754097556504628) (lf 91269800181786) (lf 4899020805)) (node (lf 94569476931722) (lf 11543199788) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336231399437) (lf 1008923970718318664) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 1130534359763107882) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 119852807815179) (lf 101166076182564) (lf 14027202705)) (node (lf 3557187603) (lf 981883680853655604) (lf 3557187603) (lf 3557187603)) (node (lf 8043744303020015894674) (lf 14362165334) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 76974940848136) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 104459913445438) (lf 85232590831888008332066826)) (node (lf 1414164371814563866) (lf 1144014369366540342) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690001951) (lf 1130514566271811592) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424567) (lf 8560172030501967134728) (lf 3424567) (lf 3424567))) (node (node (lf 15369281699) (lf 9150449837458353291292) (lf 15369281699) (lf 15369281699)) (node (lf 46734143692867) (lf 1008926169741606970) (lf 46734143692867) (lf 46734143692867)) (node (lf 136904835916005) (lf 1130517866014703642) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309935) (lf 7674584206371291693076) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 7453367392674450538516) (lf 1335429)) (node (lf 10847144912193109417990) (lf 9371900838335818137628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630151028807) (lf 1144050653250650170) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833871) (lf 1130494776941264932) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017453136196747268) (lf 1144013269854748683) (lf 114360350015526) (lf 81000834017453136196747268)) (node (lf 792728653582860428) (lf 8412697176895033917484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 116561923440716) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 16845832286) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3557007381) (lf 14227767307) (lf 8781695105466144456742) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 9150548929844295155764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 8486529217773582450784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277077) (lf 828744803935240200) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 7895981168451274506268) (lf 127550328913990) (lf 103914386186389)) (node (lf 96111964126363120197550110) (lf 9371927874227233570870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181459523) (lf 1130511268005314572) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 107761535320076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 954848892238331932) (lf 12349259798) (lf 2483101701)) (node (lf 15637880999) (lf 9371972895929856196636) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874249) (lf 117660629778496) (lf 57729796874249) (lf 57729796874249)) (node (lf 974899) (lf 1130531060825522212) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 105562444922938) (lf 1507422) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 7084369478396991160372) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 8043744303011894837332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 138001863393348) (lf 2105533) (lf 2105533))) (node (node (lf 954862087049461892) (lf 1026940568519524363) (lf 1044931877553094704) (lf 954862087049461892)) (node (lf 105015777091735) (lf 139650057355316) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 139653412798566) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 6272631650169745866760) (lf 3375389) (lf 3375389))) (node (node (lf 6375596055) (lf 98966515908636) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 105557948629050) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867797004484) (lf 134700107087892) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3473749) (lf 101164465569804) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 94561892663307) (lf 1071957876451164182) (lf 13221666949)) (node (lf 1044936280432230536) (lf 819749694074175532) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 120410282221763) (lf 12885770304) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 136347495383051) (lf 13959413840) (lf 1187857)) (node (lf 11879702701) (lf 12080070708) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 981902373625217110) (lf 6107619411) (lf 6107619411)) (node (lf 17249067233) (lf 1103509465611436106) (lf 17249067233) (lf 17249067233))) (node (node (lf 963870386419851398) (lf 15301927012) (lf 130854232637510) (lf 963870386419851398)) (node (lf 12953526455) (lf 7896071254737473241142) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 909828288926007304) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 981870486714007580) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 13690830906) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 137998776385558) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342687) (lf 96766955749396) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79174032212100) (lf 98960878764043) (lf 10335338522) (lf 79174032212100)) (node (lf 26941055131661) (lf 864785693569187884) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 1008926169741606984) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800631) (lf 1130511270421233712) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 1138760) (lf 828755801064947750) (lf 1812127763)) (node (lf 12148170915) (lf 1116991671688036404) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647124) (lf 8412724223781565628506) (lf 186922681647124) (lf 186922681647124)) (node (lf 3449251) (lf 5534689829625983565832) (lf 3449251) (lf 3449251))) (node (node (lf 120407194837147) (lf 136348502524010) (lf 936853182406590526) (lf 120407194837147)) (node (lf 12953559213) (lf 918834386655871030) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 1103509461182251016) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473723) (lf 1071931485487415304) (lf 3473723) (lf 3473723))) (node (node (lf 12148121765) (lf 10469572636) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 14630469690) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355080093924) (lf 16845668388) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424627) (lf 6494019607249497178132) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 1105931) (lf 1044916484390305812) (lf 1335431)) (node (lf 12282355879) (lf 117658213859356) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 1116998268757803072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 1130500274499485732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 864791193341919286) (lf 114360618450986) (lf 112711552868493)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 119860458373196) (lf 7449731147) (lf 7449731147)) (node (lf 16712130745) (lf 1130511271360757822) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801187861) (lf 1144030862041055243) (lf 101166478835754) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 9371927873127721943092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255893) (lf 15033253984) (lf 15101255893) (lf 15101255893)) (node (lf 3293463) (lf 7453178234893030866952) (lf 3293463) (lf 3293463))) (node (node (lf 121506572181645) (lf 774704904928591900) (lf 1044949469739335760) (lf 121506572181645)) (node (lf 140200686117047) (lf 1026920777712959542) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 1103496267310956556) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 127552744914956) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 1026906483658555403) (lf 111060741341206) (lf 4630618117)) (node (lf 15637815461) (lf 10469851164) (lf 15637815461) (lf 15637815461)) (node (lf 12101532530700077006856) (lf 119859653066816) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1666396739890462770) (lf 138001058676774) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 117657073008698) (lf 127556100358206) (lf 1433745)) (node (lf 12819226795) (lf 7896026217641687826484) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 9150566961834990714964) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058959936684220) (lf 138002265882694) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 3691175955) (lf 14630871130) (lf 1044939579503476798) (lf 3691175955)) (node (lf 105015642841239) (lf 954863182198292534) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 139654620758136) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 828753600028393480) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 1008911876090232890) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099005867796758692) (lf 1130534358286712852) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408215) (lf 8560145011103226118156) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73735) (lf 963864884028997643) (lf 7674728322658879438870) (lf 73735)) (node (lf 58827831877675) (lf 8412535047308448284716) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 139650862661696) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056518695862450) (lf 1130507971483648042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 963875882702389312) (lf 828753601907441700) (lf 3288473609)) (node (lf 11879686289) (lf 8043645206227906461748) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 123159664394326) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 1130531063778312272) (lf 17248821441) (lf 17248821441))) (node (node (lf 18790662152) (lf 1117018061242564708) (lf 1071971072872398928) (lf 18790662152)) (node (lf 136902151184565) (lf 8486367065097252634678) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832803997) (lf 134702523547656) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 1071957875511640072) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 1116978477548388380) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 14227767354) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1108013067185963174) (lf 1130494776270176282) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490145) (lf 9932685332) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 954862086377865268) (lf 882806692369694746) (lf 352267)) (node (lf 3288703013) (lf 11543314476) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849541) (lf 15033172040) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114800375) (lf 1103496269726875696) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 112159515033676) (lf 936849888703545382) (lf 14161191059)) (node (lf 819754100241744018) (lf 112162266251316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295916741) (lf 1026940568922259546) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 6124985639985762959368) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 16644104312) (lf 936856480001867844) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 1130488178260787212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277119) (lf 8781695088973470040072) (lf 3277119) (lf 3277119))) (node (node (lf 15369412773) (lf 8412634117704157593628) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 1117015860944044090) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181262891) (lf 2007224) (lf 7181262891) (lf 7181262891)) (node (lf 3408249) (lf 8560081965106489327636) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p38017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c40586fea5bf021c15f826d25be4a226e8c0691ba2021c15f826d04e24a2400b807781ca01da6e8ca990c96194c2f181bf1b9637846e880ed25ce4ba2976c0db04fa0b4a975c083008e02a2974c6ab1a12302c0b48a3aa5cf01a403b86b10d5e011c02481a89ba3385473184a3037e372c9518a9925a6192c32985e300d237f415386ab1cce038c6848c0b19124b4421280bf1ba23982972c0330de201cc10a86fd001a1b943ca841ea4e7129c93952a7893e128c75f46f5816e1bd438a46f18e961d4437286f10dfa1e6c95352e38dda4b8638780b6a5bf020c0df86a9057e09b41d9828b066e093a96ec0b70e161c3c37286ed0dfa1e64953d2a700e54b6e3fd8798a5b30afc72e52d1837e372c35483af07660ed419082d50eb61b94385874b016e085c96852d78ea21f543cd52d59a66302c12f82d2a5a7018c0328e46a5a305ac6ef52cf842a4b360e18270a597072410a527381061aac93952c984be302a963c6b10d5a1aa432b864b06964b061ea83aaa4eb0f742878422a4cf018c10992690386396c15f82709ba3013403b4dcb810a499a54cc6a905862a640d69275075d364e3548aa91b962aaa54cce1525822a646c94dcb8c2a2aca6c9c6b10d5a1aa46e883d507560d0473982ad00fe364c13b80db1d2e372c2528061258b02dc38586e50eb60b4a6e8c2c30d520cd41d583b3076a06fc9628dfd1b0201fc13b80db1ba14b1625292c389463b1a960ca9925124afe9368dfaa57b03c407b92791bc14aee3018e90a573023c16792b78e021d76406875ca56b022425380d4a5672d34531825f17552a6654c82291c014ac63fd871ca55f1c74956c7fb0e1d4aae9548df1036e3702954c1af0366375a953c005083d3746153926500c201946e852a380fa01fc6f0529f81c6037c6b94a9985861ac435686a915320ebc1d9833507a91c664058718953337dc6fe8e150586020c94d929f1bf606f40df81ad01a21ac414a806b0ca6192c13a8a99066a089411b85d895334a8c04186ab01c62a6470792731c194a962878148a5470ab403f92a30eb61b943858dcb1d2e018425280b6a5470ab416947318fda1cc254cc6ab0c062a646ed92a18a6e384294fc02924f200b435882c301064a6c14a8e150d561aa410d83b301a2118c6fd8e0d0c062aac30186ab1bfa09d46ee8e33253b14dc6864e279c4e354c2148e2aa537074c13852998d520f0c94bc335075547a68f482cea52b0ae435482dd075d4a4e15180630d5202dc932870f076a1bb41d5874f0642084a948d269076a0c841d5528f859e47a4109528d90161d2a945c80d0e594a263588299053a021c15f9287839a09c2942c465090211f47678ebb1dc20f6421292811dc94a0e4058794a503125403281b3016e1c2c38786e50dda1eb43cc84b70ac6107293fc80d0e19495e35886ad0d52495a93ec6ab030302140c0527b87660ae41ea525d8cae192c034806b0696497293cc1bd24a549de07c8150a4eb1ac435683b306ae0f52936c08724d949ce23e845ea4e31bc43a847e7901e1f9a937c751016e1bc438952678d56499a936c2bf04d949ae0429266a4d30724109526782020612932c2cf016e1d6c405870aa4c708fc1ea5261809e02a292fc4a11d9d497635480c901960eca92dc0bd24b302fc1d95257817e03ac1ea83aea4ab07fc8f752538d5646f60428184875b19ac8de43ab875a033c1d552518d520b1c318921f81a20eba0ebd21f0ee107560ea81d70cbd493e27b86f98f721a6437c8806902319ac92286fb8df62042926c09d091d492e33685eb0d2949260b4818ca48f1ee417586f90ece0c12922c66b0d91484e9098770a4870c14920c7ff0ec7203c3b1523f8ffe1a6291cc66724711bee37d87fd0d3148f626884f6a47719e420c8510a4730bd418c5237821a0c1291ac63d060948ce3358698a4630744017522f8df61e12916c58709a21f74915c7b509ed48a63ef86f90f160eea913c6770d91489637d87850775488e3c2876b90261daa3b2c7b3101e1f6a37bc76507761bdc3c452219022487e4098760a43b0ba4182521b828e0caa3fbc7f70c7d486639d87b590061ed290bc6a90cfe1b32393c6f90e4d48563d887c590261f12909c8130ff9484637b876f0655483e2ad81a6a41b14443d887bd90261ef2905d2050cbd482639d920790061d92902c0290056168a901c1db058209aa900c67d028e144a8ffc3790d7d47f615e826aa3f715741ff8488899b200440187dc8987130c06084cc8b6f198c2db51f98daa1a9a8fbc4d109e947d600a802b081147ce15f826aa3e30c3407e8130a3df199c1ae8375062d47b607c8130a3d70b4c8f4c74b10161d6a8f3c6a90db247961bb86bea3c7031c066802e83a3073c0e8865ea3c303fc27751df8ab2122a8eec06700ed476e07c8132a3b3156424751d78d5230428eac67f0d0e17da8e9cd6f0a6e35d28e8c66703fe16fa8e6c08907c247328e7c06701da01da8e6c479094e116a8e5c20903ea00ba8e4c6550c8e471e2b0837f0d7d47162b086bea3870b0413651c18caa191c8dfc5590d7d46f634b91bb8d8e46e63fe91b7902620428dac66f0d3105fe084817ea36719c434c51b189c2138c01751afa35e182c0ff8b30a35f07ec0ff8a52a35b0bc41c2836aa357074c15e8224a353158c26b853aa34f12c48d2c4190871) (ReplayFast.packedGroup 6 0x12a406a52c785420a8c71d52bd9b960b3c3af87fb0e9e4b4c95186a9257a085c95fc5c10c514af696986a91bbe18b424892650366393a928c2cb05a21ac435683d524a14abe1118628a54b01847348e63257a06dc95252518d520eac1119250a5271aa40df833707654a4607292eaa4c303ec93c4ecb817a030c9304e379b52376c0c48d809c4f389c716c2c70d521bb4715c0d10c591bb635486ec9c3701a40df8e1a9c4f0b2c1684e1b866e05426c9c087057e09b4138827303864a4a3f5c6ab08be4a74232803301211d56031926925f6085a374d2ad24d11b963fd874e8c3f180c724461b80c202dc957814885a32a646fc82d115324b1c30f87551c2a37f454c86530c961b9412185db1c1a090412181df00c60a9c35586a907061ba46c287eb1b2607dc69b89691a12302c596861b258a0bac0b583031b2f075c1b64ce990261dc23f5cd850fd633a26c2c5c50b923b2a674d2d11bf51b963aa8dfd1532385435886530c961b942ed8ce91c5a38dc3f585c5052a386c9688d9299d3194c32185b904a61ac470687eb052a02246c9827504fa398c6c58e6d0b9203940238d25015a16ac2408e608fd7022435586a9057e09c4016846301a21bb61d7835707651b9612687551c2a37f41538a990ca6192c2f186e51c5a38ac6a986e9094617243768e31085a3222376cd531c56018c3559273239a361471392e48dcb1d547068e150dca172470546e59bfa1ba40e28a990c96194c2f180631c2a0a9c10a86e51c151ba606f80db253e49cc6a146e59c2a128c3a586e50eb637f43748e151bfa0a9c16992d504e649b46ac46e98e961b9437f80370de210b42148e0f01121aac93984a7239a365c22f807b04fa1194049461f953237f416887552522187c32586570d520eac1a58e150ca61ba230fd2bf1c1a018435483ab0642385415386530c96178c67482bf1c76398c25185c9042e1d3c37687eb0c3d33a635580890d52195432583af01a2118c28e802d04e233a471d52bf8d561aa46e98dc701120afc13883af005a034423152918eaa0b4454c86ab0d524a4495f8dd31b8e022496f52bfa5221d541688a991c2a1aac35486530c96383404485e3257e38ec96fc2bf04e200b4963846306ae4b6606883b2a57f195c32592df06964b6495f52df86ae4afc15f8dfaa57f1aac04486a90caa192c1d980d108c61474016827119d3398c73485c90a1e33a2948ca9905a24b1c54c8e150ca6192c374c6e90bb64b7c948529d8d56022422f8d9b08fa3b0a948ce531c8e170c69946e9953237e46fe824d248601fc3748e14a487037c6a747559bfa2a6470a9243253a4afc301875501be4b7c1268d4e8eab385495f8603253a490c0408dfd0dd30a9c54c86e904ea4b7c1218df68dd3072403186a904ca1d543ab86e50dd21d6c3a69291059d4b7e329864b0bb64b7c70952fda4821a5a95fd2bf1bf64a24041827325fa4a749218e15093e02046fe8a990d56194c32582bf04e200a40e1927926064a4c06f8ddb1a9e09342ed8e130b8a34249748d330886029c6565303835e376a97ec2d11b851d763ab875d05a54b7e2e28d32a53b2a6416892c6a4872a646fc4dd185d6490c34b42d195324b7c1684a9d9c92172475f42d19ba206fc6e58e151bfa0a9c54c92a325fa4a7498282d11c924b4c72384a326062a7430a93068e03203438053078d561aa46898c1504be05ac9624a9d953237f49818e151c8e170c54e8e52a607038c06d93019c9a49cc6c34a9d9c2a2a643558e4709464b4c6fe82a7153a0b4c3ad86e52606343254ec2751c2e090c71f42d19c2a2a640df8dcb1ba24a7498292fd254638542e481c900c637f415386a91d7e4c041688e150b9237f435586a90c2e185498492732512366c54e8a7101b64c1a984cdfd0d561aa47618d13182a038c983c16b25254c0670a85c90b8a3b2c6fe82a70d5209d413b8e2b1b3609149398ec3253e1264980861504be3052980c1c900c61aac3548d0d181e4c040b586e5016e1d6c38782d50dda0ed43a783ab064249a294ec1bf1b96374454c8e15253a4c166ef92ff8b9237aa94ece1525fa180c54c92ff1c9e1aac94e53038e161d541328267038e05ac70b80b7048a037c6ab52ff9c2a4bf40df8dcb254637f413c92fea6031c2c3aa80b702d609a297fc1c900c6180c15386a905a309943aa87570dca1ba43ad874d24d20c841d583b505a14bf66e88e15153238ec97dc5c91cc54be607492f780a202a2973d2e725d54b7e04382bf04da4b7c944806925eb011c03b52f380fe018c0e492cb04ca1d34978c80d0ead4ab6956874ea3d7018c9654dd19bfa374413c91eaa5a34b2469951eba5e2374403f8a9925a6192c32985e3037e372c70a8dfd054e47ac6ef81c925961d2c3a686e50dd21d6c3ab82650c0637b49398def01c64b528f5cdd125e64bc403f8a9925a6192c32985e31c2a37f48f592f525ee020c0df8dcb054e1aac35492e91a6634246058d3701364b9c053861b253e117c06992d0a5ef01fc3558ed3254e392407181c9252634240b58c0aa3d737449788a9925a6192c32985e3037e372c70a8dfd054e03a493992f525d24b9c8f552f58c0634ca8f5ce491ade4b2c06f91eaa5e72a6432586530bc6364c70a52f19ba22a6432586530bc638546fe92891b0209dc6c94dd19532374496f8dfaa5df)) (q (ReplayFast.packedGroup 6 0x6f47014b978d561aa45cb838b16854cbe38887ed0efd4cae995932d9b96370a995c1bd0646380a994c6a905720d9a93fc00f016e49fc3735327837e0d1a70fce1f1cb64a1e0439286a6474c8c6fa4283839a0a0a992c0d309954c8e1b48e6ea643073414c531f856a38ea98ec7830f394c6e041828704d94c5e15d862ca5df4bbc05b53158e1a02da989ce5b06d239d294bc6a9252d4c4604382bca61b1ebc1de4283810e0a0c137530b8ca6192c2ef530989ae158c29e53078d5206f497dc2b9075d4bde03f8262a5ab06f41a752bda4a603ec0d54773901e1dca585d25301f6372c95e8dc28e131e0c38447078faa1c1a508c08301ce0a3c97b47af90021e2237ac6f50f5d0af60e982bd04e126d65088b0b023226d2508c117023a2842957c7d50ddd4a6e6eb86c31bb148be00a80470356060a912c4d3249d378e26685869bbb1aa41e183aa98b319ac34b47c7901e1f1a3b8d2250ee120064018800978b1c4c05b4baf8f861f8440b47b3901e1eca536c2eb0609097612e8c591bc6376c5368e02975b09347554aaf84e2397a536cdcb0d621ab45d68aaf245e1ac432b864b069e0d2410f929b04520d5c14a8a6c975b48bc35886570c960ed45368bad069e0d2410f929b1bb92eb61da8baf175a475a557c3d1178929b63548a6d155e0e2c53b4bc5975e2f12917c6b1010e020c14c88649c5b018c9348213259a37826f1cc590d524bac1688de31c560eba6f1cc5905a21ac43568e2d07a93776114829498b309743548c5925d6376c0de8ddd075d316660786a918b2379c917838b1a79316660786570c961aa46e58c59045e0d3c6f18baf05ba2abc1c98a60975f1aa45d783850726316a5d7c6a9175e0e2c5b04de38ca6190c62c823b049216e46e586570c9608bc1a78e251d5648bc6f185a9173d378e60782cb05e2378c1b6522f9bba315a6f1c3b9245e1dc26eec2dd155531666e58c0f0cae192c354834918b20b745578ddd14c1316632b864b0692303c3548c5916c2316c6eec3931d0d316632b864b0692303c3548e8707160e145d74bad871a2d2a599c227068d097612e8c0e95cf49041814ac9a5961e162e0862687b706fc1a5425d8cae192c35483db0ee2204c3b0825d25d61e145648dcb072a0d2c1118ae70c520b42573c6430ca6089c11985b9255e25f40f18d2895931e146f247a78cea15b4364478584ba4bac37681bd1bb509763d3825d07b61dc44098785159239d4573823b1c4a0ee498a4ae784ba3a1a564c25d1bce09cc1798e5f07b61dc4409876104ea4bec4bec2eb06051e9e12e8ddb06420e54701474b9d4a127c75642f3810a0bca1cac6a925d60d9e0de83b284bb4c4412e42f384de09b401480cf24a5097612e838307b61dc440987fd0ec209cc35886570c961ab4179874b07160e541b380851b960d245b083cd05b609b472e436784e637841b3808708991d2e12e838304e61aa44be930b1b9637841b3844d838609ba1cac6430ca61aa41ca835706b60d4c62d8c5915ce19ac34b83030bca077c2dc9312872b190c32986a9175e2d8496a836306062eb40ef81e30cd61a5c5cf85e50b710bce12e83830cae192c179839487b7195c3259309070609741b882f305e20e5617583671b964c2c1c5839507b608a496a834f16c10f6e6e586b10cae192c3568349079e2d821cac6570c960e5496a91ef06922b221cac6b10c86195c5738b6106a60c5a1b3c2730d561aa46f0808704de09b400b802d039a074c05f80d3053e0ad416084631bba377c6f18df51bda09f403182130102127c6bf8751015a1f5423287130f4e11341ed8de9090a37bc07180b7072a34f212ec25d06ce2ccc986838b262e379498382290476352c6ef8de300be037c934874b2633202c3ad82d4a62f377413a8de31bca4c563218653049216e49898b61173e078c96a531386ae0d4c57381e318952cce1b383830d621aa43568393070a316c5998de51a5b08ec1e84b338c86195c32986a91bba47bc13a8b331bc6078c69685b9049237921b3c36726230e4c986c6a91a794ace3b4878f101246ca1b3cdcb06ce0e0c32b864b26160e2c98681df256608a41a78b6125aa0d8c5d683030cd64c3a959cdcb04e6195c32592b2a61b372c13986570c964c34959c34925654c3632b930d06a647bc5b0530d9b964c2c35886430ca61ab49868ac916c20d8c5d6866b2622078c5cf85b904920f42988c303261f1da43c788090d314c3632186570ca6192c1a78357046e16e43078c4aa617190c32b86530c961aa45d78349069e08a411b85b90c1e34b2984c36d05d64bea983c2470482378c13a8ddca5f74bec7014dcb8376372a981c0850d5603ec0ca8182a5f74abc6ed52d586ae0d7456452afa5d61aa40de92af25aa0eba975c2c725cb0ae416852d5a4c21ac432186571bfa0f0c18c8b30a55f06f46e586570c961aa416582d1058e1bb41d992af06954b06178839306d94af60ac8da8a53f1aa41639257895218b2928cde10c0637b28e9c0bd24ad389e8e98d4a8167389c16586b10d521ab4960926d1c4e494416582d1058e497432b864b0d520c841a581bf075e0ed46e592a3258e4b4c95e80d70166036c07192d525be031c25584a9253e39346d08def1db63b4c7619269008e02b41ee85370ea211943ea87a708954b7e354862ca5ab362c733808325a3) (q (ReplayFast.packedGroup 6 0x4a0699c807d0d5e1aac9c080890956117c231846507ae0f84247808b272a0a7c163930525023a8a9cad38d27014e4e13a80b2a70314dc70653398a6e1aac1b49381003e006c01080cb019a09c499c5391a4ae3b6a9c7c4ab0c594e3625592dea7133a941639388a7170b1c3165389a5263a429c0c53706d24e0473193851d7d4e1e074829ca70b021c1608271005a1aac2558462a7071704937538186d2384e709937d1bf54dfe14f862ca6fb12a49bdc6a926cf0b043164e138a6e099c35786ab1c1a0224255845f08c6119401683d707c2123c0458e1326b6362c1608270a6b701f4940c0e1085a4a02709c29f054a035413880e71cb50b4e05b803726cd099e35480cf01a2384c13380d901c20b4c6bf8def24e618b49ad53799dca143c6ec53778caa192c28e86ab0d52397c6e38e691cde143c3618cdaa697368c9398edaa687369c9398ee0a60b3aa47538d950a6e4c126c5ce691b16399c29b92731cc90b4e13380df05a637f49a4826701b236040708e0f24e60b4c9888dfb269638549a18e109d5b376475680f706d205ca9bac715016d4dce6eb85371ba54dc63fd86eaa6db4cec9b6536fa5be4cc4763426784ce382a9b6ce5f055a3ab2991c46326ae0f8474f4267a646099c1699349a5323802991d3491c054a6e95186ab0d524c8c5fd817301ee4a6a991d32306d2371c73486c30a1e16029b5c6c307314da605b93678e16202c37e8072a6cb1424298536388ca117a9b0d3111bf54d261698267269210bc11782331d354d2670982d326224a8c9a481ad00be4d2c99d80b70e16202c37e8267044e01cc01b8df6a6bf1954325851d0d561aa45fd8bed0a6e4d762878dd2a6b70b4c9888e1324a309749288df4a6b3180c2284a2d8d561aa4361853714594cee155933aa6af1c2c40586fd00be4d3601c842900e54d269a584a309423b9299cc4631cc94b7694c8e9684cf099c6fe400d85560da4005800d02e61124134426781a2033c354862d04cd475e217827980be4b72133ce1500be384c1698a992622381c70182670bf637ea133d2a304ba37ec0d6836923ae1b0c1338757101a1c3496180b684cf09e413353358a1e186a98cc6c31cd14a9e9538ecf09363b62982d2731d494bfe00180729c0f4cac1528e5e85a7034406786a90c5a0b4a6f4c1c924dd370e06780c3038607249a64c4389423a8a169cdc3037e0b4c227c44f05620acc720444f9cae0abc75642d39c2a4d246e181bf1c260b4c7278ea91be2113c73483692586113c73481c91c2637c403e81ad01a2030c02f86ab016e1c34387880d0ff61d5c3cc82690c063b542318ec707ae0f842e493391d6d113e7098df100fa06b406880cf0186017c3558271005a070c2318ed5093e49bc2e48ec685a74d246e181ad00be12946f4844f25fe01f405b870f0ff61e647038df905a6033c061933485a712940d6805f00fa02dc38787fb0e9e1c2c405875b0d5a1ac40df83d104260c8416986c31886383429b8b9685a7033c0618e5f1cea09b413982d2988701f425286ab0d52310c98c85371cf94bfe7098dda889f384c2278dda9bd312949a48e13035a0344061805f0d564d5c12e8ddf25fe4a8c92880b708c61c3c9828deb07ae0f843fd8de90f324ce297fce13035a033c061805f04e24c6c0e18d7f00f64bfc9375357894a4d246e181bf035a033c06480c300be01f405b870f0e221fec3f687990e9e1f4c2278e071bf2380c7068dfb0d8614dc138858100524cdc286832102a94d5635586a91cbe399436185371a15381e06880cf0186017c3558463005a0f5c1f082711cc238ec5578e62889f12949a481ad00be01f405b870f0ff61e64386880d0f4a1d5c6e181bf01a2030c355844f08c60f5c1f08e06a6a717249654e0780be37e47058e07155f172499c444f80fa12949a88e41155e3a9429b8603089d4d4635486c306d217ec60853438d564d0c70153499b8606fc70980cf0d56037c06c80e11bb6380c7088e151bfa3604707931b24e637ec9a1ce0d06d2180c29b8bf4a4df49bc10a4dc3a686370a227c2650c22113a9a1d34326914cbe99780b6a6934d24701534f819e18b298cc2b100be037c05b93190e154d2e06880cf25bd4d267088e131bb64d2406880cf0d5238041e1934b26654d361388dfaa697184c16847f5901e1fd431f53499bf2034406786a907560c849a482b126654d2602f80f7035a4cdc3a887d50e3e05242878e0a8e0f023c3838750a68f07241b4827304c54d0e1c19342972f1aac3548b97070a0e345fd53458d561aa45ac8c4307262ef21cbc369072d2abe06780c3038607245575343827a384c0e053418b8218c299fce6f050638e299ec5371c9d4cae15582a11ce94c0e6c093031b51384e7098e10a4bf180c76a4e13a65637e406880cf0d52384c252862d24bd384e0de8e032622384c6fd533b856639ba709ce130f321fec38781ad00be01b403f82ab1c0202dc921822f1bf9384e99d932d01a2030c02f86ab1c02383411b84631c26382c1eb850f085e107299dd31102c6097499d86031bf54cee99680d1019e1aa470a863100be170493a8e0aa67310a420f5337819e030c9348213266b4b346fd532ba6563842998c4a524bd4cae998932b1b9606f432b864b041a0d3c354933517654ab69568216a66b034406786a90d864cce3168e14a663) (ReplayFast.packedGroup 6 0x39045578e9e8593022435580d308c60f841eb829f0c96194c2f1825b266206cc03e805f0d520e0c1b482c91d7602dc06c80e1253a4d0c3618c0d0b924c0275dc6a925fe1c3c3fd87990c96194c2f1933100be395c7678ebb250a10a42b9841c8c434e04133862101be03843f58e3fa5c6383a310c095015e4ba43108e3f266201f40d98e15055a017c05b870f0ff61d3c9a982d11c8138fe1688ea28c4302bc998807d036602549748e15055a017c05b870f0ff61d3c3cc870b10161eb49c0826725c638fc99c86208fdf17246fc462180fa06cc156805f016e18843f7533984ce1aa425b8ea3075e0f0c7474e3fa6723b0a310c6211c151fbe13386a91c8238fc1d746218e261f543f782ad0c414b8e04486ab25c54ce6156826700be1aa47268ea7039217241d9832104314ba60579381012a06cc03e86a906d24ba497fc6c318294ba697480d901c24d0a974ce5703920aac32586ab0ca6178c044933100be02dc385870d0e1e202c40687fb0dfa1eb43ab879904c64ba4742933b04ee0f846d3848108c14ba63558ecf01124cc41339285096e3b84971c4a701de4a4e9cb8462896f017c21684b6a50b1aa46068d8b8b8e3ba41248e9c896f022435585730ace107425b83d708ca118204ad361015e025470a938101124cc40d9807d0d56362c94280d3053e0afc15a84631d46390473a83e10b92037c97f8e9ea50b362c0578e152702099c354939b250a113c15382b1075e38f471fc3c31c7d4a16355808904e200b4230846508c6129c13682730c96194c2f19331036601f402f80b70e16202c37f87ad273a4e5424080a7269a159c97484bb1c9a17247614d8b812a4e040579331036601f402f8e6f1c76397c158928527364b8c6c55285815e39bc71d82b11cc64e0404486ab01a6117c231846507ae0f849ad93389b171c7413386a907660c849528dc72526397204ad381011202bc99881b300fa017c355928501a60a7c23183e1012a4c4415b8e631cc2396c01c842901be4da204ad38101121aac94280d308c600b414f8d8b056a09bc04a8d8f81be03843f5cd8f24e63a0204ac273015e1aac9c0808908c60f8422f9331036601f402f86a9016e1c2c40586fd26761b0c9a684ad24e6305403e805f016e1c2c40586ff01121aac22f846502d202543f58d870b924e1a9a6c6af0d52123c053939f0d52291299dc05f1d9e4d3475d4d8ba7020224355928501a6118c1eb845f08ca0a7c0578e631cde4d6c9c680d91b154a169c080af266206cc03e805f0d564e6c94293111cc64cec05b93a1239a4d5c73053a1a622399c216933100fa06cc02f933b016e1c2c40587ad1cde1b0c3548d3d0c1212e29cdc08904ce035c06f80d901c2362c138801f01aa129c740931b1b414a160578383089e1aac9c08089266206cc03e805f0d5202dc385880b0dfe4a14361938d04da09c4016846308c2129c9cd939f82d230529cec03301254e6e232827300be02dc385880b0dfe1aa404a9395014e29129cacda11b0e366c21685c904f14e3636180af266201f40d98383089e017c05b87130faa1fbc7318e3b0c4317243105285811201f43558e6f04da09c4139802d039a118471c8465250a00dc0498da6a71314340ab5387816e1c4c3ea87ef0c414d7e36186a918294d4676c86530c961aa42f18a9d181909a613482629c87017c9344e13a6a23b625ecc05f0d522f625f3c49300be0f745f34de980be2f9e216841e8de349a495f86f0815f02bc708416b80be0af41388e4f039a0abc1698e32815f2f9c25680af05820b1415d829f01a6031429b81b302d601f43558e1308be49cc23c846307ae4ce46c7805f0d52189c2e08e431bd2391a721c05f09424b8c7214d8f81be03646c74e4380be1e643a7841f08524b2c7215339836601f402f8d8b1cc6398406c803309424ce2709c2c1058a0aec14f80d300be399473e8e4901be37a60e486a90c4e1704937857518292f9e05782c7053e034c06285370d562f9c7518ea51d4e117c231846507ae4d6a5f3c0af058a0aec14f80d3018a14dc0d9807d0d561aa47098be708be118c23283d707c21e146f4533988524da275ac7ad097137a60d9807d1bd23a047618eb501be128497fc42904f137a60d9807d00be038424b935b1bd2391a5f3c05f0d523b4c72480e1092e07245ecc78524dd09a63058268815f1aa492b86a90c5a05ac05785370d5e192c356865509563afc9c4851d26e64d7c28785670b1e2f9a057c6a924ae02ba0b6c08704e2007c99c40afa71a384c15592ff0a6e06cc0b5807d00be1aa49b98ed301ee038424b80b70e161c34405880d0dfa1eb4396875702da18b476980e1018e030475f842d17b202bc1314e138a6e1aac7068e13011212ac0108462a5ff1aa492b92fea6731ac4043826d04e203540e69386a5ff01a40b58e1305564e34354862d00fa14dc76980e10366017c24b80b70e1e1fec3cc870d101a1d5c396870b10161eb437e806904ce031c0608ebf085a2f6413180af02da03c4005841d250314340a94bd980be4bfa057c1870d5e09cc5ec80a9015e014c2444bd99da6125c35786a9091636740468bd90ace12da709c5371c1a4e147098e6282d738440b4816b00fa017c99c9281095a4e5414f82bb058e0b049828e5f188639d406c803304ee4bbc047539989524b7a9cbc02101a9)))) (q (q (ReplayFast.packedGroup 6 0x4c6e7518e631b363afa982c1b103663aa2966c07d00be4c1405b92cd26360aac743531b801a4c449668e5ca60b12ac00682b726354b36117800c9bd31c3c3fd879925fe37a23d6c4950f59003600692ad84ce1aa415c83af078638025f3d2ad016d25160d98e1088430aa4934400d884202540068e3f1d4612f670a8e410d56194c3258944801b00342108ea71c82025435586530c9612a475185e31c263852210c095097a2f9c9988ee5094610825f3c4911c7d25162f18e12897b003404a82670d561aa425e8e3f17ce393c7268e570d8603bc5fd8945128e03541b4931e97cf06c403e805f097a38fc22780b7089e025435586530c96178c2108be71c2717246844be78e1a20343ab809500fa1aac6c7836903923adc5fa44bd801a2f9c22784bd036201f402f80b70e221fb43e980950d56194c32586a90bc6384c758ce4f1cae1b0c3848d0b083231f2709c1b100fa017c05b870f0ff61d3c06980c7012a1aac3548e130b922fcc685836907261b0c73492cd0431384e0d8807d00be02dc04a86ab1dca3b846c784a71c26366e1b485ff17e92f9e06980cd0362003403e826700be195c32584ab09523b4c76d8e4d1d860f7415780b70e1e1fec3cc87ef24ea107c2118dd5085e143476f8249068e055a3f7c6a9257d117e40687a482d7022422f400d82d6003475147ad892e3b1a006c00d02d6025471f84208007017c05b870b10161bf4039800324dd00360b58ea302d6025402f800d09791c263618580897b0254210c6ab0d523b1c76783d78d86344a006c1b10922034c063807d09563afc72382af016e1c2c386880b101a1bfc39687570f4a0f5c2258005001a398c14f826d1b3609cc04943d7855e0304063807d08ca119c2358eb11b360a7c0298e63268e02b20b5c09500fa017c35586530c961aa424a842d02d638fc22785e308423aa47208e150366172405b8d0b0e161c3c40587fb0f5a1e6425e856d07ad10860b58e3f089e125403e805f0362108405b44b986d22f32210c495085a38fc38787fb0f321c2c40587ad0d56385421080890972117a210c49525fe1fbc6f443d7883a10841eb83dd259e2a7476c416b885a125404a807d00be1aac329864b0d5205ac7548e4103661c2470a844f0bc6172405b8d0b0e161c3c40587fb0f5a1e6425e856d08411c260698495012a01f402f86a909563a941ee87090f3b4afc5f347098f2e1e6440687fb0f4a1c3c22580b708d60aa425bcd95053e397a0b5c42d092a01f402f81b10e12113c05b870d101a1cb43ce850d02d6033404a8267260905ae03e81b100be02dc38887ed0fa61c34406872d01a6031c04a816325364de40b582710a1e070c25b8dc48f3b1c3c3fd87990e1a203439681b1085a125404a807d00be1074210800b02e60da43f78d8e8e1306c406980cd018e125403e826700be1c242869339016e0aac1578e4f1c76143c1388dc50052054a384c4ab0362034c063842d092a01f402f933f016e0aac1578e0d1c760f7414f826d083a361c139879d08d61c249ce533f80be1c3c3fd879925fe107299cc4ab01a6125498dc6a9262f1c3c3fd879925fe4afc6f4530582a606c406980c700fa00a4078827102e64c061b48dfaa5ff0f7470652e98d524e2a972c6a926fd4aae0b186a92556380c96ec34107654b3e35584638112118a94cc06b056e0352942cda1053e399a75dce6f053e369a75bc60b04c538fe354931698131aa46044e39856e4b7a6ecc62700be4e0a25bc05f096d363e38787fb0e9e39bc04382bd1cae0e0c227826700be4cfc15a81c504e2084c00f802906420c8c0a88dd898130b143164aaf955e3afc731849326fa3b0a557c49b092a39949be8ed28fd70a941578e3c8eff017c7238e63010e0b0496740af9dca02bc15684a300fa017c0e484b78b9249ba13cc4b700fa06c41b48278896f0364070934a84f33b9415684b71d8e128c13c86a9182a185460744b988ca12e225bc6ab1d8e10a42168eb7239a3b6a04ac0951c210b267278ee50ca6192c76385e30b92302214fc2b5263502be72792dd1531025605782672702025414f82c9096e03640709305058638fc54c44b7812a02bc9c0829f059238541568089266206cc03e805f0d5602dc385870f10161fec37f87ad0f321fac54c8e751d4612dc753877f2609188613b86208fd702bc998807d036602549c0829f05923854156805f016e1c3c3fd87990e16202c3d68267056e4b8c3f58e0b096f022402f84b68fd73a9c94c8e94896f1aac21684bd0972158c232841d07ae1182164c1b300fa0da416482b71b1e0b2415b84b6859301ac04482670592035c06f80d901c203549a184a70d863a043f580e104ce022403580d701aa129c76180df1d02170c1198ede8fd7194c32586a9181a08cc2ec42c985560b2425bd35f26620aac02f80b70e1e1fec3cc870b10161eb437f86a91d9e3a143f584b718291fae04486ab26863b843bfc277094e18869b1939c85934d7c13392e32662017c05b87110fda1dfc38787fb0f321c2c40587ad0dfa01ac7678ee1096e10b41cc83210592170411281cb1c7200dc03942c9885a09e214fc095270202bc31082c9053e037c06c80e1260a0ae43f5429f815e4e0404a86210592022435580d308c60f841eb829f266206cc03e805f016e1c3c3fd879925ca02bc70a805f1d46) (q (ReplayFast.packedGroup 6 0x3437480950d561aa473a8e8507ae3a0a374c00104ce1aa43bf82c707661ba419a8e8e8dd3003473d82670d520b1c1d9832100fa017c7238ec7054606cc6c980b70dd2398a3bfc001012a1aac3bf9311181212ac98d477fa60a00043ca879900fa1aa43bf8e4126f60a8c2288e5e8eff00043ca82a5012a1aac99c86a900021e6431385c100fa017c05b870f0ff61d3c3bf479980fa017c35480d3260a391c75182af016e1c3c3fd874f257e391c02f92cb0efd1e560068e7a88a307246ec4001801a0254329864b0002114454c879c8e43178c16944518002114498880950e41114600080950ca6192c3ce40af8c96194c2f186ab0d5239d471e8e851d06000e36185c91a15000605786a9271602bc6049305015e10b4006807d04ce017c3548451265602dc385870d0e1e202c40687fb0dfa1cb43cc874f00020da4720800324d201cc2e08321000a18c420e80cb0a1a051c0ab8dcc801701f402f800d265602dc38787fb0f321c34406872d04b6025413386ab262623040b980f1001603dc20e92811b91114600684510f2a1fac1518e408f2b02bc216807d00be1aa405b8785270a0b049a08de88f0b01f43548e3b0f0a000a228c00d1cea396c9c284508e3b3a943018d0c815f025400680af26221c7454c87218d561c8470a85fb1a19000604a807d00be0002390c6ab0d52397c73793191a251c7605780d304ce1aa438e930525ba4aa238ec4ab015e4c44069842d001a0254133805f0d56192c354865519b60ecc190833506821474390871d0542342466b826117c91c76216807d00be02dc38787fb0f321c7499f8e970f2a4d72684ce830a1e3722390ce691cca371c1ee92a50a1e1c8498e841c99b712ac069800d00fa017c3548d8f095602bc98880d3001a01f402f86a91cbe396c1528d0e815f0254329864b015e1e762f186f19c2a0b4e35586a91a26343430a8d08816b39d430e8e84815f034c216800d04ce017c35480af016a06cc9828e4f1d060ebc1d983b506420b4c3788e6885a7034c063827104da070c139928e815f034c006807d04ce017c35482d307660c840578e4f1d060a8c05b86e919b502be00680af04b61e7496382a91c791e7605782670d52034c16983b3064212ac03e805f016e1c3c3fd874f0f2a390c724479580fa017c05b870f0ff61e64354879c815f034c35482d30956031c216800d00fa017c05782710052073466d8e1f0546392470b803700e61bf440587950f39387e06980cd001a099c02f8e7d1c3e0f7401b80730dfa202c3ca841d0a1a143c0a98dc899b7034c063842d04ce1aa41d783b5015e09b4139805f016e1c3c3fd874f24ca099c35480d307660c8406392671c7902be3548e5b1c760a8c05742d38956034c063842d001a01f402f8e3919b609c40e684511c8239d471282a305a51146006809500fa017c3f58e0d016e0f74386880d0f4a1144304844a9c7312ac069800d00fa017c3548d8fa656343e98b80b699b7034c006807d0d52396c72f8e3b054a02be95f8002801b099c00682b7015e12449b787ad09220adc2508edb25c638fc95340af801a0adc1338e39015e382a4a3c6ab0d5239bc72f8e670d8603bc4a380d48973398c25c8ea31d8e187635586a906d21b0c5fd44b99d9e0ab62548ec2815f003415b9311012a099c3548d0f07660c841a082ad1c7e02ba156cd0f001a099c35482b707660d0419084b9262202546c780af9c2a0ab4057864b0caa147430e42ad9a1e003413386a9056e0ecc1a084b92622025403e805f1baa371c97182ad1ba602dc9a1845f0e19187603e86ab0d5203dc2878cd719b6187430d4d8f80fa1abc355864b0d5a19542548d9b0b1e14747338dd5259a03dc2878cd704c2186a687c4b9001a0adc988809500fa099c02f8d8f25be4db405b870d101a1e9475b934d00fa017c0069311056e12e46c792df26da02dc035809504ce1aac3548d0f06d22fec46286c301aa03bc7704d8f89720034988807d00be363c6cd936d016e3aa4386880d0f4a12e49a58d9b89523b6a6c7c4b9001a0adc988809500fa099c02f8d9b26da02dc386880d0f4a363c75bce5f1d4e385497193431d49363e03e805f016e1c3440687570e5a02543558d0f06d22fd40b980091d6d343e25c800d056e4c4404a82670d561aa46c78e670d864b8c68785f91cc9366e35584ab09523b4c7538d9b1ccd12e600682b704ce12e471cc1b1255512e625c9349001912e625c8ec709724d1c9808ea2897312e4006931100fa017c9918e3926da02dc754934d8e1a20343d2934b801a4c4413cc09500fa3b94734827926863b52991c4b9001a4c4404a807d00be1aac9a3936d016e1c3440687a52602397c70a93431d4a02249915301801a4c4404a86ab0d523854361930117f54d1e25c8e399c72003225cc00d269212e29a1c3dd26b14cfe20e800b07ba05246e940af815e39a2966c6ab0d522fec5f7856d17c912e625c8ea3001a4c4496684b9263f02543558ecf263e39a499cc36917ed4c7e98886ab0d521b0c5fd83691cc512e600684b903624c7a25cc4b91d52003498892cd26da01f402f80b70e1a2034396870b10161bf425c842d012a4ce41b4800182e600040395339a62239a225cd2cd001a12e498fc22f1d0d12e621680950d5612e425693a100194b360069311012a1aac2559305259a) (ReplayFast.packedGroup 6 0x179c5fc40f5815e025400080df01b20384005800d0d5603d46ca8e1524e61c7207ac2670002035c3558095015e0da446288c101c2002c12d80f501aa1aa45fd8bf50cae194c32585e317e6185472b8ecf0b8e3ba416d8249068e05b207ac6a90d562fec5fa86530c9612e42f18bf30c2a362c72b40af8002037c6fe8267012a000406f80d901c2002c00686530c963aec057806b26220adc73492e3128e12e41198e6d0bb2170c9aa40af800203640058ebb012a002c329864b0e4100367408ea71dc24a1430e8eda8017002c2548e3f0002037c6fe400b8002038406c80df012a3a04753928506d2002c1178e9480170aec35586530c961fbc5f985df04923a52000c00d00020b44000800b09224ba2000c00b0002310c75440018002098c7634001812a0034000800b092202bc07a817104c60da413c825b0d621aac94e927304ee0a6453442798016127475f426382e203d4057800b09423aa400584a10936003404a836904b61ac43558ed524e60a646d1827714d105c60008ec3001600042508eda81eb003407a8e7a82db2e5c9a240f5801600342508e82815f002c057933125863b92057c00b015e398c2508e68815f12449bd400b801a02bc16886a9015e0b1c00082670766002c07a82a102da495c190807d1c9a0d046048dd5055a366c07b81af266905b600580f50542099c35480af058e0ecc190800100fa017c93487510faa1c4c05b81b3272103d60058001015e0b1c94f82670d520ecc19083af076a017c7338087057a49b41388e4d04e6070c151928e815f02540b680af02e23a8a057c16d01ea0004982807d00be002c00680af2622381c05b870d101a1e94385880b0dfe025435582631d4e38549a18ea5011249cc25386211b29098e0b6809502e30da43558bf682db03d40579311012a1aac3548e6f1cbe39740b683d71d8d05b605793111cbe03d4737930500fa017c005800d1c0e02dc38887ed0fa61c3440687a50e5a01ac04a816304ce05b494d827927121c220b6d31106724dda07ac001260a01f402f800b001a02bc9888e07016e1c3440687570e5a1aa4162816d01ea3a9c25486310b82175c75191d71d5503d61628001012a01f43558369118a05cc0b8800901ea061c131827304ee09d49cc8db91b4238c46048055018202a20b6c2c526221aa473384a90c6217042eb8e6323ae39b2057d305001601f402f8451089e02dc385870d0e1e202c40687fb0eb61cb43ab874f015e05b475180950002096c25c844f260a01f4355836917ea05cc004826304ee4a7416a861f1cad0b56982807d012a0da40b980f10d5623043548bfb04ce017c93492cb06420b540a88eac82db02bc75180af1c8e02bc982807d00be114422780b70e16202c3ad800b012a1aac3548dfb02da3b3c68982d58d56185416a8bf482db021c05b870b10161d6c5f3926f0642070c5cb826f04e60b3a057c001260a01f402f8451089e02dc38787fb0e9e1c3440687570e5a1c2c40586fd0016025437480af02da0da472093531c2905b632586530bc6025403e86ab0d522fd45fd88c502e605c45f9800901ea061c30a82631b7e4cec139827700ae369c07480a8815f11442279305001601f402f80af1c82397c70a80870b921132057c09508a2192c32985e3260a01f402f844f016e1c443f687d30d561aa47588095001a000422886e90c96194c2f1930500fa017c22780b70e1e1fec3a78267015e1d540b680bf0c96194c2f1809505a6025400086e900fa017c05b870d101a1e94385880b0dfa1aac99d91cd1db20f743bf47558d561aa473787550b922fcc1c98d0a815f025400084510dd2192c32985e3260a01f402f844f016e1c3440687a50016031c06984a70f0a09c4057826c8f0b39bc13c85c926a91ba632586530bc61aac7268e131dc111460009305001a01f435486e9055a1e1499587950f321144720479980fa017c05b870d101a1d5c3968001055a002c04a86ab06d223140b981710012061c131827304ee09d45ec87988f2b0004982807d001a1e1499586e9055a1aa42288e4c8f0b000498286e9055a4dec73146e98dd21e14006932b0016025403e805f0d5602dc386880d0e5a1d5c3ca8e4106d223140b981710012061c131827304ee09d43cccd8725f2385a3cac70f0ff61d3c254805f0d522b223c2c00d2656002c000809500fa017c35886ab0cae192c3568e4d1d4e07240d883690f2a49bc13a85c71c623b7c1218347079a2e5c5de46e9812a01f402f86ab0d521ba4254937d25ca397c0d880b70f0a1c34214880d1cc21e948e692ff0c5a383405f877f8896119426346e9801600047268e671d4e0abc04382c104e209b40d880af838609cc3ca400b801a002c168800b0002003494f8e808017003473d800d1cea06c403e805f00163a1415980b70e1a20343d28095015e4c4472d80b504f1002e00680011d0212a4604800d1cea06c403e805f0fd602dc386880d0e5a39ec0068e7503620004740809500fa4df472d9313001605cc0b8842901e203d40c38e771b62015c284813280031eb400686e905a200043cc930500021dfc751444da58a49bc139844c8eff1ba4227807d00be02dc385880b0eb61dfc04a86ab0d52344c5fb82d587160b523cccea326221ba4000931e8f2b01f402f80b70e1e1fec3a7809524ca084c1908b968eff))) (q (ReplayFast.packedGroup 6 0x37dc1918dc3266e1d443ea87130dde02dc06d930301e612f2078cdcb01ea1fac99680850d56061407880fb1bf237dc6d48323038a010410985f9801e4abc3a844bd8082003a25cc0011ac111362268002896f4aec74e444d87ae03ac16ad1dd057b012404286b10d5e1aac91742ad8d520ab207ac06100c63712001c001000603d46a582351bc903d60018001057a000c98886b105aa113407a823504560a5474883690d5639cc74b853714d209d471140f5889a0da416a80032622000422780f50452358207ac0011aba1ac43558d53052a03d2227c0011c4d11369b0800285ab000c1188001045e358215ecd63046a3a1a10ace0f01ba3602005c0872385000e6ed800300163a9416a8e4100fa4c14754849d0a6e3a1c0008d630c86194c1208215053e3a7c2de937d1c4a39d40008d630d621aac72f829504ea2a5c2d58bac853f01348e742159cea00046b182411c4a071415180630d523a9c071926f0b8208541608628842b39d40718e251cbe09d496240f584ea29a2005ce0d0006002c07a81c307ad03d635886af034e0f5c35683d10cae192c70a8e110a6e28b407a816d1c6e0d3c02480f906a604c20e1c04701ca477205ac0630429002e706800300160b043548e2b0d62021c160826d04e2073414e81c3003e0f5c07280d509524b4c6fc807d03621fac05a870f0ff61d3c35492bf0429098e068934e80173834131800a84d31c4405b426380060f5c1318047239d098e35882991bf60da46fe92a10d5629a413b8d8081eb1ac432b864b0d5a0d1c1e6816c80170f5c03392f5001502d67078493016e038c6fe408d81ca4b9a005c6b100061abc24581a70d620a643558dfb06d2384429b89d717aa29a40468d808007376c001800104d1000e005800301a238fc76c8a9d0c96194c2f186b10d5e1aac3548ed50d864d44685836902d2399451e829f034d000e325800b01a238fc35886570d5a000c1238347079e0f0c0b6400b80160004226400b816a096c07a84b70506389401e8e4100c6002c3a58e151d4a01f404382b504e2070c75183dd0b92098c6e680f7001e1b9c406879724ea3aa2131c0011ac602d404382b504c609c207ac6570c9612e41a7800b0ca6178c35482bd1c92374c76c8a9d01ea3b5215ec0b5010e0ad4136800b0006192c12584b90cae0d3c15e844f0c390af632586530bc61aac15e8e571c8e393c72985370b862e4215ec6550c96147435582bd17222e046c293791d9d0af629b8ee51b0a0af225cc00b016a021c15a827104c6000e32586530bc6000435586a91aae35ec6b58e27000635d2005c0b5010e0ad4138829f00021abc32b864b0caa0034245800b1be237ac6f38ded1a96377c6f78d7f04c611ac1a78dc10a3a0c8c2878b70801702d4357829f001a122c04382b504e2096c00086ab0c9619540058d631d4a3a9c25b8ea91d46098c23585371b9a14742878c98801701f4005800d016a021c15a826d04e609c414f828304b64b4c55784b904c612f47248dd31d7e3b4c6ce8ed5055e0c8c07b850f01ba186a25ec64b0cae0d3c969807d053e003404382b504e2070c1368273050612f407b85f90a6e187616e816c8bf33b6c7638e331b460f7401e846b01ba024c00793710e0512f6357848b0d561aa49b98dd51afa11ac5ea8ca107262dca25cc001097235ba131c029003e195c3258262897300046ab8d731aa6350c157803d08d60374228d2ef012502d605a800ba60a002c6f3444f8a6e4dcc1918e4e84d309a46b142c9937a0e344e942bd8bf22e92134c2471d0d02d615e80b524a209a41648ea505ab3a8c25e85371d510b2632586530bc60da41648e491d7e3b642e48c0a85930da435482d50c06304436182c885ab192c32985e31d9e3b9429b824b05a9098e131815085ab1aac1b4861d17e6395c2e38ee884d300043558d631ade35ec1b486031c4e2fd2131c247068d02d66ed8e3f001a0af405a92a30922098c7018e0d1c220da496986ad0d5e163c35586a90a6e09a45fd8bef101a15b43cb8e0b1c1e0f7425a841c84d31d5c396836905aa09a21ebc0011a9d0af60008d59048e397205ac0b505560aa472040b5816a397a131d2a3000237ec15e826307ae11366a582471bc90f5e24892d3016e1c3c3fd874f00020f5c6b18e411d46092c96585c71d550f5e190800102da389c1238e91078714dc74b426389224b4c05b870f0ff61d3c06382bb04c638b46ef426389224b4c05b870f0ff61d3c32b864b04c60d1c9348e411c92393c29b816c84c7124496980b70e1e1fec3a7870d101a1cb4000826306d20b5412382131aad0b5600481c902e64cf472442bd8d5a1ac41e782bb0d520924156d30b0c51098e00082471ac50006131800084f31fb438b4267a60e4ca41e1834a800300046ed426384ce2c2a0b8c0b70e16202c75a40f58d860c8c5d440b5855e38ea057c0e70355025694186fc801b12a471f400b836a06e46eb8dcb1be1000600080df1bfa4ab400080df012a002c057800d016a3a0a006c0af04ce025400080df01b20384005800d0d56194c32580f5056e4b8c0b88e151d4a3a8c30182331d5617642e18d0682e3099c04a800101be0364070800b001a03d415b92e3015e1aac1b48bf502e2187492f4171812a002c07a86ab0c86194c32586ad044e08bc11985b91dd217643538bf117e6) (q (ReplayFast.packedGroup 6 0x36562728546827703ec0be41358276005409a4411814e0a72203c407003210426c9c0e90159363e029848107c210226c5c64d0b71361e32d85bc9b0b159c2c34d8189be142a6bfc38b06dd35f6102831c9af70ffc2854d798d2214726bac691069135ce2b685869adf0dd40ff831e9ad70ba41c6832a9acf0dd435f4d6385ea0c6a6b0c375063135761ff85bc9ab31dd49038a6c9aaf1ed43ba4d538f6615b43ed85849a9f1674017453f8ace14fa6a5c07d01022e446a4c4d31a8f48ac3e44d43857e0eba687cd070609342e095850a9a1316742cd802e9a0f18dc34c4cdb89be151266bc64f0a89328633186be99331ebc1dd4c43825a0c72608c2c70c5530263958bfb823e06425f9c38307752f9e674873697cb0bac1b84bd980fa01ec0c74bad90021a625cbc4ab0c552e46269854086cf0afc1b346d38d121b4a5b9c6bd09112dc602980aa961705ac23183e123b1107e3808796812b0f74217841f00e7025403947198e321bfa564c55b03552abe02380aa953b0aec54bc4a90c5529a62728544945b06ec080817c928f030405f862c928b041c0be48c183760542409c5b50815203e272854f0a8900fe06e803f08e2024a406c17d030204242a245f98bf202d2405c5a30cbd200e2af86be8ff7033c31547f985720b923fbc68b0d951fce1be83168fe31e5420447ef826e157c0d347ed8c9a1a9a3f5c2f5062d1fa603481bf01a90f1e1e386be8fcb1a243f0c6d70d9d1f7e15d82e48f0b034c26242658aba1afa0e3c1c704ca1e140f447d7826604ec07e83168fab0f6420e4397837e01a41cb47d38f2a10321a1c343067e197a3e6c2eb06d51f0e14986be8f8300b420547b9858e18ba3d6c02904151eae09181ed005d1e8e3d183a88f53074410547a587560ea434487a3858e1b2a3d0c1bf05a91d76150875d04c91e7e2da840c8e871d0c31f479d81d2121405647998eaa0eea3cac3e507c6197a3c8c6d70f1f1a24365478d8ed61d823c2c7450eb11e0e06d803d04fa1e0a1a6c6e504250d161a286510699099e0dc826681e3018c078478380f64ae203bc07b00ed114603d84508f03018c937477f81024d0a3bec49d24e91dee03d939c80e7017c039421380c6084a049c07b0125025e03d809684cb01fc132416f80fa05ba0b9c07d02e5107e032841e811f01ec047441d80ca1072211c065084508660318218842f018c10b414980c20522225c0810895024603d80908edf200c3fb476990061f023adc8030edd1c9640187248e73203c39c46eb8ff61baa3a2c7fb0e891b8e40586e28eaf202c3d147558f1e1e323a8c78f0ef51d3e3c787688e7f1e3c39f47298f1e1ca23a5c7e10fbd1d263f087cc8e871f843e1473d8fc21ee2396c7e10f411cae3f0873c8e431fc43f4471f8fe21f9238ec7f10f551c5e3f8879e8de7204c37943df90260f7a38ac7830fad1c4e3ea87488e231fb43e946e7901a1b9a387c80d0e8518fe3fc863e8de71fcc31f43df8f220f7a007c6f3001d1bae375800e8dcf1b9c00746e38dc6003a210c06308411bb697586ec8e1b021c901470b810e47f2384c08723e51c1e33091f88dfb01548f8445b8112116a056c083015916e633185b88637199c18d431d8cce0c7222ec08908b911860448460844b01ac1124271810e09c2135c08704d509b6043826c84df021c13746d38d521b4a368c6a90da11b3635486cc8d971aa436546cf8d521b3a2a3c6ab0a8d152635585488a971aac2a545458d5615120a8c06902a1055e03481568157020c05540a9810602a20aac06902a9054e03481528b7f198c2df45bb8cc616ea2dec6630b79142e332850a8633199c18c431f8cce0c7a18bc667062d1a9e33086a682ff02140bf417d810a05f20c1c08503051536355854c811b110404646f180d646aa377c0011ae51ba60008d6e8c8700046b546218002359a30fc0011ab918760008d588aeb00046ab45718002354a25ec0011a9111360008d46889300046a143d38002352a1e5c0011ac50f0e0008d78872f0b1c96842d580d249da169c485098d068e37086be8343068c35e81a0857b0dec14a42ad9f3606247f0426784ce186c0a485750e3e08541cc42678ae615c49978398842b1f543c0416d855e018c0d8839724d21d3c3fd877c816f0f4c35b83ca811b000c32b864b011a372c133408d800602346ee8de5000602346ee82b90d520ecc25c80d10ca6192c05b824b0c5a0b5205bc0031bba0f0a046c0030572195c32586a902da0d2c0df83af011a0b74936408d857a000c0b6808d016e097415c86530c9608f412582ad0bb6385410a853705a508567278e691b4638cc77182a904f61714979408d8c96195c1a5808d000606fc94a40b79bb6000c15c86a9016e031c6fd8603266502de0018945057a03ac325865702da0d2c0df925d0572020406a84911bf238446fd8d8100c60aa429b86031c2a003410a8e0f1c1602dc23583dd0e2a112c223c7830f510b562ed86f0857b05b425c418590161caa0b6c24707ad03c6934825f23d101de15180db24d209dc3834003800603c425c8077017a0b540014077857a019c04286b10d5e1aac93e818501f601dc0d540f580f6036c13e803d011d03c6001844d1c1a0f5c11a82411c061ab435883d11b9603d432b864b069e02040b1825d0fd605b42238449265a06d40788dfd1bf2) (ReplayFast.packedGroup 6 0x692729c1c51ba70ac405a4a69a12a10b484b4a0d85864b72159c1b905664daa4bbc1af01ee05224bac061036e2f12497c4e712330fa432f4907832a04ea482c55308aa29a2480cc990d3522b60cb813a88db19b433886d7125e1f943c882c708da22b460588d1119a2d3431183a701aa303c30489b117ad22b62ac87488fd318245bc474997ae1824607446d8cda1fa4699892f0fca19c43c887e917560e9c4bb83830c6e18d43118d0d115a28fc0b4836d0eea1de43da87490a8224042ab8559199e11b465749018fca1e44163897112ea035436b86350a3e333c23689b1195d11b623684f4915b1f943c882c70c4625c44ba80d50dae156c2c784c11dc221a6657861115551fa64bb892f0fca1e4416383830dae19b433886370c161fa45d388ad11522e4c53186230c122de42ac8869074606f45b18901139a029c1bf81a6920305a43b8836c90d3156450647e98fd2155c2ac855b120e325a424c60919591fa649787910dae1fa4254858e8fd324bc28f87e5074e18dc1c1860b12ee1e4416386d70d5218d46e987e90026009c0418869127e24643048905091a0fb420686630d7e13d41bf87b1109233a473d47e98dae24bc3f28791058e25dc1d3851f0c161fa4729858f125e1f943c882c71202147c64b8ee1120d240630489009dc303540748dd89ca718245434c978c12325a6ecc37f034e2b2407d91bc920f24bc3f283830cda19c431b86351d0204646ec84f71aae241a6ecce531bb13a063048a049ca718d43d984f70c12046450247e98cd2163c26080d50fd2004400e891510ce24f48de851d239204cc42281691d01374e044846302d60084506c0d5136313042c74977925e1f943c882c70c260e0c36b86710c6e18cc2a78e271b2a203c0b181bd088212ac1b687770e4226c430586050c12096c4bb83a91152298c5bc8dc901a926c633889b118ae3b4c5d549b1925e1f942a78d95037a1b5c33483b51ba625de2c7892f0cd239842728d95101e147c28e892f0f2212ac3f282c70d5219a40808a2d067e1fa426080e91282197c33386bb159204dc00c845c928312ac1f4845c925f1b5c336866f0ce219a45c4892b125e33ac4a08cd90d9e1b2c1d283a70c460354677854f0cde1a4c3058a950c0e18246728c9d0982027c24783ff0a592506336866f19d619c45c48977074a0e9c497892b0dae19a43658623128125de33487e0928303546778609193a130467785330c162a5404f8b0b23bd241e3f28383120e25047698b93169a153c6ca816306d925063f28383187e153c6ca816306da2f1a483c7e50f220b1c1c1894111c6314c4738b630c460e9c06a8c57178e0dac1b6825f02c605a453c890713d925063f28791058e0e0c76983a3174e22b44548b4d0c460dac1b680d51756097c0b1816914c62734483c37f0136483a46ac8d5022e047450648d59362046458348af80d2054c01180d490d7032c00f826b00d621ac4578977120e250472988d49dbf1a1c3654edb89ba1a4432f4ed98dbe4792726c6350c6e393276ac55b0b1d3b4e345839f1c7d3b3e272851c9d8f0d8c7564ec3834e069402780ac9d7f16348ec4ebb85f2049c18e4eb786fe029c14c4eb5871a0eea758c6811d5b1b743534ea99d5238e2755c083010e081414d4ea98106021c16e8ea783ee0a5a752c1f7063d3a8e04191de9d3f046491e4e9186ea0c5a742c27d1f513a0e0a390529c57031c05c8089010638aa740c1191f9d18fe31f873d09e939f62b0848a91ff184447f4e7b82d20db273bc54f1cc121963ff876314d9216643288589ceb0474739d30f0609219630488649cdf07ec14b4e6d85d2045c1824e6986f2020c042920e9ccf4acc5364e6587260eb2731c7ff0ec625f2730c089010a152272fc5e50b7123fe30588fe9c87134c27b487f811202142a88e42906f20dc08c811710fd20de413811d106d396e33e921a9caf1d9c39e923c9ca7097c221912520960c8c87c4e4f89a60474726c4f71c930c14723c74f0f751fbe0418023002602143f781a09c87137c2a54e418106021c14d4e3f8db21b3a71ec5d10cbd38ce1bd8e329c7738ec459838b113d38ee1c2839311d5025624d80949c7325d430588689c6f0b7414c495b92b6181c4ba4e3383ee0a6a718cfdb03123e52716d2111029359e3338d669c57132c245453d8ace14f2713c089010a13942a54e258ce20bc41828e238f1a0caa70fc023018605423b7c76f1029385e1bb8da69c2b1af41ea4e138ace2312708c6330c7214420edc1d903b6197a6c9cd9306fe02aa371c063038a1b8a707c49f07ba17242114e0d8aa63652705c2af03724b82703c0db1ddd380e0e281e6883719cc363421981ee06bc030931525c2186c37386e5083608626fec04b23b937ee2f68c889bf32acc3078d309bef17ac2f38c849be301643e94def88d6119c7c14de9993246ca007c447001d0cbe83390690b8a411a193c3270c6e0cba6f3c055026d377636d86be9bb7041c8de4dd98f0e0eea6ebc27703924bda6eac059005d374e1d483ab058e373636b86ca9b97167c347865e9b930b841bb809f0531371e17a837d063137160de82bf0751370e28f84089b83039c0564dbfa40e1e226dcc5611b63029c0d54da985720eca40bc5870e96205a6d3c2dd07a9368e0fb83169b431b7435f4d9d8aae1afa6cdc66b2449))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc454879f11c20f2428781b7094201ac12486f51f0212142408ff31ffa408c04083dd00111bd623283c9036e09241218fd701b200cc035805d1fa6105c7e843c980d23f1a004c2a301be0174970806f25b649942118009041e186a1e3c3c9078d12ee37a84ba921f252428f892a91c31e7c033842d1df51e7e3cf8fde914f0714109479f80ce190c23f83ed00d2008400e80110a1210242069295026e3c043cf86b50d461b7c36b83130a5a4a9c2dc85e5049224544078d950a86120428e829d0cd21a343488985114e232634d897e914f1ffc40287730f661c7c43188a70c72165427c890e914f172c30a897090c7218c47088c912c6229c48ec25f2359245649e847f003a1424008813706260084206840900ce190c94a86a30a5a4a9c2dc85e50f3e1b5c1f68915123a3f944c552a780d246ae32c864d0a39245623f80670c860084008850908124a54351897f0a1219ac91289148f3f4d94351929488ff47f423f879f00ce12e477491998b1a46aa3cfc5091fb111fe033847f0a123c0c802842d200d11fe85a90b1002211fc0338069003a10b48cc8f030f3e4a9c2c786b70d4204dc29692a5062d4a9e03384b923561a84298447f80ce12e435a8505254e11fc8d59004a54f019c25c85050d6a46ac781447f8042004428284090aa60efc23f856109061af44548069003a10b4217900720a24564841915d0272143c29b879f062e2484952c65d0ca21472951cec108663aba950c01d00220dec1bf8130a3d70aa48f5529f84fa4b1220bc2a3038a09f420b525d8176004492e441788a2024c20b87030dca02d2471c0cb00ce007c139826b11c63bc413a8ef2a53b19c47a7d2fd2439238e13b827d1e6d233606580c9075e019c4b888cd130a238c12f838b1e9d4a6e01080110cca198c20652958a1249ba454c8a922294a3e9c9861ca1af0334035806700424b3c786c08d0dd122a64548429219922a645490d71e194a169119146a5074c3c5365281a18210b486151ab804200449378408a1af0004010801d00224314284840d081204dc09986632356163486b842d21993f967f2869a915322a44a4527f8ffe1d8c90e4fe58ffe3f363d984fc9e1b3c340348fe51f9949f606680bb098d3c360338f0ca4ef1a5437987fc9153160c4545025884e3daa454d025019a02ec26588a8a4eb16642dc49518bd617b44a8526f803a004409b813324d3199c8d5472d8e5a201a454c06711523de2932c2a300ba2f14938813f04254096454902524ca10a4383936524cf033405d84cb2185499606680bb0996432a2f0c763060d17762f0864d0bb940964548ee92049497e21491468f3f0084008879ea4bb06740545251a23e09dc8975245a0ee06247cc51138c7a18dc28848a9a22610cc4548707248a4d9486052459152444c917c069207a05647ef522b89ba35ee2ae8d7aa3e719ac3625113915240560338f2c9f37029c24748a98e0e25fc21588a89f070e2c922495787ba112a1dfc0c9003a46f21d8c0cb01920efc1d848f986220de41b2486590ca1a6a479cefb11db3bbc0c48f1a9153378c34d470780ce3e0c38386a511ea22a446e842d084a3d4c28491fc91bb1a9485848a980ce008400888a91eaa3e6c91148a980ce0084008842d084a255a450d2231ea91c1e4548f8311da1a0c29091f31142405447985870fb246dc88a88dd22261c1a46ec8f911ba489a8ccc0671eaa10ac7ae505380ce414a450c8a1202b405478350539e1e10ac78448eda0a646644768147114247ce1ad8ee523e523b64769053a4563e0a80ac4371e2f10b48674f0780ce3cd42158f2c9dcb19fc38349579f363d4a454c06b00d2414c352869d11520d2c32e851d12ad3a0e741842d08664052741c0671e12109478349578a5201a482986a500d622a41a283831dca3e0c290895711e623b447c88170f4d255e8a98067085a3d6a454d0530d4a3e0c4ab88a91d0610b42198069209e450c0ac850920093a0e4ab852120a61a9403488a11d0623b2454c9570a42414c49588a9028e1a9403480671e2d255e829922f004200442fa840d0d4a23d4033891512ae0fd47a9522f9f06414c2fa86a500420044206922311e904fe0a1813f24fd488e21684332285414e8298ead8d0a0d647565053a0a60d8c911522b80ce48448cb84371ee5488e7c1806722a64846216842b1ef9414e450921100d20d8c8295211828e23b43418ec6a41f047427e520387060d3a8fec069111a468e0338f269e030074008813306fa04da446cfd902b240da0b6c06900ce3bdc0358eff0196032400e801f076a0ddc1bc83bf04d605f47828f011df20c8c0b64841911a46ac4204f83a3463e0c352852100ce3ccc8cc90db219a10bc476814706b622828d1cf83222a444e00e80112332444c7f2519980d2410a7f2c1591fc944560338f32a2270d8409b510da332444c88685c3222946668d191970b8a46628d1c5c70b92468a8fcd1530b92458246ec8f9071a23728f9c0cb019201ac03483450d0a3ab41d751f1871a489c8f2c3b923af1d5440c4db986fe36e28e4c4cb1e61470e3b183049f2b3e5490051ab86fa4712892c5550d7d43e610290699b0e0c5a823c06b1fc316642ef4f9b8bea10327cac7bd0fb13e0e8ad8ee9819a02ec2654ee580d601a41cf83449dc7047491e4ee1a4460eea73dc10701fa) (ReplayFast.packedGroup 6 0xf1c2058599208e16e4343868f061e0ec41b283791e463ca4055817d064623b441443c78b824a6c0ac87070a0a01ac033805d1e463cc416984791dde3cbc88a83c709361df40db8f25263a2182383c5f92536019c0108011081a1024383843f0b32411c40e869f0a591c1e35185310df7163479845f980ce0f5a21fc06b00ce0b3c21f85c71e4510fe486811d0232210220ac5250a4210fc38342cf80ce3cd213cc7b30fb6162209fc8e3100d048637d86c4819721ac216800901e623840868067082a04fc7838eef0d4a092429785311e4a13c40718121090248ac797808107ba032c435842d00ce01ac79182a311c23c1c352800901e6010420b412180ce01ac79182a301760084008840b015a02ac2d285b504e6061c7908041038a07a43a087470e8a4a3413c875f04260484167832106020ed41b2413f882a21ac4708009092a10b405d806b00ce00840088f231e0e3bbc1248f2501c60a8c09f840b015a370c2d285b504e63c8402081c503d23ccc389850f103625d209fc42d00ce3c1c09f8041019504fe033842d1dde120479783dd010201ac7918f070d4a092479282a301c61254079805d0bf216d479081c50dce04fc3a682128bf30204033806b1e46092479282a3082f019c0358f2300ba17dc2e082430bf23c8220ac00910d6238401d842d00ce10542328f0704923c942168f0700ce01ac79180dd00ba0d361a680ca882b0084004886b11c200ec07980110816169403d842d00d6019c7918f070b6a09247908f25038a0a8c13e81e90e824a34371841501690d360e282a30dea105c3818143069917e60e285f88197090c790401f80fa01ec03f80cb0192019c00e801f108a3bb4779826b06fe05f2422c07d010202ec033801110c6364c23e8f1e878f435c06580c90176019c00e83c70d7e0b941bf829102fa23b4422490f8cc63b6247cc0671e56109c1248f3491c71d2c2c448e1801204348fe42d3819a02ec16948cd8bea149a3c1c27d038a0a8c3c1808f076a1c0c3a286e51c06084c180832106c9023e13e808e919323242198435232923268bf8437230522a621a8eae90d7002480a810d245d219e278852890c7032400e819902f9216e2c5885a90bb16dc40fc6590a15011634a872d0875002606680bb008a132c00444bd8a6214bc0b6c55d09ba142a004c00902da11fe03383119e563cc42128f2c84331e7c7b784251ef501160b680091152019c188885d1e5a019c7958067084e3cd402282491e490116033806910c63c4c2878efb084e3cd42c6847f094212f410c82a30d7e090c40f88e31c0e0112431c42500ce3cc2430c07b0546036c9ba485d82da468a42dc58d0d7d207e950925c903b01ac34685de897b0074008858b0aae156c09984bc8f3f10ac81244bd80ce3a0c785447f819a032403480670042007432a864b0d5612f496792530a3a143c22789208433019c00e80110cce199409b8d44808b0324033805d003a0f6423f837f06f6207c0be8efd1dd63be40e2804500f604fc10c447f90ba4a9c28f85bd10b60fd4430431182da0024454806b00d2019c7a18f3f1e2a3bfc7a0850f084a109c7a38f490b1616341888f012542090c28f925d049221744718f3c8623019c0358d550aea1afa0b6c06b02da425423f8039086a05b43cf881d0b161634188481f803a004409843118002032c02e801d0022007c7ef90b1219e382435286bf06224a84098925d0492061c47c8f99214e09ac190807721392076774879f88fe10cc0b690ca8deb09f4049447f801205b4860444d8b3216da0b6c16d085200247ee847f0b1a11342c184290002002445486f50a1e243c93746f580d240ea23fc42d08520024933444d885a10a4004927d21850f2612185bc82db10b421490c3001322a4010801108fe1e7c00484090a120f2437a8067004200442048509089a1414205929b019a02ec03580691dee3bfc8298f0f0a1e3c2c2e384c51b8614942c689290d7e411c2cc816d0d1e16e40ff836487930084008800908121424454879f019a02ec03483c9103a10b4263843f1f9520761e480110042002403384090a121e7c45480691dee10fe287892a879300440108009081616d423f86a500ce1024284844d0a0a13fc3cf929b1152033406580bb00d2147c28e84c50d1a1a44344843f06ca0f1c317881d0792259a40ec4a100d601a42168fcb1fe63fbc7fe9029036e071406f82a30b9220743c0443f80d200840088009081213fc28e86890d221a343348651019a02ec284851f098a102c2da847f0d4a1794282879f0196032400e831d07620dd41bd837d02fa3654317845b10d61a543ff877310c60f242168fe2879301ac0338eff0b923c42004c47f00d2008400e8011079214242068137062610fc2dc86a50a5a002432a864b0a3900261e48509003a004423f8f01026e0c4c010840d087e16e43529365252a1b7c36b8249103e0024065801f04e20a544668866801322a43cf84650792142400e801108fe04dc1898021081a10fc2dc86a526ca14b428691990492232421684a100d601a48208a691f3a42a40db848100120f7486948c9885a01ac034805d006603648208a69215242340db8416887f142432992a7252a1a8c29643c98f3e0f2421f86f5885e3f9a21fc0671df50f2623f88e107da179435283c9087e1c5c40288c88793)) (q (ReplayFast.packedGroup 6 0x142a545c4d7151543e62b0924ca1af016420650d385d21fd491f50a7823a346284ec6410c8a176284ace4909f9353e20c85eb0d32201438f85ca998b0ba433d86f292db165430a896c951f16fc2dc84031a9d2a365468a8f0c1e3312547c60b151b2a343038a8ea0a71a3c1a550358c0e40d2823c99f0c1e28ca7cdcf9b236540d6307899ea067181c305899aa063022c0c9502d9c923b8a654c35b0d4d2a8e33f86ca92330ba418143e787ce2462544c6090c162a22542c60b0c12292a541ca831546183c3068a8495472a8c3088ca89963193c2a34afd955a18446584a838c12181c3058a8294a329443088afca053047c68c4deb80a202aa64ac6090c0e32526e1c2cb052934667268dea994b0e346e14ca3994634643068ca4994718243038ca2a04b0fa42d150158c9a16da804c4a708b93f9691a84fa9faf15b49164b279fae2c9c3068afc93ff181c30489fe9faf18243038afa8837185420d47998f3220627e5c1fb05293f1e39c87869f370ba45734f9997ce10fa7c4c60712b13d2635486890cbd3d1e25384ca9e8329b418282e9168d3cf68ee825292a30ddc4a84b4b8d361ffc3b18a6d060a0ba45a54f2595e21a62791cc8307593c86920869a9e3f17b457a4f158bda27da579c463094e123a23fc089005e04c423f44cd8b0e133434a4a6994d22bca685c55d0802342a5d6c7750cd62eb2789c37712e13c4607d81309e0f322c3038c84925724ac69d4f01870a37a277fc6d510893bf61c68de89df7324469b85e91a613be606881509def00a4015827101a6118a6f6c0cf01a237b2777c1bd075d3bb60b18be49dd700ac00c81369dd3185467e4edf8c0e34c2755c66b1d5537763308ddc9db7139c0174eafa61a1a62755c11d24493a0e33b838d0d8d382e1f484629c0f1b5c76f4e038db21b2a6fdc5950cda49da6fbc38b18b2484c3e64df594da490462c4ded84e200b42314deb8d3237863ff8ddf8ec61ecc3cf4dd98c7a13da6e9c1df15ce1a6a6e1c6f7243936862748d9381f21472471c5f511c511362f7844c9adf1a9479348c185ba23026a2c6810bb1322630a8c889a73185468e4c878c2a332a641c61516592bc62f087fe955f13a432f44f589a62e4490a84f494d3181c5784a0d89d205346bc498b877a1ebc34b47d98f8a1f624c2c119244925fe32086be9253134449446f98df213f24b8c6611b41075e5f281d712f925b620c85ca92cf165430a860492c70e2c5f5495185ba0a7213cc11f04f248f24a4c7990f7524f62f885b89257181c69749298cde493a490c059091d245693f91b2921b081c2de48f9a0024034361900891db07ec2de4875801221d2471c1fb0b7d23860fd85b8918307ec14e486b9052315a431c60719c9218605f80bd04e200a40be48458cfe1b3a420c81b147d20a63038c4c903b0b7c14e481b8c0e28d2409c6071a351fde3038cc68f572cb430a8b368f3f48d427b47839652181c598477f8ab637623bec05910251dee0fe87aa80ef018c03b474780c6382a10cc4ad04311bd601e86f48e8b10bc3cf47418cca3b6a2f3c5e71bf51c4e24d877e8e1f15847cd470b837e2832383c38d244d1c0e08088c08df70d746b7462981b21dea20bc07d010237b46f5807f1bc24c446ef93851bea194c32584168c4f1aac0c1802b0302034423181bd000515fe1bd8eaa898b1b5490b44a182d6117426f847f87c2142a21fc07d00fe2f9220bc5c90bc625a220ac5f506c63b921e4c65b0bbd0f1e32e834a877f0e147ed43b180aa04e21a6c2d31a52183465742d38c12181c65542cf8cf219bc33a8d38843310b446441e9990e37dc64141e781ca2aba0dbc04923b5033626f85468197197c3ca80b18b4200ba047c1d30e1501ae1d787f7075101a61bd90f880bb072c112403b8c4e034c3144035809a4772010c5c91ba500462b081aa80130044470886b0012008401d842f085200d402e80b100d20324035801d207640cc822904305a61a94124824303663e2481a9031205a05f40c3878280bb10bc214803500d201ac02e903b2066411482182d3049212847c4903500f6036415193150e021c3c1219031038a09f4047811703cd00ee034806700223c4a010c011004200ea05dc7030e8a07a201dc06900ce3c4a010c86b002201a42169040803f1574285401180120564008800901e62384435810d00d6019c2fc80bb00760084065858d0b16353479588f91e464a9c1ec8043084e3c9416782a30d7e007c1e484168197004423f4021817614b433285570a16137c23f80cd00ce008479988f90a1e3c9449083bf1e3614dc797845b08fa3bbc70381b6807702ec01d852e8177019c35282cf084e3caa01dc10d019a02ec01d853109ba142c2ae84c508fd00ee2fc80cd0176019c33086a50d46148410c84c5254e207421f401191c20044065886b00760022187c4d309e900ee94d80f3019a02ec035806700ba05647918f3105a609247778f250076381c0db84c508ca0d320dbc06700d63c8c151807b0bf201742c1885b222a06dc250850f10c2186c38a8321064615fc79486c10761004606588e110d6002406680bb00d6019c0ac82cf0e0e10540088f231e62171c4b6895107fe131428f89290a1e4452008c1590022033405d80670df64722008c1590e0e105428285f92536032405d806b00ce008400e80110d7e) (q (ReplayFast.packedGroup 6 0x13dc90c9248a81b0e8c1d080d49b7f36fc9db540b9a7618246595409853a0a6c16c8270a80f159c913540580a6015c0d05403810a500604181a6a7ff020c044848ca7fb05341a553fb869208a41a753b1a74a4ec29fcc3ff0b6d4fde34782230bbd4fd607280aca7e7166c1fe85b6a7e34f142a553ef8b7e16e42cd8408a7db196c3268348a7d70de456453e98d1e177a9f3c0ed04ad4e8e20293a2a7cb137c27191bca7c716740f985b8a7c306ac0d380fb1bcd4f7e02b8136a7bb0bf48de53b9a77231829edc4e707d54c0e04291bd019200ba676c69126050b3e1678cec991b082464653d186fa06ac0d3812327a14f6617a8dcaa67b2234793444989ba4cf2059c61f0166112267ac41919e94f5e1ff848ea7ab12b48d253d387fa13842854aaf8d1a2aba9e8c085005d446635b81aa9d0b446474290e0a78b02249e24a57871a0e2c52b53cf87160db2947c61f00064a3c2b853cd870a2b329b8c64f0bbd05e60bc9370a57b1afc95e81a6899302f426453cb8376054a9e4c0590b6d02ce93680b304ee18729e3c1bd237917e62fc81a70356021493c80fb24c2015c00193c587c200ba9e1c4610b360f842de53c1857e09c2947d26d251d49e601680290d5646f493c80d1277f4b3c00153bd8a16147c327865d09c646c40e593bb86960d1c37bc1bf02a50c0e37b83028a6b1dcc3fa853506d932361be8c8c82eb05d40d24d6b8cee35aa9dccc17070a2ed29dbc38b0775478e276855526f2151c22e817923c5472e0bb8546991b472c9d593b698cf32343048c66a7431a3c9d2865ea71b4e349d053b782460c6259ec38b167904161a581050cbd4ed605f80bd075d467e8cb9211233d4ece21584371ea94ec63488aaea75f16e432d859b0b3a0c749d6c123005d4eae17b82f9005d4e8e1be83fd27454e9617d93a48f3b014c3ce451b8a36146432f53a9817e030431853a789ca4de29d2c2fd005d3c6678c850f1ee946ee33591ba824319ac09053a3825a4e729d0cbc907262d929cfc4b10b114e7675d831d05ee00ba9cdc12d063d4e6634884e905fa197a9cbc4d70ae648ea9cac0a71cf92d061c5838d16814e4e17f865ea7232ee41c98b54a71b0e341c58b4e9af3053c6bc5389992212c465a53878eb620529c1c68526f94e062ad8ddca6ff03f407f865ea6fb0bf41a3537b8ac212329bcc5550a894dde17582e916894dd607d81a6a6e7026c0d3477f81aa026c3bf537189da151a676c66d19d94dbe55b8393159d4db657f84b115e94dae1bf80a726c707ec14d536189d611729a5c02326954d7e34685daa6bb2d840a38c34a6b719ac3378cf2a6b319ac3388bb2a6af12ac949535584ae37f412853538bd234d2289c6750a254d4697186949acf1b7c6b3534fa6760c5a9a6c38d07714d2e009813725954d26116834aa68f0d7c1e75345a3ae1b1a9a1c7991d052a2e2698a8aa683130425f80d4a4071a3432f80b18b3e02c25bbc5a116ed144e3de91b709ae15cc28986c9027a480a99fc3f90a151c1e33a81470e0e2ebe5d78512a67b1a34065533b83da07f4017533989ce167c90a4d2b89ce372a625c60b18952a9e553860b1a552aae307860715551d5e3ab86fe955b183c3038aaca66f038c15392c4a1a719c486953359c8e13ea996c35526594cce0518010a52702249494d399a72348a998c2e9023a0c12997c8170d913ac61b18eb0a65b04b418c5277a4ee182c3038aa4a657159c2b68cd8a6531c1c9108918957f19d433b8abea6470fd4187531f877636fe6df8304a6371d8c3915319802e00a409b531789560f9c2315313805a13ba984c10d09f94a5626b8563252a4c22724c11d1c914c3e0d281a7261b013c09b530b85d2393a983c11d212946ee8dd8698a60b0b0436c86d09f2b04140aa45859f2a1612264c0d1099149fe93f91a8a607139c32f53018252082418e4d539aa647da97fc6a70d0614a297cc0530351480626b856324014bd62fa8ec6a05b047481652f3823a390a5bbc21d0bbd2a1654286110c122982542cb770c162972528ca8514a14bbe00b802d081114f6269853ca5d3333c3058a90a5cf158400c80a308062bca972c46309154b8e33586710cda2ea2970c15306894b7e2ce81ef0b794b760b592db89562a8a969c5df0bb208843164d2d9a5a0f3a966c4dd1e914b2e0428083035107762ce81dc9df305ac77c851c95e72bcc24652c787fe4b0e1f0845ca57f19ac73952bb9a7a182c55952b984521a9a434c8690c12182c54352b39a1a182c54d4afd9a76182c5584a8995122bf2957c60b14c54ab634782230b3217c42ed5237899e18f491b52aba556347a8f2ce83071a479291bd2370a154aae3058a9ea55317cc3534eb18be63ac2953c68701954a862fa8ee4a537045c18352958f921da4900528d87c2118293fc7690f912a8e36a8aa2a4fb34a42f68c8aa4ef34a43078aaa9e433c84183526f8bca16da932c1510a39411e3ff8763208e499430792679cda2982932ce6d173d29de3078a76a4bb0e343d3524f822e3292926c68f0b42197a920c04f01ce02a2917c55d245d48d68ee8258a45f028c200848ea45b0ba4739522580ae102a90bc59d03de16e2578c69903be2bc290ac68d0cbd47f610e85a103b9472620c8147209d2c968e48b2496eb18245ba51c98d1e032a8d1c55109be466602c911580aa) (ReplayFast.packedGroup 6 0x20c408b8fce906f0e2c1c6889c905b00cc2f28e3701120214654835b1e761ad436d86d50a92239c042893f11a226244a6856707164212019c5e51c6e031406180830046004c04280330fde068435b810d026e32a41d4887f1dfe1484195878d1166226449988db05e20e14536867d028e388a3c6c78d0186008c0a8889d117e23141c68f448f1b030c01181510f1a0da4437478d87160da44438f4511050cae06280c307523bfc439889f116e23ac1758a6d0f1a19dc1c9832b0a42051c46f436985d636fa04ac5e5085e2322019c0c7018a030c05c8033106e025429088ae812b21fc0448159208640fc81e853711e100ce009802302620224041808506d23bc415680c5010600947c08fd901b200cc1ad80950b82171c1128fd286d3004c01181310bca22341b4882c911b030c0118ead06c605444464369818a030c1b483a912f50da6043835b1e763fe41b4900091e310bc478497b92f6021c7ea4f439f1e41b40c48fd09e7703140618ee5075d3ce60438085022e3f3c7ea897b86d23f6a318c97b0c62179479c8ead13053ce64ad86310bca260c06280b90106021c65486b726c60b924b7c1891f2118c64ad85e50c6216644708e388c6302e4062863112f638dc172463192b625ec4b780c7018a030c04180870bca230447081fb0c9a0a6c31586b707521b34318896a92df020c04385e51c72230447081fb048e193414d86b70d4e031406183a9004a089445888e911b225bc1c290fa9deb49447db4ef1a48a3f7a4bdc95b1e7638e24b2c97b12ca3bc413a8ef492cb09dc13d8f388c6303140638631004a08947a185c712c93d160a3857320b13cee04180871cdd0f2632883c892cb0314063862f018a009411280891e8a021c79d8f4b0b86259279dcf3b0c063d2aa78c50908193dde3478f769c6f020c0438e3906ee38da7bbc2231e9b177c32d83469e6f33a4a264ef3852e49da4bdcef31e6e09f47a6495f92f6181c4af4f439eee17147a154ef805a00ac17f481f8aba0ffc40f8d5ca8c3518481b54ed89d61512486c405121953ae14d80e7015553a62ce81f31ab94d161c59345276d044617781110609539e6bb94df1db95396106824e9c5310b471454e38bc617daa70c6610cca14b2a6fc42d1d91537607080df1cfd4bf633892fd1231529623e80e92949536e0e294d9854602d2a6bcd770486357aa6ac481081d534e2428b70a9a30894127541b8ce2506aa67ca15023a26e26e1c68f069d0ee61c291ad0772096c6e148038cca0dfc40154cd867a197aa65c3a702a553269bf802ea98f043443247c1802e1f029d8d3b1005d32a63428ca8a98b1a2436754c385da0c12947c6b1052a4a3aa60c6a526c92ebe33a8baf0d9152fe35e8298a7eb011c9fa520da77e0f8400151f7a3ee1344906436b87260bc41b554afa95e3e4aa5ec0fb01fe151aa5dc55f0a1552e61a987eaa1f744f42e390faa96f199c18c86b10cbd2f0e3468b7728f200ba5afcc5517860e4c5af54b58d9e00ea160c2c104e152ce36c940d0d9d52c6195863d0a29258e61b896319e541d683a81891f2d52be0c49072a0fb062483e40bb807a09f405d86f486270dd418983d4a95b00a409854aba6fe04c207bc0f702dd52a61bc81a6a05740ac287901ea58711e496154a78b6a51f2a52c4a7098d0f4e31383d2a947181c64554a1817a034426352c3894e4b0aa4fc17d29330054a4c549d85e20db2a4dca5314da29baa4cc02b0815525e016802b05fe1e52a4ac479098d524e87e8323227952462cc85ef0b714f2e08093caa91f01248f6548d809204daa45c15702aa02f400a91dc927b166449e548980c2018c19645fd8386093a0e3c5fd038d521e2a78546a90b03e40aa5483837e055aa40c11d238551fe2a88d9495e32bc42df547d80b2082a3f6c36103fe51f418b86b70fda16e2a3ec65b0b7151ee08c84fca8f3167c2ef5477825a371a3b7c76f0d914f6633393d8a65b0bd49964fc3a2e244dc7e1870904ee44a2a3ac39d016d51be1ba946ea8e70dd40ff946ea8e30d4491c546f86a21faaa36c059278951ae2e485c522a938b633b8e2d244d4da602f9368883b126c1ee841ca8d3514c3c340cd8aa20332a33c6d928cb0de433288029caf395c536546387061b3a6f1cde3236951863529044a8bf19bc94141c78b4e071a821c1592085517633a8e2d0f4d516e0b1944ca3af475c9db545984221732a2bd1410b9244f2a2ac6930a5d514e3b9944ca8a3047c90e544f85d25052a26c2eb06d914462688510a89715544b8544988524622a23c77306d551166f1924aa887047c27e544182b23cd2a1fc65b0c9a0d2aa1ec2eb0de53cfe79f85c91ea950ee1788385065150e640f85bca6f7076c13848c186ee2302980c0a726f54b5e1be93009c1f1b7c76a46f581b61bd2422c6d51089099e2a78d9482f315540bc426180c2099a078c26101e1085e2e48e0f25ae085a16cc2e105b20352a1bc5570b1d50d636b94338a9e163a724cee305d63922a18c05723ea04ca422c67f0d960b1c422542f86fe4e02a16c1fb24e950ae02491dc9b470dec6d154298d0e18943665427953a1b42a12c11f14d9508e1bd86bea843015c204523f8cde48faa0fd249283b4824536541b99321a5aa0cc6d70d521afaa0bc2eb282b045c739541388aa1512a08c6d70d523672a07c4d30232)))) (q (q (ReplayFast.packedGroup 6 0x1549184b8b85462e2a240c05307c21204205529f81b64a7a1e2c3c1078a1afa1e3c64f078d22864509150aa3b04ac09280b0aa37056485682471e5154669db87af2465545e1c29504aa2b058c70655138eb60ca292ec2410b7d205e2b6881724b9544696d862aa087051c821550f86f24d1aa86c1472a0d542e0e682c0aa13436435290b4aa0f0e4c178945caa0b0bc472d5503843e088c31555018ab25062a7fc5991ab94c261f69308a9fb04346dc52b98d0216642f794912572177aa7dc663237d53e62ac858e925304644944d0583de3412a7bd1b50f5e4eda7e5c37705ba3f2a9f8c65d05f605f49f854f5823e0632a79cd1302d22912899d1231f7a09dc89954f19a6a185469d54d58aa6115c1fd848ca99712a4265475f8dca1d7c97654af837e0d0416a4a778c0e29da2e6c5950c2a1732a4acc2f023e27c2a40c68b068e532c1a554718b4209c2a23c509247d50b602b94f0a42b166490a51258d564492a11c20d0596094287dc14721f5506e02b850923ea04da9f2c5f51d594cb612787eb858608921aac3550fd52f9e0b4838524922f9ca4e415f86fa4cb2030c06100be057a731ce6324654ee62fd9446a71b067c2ed536387161e9a9a9d3e50341318e2188c62a68f0b8c1ea531b822e04744f252d1822e04744ea52cba032168c9028017026149c636e8375268d49ae34386238c461b2a928c545030549161be9380a47f015c775840ca443022c13b8e84a427005c014813298c711c42d58c62a39700a401692ef151e10323e9c0570fa52c262f98ca891d723ac08c81171611447e34386ce8f471e8c3674c21870a0e4c6104073885201ca20ec1a7009e0692039c07308393b6e07f8edaa23b342410285bca2330dec102939c8157013c05550fb822e056c98d921c9dd3182465a4b5796822d5a5dad38d17691f662c387d90a7507a60f48ee90bda17ac6924ee9a6a634ba682cd090b7533fe6828ee919fd43ae1c2941aa1cb24649108e82a10b0dec9d5831ca0f3100400f506d8d6a123a82cc37528de0154a38505186fe0692821c69b02b61c9c403503f8b3e1762811d0230cd6344a817d46f276935f61bd8d7c96670dec0fb94b886a30dd417a946f06a22ccc1e6502388da33e280cc02b003204c24d7c119023a26ba7d9cfb3023204744db4fb39426045c5864b039f5a282408b8b029f5b046408e89ac9f4b129c23e816a9ca7394c7d98fa504ea3eb27fcca43022e2cd27f5d051200e05647ac4fdf8ac633ca7eaccf92656344a7e8c6bd079d3f3e327865d06913e4612f8419223d3e3e6078a3f1662505c69d4f878dbe0de41e741bb837649aa7c2c11f248e13f27a5c37b05f2048c6be4f458cce508a79dc6a925d60eba621c37d18853ce61749481247d080e101812f06393b3601791b107f252ea72ac489091a1c1607480a8833f196c326834681fb1af4748831f01fa013c0cf80ab0aba04ca223c1fb127905be09a933c81bb1204946409186f20f42002c49701ba11ac29b816f0e6a1cc42238705089600140484e539ca6447413d90ea9ca709f413b90e49c7b1ad488c4e33837a06822f3c37528e107a60f485e7191d388e02993c49bdf129ca4a4dd59baa3b642654dd5898e15642654bed81de2fb2191c3a91c060eca109c323042536fe29984629a8f118c22e85530a8d30e634586cb0d6a1adc0d5817c97db0aec96847d5884a1f525e0c5570a151e6e3ca8dd48947128c2e4879b24e2394a5c5c5c70169128e2e483d90946108a5bfcd5928992d7e1bf87088bab175471e409b86fe026c0d54b5d932a183c46a4a7ba95e3f62538cb5f181a0e145d44a679746313c1c28c0694cb29945ae8393178129961c6838b168d29665af838d07162d2252bca5714b2299c1c98a7a94af295c532838514e11d76071875c968b017412c4b3da71a4ee2526cb5b07262efa4caca4d132a04744c64a4d822e046452649bb8aaa472a4c4cdef2031260e4c1902308de3e1a4c1c47108ce3e124bdcee71d921724728496b80a6198c332896a8273015c09c496b87c253524a6c1bd021524ce49985c50b8e3b32499ce550b8639120b8c2ab02e123c6a77865e91d7283c08e89b291cf047408c89ba91bf134c6a3853a91a30e2c1c68b44919310a486348bf81da50aa45bc38d167922ce5bf8be3070a30ba457cbed17160e1461c489f885a10947b7489d802e00b420648999ef210bc8c9488f89ba4852443c12d110d00ce4ad80331c7122361118256806723dc01985e50bd650b44b5488786fa157c965488383fe24f243dc4d3023213da439d1b3242646b2413c083010e38ca156c887104e21ec44784430112020c04282ad20f121be2ae83ff27fd21460ef893c906f156ca0c401b90fe006c04180270046004c0128133026e15549e848318112020c245482d8d6a1adca01478d8106021c35b829a8c6309ec13b8fea806700cc04180871c6638e2019c6310066260a195c159200100ce19580c3004620b40a880331c6e0314009808507521e3409888311dfe214441b8159205d214600980230262226446d8f3910a120c60428fce8f1b031471b80c3105a0ea4195802302a200cc0418013010a0684086813710fe3bfc290878d11b622cc4998385028e40ba195c023105a00cc71b80830026021441881a1021a0cac09b483190e6008c00980850262) (q (ReplayFast.packedGroup 6 0x17fc1db8391136e127c5158c23142a2bac4ef449faa3254bc4ea4391876e17fc291837b0a3e0c942868391093e14ec56c8d9b15a514eea0795191639127e587951915a10e4608b83691292493c1c783910d8a2f8445d8bdb0cd61a6495f8eaf0ffe1ff4403863d05de1ce43e391b70e4e064c0ad80db04c2186c8f9849f0a751b161c8838f249e045c1b48d191c9a235c5e88bf91c861ec43dd91b70e521d3c0b0815b022201c4130861b0d8a127c46f4949822e2f2458f83bb17f21e1c3d98e42876f17fc28f8523064a0dec35b8bb915b630b408f8d19185e1a243678383023e3464192894918f62fe47c28a6d07ea1d843b387631a0633a439587870f9a064c1db825b01160b2c7374949823e25247214c2f982e503c68a4c2d97920e0c3f2811717c6507c6604bc9822e2c7c5f0941f197d2c7e1dd87870f121d8c4008d0e95b72c3408c8b1f15b62b4c34486cf10f60e0c4a44b1f8b062c7c34486cf07062f24a078b1c963f503c58f4bc99792408c64c86989793390c0b487b10e7a33a44038d0706d92ee61bf837b136e0dec291837f0a3e0c945dc8a1713aa28547d9846d25052ee62c18bb91456275c8118fad25052ee65dc952f13bd2ee657590a718452bae9238e428bff147c291832506fe0dec1bb8aeb0bfe27944f790a7135117fe28f86b70bfe2f248148c27185e2ee408b86890d9e0bac0b48a6d0706365a2ffc51f15be2bb456e8acf09a61a24367816910f60e0c3d887c519d215041b785ff16612f2628f85230d6e31046168c2318c22f2472186890d9e05a43d883831e6d2bae1bb837b06fe350c7188adf15ba2bac6cdc1191b3538c66a18e31188230b4a078bc89c63350c3358117250634645dc4d4393ce27944f78eab1351308ea678119022e2c3a55ac38d07162ad25dad3cd15b52eb608b836896cb350c14b47198e32024a5aac385293927461c5838513a12c1661183f1183526be7f394412089269e4a2920b02f924361fa8f8490471a4c2984499975a54d2192d54b06490efe3038c0e864b0ddc35e86b7064a553c6ca4325921a0dfc1bd8377064a269c1df8499070a0e2c4e888b3023e34645da8b6f1f0a0fb41fa88e314c912661bb837b06fe243419283bf134e139435e83bb0f0e1dcca9d944c877f269c1bb837b06fe243419283ab077e2b341c589a52aa22af21dfc9a706ee0dec1bf890d064a0e146f489a706ee0dec1bf890d064a0eac24c8b11026a239c1df4499934e0ddc1bd837f121a0c941c283ab026a126429189b916aa2c3a24cc37b06fe243409a89a706ee0c941c283ab09322c144d78fda89330dec1bf890d026a269c1398377064a0e141d586bd2a6e0efc24c9039070a0bc40ac93b71e521e1c0e187731c624f3a24cc3bf0cee0e144128823276e4d1481c951b0f16050c851874b093216224d3c37706f60dfc48683250756269c5768ab713522b741c9955096ab0d9408c9000934f0ddc1bd837f121a0c9427286bd134e0ddc5aa8b650d0655225aac6bd1b2a058c1bd837f121a0ddc1928b55185e27c45e5c11d283a53d25aac37f06ee4b043ba9207263629b259dc5f511c1269e4d389bf20522d524d3c6710d324a0c3ff94950ee654ec96043258d7a54dc1928bcb167619dc5dc8acf13a6047c1748135282a48745e487670a462edc5df953f1fb21a947f3432587560c945a88adb134e2b4455a838d2aa304d408c8fda96a30eac09a92d11fb20d94352955116a230045e99555a43a3f9caa9d53f0ecd55469688fdb071a2d32a9fc7270e96058421b8588864b0eac2918365064a2ad459f8b4f2a5f4b4468c4325864a2b6c77e8ad8864b04d417492d11f924004192838d2a5e305a76fcedf1a792b565d0860717552436290837f0d7a54fc4864a6794ce2b52486c37b06ee0d941bb86b7121a51fcaa7c6890d9e3e3e0de87a2921b0ddc1bf890d06f60eac8568a650c0e34ec69e866b1f1d55361199311052d552e35e837f2a7f1a44a9f490d8d7a0dfca9b84e50a3a1af466d837706fe24342849537080a0dec290869106ca4b1c06091dd2679084e15181c50ebe084a486c4e506fe0dec35e850b2a92193448655498d7a0dfca9f490d921a52f4098494192821512aa3c3ed1f0955161c58810aa8706f44a255418d1254fea9b8eceaa7b28d45948cc7205234baa9bca2d1b29299ea9b8b2a94cb2994533553b82c6151aa9cc4e528fe1a24516851caa6f5464571553587165132a99c6510c92195c32e937a9e2b3c5451a55318cb6194432b865d03b64c4416085daaa5f39cc56d552da4a2152aa95c107030554a61c99226aa4f10141a645cd8ce617326ebc2a31bad084e1578212913f10ac44f488f8cca223aa76c45729d9478e01491e2aa4b221c3f753718cb24dc24abc49b12ad548e07794ca8fab12543ea503f8d1a40fa101c37b04054cfe07787dea513157499f40b3a51202caa90c54f282551e63469478a6cf12ac9b342cf8d260b3a4d8c559136149ae36b926a99b7154466d47ed8bea1fb2a69c6a90c96194c2ef803aa81303a4a6944498cca11229dec55727794a9e35492a6a75f0df49d7410585fa041299bc3772811126624c9336aa3f19bc6a742178562085a8f1c01523c517e635885f8a60b0e8498242cf8cd60b3a926c2fb249926c636f89b098db31b463e856d18ed2d165a28256a463) (ReplayFast.packedGroup 6 0x1f14395873d17222fec27d844101160fb42468b04806f0c941bb837f0712001c01b8c4113ce2ef42908c270e5230f44868c188e5300dc192837706fe001c6208521184e2ef44f38389055b551c4714037800e0ddc62e8377006e1484615403784e60ddc1bd837f07120ab42868acf1c861eec3d987290fb64c2c97987bb0e7e1d3c08e8a6d060e00dc4e943b79c8e390a1c4c37b076e1484192838915ae2c6c465d40f16190ede1bd8007166905c61bd8007076e2cd41bb8007076e05c462e488b8ec632fa0b8c88b000e0c941db81710d1a304c53687670ec61cac3c3818d02d24edc68a8a6d0ec61e1c35b8c989117045c0b845a9822e507a1dbc5a902e2222c1db941f02e2045c1db488b876e05c42d4839106ee2f1c08b8bfd0a422f7c6a58e430f761ecc3aa87290e7e1d3c3ed83bb077a056c0c98111243a161c15280db04c10ede1bd8ad702e20c941bd8377111614841db488b86f605c42d486b7161214840b48771281e2af23b8c3850ee22d522d4c6b702e20e44192837f06f62c242f984470a4204d458185a910ea2b4c58c8aef15820e147f383bb2a7e1e2a43ac87517de2f34aaa8b4290eb0bac53687630f0e1c6443a890d0c6e2d9a43acb8f10030e141dd471985d62dec31bc385263d16a61bd8377177a2b7c60c8719121a309a0b8c007064a0dfc1bd83770d6e05c44eb8a2b13ce26b41758b09138a14841c28b03263d05c61bf800714861adc584817088d327549db8a1682e30dec1bf89b706ee0dec1bf800702e211a44ef89cf05d60e147fc931e88d30ddc1bd837f000e05c42908469137a4c2c4ea446985d6393c4e183851f664c7a1b6ca0b055b0474575417193a626a44f782eb1352393c29089e4800f0db40b88469000e0ab443285eb0bda16a431b4719888e30f231bc37718a516a61bb844718990db635b837f064a0ab4234800706da29b43b187870e9e20243b3872b246606341dd9283070619a436794f286db11a4156800714da1d3c404876302e20dfc35b923325061a6c925866906da32fc51e436d86fe30ba0b8c469000e0ab4192837f0d6e05c4733836d14da1d8c3c389c107761a441c1838b0d9e27ea1b6ca6d0ec61e1c3b3872b0d6e0eec9db924907062d9c5e58c7c82e30c941bb837f06da001c15689e302e230621b6c39106ee306c234800705d60ab4192836d0c6e05a42d4463787220dfc4f945a9a04639ca1b6c469055a001c536876119d20bac1b683832a6a0e4435b94c5190111ce37a92b725d9001e1c8800717f906c63a5803782c2056c0c681930b12038401b897708e61c62003c377178e0c941bf8469055a1adc00389d7163e0e0c2d48e730cd219ac0d845a98c6e0ba434c89bd100e1a443a58d8503631b3c4f0400788d20ab400383bd1d5e1e1c31b91c2800f2c7c1c186b71002001c79286690cd61b3c60a4007963e0a942d488750d3218dc18287670e561d2c0c6819317b2161c2c481b1092e11cc94f8007017521d63ff88070e721d8c3a581932986162423980ba90032c7c15282730d363c843ff88070e721d2c0c681930b0e16240d8803d01b6125c23988cb08a11f8e45b8bd28c6b076c14b446997720e241c8832506f60ddc15686b708d22b8458c8be724922b0c39586910f160eec9db83830d9e2c8a234c389055a05c41bd8325163505c60b492490e761cdc39f88010e4a1f1467487e30d321a6c03081610b0e162431a8637086e03842b485650a820db41b8808108d205c2156c37b06fe0ab47d9438986fe0dec4db42ad87220c941bd837f07122f24587810d0d260ddc35e86b1055a21d45618ab915822b1455b8c2d0bda2b343448be090eb1ac435e837706f60dfc19283910d2604345878bc907120ab426e8afb198229a426e90790d7a142c1fc869110ea1aec3588b310c0e2b8c533888b274a2f843a085eb11be2c9257dc37706f62f241c483910d260c941bf86bd021a1ac458782ad164d2aee3048afa899341f47cf42ad90ea137428593d32456101426482ad1a0513265618ab915822aec1b289a5096205a483990b509920602681c4dd274a1d0468488df198335e40c0438986ee0dfc1c4837b15b91ebe1c587ae992f325c6674cbf8f0e3266a3183ba98c316642de4c2f888e3c52616c5672a892f8635b8a2fa8c62402500d46907750e265e4837f04e628bc08b8a0107123c54480438987123c5434d438987120e1c3ff880710121dcc393874b0eaa10fc03085890b0e2f841de4a01823a28bc08b8bc904e6280433686991d5e1ffc40487730eaa10fc1dd8387071219b434c88070e4e01843a585890b0e2f860718497258928061bf810d17c248ac2238a010c1228e25f0c37f088e283a5e5c6910d9d28be1bf8391022e28ba5e4c37f1772045c4ee4bb986f62b5a5b2c5910b792c3e1bb837b06fe2c3c56786b716ca37a477e8383298a27825b2c37706f60dfc5878acf06421adc08b8de91dfa0e0ca628bb4959f274c08b8ace961f0ddc1bd837f1e022b764f6811715d12b6e04182968f5f0eec3d78c5895a3079c14b4a1586ee4bec5b249f18c122bfa473c8e7142e045c58849d1804604c24dfc60917ad25260ef927491bf196c32c814d02151b160b48bca8bff07ec1a642c9893e0b2229dc1eb03f200ba24fc9d113e20e4c4df43b795be503c56e4391864a0dfc1bd85230a3e))) (q (ReplayFast.packedGroup 6 0x52640044a7daa2e46b453e825f18e13aae36c8b189d4b52d43664e8189ba31da737d079005d399e16b82df01a9391e05f82c51e7911bea5087a288d70cf4127446788de391c23584671f69391e8a284711f7111be7dd915908de451a718c6a928cd388e71c8c2c9c2318ac3684de9a78e1f82311c6890c45371e8de94a891e323c422e4da788a60ab26cdd4fd2439365e55188452a22336a6c0d49708151f761d287dc9aaf0e1477095048c6f0bac31b4d4397c20d2a224c52f097a1374a3c840117c211240a6810b069e058c1c18a00961f0dfc5874d399c7a1e8c71986ce84a3095468782509a2b0954128804d1a1f03ac8ee4d09a7960692683c65927ed341676a80d501d22b22681c1bd034933ee068862a9117484c18e40098012222a3ecc0090fb11d76004875c90eb002443a4cf7801248c20e3c009038d14ee004853a99db0024a8e4cd780124fc2660c009223132ee00490849933002488e4c8d8012472a63ec0091db502c600480b098ef00249014c7580124ad2622c0091c451e6e004879a98870024a364bed80122fb2620c0091d9930f600493a0987700246844c2f801252ca5e1c00917850b6600482d8985b0024a06444980121122614c009275d309e00493c4983700249de4c1980124f4260bc00919192ffe00493aa97f300249d14bef80124d025f1c00927392f8600493a48eff00243bf4bdd80124cea5e9c009254d2a3e0048a8e88ff002423f40cb8012032a3bdc0090ef5035600480d4805f00240174bcd801246c25e5c0a505352f26a4393610a912f1e66b8dcc977f13943f289bb0f492ef653f8bb98c16322a591c6d516452e561bc86a928952dc6406854896cf528476a4b558ee6516c0d24b5180121a1c93594b2969f077c4a84b2584e20b0415f86cc90f705a443d8d5729392c8e354926896330d741ba8da6961f029c14d4b0580524c4a581c37707a92bee632860d19092bbe07382e495c71a342974ae180124d3a56fc52d0d1236543818ece959f48a42c44acd8012341201fc50f007d2b0e004812927592ae6077929891eb03e40a94009801223d255bc55b1acd2ab6102829c954f15646b34a698dbe0de41ea4a67823a4a0a507ca0f0639296e0968c430cba52ea524c429219528f62a88d80945718ac365445b8a66116a50bc8370a61283e32e850a941707dc62149fb85d240b24f9d17d2212171c8b949e98daa200a208c37f0821279e096837d2976279632e831893c743bc86f85c921e5278602b92f882ff137c0bf49d98ed2384210cc2191ef651248ca49d5845a538a44fc2bf2a65086610c889f1ee9274e75780df02c12706a418efe90bb0ffc2ae885c803b00ac00e82110ef652e24dec561091d06267ce81891fc526b69888294932349f469d497784ea3e824a2c0370539237e7e0918f08de45fa469c0c3075d222e8d8850a90eb33b49d847d98d561f623eec6d728511f6632f875d89da1d723e2c55b20a11d76275802e8eb73a0451f4729876204e42de47258bea32a238dc48716e11c667fc8c1318ba2cd41b48d3e8c6302f405f806b0da1186e6028c4d1f0634c20e4c1c90eb9176ea0c852e8acb3c647be432b86563d4227dc37b1d49127e69c8d1e811f023c9368346883f12ac22e403f8faa107c01f4469817a034426542c98592127c4f044518ace158c63a42658cca0992222d1b323723a0a033c067009253221dbc3410fd50e4653e8a5b149243ec4c84389a2c651ac880436d8c623e02192c1bf02a103264a2952b0192154ca7693aa855b03bc2654261a9e234fa108c3531b8d071e32e84e109c64cec62141b18ca2196c2ed4171814e2bca0b2caad154d046e1bf8a4281b71a2c3f0403d874a50a201bc11b06fe001c5218391000e0c9408d8389006e2ffc08b941f19f500de01b8007064a046c1c4803d01b60bac08b85a9263e0e145ca40db807a00dc003832502360e2434886b7022e16a453683690ec632fc68a403d864a046c0038bf9006e0e2428686b704e605c431e82e905da0bbc5a78691022e071c183803d03621e2a01ec117038e0c1c46988d707760ef41c182a504221f6c3ee87390e4a06340c9815b02ca036c01e89770c36098438d87d9088a1b9a108cd850d9e305a0d8c7270e5606c20e3c7670ec61d2c65f8d85182d05c608b88d3060a4c7c3b387630e4e1cac3a58787031a064c1de816501b60a945e8939f0b0e05842b2806f08a1046e01b838907220dfc1bd83770a420ab408d86830d6e04d408b8fd906b605c42d48b3f249e48744458be282e3503c97987b3197e2d4208dc2ad06da0dfc35b837b02e214843418037071209cc09a83b705d2393c50789d50cf60e1423483bb263e0c0c3b987890f16046c8d6875b0e9650ec2c38211038e14d21dbca131c9e0bac4de92d1076d11a63c38cbf08d10ab601b832506fe0dec2908389055a275c1758a09026a047498f8fd9070a0d6c4e242ad86f60dfc290803707120c941568bdb026a2c0c38c83b786b63f62156c37b06fe148409a8389023e00dc1c883251fb20d6c3528875055a2fda1b6c32507220dfc1bd852107120db45118cbb17de31dc48682ad19ed0db6290836d13b22f7408f81351fb20d6c9bb83b706090db62d4836c806f0e240038391064a0dfc1bb86bd006e2efc61d89e9188a05a42908c29284a047c26987610ece) (q (ReplayFast.packedGroup 6 0x742f2839f088e07ec47085bf2362196432d83ff11f2155c36b91732506250440181811f5a1424085439f8242470c47c8af1073e16ca578c12111f21b5c98591b88b6700749568af10242155c0f7803304022f3434586a90cc617949f99419256e2f841c081250b66142a8e1c01d255a397c57881210bca23e4941839f070649bc2ab933b0cc600cc90b85b90b7e46c4a0c9229179a196c7d68381024a042c0b186990ffe1dcca268c0b0bd62f3a47cc8f928a916ce33185b32385250632c89411b994ad61bf8ca0a55b23e494fc6930a594a0e36b91b8a4df11b40905247a6fe04ca6c5c05100aa06aa47cc01d02421aa49568d8b11f22bc499d4d8b89ba198c01985991b1540be4f88b3091f3007447c92ad205e480e1ff8c6b98d621264248d32a3731a2c752502f803a4ab409083010d1640bc0fd886902da21748dc9100a05f4a7c00e4fad866e0d0468a4d8ba49a49bc1fe924691f3007433181210d5216649cc85e5044651e495a4121824223e400e85e515e24bcc99d4af186a607fc6b1850903fe4a7a090c8f9003a04841ff8af118d717ac97c4af1824223e49858d331b160072090d02f11f2007457885eb191631cc64886151f5a048463f85730aae31e451e94bd24052bc6817935b261623e400e85e51a662bc451d884910bb157c2f2885d0b7e0494635502f91f2007481785eb0cda322c94183ff25d94be69768c8aa50723e426e801d0bca2bc44fb94bb021a4a0c5e7502fa61623e400e8d331b164c2c69b866b11f2137400e85e515e228eca5d810d2506302a578c11715e1362e1ff884891f300742f288f906a60bd4a3981ff1666358c3f985b91b16474402b813301f24fb41a5902f043e0b9491a48f9803a23e497c933b965a17ac57a53138c16294a47cd0a7261600ec18092ad19a6333c6438cb91f5a330c8dd838311f230ac1c58bde91f30d5c7c381351f6623e2985c01d25f31794979c68f04463f828ffc55b23fd4bb63048c64a3ff1b7c8ff52d18eba151295fc1ff29714ab600e92d1255a4bb42f58c8b15ea2ccc95f52ed965a2ccc93e52d1803a4b4400e92ad0bca16fc1f692ed0bd619b434c87ff0f66483c63452eda14e332a968c1fb2583429c97452bf8c1629fa956c6630bca166411192ad28f2534c9cc92b4a56f08040f7802ea56b00cc2f2893d242e080401752a7897e163a94fc5e50b7d4a662cd859d0fe949f6699860b1551492e7748d3c9cbf166472f52478b3210147c15233928e532a918c7f5198148a600a8405240746c4635c5e527e6198c01985b70cb2194c3268c6aa3e70494a5d51cb987616da8e1c4ff0cbd46e607c813100aa46c28dacdeb053146c601985e50b7e16e48d6c405187526d64ca860b1369463e1fd85b6951f16fc1fd8a8ea2fb48149bf51738d160e9c367514789a250f2550c60b154144769029398a233076c14a51098a9e1afa056c0150159440626e851ca1e74b2ca55441d883a02b4a5450a3947a527c066454b89be1544a9680fb0a953896712834aa10b199435584df0cbd4146024850a9f0719945e68c3c9cc700dc14d4e2585ea0cdc0a980f906311fd609787f499ef196428e4cc9824e02c2635ccf70a152be62f68c9094ef2be42f68b2a94eb31ac2f68cc894cf29dc53a48118c0e333a30dc5731f05007600e84598bda3c1a108c60719dd007634981e908b2084400e86930a3e4114a9e401d88b2084400e851f1652331c08e861b1a6219ac3bdca671809186e2369283180911664088e6308b23b4c69844599cc63394347866f08b228d401985e504460d5c602941716520bd4712861b0ef63402731cce50d1e084462691b510121d541dd83830fc231346728d3129ee30123fac127005d1dee355937127b11bde5959417180d186e2b984d7068e0d2c1c1813d175d116634981e908b2339433785e504460074594861b1a02135c8da8c050ffe0bac3fa859127d1186e108868f0bca1f849b88383180a46d4a4387ff0933058ca2944599a623394337821100661794111801d165212641bc83570dbe0f3c1ea8c0507060e6c1ce82e305d6035422c8d0109ae15cc3b7859127ed126600e8b2904463394108855b0bca46d43fe861b1a024dc424c461ba36e34c42b9861a893331346988c052a76126222cc55b26e211262a295211c1e116480442119a364114224401d8d1e0df417a80330bca084400e83532972088c3bd8347069651e437b44498892204634981e88893088c59490510bca11241ab8ed31a62301433582eb14ce4afc4088e63198e043467281df09ba3454a5d444984461a3c828869300661794626945528f2421469886a9214e331c33284dd069a342c61e8ced08923012842d51918092046347856d024220443098383271941f6092802e989704940044a75989629d2828d051103628ca828cc051a36411459482eb190a045caa98304a08b2ccc93b4e2585ea179c712900181f20d2a7e0c2dd24ed3ee608293ba9f5b15b40904e2597ba51ba273c4e718ed2d5617881471cb638943b6810d16a931be63685670ae631ba0e3c887038d3cde1bf8f19814e15840d34ecd872633a47664f15828e5172766cecd29393b6e0a385731c593b360b180cc98430b742fe8950976f1b7c0484b5386ba13ea45bc5591e891f8e3f18b530fc630845db47e38fc60e1445b8b6e98e3) (ReplayFast.packedGroup 6 0x4d3c1248ea7057a080c0588bbe81932b0c96b869306f6199c06495010a5d032696b837b03ee3aec59981551586209c2238693000e0324753831d021a21ac9378ad481932ccc1d5855d104e07dc1bd866709f6368c469812f0cba195c66480c904ca0fe4a7686e11d7e027c42d84890382114c949822105ae2f4a753c65d061248a25e9cda303ee093c0e191dd1d4e02fca99454b8a961174068813b01992efe32f8bbf0bc514aea80852a97971974755948685830b042ee45eb97a64b5c0fb837b0cce2b0c41385eb09f6368ca988bcb161e00643eb45eb86f6199c34985eb2a0214c22f5c447253e1a4c783800706f607dc9a7844728f24be44138bcb063a4cec2f5853126820a6c052930aa68309c405f82d7285626b299dc1f708224c0416b938f0bb94c2e1bd866726812f2e1bd86672a622f2c5ff52f986f6199c20680a500ae0a6ca98831c97a74b5c1bd81f7088e1a4c7838667000e2b0c4138bd309f6368c09786572a622ffc12882bd07f208c499d852f207e548c10c4bd3904e15741bd81f71d764d3c97c86870a06283c09780b10bbd140e1bd8ebb0cce0fe42008bff17a6140c65d52f9a69e209c2ae837b03ee111c3498f071d76199c003930b141e04bc18480b126b6137497c8c76a6b714bc9a0d3410bb94d3e0fb9311045e0af29a0c94723ba0f0c99dc85b04314c2e41381f707f210042848cbaa5f3534c9af52ed83860a72851c0d121452b0e56192d7910649da956c65d09c613845ee831aa507317c6799517182949be480838d208633ca469c37d2735031606288d29c4f1aac71384e518ed313e4808c4e9a570bd4347835304460d2c333814d1a562f72932c1fd00ae0c7a916c65d24534a2466452038dae137ca438f8f0fc147ce3fa8bdd063d332617b87f520f22ffa379c14729611b9e22992d28b2f1a1c354859706ba199c8f78d610cbe07f4664459786ba0dd432e84e309c22b82196c55b27d603eca5442d39a52331c1698b28821f098c93240b5821e1dac0a38e5b065a071415780b50e9a1b9c2cb84d90de5470e93b834d0ce253f491651bb85ba21a252dc6b7052908263048c2483eb04b452d94bb041207d28dacd291a4a34c4222c615088946ce36b8ed48f571eac59851b1828e35aa6e0c28f1b8141be36c8265069940c6435884115aa19c47e981190fef1fdc6674fd38d323abc3ff82cb0e7240c414e4fcd993e18246864e81888e21a272fd42707a131ae254832298231f946088790970b32743048cee96330ba45a64ac3888e0d3201fd0b7216a3e4c85790b1007e40da538c1bf0d9d26b64d6825294b32964538496f9fa625bc8374a618cda2e1252fc65923e630ea445c12903fa07b4445412986fa1fcc18f812917fd222e1be8ac317fe0c6237cc6f914be181c53046f98c16183c5cf45eb85ee222a003c693006617940038c6b03d217ac58c86711d024f8c47091d10cb6166c1f68d7d021a1fd437c8c688bd7001c34981e918d6007401985e50bd62e9c72f93e311c2474432d859b07da35f48d9810d0fea1ffc7e68cca9e7330a42dc865b25ad2e163378671170931ae00385e518d63ce478391b103f6480c2df51b19e722ef242ec3ff10b93ce600385eb0bda349463585e51cbe07ec2df83ff109131ae0038e811e724cec63480071e0e07ec2f285bf07da46c44fb8b19122a04346dc8c6aa3632c647d6c2e91f5925062a78940a35f46d414a4f399d02001c2f285ed0bd6349459681fb0b7e0fb479c4fad823e425279cc01d174e19c466586990ffe1ecc9074e81977a397e2f5800724f9346e4ce860b147125063268940963300745b540079d02111c0038f0683eb07d45e640079d02111c74080071a3617b400e8ba11632313428f8ce523661ff43b5951718092d5672f8ba0963300745d0846d0aae0ddc36f82dd16322ca4a278a35176e0e0c28f8ce516aa301222ccb3114a62ba422c8ad69d9b34a45d08aa5180a1164626446d88da4d62755d5430fc13a0643485e5000e49dc73ac59927f1346e68d84470bca346c0038e738b324fe44344deb87fa0bdc3fa4d1b8bda00745d08d1b24ee37ac6268e5f9e0230126f5c5ed003a2e8433880071bd634c47558b290db21aa4a278803146937ae2f6801d174246cc3fe8c05236e0e4ca038ecd1a012efe9c2800296df199474047458386094a04ac0950e8a3da42188f7095f34ecc7ac842f22a12bc60748dea8ef719c4a274007800e111c3bd4a778cc6540253acde902ee1e8a4c8c1351f0123e63f289b118591dee3bd81df000e00748d788739f364abc5d5477b9cbe001a2d9c30f163504862a7952c800f00743498f070bda26446638ba1000e31348d987ff10121dcc3aa927705a62ca41bd81f70b65001e0908f070bda00745d08cc7000e339493b8eab1e722ca222cc25f10e5001e0908f070bda007493b8007198e2e8422c81f71d5646cc3ff88090ee61d546268ba10b670ee46024459974219c43bd8b2885a70ba433890291ce628d40868db905a50e7e36b8bbe82430e7c22c812124ee00745d081f723661ff43b5801d174219ac2f28c0505e20e4c8dd83290c2608340d891ef1e023132090c12114ea29dc2d9801d02162e8a2d9c01d0bda2dbc085c67102150486335801d08b204821cfcaf91a6104865948ba1198e042e1748e74803b4ab4090868b0d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145437c89150b2a1a54402871f0832173c10780631a9e185c3fe87bd0ed61c5c57488e514f233140a386f31f36078450d84db09b2145c37583ed07fe1d1c8d284b31849245641483908df3182c539463183ea20a20bac9b30d2625d41b286f9122a165405a82b30abe206c53080070d2a1ff43b588050e3e1c5c3ff8763123a1064a8f85cf0c26185410693131232487450d81df021a0fb41ff843b0a5e01b40ba9283049e524c36b86310ff1247653080070d2a1ffc3b98a95123a2faa4d9c0b524ed25d637c80b5056607d43038ecc922b1be405a82b31036298448a8969000e1a543fe8ceb14722cb248ac1f50c0e2a8237cc0b50566206c34986f906ca2cc47cd89151556077c086927d1a52207c67784190a5e051c0bad04f02ea055c35b8b668df349dc0fac1ff03e902d605a8c1d016a0acc40d8a61000e1a541bf88090eaa1ffc3b98f0703f60ee45e7451592d21be457240b58d26001c40d82b3016a0e4428a836515d20ba44ba8dfb099e30dc20c84d7187e051c4dd817902a6413a4bac81b14c2001c34a82b3016a0e4428a8ae90ffa25a437cca39186514560fb81f510510e4653080070d2a1ff43de876b0d264d7461a8c5108321bcc28a8517070618e46a786130d86316c4cf86d0816b02d434980071036298434a87fd0ed61ef415983910df20d942ca855f14c2001c34a88050e3e1a4c4ba89b30832547c2e7946b0bee07eca7481c09367165458a860714360ffc6724975800e1a543fe876b170a545c4df40b592ea206c4b4800714c21a543fe876b0f7a0acc1c886f9016a2cb24cfc6d70a5d02d63ff87630ffa246405a921c92eb206c67546f983ee07d430386f919ca106460283850de51be68c78ce08bfb0a5414e86f10bf90e46159837f1036298400386950ffe1d8c349839106ca2cc490e810d1b7221246778419028e05d62af904f02aa05d40ab4391910e04b450581f709f607d4753834c8567206c53080070d2a0acc5078391139a1ffc4ba87630ffa2b2c5d385950df22a142ae83ff246e50f45a649758d260d9453080070d2a201c39388050e3e1ffc3b18b31174a2e1c5b48117282a10641838b6102c218ec2e781df059601b4a7243919036298400386950ffe1d8c1598a0f133e25d4305839092eb25d44d982b3141e206c53080070d2a1ffc3b1899f000e182434a87fd0f7a1ffc3b18e6d13960ffc5968b150832051c821810d0a2a133c00f49cb8ffe1d8c7368afe933f2cc44cf8b4b1f3624540ef810d103e184450149b38d2614bc2ab89f51036298400386950ffa283c4e589b30b2a28741ff89b714371ffc3b187fd246e33124d9c9691366286c51ccf9b016a245250ec2b310d127d640d8a61000e1a543fe89cb056640ca4e5c69313ea272c29749d39aba21bc4e94a0f856625d40ff89eb9c7221a46ae89d3a532207a4e5c7bd0ed627ac51c8a1d028e106428a86f30c720e0c1c6951f1482184c36b86d092eb49dc159ca0f103629840038695100e1c9c3fe87bd23c648844e5859516d62d8c56589cd171222ac20c8d4f1202505ca0a81172226185c159861902b6274c10a897493972b1c4e594171691488600386950ffa1dac3ff8763244239b450f89ed2a2e2772910cae921d62b5a8f1cb3116ab2eac3bd8a3e94071dec5014a0f96aa1a4c507852ea3870dec75d89490b7a196c1014a0f83f6155c5078c9987fa10142848c98941f0dec75d8949025e283a8cbc57f27e64f8c2df840524612d565aa8693103617dc8cb83651e0e2b543038007166224548e191e3083245528f1c1171471470e08b8a1ca32f2b54349852f06f619942ab8b550c0e506462b8efd1dbd2d565aa8c4ca31f545c6014cc98cba33228c5c6d70b1d2fe61bb9372836700940d943e98cb20fa20facbf903e92f2e3288bca83eb221c0fa50478aa653b2818c02b23c517e635785f89f871b5c8b94f7d8b36463a7a0c4e12511011e35886af008e01240d54e7384e63f0a66bc2a30ebd330617e8cd680e700e40394c998afe3302646c2cb244106ce00b8c8c800b06cc00243e987d2351a60bc43729bd25262bf8c988253305c094481b90362b542f884471ce5206e0648f41103625248e14f418f062cc44f88e758be239d24a4c5f112923e6a05ac0410ed60ba4a4480b49037206c94f4b4b800e411c34d481b903649dc2f88e72933f499c4cf481b800e111c34d87ff0ec63df45a586071e82045c40d4b4b81922d2c08b88409efb032422387829697001c5a58b309d7f452c8aa842522b92d8659889151d5e2d82755c0570fad3586a42815505f235825fcc88717f12f4e11082d7049d207604f881c977f00645a9c0a500ae2bca2f5d18b232e10a47be40c9a5ae07dc2f580c906ba2d4c16e8bbf1587013c024954d049d04f616e8b5306ba04bc5df40c98bd64b5c2238ac3019204f2281c68d0cb6178a09ec13d061307dc1bd84fb1b460bdc0e087d7014a057614e815d05350706587841102bb0b5c138413d966607dc1bd8249082240c2064d2d71586209c22385eb0d263c1c0fb837b1d76032434684dd03821aa428f850302da043409780b116de0c2466483eb08a62efc12582ad220204f4003869b1142201c393815d08524a125dfc1f7057a4c445e941c196660dec1d581c11b46195c132851f0dc1070626e868d06f607dc75d88270cce) (ReplayFast.packedGroup 6 0xd4609e8eb106be0d449368d61148129ce32d859f0b42297e3fa83189483297c0a39049209e10645204a5f969a2e9c7c88a6294834b245544a39a9061f8250ec54f1791286e6448c90942f12c46594a0f99be348c2b98fd494174cac7ef8fd49407488c2128f5293ff034c96c49f5862e0c6402a91da93db16d46f58e9093d7315c4c28d3a9397015ca16802b02650d46756868505ea51bc36e835f06ea0d441ce822d1c4926fe57c8ebe80d3326403449b380d208144cfceab063d26163f6835f0dba0dd47e083d492eb1a041b092a8929335bc79a491d8d561554650491598762f843a048d590de0ffc52f4837903e21bc1ff855d27a62bcc028800929d202a406080e908c647ea414cfc30d16153c6e68b71095611745e4881b805605f2400c68b1b991eae6e580b118791e962088b0f056a4dea0e6c4111d6e1c3c9ca81cd188605e477b474585861be616286cc8de705a41cc46d3903e0ffca748207001118c67218b1a8c2f1b5c53a44f38b2213cc869457faa7606320f8c1f1197514561ff8a3c89b3332418c44598c0e2dd2222c1f30b79106e2cc888e8253279c44383fd02510ee60aa933c8723207c6ae82bd8256049461d410b8e1e309c9ca40638216018c5d5420f888e07ec2fe406382164abc10783910216018c01b83b903ee0af45b18609139a11b45bc89d31fa604645be420f841e042c957420f82160e440318037077203240fb82bd16c6106c4e68ba716fa19b4107441b8afe07dc01b8ebb232e470c20283fd17fe2b84a608cba8773042c1dc844715a90ee6003839100c600dc085869b0ffe1d8c1dc8b63159627345d381170cda3f4a1dcc1df03f6181c4e4929b15890e46031839107720324085800709b24d443fe91b716c62d345d38bb30716106a1dcc10b07221a4c30c8ad48723042c957810b07222b2c8538b7c87230e4428f806287231a4c2988063006e1fbc003810b0d36201c3a582bd03c20ffc5b58b79273e2e6a15ecad502170af40858f01181d0af60858c5684cf48147a44209a2fa04ca085c67100c6001c08586950ffe1ce413382090ce2182c97488691342261408c92b32a2a0632104c2bd041207fc4f58267800e19c434a82bd041207fc031803707721ffc08583910f6603243048efd0a2a208c22c80690b7a092432d8aad1afa013c086894901f6099c2228e431a2629dc64f4445888a29dc64b445980c6082406480070ce21a543ff87b30722042c1dc882307da136422c947b088914560ff88e123a2196c1f68d7d021a13f47e98a1288b3032426c851487730e4403182bd000e19c410481ff0216208c34a87ff0f6627b46158985023230fc27e826707da1c0c2de864d1d9d0e4615e8209104e018c01b81ff238610141fe850917c5082608582bd00c6082400386710d2a1ffc3b18631000e19c434a87ff0ec6182c304839114a5082610480070ce21a543ff876302160af403181fb006e0ee43388fb3243a3f4c4db43b9800e0af4085820900c607ec01b86710d2a1ffc3b18609072226dc4f88fd3021a48aa1c8d21d021a48ac08b8a048413001c33886950ffe1d8c0858ae915ba4872085c007057a042c1048391000e182c8758a6e872307fc1be86710d2a20243aa87ff0ee61a4c1dc86171dfa3052104c10b0722082422c444599a6111466546318c164ba49988a5288b3001c338869510121d543058a57077508261c880070ce21a543ff876304124ba4998845884130e4415e8063041221a21c8c69306ca042c00386710d2a20243aa87fd236e1ffc3b182bd00c607ec22380370bfa0b2c1c886311b364d3477446318f563a0c59b43918d2600dc0fd86710d2a20243aa87ff0ee60ee433188370a6208244df410b800e0af4031810b05a607d40ff837d0ce21a543ff87b30d260e4430c8c2b0c6209248349309063d18c67a581f506fa2ab4050894907da363c187880f187d18660fa85308c2f07d41be8663142d042e08582d38c1629e2104c4dd0cc621bc9158d0b07fe049496f8c3b05fe3d22085c2091856042c5744209800e1a4c1b28063006e0af40fd84470bfa0b4c401878d03c20ffc10442d39d36092c25c42bda4ee20a430382d3019246d416980c9057a13c403186930a6213663f286d7182203443d242d38c0e0af427882d2857b136415e92768b9f18ac36942bd8ce2001c34a88090eaa20a406486930bee07dc1bd83bd05960af414e86f10e89145652284451475136e168800289b3136453380070ce21a5440487550c0e20043058a6a89b3001c33886950ffe1d8c26c8607160e487408688d51b72325226cc063000e19c434a88090eaa1ffc3b1869306ca20a426c860709b61e0c26e8665006e001c3498919243a077c086881d20f2477425c90b9077a17dc165868d17a64dec14a44db95761dec4ff44d9800e19c434a87ff0ec6181c1a68d9b165112ce45f84291eb90e462bf8f3880c7018c94f42b3856e0892107c1191fa502d62ca861928b1018e0318b6b00c6083c1c88693056602d41b28ad5255e16542af869306fe2e2420c951f0c2a3a3c5d9899f19410e460318baa841f018c40d8ba683c307ec0bac55f0b7a50e496f859b025641f205ac2b303ea2b52031c063183a206c05a806314c2001c34a8bcf0ffa1dac3ff877314f9018e05a82b30abe206c53080070d2a1ff40ba83910c62)) (q (ReplayFast.packedGroup 6 0xe76075829c86eb033c05e82e486bf0b94a68435d89862282046c08d134229bc548940f15350cae385851c862708fc05b42db8d5a4472113c7a10a39085e63e868d021f043c81f41c999661834697413d891e2a0a094ca4319a23444a078c1281e3114c1f5408d8c1e28d46028cc7281e3402033c08d00cd035e6fe91dd00920c7a046c6570d5a02341ba835d23de0c6411e831280cf0d74046813d0a1a0dd41da866700ce0c84a3785e720b20bd4348823d04560f5405b835f06961b641c181c323ba091445f814d257e2ccc0f680b90182035c570879b0e1234ac3dc892f03d204a407886032252443c89b8e73039103c610b87d5084a1e5c50d8c8b25e244ac88b91391f8a03c46eb4217a216461410b918c82534684888919d042e4652033c0671d52222c00c808d06ea477405f80bd05c60f5405b86d90765019e094808d0cce3aa492a81ff0df6194432d82f700ce012492383fd0b7904a693b808d06ea07dc16e92ec81bf41842129066811b0dd4333835d011a04a4a37905901be39a42ad86df14d23e1c1ce839b257a37045f78e0e81bf04a4046835d28ee51bc2988bc91d5901ce06f8072825302341ae813d06ea04a453482db0cae0c5c1138e0f17fe3c3216dc08d156e04a67548129011a0d741ba888b03ee0b7401688d305b504a693b87ed011a0d7493b81290a610c3633385f709ce222a16dc3cd0a61049e195904c81fb0fcc1fa8a80811b0dd41ae81270cae0c5c0ff837506ba03f436f81270cae0c5c5088abb011a049c1ba835d0cae0c5c09e80fd0a46194c32586a905b608fc9c783c30bb207a2093c35d01fa0c3409380fd0dbe0d7409e83750cce367434882f528de0dd44fa82270695049e07e86df06ba0dd409383d482d753e4203412782d603f40ff812709b22a9c20344d981fa04f41ae816b09b20dd411f8a0f03fe2a9c78389bf2942131c25487911b5113661ba80fd06ba1b7c1e7416b81fa0d7418682dd02d50c361ba86df07a905ae1ae80fd024e0dd418f8e910cb619443338ae50b7a49da093c51f027903f61ae84b901f902ce35786ab000648340b5408d80061ba40598227011903f609387ed06ba049c186927706ea3c4c0fb8951103a03f2093c1271666049c1ba92bf24ed12f68cd86ef1efd049e298830d06ba04f41ba8ea909b212f4093859713da07fc0f68bdd0bee279416d82e3160e11a40a88c75220219349ed49ed86ea0d7475484d9027a137474889d30cb60bdc6648f070bee0fac4f28da70129165e186835d1d520dd426c84bd024e04bc09e84dd0cce220c63b8c5b14e63c1c1f584530b2e27b41568233012927b634680b7295e44022cbc68d1d5213742cb8c111c7e043a186c35d027a0dd4186946f05ea1a444f685211d5a27d49a44b8580762e124f6c30d06ea4afc61985f7061a179c1ba92bf098627b47834c3386ea4afca37813d1a5603244af4bc9847e0d7a186c35d061a04f429084c30fda31425b0c2d50a390c36186853093db2f2404a430d86ba0c3416d8c3313da31b40ff84c316c131b6748825505ee08924f6cea913da17da62dca73111e0be417b91f29867130c6198c5b1106101c5834c5b89860d742f88c51880e2d9a619cea9061a0d7409e837514e6223c17c82f723e600646198227047e2f0a619c37506ba130c18f850918c22d9a5c2ca1b22c50c36298835d027a0c341ba8319016e165e17c832517090c361ae8c3305ee0c34127859718660d741868259098617c461acf070a122282619c127025e3aa41ae813d06ea0c5c92a8b6f03da17dc4f24c118d1a02c42f14bff8d5e192c32a92730a3a1c0c0d34bd39df200ac2304bc98a1250c25d2cf1721b126165d28985085210cc8b64ba5a2ce3d842169164955f1e442548c1093132abc273802e9307260c4c49016970f00ac2064b858ca244025baca1b21752da623484c30056115ca5291bd034d2a862af8561080d04f61ae813c94bf30b472f49859ec610947b2413d930a0dd409e8aa105c6283c1af852e93cb095c2cbc7eb016d11462eb824e827b261409e855708a2165c7484451930a114409e855706ea142418c85978cae359a228c13d130a155c2928b6903fe2e141ba898503da04f42ab89e5025e3aa452f8b690a020c342cb8b7504ae0b6c2284b758dbe0dd45ba4b8583d20f0c6b34b75844e0f525b4c13d06ea1b7c9314a1194220f525b3c8a11e0d27ae0ff9276827b14bc3498985076a04f44f54b6194063c1a50dca1b1915297e5ff8a5e93cb27942854b4b8aba12325a4c5571db1171e5a485c50b8e455a5a4d0fd0b86440a1e6c6dd1d620f32583c0951e0d0d7e1ba835f15f31b741ea4ae580ae491a56ec0570819036606c8f92855f437c7d3827b21ed0aa615482b1055e449a4c2c9850a592b563f6927682d7123c0b547d78fae0c7a563c4fd25d12b164ff846924b2132a228c59f0bba4e3c1f5421998de31b42288c80812b025410c43cda65a0f3255dc0b307992ab611485de8ddf10b48d04603a336464430191288c431bbc31084250c852a866fe91dd025e0c7a507c6df268d280e57c8a0e91432284501925f1eb1136628483f909b127b61ba86fb03fe27b48344a7d87fe130a1a8c1c519ae536209ec351027a2ef253ac50f22ad283e7ae915d085a4552505ca0b141d0d463f6886306a249c2520c50712e1) (q (ReplayFast.packedGroup 6 0x7dc4e985309117019c1a9870581921c12186d04709ca168c7a441ff81920c340ff8164861b0c340648164861b222c3f989d306a6032429885590fca55041c1830c9117236c3f947f9845622cc8ee45db858e22ba26cc8450c550c5605c91dc8247139435e88af2a6e35d2090c1232932048200dc01b05ea22641a5831513e9035e27d810d1b460dec0fb8b330192019c290812f0bb6136406b40f180921a2407887a28fe70d3406487ed2815035e17a82f70bee035a133c4e904cd1fae83a8fdc8df308943f586f88f833bc421788f28d9b1f043ca85a28017002c93686cc8f230ea47524705982631745d88d5719e10ede5218c13076e31722edc84d11b222c44748be712850ede5d88be71a2106de70d86ce824f06040de86ce8193019c0648b3300c503fe28285da8193032493b81ff00ce1e441a992bf05ea358c3f986bd10d2274c09380ff0b7a1964326859b0152226410f88af069228b42a340ffa4ee07fc3c883531ac621a44e9805705ea1fcc09980f9024e019c07f85af27da4ed43fc923481ff49dc0ff879106a6358c43489d300ae0bd43f9813301fe0fb408692bf0d620074333865f0cd21a543ff87b3158d049e93b81ff10d2274c3c892bf0d7a1adc17a83530fe6358c033868b1116234c2de92df024e3a940db83b70d2633dc29640a995e6013c38280a90912030470548d3a4ee1e44349886903fe0d4c6b1805705ea1a2c4e992bf0d621fcc3338ae50266234c0ff88db93a614b2469c6590d16364a468c36d1fd1231e3088a0491674ed41a3489985ea1fcc1a59327113122be777854691330bd41a380671ac64bec0db488b8d160e9410f8346836f0d2c0db824e90f752dc285885987ca168a3fac3f907ce2d2c3828b728fab19bc3368ce08f43036c7e188010a9e0e945cb8b70830b06140b94797980a183c537479180ce018a30cc79111a229322e2cf2902b240e2188c311250210cc52444a18942006c1b0806700c6317469f8bb1071a09849a144a19106019c031801b06c224aa229c60f15650b0698882c087e7091c568435f9376035218fc50913950c66346852c862f07dc0b2430d9826290c5d88cd110f6344217cd2170565094650c841914610706a1582b280eb309c8ef401b80361fb40e0401b80ce006c1bd8074842f1af4247848d08d203b463a41c180360dec93b41a39e8e1232093d24105ca03bc2474123a51a428c250410f8eba151a034cf2700d242ba00dc10f0fda006c6d1927680370c5c00d810f0cae4e02087c10f0076019c03183ab0345035e159825107e6035a087c1270036043c18b821702460c62093c2f9063e070418b8217021e0f24115812685f3043c18b82170246006a10bc6db12e9070608785f303820c7c122812780ce018c59e82f902aa0eac09341c1803617cc0878123825a14b2087c3170036156c333810f0fe60c640f681fd0246389c0e0821711164c0ca004217804e085a0e0c01b021e0c6409187f303fa07b444183170a46156c03382450382009c0418c1883830eac1868063167a0f2a087c01b0d1a0d7c346865d03820be408741c180ce0c5c29185f100360704445806312bd07062e28067062e148c2f8801b0a3e0bdc32d865d0d1a114c4ea831f0c32070403a46199e0e101c45094a116c1171632e868d0a3a0be4131815086bf19744458e1f0a390c5e00d835f1116500c2b0831686bf00b400d87970a4e0d7c7be927686bf006c3cb802d0a4e0d7c56a86188b3f334c6438cce8a4f07dc0e0435f86be149c81f852f0b3e1bea293c06700360d7c3cb80630be62cf44418f070dc20eac29383e1000649a2293c5f30b3e279c2e293db0a4d17162f98561003200ac0138b690a4e261411c8c108b8717142e191048c3318642fb47978f2e019c385c06328151bee2f98d44862f209c18b435f80361e8401d89750e16006c37d835f0f4200ec2f986810faa49945bb87ed005648cc08592768fab00ec2b093ff0912222c254859f25a51e8603383ab06be000c00d86fb0dc249a21afc6fb0036019c044888b00c612ac316803b058a1e842f9868106bd1e8603383ab167a1b84934865729a60f2c12287f28df71bec3cbc7ed06991e466008c47070a2e72385c82d11151bee00d86fb03ee234c29846fb8076220c54146ef8456280a328c651115d1b9e33b86c72a262052328cb5707262d045dd4603913210dc9088f7288a3114412c45e7a9d60a522cbc8b327220e2c1c68b3e86bf167c37342b384b20acc12a431791fe2162078c0cf017a0d7a03ac06315f9006e00d80d700ea03c43eb81f7062d006e078831703ee267c6d186571366019c00d85e7116e165c1d590ac8bcf16345b3459794ca1834281cb79196a0e4c5eb431795aa0c5a1e6c6ab22110c5e0788067075649dc0ff899f18c200ec03181a3967a09848a040f18036019c29283ab00c62cf485640c590b62282034c4292161006e03380690172031406b80f1003642b485b8e3b118e384c46d40f19c3e4cf2034c31700d20c244d9834c80d30c5c27d8da305ee1fd40fb83cd0a12141c07884fb00d230d2078cda303ee19741e6865b01e2068c2fe4317862e2b5429844e78d022b8a18bc9eb063e0c5c93b84d98cb637ac2de44538a0608e481f43f3817e08920d1c259062e195c03386670be6068a078c4c301e20ab21e6c0d70386) (ReplayFast.packedGroup 6 0x1994966475d8dbe50ca1f4c4ab07d11d2679d80d10d520eac11187b9153208c494b84b88e87015456147298576391a382c01b0f51186e0128acc8a4f206c80444fb8d12380a279c1ab01f64f1a1afccb11c050d4e734855b08920d7a090c55709be0d4c09084f2865b53bc1f3417586f2449207fce8100890286355887f09be30f2022c69301421c14022886909f60dfca9286a902ea10141fe8be10d16001c331850909fe197c2ce85af1876057407f81c3029a26ba022c0450e0a0cb434986e109f621a41bf8e410a4e14240ba45278abe0dfc401891d2786000c9758d03075d13ee3498531008b0114382855b0d521b5c95a886883bb1b5c3658a971da90116293832d000e147c1678697100a1ff438f91b70f7a0114167874309f61ca43048cef1a1a186c62b4045865a001c05085270e0a21a41bf8e4102ea147c20283fd17c20fb400d903109be26ec0a9802f0436077412d82cf0d2e201438f87430e9230540228d368e9318245988c0f1bee315a293c01b0a4d1d0e64e8cb5195e31944b68cac8e532fac6058bcf272e2fda022ccf319222cdca2f8419008a056481e4705909219b400d902f0eb6505c3a4431d809e0c7233ecb37282e3052318c4d72879188e32985bc8bfb325c81784b30eb5173e069921e857b196415e94ba8a4f325c853902e827f10141fe8914815b02b409f441d8ab60de420e4515a6fe1ca2196d1bb065913ce1a98a3c865b0284196837910d20a5414e835703860d56988824e865b02844348377052a0a7498881e706ae093a09fc55b065a371a050c0a10fd22eaa050c13f000e198c43480630142157c8f38fcb04b619c434b87ff0ee61d241b5924a81430284338801b000e1a5c3ff87b3205e3d3c00d902f192e149c1f684f30b7902864348063014203340b180070ce21a5c3ff877300363f2c12d83550e910286434813f2062018c1bf891d0f1a14542de855525de4cdc62280a125a116ce16e82d08a97006c528452b8c4630ba293cc97061e3f3228ac59d1876028499b44fb8c1234f226dc5b3161912ce08f8e4d1bc21a52250c11f266a5142236ca9128a226821dbc3ed27a90d4e80c854a827f1a4c09f8531027e018c43483770036001c331830b1f6611b434a87ff0ec61ecc1a9921d060a37645be43538c622c3209fc06310d2006c00383b7027e1a6c1a9935916aa1fa430482e9282a28121a9cfcb0cc64c1436c88050e2e1ffc3b9825b05ba111c1bb953304e2167496f92cd07da0d4c1e883830f9904fe57f8b2115ea1a6c258813e876f0b7422383770cc62d241859411278600ec26d437d8ca21f8c20c8a5886f71af414e4371993e184454d4361838a02ea010c1c519ae00821aacbe506e20bc4565435397ae2ff45f58c0b234e2f3a18ec5e7015602fc138430d945a4b5409d430b8dbe0f32184c79503ed0bde58281d485b71a2c1d38ea484132fbc1d287e083fb12a436841f783a2202a007c3dd001e255a0f6c67d03d907d635481db164907c6086813283db1d0c90041338a2a20da097c55727a5048e72192e881af0e8c0be40c98db2033c06883a31c21006e00d80d701920d844ba86ad0d6e1b5429084a105ea088c829835513ea20b469540c98192006c1a984471255035e00d80d706c225d434086b70daa128417a822320a648e4078c0f92775035e00d80c901ae019c38240d791062ccc0b2408d80a6057200dc0d70fda411406b801b03e21fca00dc08d01e212840f681f501ae04bc341836100361fb433381fd045a04cc16d8ca8811b035c3f681ed01e2128417a81f5166604bc34183610036087c03394b9024602320fac0d70a4204ba0f6c0f109420bd459980d706c204bc29187ed0fe6199c91c8d630d621af40f681fd223a38ac1db40f181ae04bc29081f5242603c459987f30fda148433382f5061a0232078c0d7025e14840fa87ed0d521a0c33380f103fa0822078c0d7025e0d840fa86d50fda0c7c2918f071dca1aa4078837b1e8a17f418e824b2a462282078c0d7025e0d8429081f524261b5435486830fda019c33380f1041107d606b836109f62b52097c0d70fda41143f9812f01ae07c659184a0825f035c0978b3315a904be09785290942035c3f686a90fe61b5445b9276825f128406b867f00ce07d40f880d70a021fb418f812f0fe61b54354855d1e8a19fc33382650616197c3fa8d97015107d633f86d501861e8a0f8c7f30aba035c1b087ed245a4ab417b41c797de477a0b8d2191d3d035e06480d706fa12cc0fa81c70fe6035c2b086670d521a241a981f70a4e209c20887a5002e00b40f88309049213946148add02e107d606b837d019207d4259c4a116664afc0b243178eba115c9bc41f5838e035c1be87f30cce14aa0e3c0c90fe6035c0fa8887025a071c83c837d1e820c5c5f1431b99ea324a06bc0d709422ccc1a9414b829625349fd42f7863607b443d41298832413a06bc12906a60dec3f985cf01ae368c17b84fb03ee2ccc25987d7009217dc15940d7aa72035a2e7c06716661c12259c37b13a626ca1dbc6bd10ea00bc81283e51ca90d4e0648afc863b1ad43c741ffa2aa452c2598ebe82531aa43f9866711161a2444c81290aa624142728d95134e06f406785ce82530324094806703fe0dec3f9882703ee0d4c0648ea7063a04341db48998cce07fc1bd87f32a02)))) (q (q (ReplayFast.packedGroup 6 0x69497d93dd19b6310c127410b8abe285c08540ab807214bc4d3852901562cfa10cc68511662484085c24f06ea4bec4d940ab8d0a176c2a883450696550c2a3403f93a622b201cc52f24ee00e47838ee5047200fc26188a1288e2ccc99e403f844614bc01c85290daa1a14330821b0692274c01f850115c500fe111852f0a523b9411682390daa1a14330821b007e13fc571403f8aba23ca01cc52f0d0a00fc35386b7062e088c297803f0a521a1435386b50216130c10f821b008a02ac10c94470a0226fc56d85db007609c450d88af1ebe448c8ab905722be45048a6803901c201fc1558495036a4da210cc52f0d0a1a9c35a86b7142902ae29785290d0a130c330821920320c7c59f80ab15ca14ea055d0b904b20b7c0558b40807f14a40858239046608b401f8a9f06fe292414e819501992926111810b047200fc54f84c3288e292254fc52906fe157c50acd09267900fe11c84c30446086c50a81352032489454f85db007d2b9626f8312807f04d42a884df04e6336ca5e847f009e00fa54fc4c3149128562948219967e176c99e410b8a5e1a1410d82190d4e042c50a4317846208ac976410b8a521ad429786850cc22a7c0958125288e00bc0858469062d2a7e0538e3c942b088c29782190a521a1435386b70d6a19844e98a15063e14045728a9f062614ea54fc223103a2a7c0d14ae58a5e1a1435386b50cc2123c54fc04f15c92856111852913a6086c59f852f0d0a198426f88ad862639ba10cc2230a5e1a14330821b047208cc1168411153e04d42ae831f169611a45a488f5053a28544568fcf0a8e42dc03482189697086c1118233045a104454f831f026a157429786850cc2123c5a4c04f179a2b961898130953f14a411682390436157454f88f391e62b9254fc223046608b420889d30a5e1a14330821b153d2d068448f93215e318c85a4b3f941642da54fc40109fe0c4c0174a87950e12c454f4b3386823bfa58ec4a915452b8e75285a3299929264508ada8c5f12a4317431385fa482a022cad127ca14b41ab8b1d149200745688ed315c628c40228313217101162ab8aff008a2ccc45f83ff03864762189c2cf003a0d5c0ef8201047e16d45348c1b021a0c4c34a83830ffe1d8c1838b311e4619f2599c66306ae093c0228d5d078a067a571cae315a12c765688b1d047208ac11193e5038614b446093e5164a2bf258ecad127ca14b41ab8ad11492007458e90b8964b0114591c3ff0b7d2c761ab93e5044614bc769821f046608b4a3a804507fe2fbc58cc03b11422dd257fc81f00892b9602d800894932b441ab8ae315662922571d3e50a5d2b8666b88a6933f193c4cf4ad58d6a38520e4c7a903912b461ab8ad50dbe2b4256acad50a5d2b768039003084a401256dc03b143608648b04ad586ae1b74568ce1724ed2b368ee803520a12b1e2f786a6862f0dfc0539301062e069c9ee83e6958711140ae44d989b22a8a55dc7eb1de210940c4c18920f511162ce8444956f1aac2a98f128ecb1d946c24a998e1e20740d147658eca390a4eac53b052d1d0e34889d48693198454c4347868e0d2411980f90e8604c2559c1fb1f964c446104aa7906e1c3a54cc6a90daa471a33ec67d14892a5e34286db0d4d29ce36d8724949b0824a1a4a498dbe1c9457e453d823e352429e46038c06467a518c5f125e528b613d911a857b46b415e4a198b5e0af2169c2d318ad285e34285211166269c105947d222928461fd840317c1122e613848a81e31a3c07849f5a412064a4f6c55316e1068e0d184c286db3e041b6827d1fed27ae28c834293cf17cc7bb49a3822e268a4f2c169163925d6111801b12ea379ca46825493c31b7470b49d585fa4ff24e9d0191e81272e1f384609377157c09589e12975059616e816493674e0c97041b18d56088c0d893cb0a8e269e3428661133f196432e8fb88bb74f2c06641b18446414c1a283c70bb606c24c2ca3d09be342c0928317005d25fe11c834a92eb0bf407c892e92db134433c863e92bf4ea43ef49578d6a3f424a6cd21142e323a4a1c1db0bcd24be11190529243015410540f181e2414a482cc83166102be05782e491ff51c498893e891e7029400448e98cca0f243cd42099f861a2c10448db8026009c20693fe91b3169443548d383d6310c751853a810f021c56d48b380520bec10d93ba86ab0d5414a48b1809a1032051c5610146248241bc0a706fe15846dc8837034d22664438062911707ac0fc8c4b0a75221e00d887b800e21ea224c64f08910ece97583b2910749ec1e7487b8fd219c4555869b0ffe36e40868607014e2cc45a785e090eb12142fc91fe909304ac999483781f64f7a413c64b12fd206e6c5820a8feb093c01a81c30919083610685dc8fd316941a6441d8f864f82056c41d015a46f229ec1690a791e968b885c9220d19c603180070036181c3d287e90ce21fd42ae866523ce202e2d28ede8feb2cc42d288412052333a338c7ed0c1e40d43f18a630ce250523f9ca91096626823f6c60f14a51e96303801b166231643ff87630f491fa62d2801b164e18343d481df1f362de23d6c0550f5a04c23f1c2eb16311f5e3aa93b68f9b00dc1c0431d863a05722d6c11f060e16b47f247a981fe0d323d2ca3f1cda2eaa3cac0ed098d19ee8ee8035009228f205ac67b0169186e00b861a8f1f) (q (ReplayFast.packedGroup 6 0x17d400d82cf00ca0d94858406583f6150c2d780dd0cc646fc223855927fe1674104806523b10b3e2fa82cf006e14ba167c5f501ba0b3a16dd4fb059f0994298406b81ba01ac01b826529f617d4298406b8a8616bc2cd859d0c9a196c2fa81fb03e6111c06e86630b66207c2ae82650a5e3b64031806b0f422bcc032d1b905220192035c5e500361a6c3fe91b700c60434167806b0cfa157400d86c707060d1c11b830d069e03345a991ec80d70b3c035867d0c2a24146fa8c0a80d72cc44328c0e80cb0b6c1d293c100d60a5431584ab09522dca007c0650102003a3a4c0ed099517e635f8487053916ce2fa852c8a8707ec6ae85f501ba198c29891bf07f700dc29640dd8d52194c35586b1088e07ec470803b0b7a0b4400180dd07b70a74125824909710b4632b864b0d5216cc1688f3b07561d2412483da83e7198c05381f3238e194c2fc88ec83e74dac50d86ad1b720dfc78c80fb010a029c331854303e60feca6a930107ce37b46ed45439b720dfc78c80fb13ee104415a837f1e3202146dc80fb151e0e4450d86ad014e198c0bb937b09ca150c0e388cc94370dfc78c80850c9e07ec2088a1b02ee292422a8e66949315842a24a1ba6d60dfc78c8db901f627de8de80bd01a237b49ca858d13ed285e6f6925293ef132c9ca49f5822e27d473649e986ae385a29dc9511dd614ea4f3c4790986149420349b3a2c229d482b49a798c200ea4c2c5b5080d23de2ac86d70c8e19042a38dcd0d9e06f416388f397de50d2474c01b1661234628493de81bf234447480df20d523a6213842b20bd234683390650862417245bd313166122be27f840c86db0db446848ad802e52b21f5c3eb115a10bc2158f30915b432c21b8f2c90f72ec443d8ba08e271b7c35e858e8c870de433186a90db2471223dc1df284511d623d8475000e323a23dc475191e006c57a8bcf05d6374c23a801b15ea3c1c23d89f7191e23dc07f8bbd072231a4a7e8d1884ff09fc1de447b88f611d464786430f5231943068611190a07ec53f4643a94632140c38475191e001c3218133021a21945e7464388ea323c00384b318d1176e3408ac688eb11ec23a8bce88ff19dc1949387244d11d623f82eb0cc231fc3218c1d0dba176c634811d212a393c5368c790ece05d43958bb913ee29fc55b819308ea31922edc2eb0e2632442ed852116d631cc1c98f148c871c4c64882eb07164c7c08e864318d11f762cc85ef0d022ab2389c713179d1e1608e8ddf197d1c4e00d8af505d619fc36a8f070e4a17d45b58ec7183a355c1c28c73263e148408e8c688bb7176c64884211e0d176e2ed847f18fe190c60e86a1a7ca49da2edc47f18fe176c783871319221c9436e86a08e271aa44f446a1983a190e2d6852118e5176e4fb8117283e29b463c87670e56137c2a8857f13ed16b68eb936288ff148c639847f0a4a31a223fc01b1c922bd223dc01b15e9117e3d987630b59108636a8724866349ac7e187dd01a90c560098314840f0cc41b241f3840e07cc01743eb974a3cd21e5c65f03a2041c62143a78546229a0a5c14b0355023602c808c86bb3d5c7ad85371e390abe1578427086a3cb218fc0bf017a0ea218bcb0503a10c4e23d86be855f43042178f2a85571aa41d583cb06fa190a12ac3e72011087e36d88b6843700545c34219817e1e12093c2b90989041636a867f020a1e42085cfe31e620564820410581a21362079c5f7015707a485c403f85462b82002c0ab000a14bc01cc6d5161100160558f070072001401f852f0d1622cc01c89a70daa3bfc2949447074e0e94095812511ea00bca1f83eb25b628aa01fc68b0a5e042c02a804900ae093c450952315450016055868b11663c1c01c83210a5e14a433089a71dca3bfc1d383a5000a061c2af94bb007e070c1258245159a013414f81a10356030404d93cb16be50fc1a581051bb6310461385330c5603cc54382af22663a14210874d08be42c438990b281e70c8487f9131200e43c47dd9121008201da01fc0390a5e269c294800529763bfc1d3821f134e198434588b320f20c4c6204005807214bc77f83a7134e1984294868b116608640028a3d0aa200fc026949919825202002c52f1dca0864122824b038600e44d3868b1166086c00286bd053a2a0a002c4c303861a2c29786d5024e3b942f285290a162b340269499017a054c23f8a7b1fb251847c99509216e41cc85980f30009086e29789a70cc214a4345803e843314a4783821b0431087ea4c81532679086e2ae850506b9086629480390a5e269c28582192932520499e833f1dfd086634589a70cc222cc01f41b18386052e9ba948c821740640988be1200102ae01c80450a5e14a40558b0913ce17cc35a81b102160f24078410b96121ad42f986851166269c022850b1a2a23a401582fd2932052c97d825726aa070c14f80c125c902ae01c852f134e011405582190a52157c297810b15990866055852f0d0a00e40228219291e012480c8d428433070c29786850436086435a86bd0d4e092c122829c84370864294855d150508662978529134e142c02691dd021702f49da89b28157011401c852f0d0a22cc29480ab0216511c10c821b130a130c58c421b8abe200c350825704aa0b7c14781a3137e2b6a085c55f0d0a22cc4d386612976042c1bf8d09068a50fc1a58d03020a) (ReplayFast.packedGroup 6 0x11aa0eed4351f8639dc345867d149a250406d86d7032e04ec2a786ab2a823b3c68286bb13d504be09780d7058a50d40cb862a825f006c00f836501ae04eca1a8e770a9e07742fb8adf058204bc66d8a3d17da11e414f877d049d077606b9435032e1fec0ee42c1817a2b7c66d8def1479077600d801f06ca035ca1a81971cee2fb40ee93e701a9077609d94350a9e19f4327854525862f0456f40d7a86a065c00f8e770dae153c55188011b9a1b4400d864f0a8a521c0de836501ae07741c480631a69077655c82c318ea03b45a240d781ae2a8c2fb40d7954620046e6864f0a9e1514a1a81970276035c56f41978a9e129c2548bc68277065ca1a86d7058212fc0ee864f290e0d7c36881bd02750d7ea1a82c10a9e12fc0ee864f0a8a4b0c26c801b1cee08240cb88bf003e2a7431582c515be0d943d7824e8583065ca1a82c11b9a12a40ee42c1a86a153c32785450036406480441dd8cfa18ac6e641978dae153c0ee864f290e065c41342819aee3b242148eb883bb19f40ee4121852e0e0206bd2c7147902b698d89a8803f02b406b86d70a9e50d4090801f06be1b441d18e231362149a00fc121286a02b42a7801f017a26c40fec5271439007e0909435015a035c7698e770a9e388c6178eff0c9e1514a4381fd019e04ec29392c3003e2b7a0fec0ad1cee2d443154121a86a1b5c0908bb70fc21b4415d80ef050105de46490ce8243048473b83a106f202b436b83a31a0a035c7118067136238c4a1a8eeb20110486a1a80d7015a388c0778a6919b6203c1b1852c815b035c76986d70a9e034c06080d1286a129c25f81fd095202b45b840d79da639dc36b854f0d560ddc650841f02ee035c275854505824b6c00d812115bd0b060bb8e7709d611720bbc41f0d56153c36b837719423b4c73b8e0f02ee22441d08bef00ce3c1c2248d05117e506c160867f0d0e47540f482d9a19e431c2148f348583153c16085451cee383c20f817711220e841bb86d71da61124682890700ce2fbc4a081790d5623c4332853a858339dc707841f02ee22441d083770dae3b4c2248d0505b229a4483806702f2153c35586470c9e137c272841d0a5a04dc0ee82970d4a005c16044498a9e112463544eb8a9e23dc8f3445d8a9e1b5c20f80d70a8a0ddc22e802b02fa02f43ae8b5114bd035e32784ed01ae1b3a20fc3770dae153ca43854906be13ac8e0841e91231b5c5db81fd05b1217693f92008feb357407f47af89be151c51e91a31e21149e293880c8e2316fc2db859b256d1bce91e920f07e231ca2e3d3c90b7116062cd85bc8713171c1c4457f8cc6485226dc36705310eb6a4186ce86a7006c56543239846264216bc119022e2af2165c1c328560682056c323015a0a063278352839b070c0a54115966227c42b489b715ae045458d808b1195063e0f982d6822b1e0c08a818f01fd045656b811515960bc403180071662073459b8c5907261ffc9dc83ac839b2cc42a987830cc6479c9894115800e2cc42a987830cc64c4c0e68b37022a1a2c8f38a2f15d107360e68b210116001c34d87ff0ad226dc403874b0e72154c6b98b151b2a058c7d9818c839b2cc456b80070d364c4c40487550aa61e0c35586631db22ba40e687af166d07365f980da831f07ec528408ba05e1e0c2b48133021a0ffc00389b70aba274c34d87ff0e7206340c9816301160334579411588ca224444986c10d6a1b5c36c8b2115d2136c1658321003a1a6c3ff880710121ce43a58755039a26dc2c389010b120ef40dc82a5092e038c5e28269262a08543888701073204542b18b1b09be15fc0f88782822b16049248169022a063c1408092839b073426dc4db0ad32cc43c181f32625136e58689b709b624a458a44db8d821ad436c86d71642136c4db84e5000e1a6c3ff87391f6615fa26dcae9136e22444498b1b00c60c8400e869b12021ffc40388090e721ecc3a5875509b616242c383bd07da12b424b80e30ad20a942478bc501160854379818e85971b6403141cd8daa2cd40e68f1f10ba2ca20e6c6d5166a1b5c59086d915d21a6c403874b0b1212b44048755077a0b2c59881cd26251fb63f68b288fc7013c07d819502611e86510841913f106a62b0837f014e06a45874757805a006410546cb9e7e3d7a33ecdcd058e1f82225c757089517e625884748b6714cc8e64543803604c2243c01b008a055a201c0f911a10fee00d8134868f11943d4431b9b7a36ec35f43198cc6471212dc03b22c506a60d4825b1dd90b6ea7e886485af07ec07f42cf83d647f208dc4112a163ada082cf7d256e2a3a035c6810631019606e81f30cc6006c22381fb00ca4f8c47085bf1646164432683ed080601ac08d8037026a0b3c39282db020a0eac23a8fb305ae403c809842f08563c1414f901085af29644b185970cf210648fb896d20421f8c3618b36820b041437c80bf05ae3cf216dc03b0e520412167cb2307f5046e33180dd03f601942df93e30d7e121c0ae406b86ee0b742fc406581ba17d4032837705b5019600d85f5088e01ac69a85430c9a037433182cf237e00dc08d8cf100ca1b2c1a384190636307c57b8bad17a101962fa85430b5e006c06e8663059e46fc2cd84470ab20fec2ce864d0cb607ec4d380650df20d949018af3262e0a4404f87f4868f17d40358447068e098401d90d0868f))) (q (ReplayFast.packedGroup 6 0x23434884dd0cca0f5c1f5874128120bf42d141f7806e0234101851f027e1a4426e8665063a52ec28586af1e0e1d040fb82f5003208649bd85e6863b080c09f8521011a0d540f4831c86ab1a4433286cd0e810c7601b84dd0d5e0f0c285804d07390bd609f808d0d2219943a086cd011a1d04101813f0d2200dc26e8665297602541ce801903ed080e10186912201080e284813f0a4200dc101835505ea1aac3578457002e2efc18e44578ca60e7425c83c306724fa40f442f586aa0534348803709ba199417a855d2a6e0bec2a142f585ea0c721aac2030a3e00dc09f812b073a0d5422b930109862c1a235c4b91c36000a22bc037073a04fc04686910cca115c0538fa51396188478344578abe00dc0dd81a686ab04ac2af814f029a04fc046869109ba199435590851c4e15140669025120e0bf60ed8e62857b1c3c9808411094e0ab2101c14d040604ac26e8037073a390409f8521011a0f5c33287ab0bed080e09f852104060af40e482fb8aba2efa15ec14d0a85080e2a89536827f023401b80dd0e82166c17d81fb1c820bf40a68915027e16fc101804f04922512101c08d01ba1d040fd80371c820bf40a6813f0b362454101851f057a167426e857f0a4248ac57f8a3d02ba11440e184c306210bf604684dd01ba15fc0fd82fd15fe48ac290940a85fb023406e851f006e07ec17d85210d221374332850726ca32842df823706ae09241a786e114b60e949bd42fb811a03743a0859d006e13740fd82fb080a0bf4285804f02b90bf629086b50aba06fca0542fb811a137406e857f0e82166c01b81fb1c82245428f814d0e860e7429082fb046616fc5928b230a1225342618fea85f707ec1aa41f78b4607dc17ac0171285023632d808d11da0bd20ffc1e903fd0bd61a6808d05fa0bec17a865b09ba15749ff852702da00bc09893db1e6e115c235408d811a0bec17e847d010600bc1fc8657027e0d3223ec51f011a1424282847d1e8238ac5f0447d85f60bf40468c27006e142428281ab0a421374928815d03f6130c23e894d03121d6a23ec2f505ce11f2046c2fb006e0232293c03709ba029483c805502b913b60f485f7170913ae05b86e088fb00743d4869b03be2b9c593446b85fa35e48de439d83860e748ee445d805e1fbc098445198f62bdc5e885a913f111269e393a702f9107e495940b03e62bf220ec9a314a90fee05f932485af0b5c4e1811d13490fce3078d2487c7339c5f4838b18610f2e603863116550ec604a824911410e7e2f484748153274c05442bb80362c820f6d29510ba14e40f641278576049a1b6d03b1e5605647ee436580360d921afc35b00360cf62908004866f0d6425c42d98ab64ad2157c2af05b10b3e3558a1685970f8c457425b81a2096a162c01f1bd1035e43780d68587154ca0942c18052186a146c1151669012e02587f881431994050428584820fca12dc0d318d509562549436843f045c0c64207803a1a6a0fec97d14da07760ef810d127a2bfa0dfc1fb00ca03fa0d6c4b31985065e34085ef1fc105de772825a815f1adc35a80ae827726bc19b90be824305647ae40d78aba1b4a04bcd3f0716317200fc121003e025c66d8a3d08f250d204bc01f01ae381c31286d7223e39dc04b9487037a23ca04bc09709ca14b200fc13b012e007c414870a8277048404b80d70dae447c343801f0a9e05e48d9813b0cba1514a4392c30c2e28f419f92a50a5904ee09080d70d0e39dc8d9801f027605dc104847d1a7105de09d80d72366048470386250dae447c93586871cee1aac50e8255037a1aec682413b812e336c407852c8243006c06b8e070c4a1b5c88f8e770a9e52f4090817719b615240de819723662fbc09d419782720ec4630417781ae048433186d7223e1a1c73b86ab02ee46cc0cb820904aa0cf42f883c8832f065c0bbc0d70242166400d86871796421409a4121803604840d6813509be05da0d6c121032f025c00f839f02ee137c296417781ae1b5c88f8687003e3e3ca43412181ae381c3128e771f8650d45f781210277025c00d8eeb0a5a402440741218dae035c70386251f8639dca1a8bef1e0e250419880ed012e006c88f8687003e1424842820700d103de7d9836c812f035c2f980d724d61b5c7038625012e39dca1a8bef143a250488f8687003e3b9407b81790c2e0cd42ef40f781ae025c73b854f1c0e1894a1a8bef24d607f204bc0d70a4a198470386d7223e1a1c00f8e770a9e1aac05e9433037a5284a4385490cb21974a528def0626025c99f828d238e087c14282cf0be604d43ec8ee5048e016a04bc0d70dae50cca5086ab0cc2153c88f81bd0a920c4ca529487017a007c04b82cb0be6048204bc0d7017a1b5ca19854f223e06f42a48def2942113478386ab0cc20c4ca52948709da11940df81ad0a4a381c00f86c10b0614cc09d8197030e0d24922926d026e379c01884510d4a0abc72981770fa24a2c38080971f1a03dc7c541778bd615ec0bb8564832f007c06b86d7223e14942a781bd290e1524a1994a1294a1aac330831307f604ee0df8e33024204be352933c82433b949b8801b04524c4409040d781ae50d40cb84d881b728ec2f48a3481af006c06b9435032e04ec00f8e770d5604bc7e1868b01b629345f6867d1282035407681dd0a5a199426f80cd19b628f484283cb040e) (q (ReplayFast.packedGroup 6 0x1cac079884b17f6064448d810d147a042c332855123ce21b2085c60f12ba18441ff890881e703cc4ae860712f103ce1bc86d91239026600d889301322e5408580f31da6226a079c099172a03cc03e80aa821703cc03d89f481e719fc30792f5107d026633086d902ea211c355807d01321544789885701573e6410f409980fa01ec055819101321cea055c11f122d02663da9207243a0c1431e84f71da6228a046c6650a61012e00989d0804b029c1a64023804a157c01b81a5004600ac046804b0755023604c804b8096009401b84dd137604b4092808d01560b7407940ab9c6e02c2046c51f0abe14240128bf90156130c01b84dd1376023409285211c6e042c0958c3b160d04ae71b850902563c1c28f855f0a1200945fc80ab098600dc26e89bb011a148408580948257012c09681250a42137401b8025137600ac33284450b6e00bc17f9339021503ce015803709ba1994346888f05fe073c88c40ab814e068c38740998a1200dc2af802509ba26ec046812d021a1484011802b06ca018c59e913b1ea20264214913c8133307c6498b6d194a2bda046d1dd01ca069a025c02500561374355864b044e000c79b8bd2804b1484025812d032a04940958085005613743328025011a1a3405880991a1e12e444782ff039e0bf204cc0370056008c0258195004a023404c8063075602ac59e8e8681570214025812b024a02c4346812d032a00ac26e8665111e0bfc0e786348133136c05b408d804a012c095802b010a00dc046810b0132343c10780aa8133023404c8025004604c407940998a3e00940258195024a157c011802b006e11a4261809924a63adc132836709d504c6042808d021600944df410b83c217da079c03b16e9026607781a2811b142402540258a3e00ac1b2804b032a0b7401b829900560d94025819511820b74011803706ce0f443568951004a0904121866504e23c1c05f80d31baa4d9404a404b8a3e00ac3818099009600dc2af84dd2976006406583fd0a4200ac381808c8197477407281aa8133139c880408d8bee0862025c4dd2976148428f802b1b72012c20581fb09861c0c01b80ff073a2534085404b9b721374a9394ba8047148401586a9006e008c03186d904ca1ea40fd802b0046018c354803720dd008e20f84dd0d12008c36c804b0cca07d435480370db20994046809905ba46ba046c4dd05ba0a5ca5f91988097008c015804b05ba1aa401b86d904ca1a2400d84dd0cca07d4a9c82851f9611446c085e705322bc4121809480971aa401b80230db2099428f804a8047147c0158365009600ac1b28023011a0214344801b0d521374332855d13a6032c098802f24a248ac0b681d103b6120473140cb80360d9407d8ff91fb1023628f80170a4e012a011c02b06ca51fc011808d0a3e0bec025408d8046147c015836509ba41e4025402380560d94344801b0d5200dc3328023011a196ca558037003600ac1b28023011a51fc8398fd90196070c079811713ca2b62079c365139e27bc4ef933d070a040c19290ac81970b9c53d89b9139e27bc4ef8385060642b40ef889f1cc5008e0138083004629ec426408d8cca13747a4851f00560d9404680cb01e61a240998c3b01f24402065c36500950236354841b1255012e261894d21690096990829c80470094011845c8057032c09f8521011a1a4426e8665005601cc02581f7061252ec1ab8ed30bee0532025c02b019604fc290808d0d221374332804b048607fc02580cb0a4204fc0158243039201cc2af8691011a04fc065804b048600dc00d87ef1116090433283e72602080c03986650abe1a4404680cb006e006c3f7888b07ce4c0428f84c283ff0c240e4c1e90391012e0ff804a8407025457d41ff827e00ac29085f6809701cc065813f09ba1994348808d0096074401583090e82409498085212172007469a8d2f0bd2319a0a6c1ff09d901ce015813f0a4203cc0a6866509ba1a44046813f019600ac290820306121d040e890250482143411d824303d2435479a90c7219e01cc85542038d22012c12083d680971aa402584b8829b00ac033814d03ef1ab44f4414d819604fc046869109ba19943a08309259605320e4ce9b04820f0a0a6c4dd0a161ad44f4402b819607e4506802b029a15740468b6f0a3e38aa0a6c13f069900ae06584dd0d5e46640a680270056072425c8229019613743579199029a009c01581c90972090ca3c41c9848a08ac5e1414d89ba05343298691018237f425c81c9067214720e4c2430bbd05363298691277e4b3c5069101068211ac12285de8197080c065852102da1ea4a0540cb8a0a00dc0e480cb053a070c4d640cb806e390409f866504c6070c24080cb0d7e12e478683350005032e0fb8053011a1a4426e86650d5a032c0a6808d0d5a46ac3a04263839207dc73182b511fd0726101813f006e13740e486af0a160f6c19082f50d5212040018f3b04c60b4217ac273076a0b7414a829d2622070c2ba85710c3e0e9c151924323d107260fb8037040604fc2908e4105ea0a540e4808d0e82174c34884dd0cca05b483c80cb04921d0a17ac0371c8207dc04687410ba61374332924d027e148410182f516de41e40e442f58d2205349e0834e83ef04fc29085f7027e07dc783421983d226ba0fbc1f7040605b47a0803709ba41e41ce8db9027e) (ReplayFast.packedGroup 6 0x940ba86d905ba0242012c175004a05d408d833905ba0e841bc94bf250e0a7219cc37909e652a20bac01b1da6221c0ba869303d221ec51a801b022a0b8634d87ff0ec639b2132c8870d26045443d877b146905d693b895b06ee05d493586870db209941e88c2d13620d32132c2e1185d05d693b801b0db23b4c44386a906ee208c1328174865b1a4c2fb432580361aa4196846282eb1ea40ef81748587007c2974175964e3e6c161411b864a046c0ba834c866b001c3d481df25fa0b0e22c8b9e82371b642a991e71cc2191c32082c30a8e1b3c7018c2d05c2372408d8860864b05d493b431d80360bf2184c69314c21a543ff87fd0ec60c241f682fd25d20a3493e832503be2d9418e43258c1611b4957431d981e0bd467743098d2a1ffc3d983058d264ba414683052886182c51f43058d264ba4146944313410bf63498873051905d60ba8693003e14c20bac6d90cc605d4349801f2a7214ba167c2cf13e50bee46883b8821f398408742f58cf2451a179c38703fd0bc6103935085cf1aa41ad852500090b465928a190fe90b3e2e187a4850b0ff42c0427b84464f2c6e142718c16303a134c55901ba243a131c6630a2901e603c84ba844f01e4371421980f21d1a107c07904d1081603c86ea840701e43c041ff80f24b120fbc52f005614c2059c0c123a602ca0f8c5670ae62e0a0d4c6c1035107860de8efe83b71a9445041d7a6f62c1413841d197da2a8a0e7c4751a26148c33f81a90daa073c66a83631d623b4c67e8b8f075a47220e4c1c91726344c00d8b1b0352340436a867f0d52074461f8785197e32f43b18e6d243a2464514810d03be200c40f837083a306a468081cf882a344a0e4cd130352108468041a980362c6c23a81a9197a0fd498382eb17ed06a62d28d130d5224fc292835f0a4233645c98d1300362c6c87d8a290daa1aa440192b2834f28a40cdd0291979066654d860f1a0106563038d0c83231a5c3ff8763032a0c1c0f88190832b1a5c3ff876312fa275c8148bda8323001c34b87ff0ec625f45fa860917a905c605f80c10efd05b607f92e711aa1fd20a6c11d1bbd04fe28c8f94826309dc13e90e2825b04b413d827d1cb104b670c82771c3904ae7428c8d04f6439a092c479284103ce3468fe0815718f45d740819f362a1203fc0a727d501ee08681a880f301ec03c869b000e01e203ec01b051901ee467801b0ffe1dcc21f811500f301e4472807f015601ec00d885280f702ac040807f130201ec180811713ea21541ad807d00f63e4c83987e31fb102ae00d8893010201f403d811703161cec39592070f1609fc183408181e6211a03fc081130e260436a867f015601fc03c88b517b21ce465f40ab80fe03cc415407f81e60204055807f109e006c412843f0ee6260436a867f197d01fe040898100fa01fc5ec873719d210fc1b783831dfe006c44b40ab81e601e403e882f003602ac438408192e601e4040807d00fe233c6bf88e48103020403f87770e42181c4b38969024a224c09588ce824b26040928958825725644c0807d00fe52440ef81d6824b0814a4840f3930201e4079410b823a3292079c8e501e6233c1c5807d00fe0dbc3b98787276d03ce4c380f300fa01fc33f86d50216002c838410b8daa19fc079800b021601ec03f8eff108a06f41d4835b1f51042e36a86a90cc206640cd86be81e703cc4b981f31f1103ce481860912e5026600f92dc80f301e44c0852500ce02641bc855b039a020403f93810d56105c30e86e91dee0b3a04cc0791302026403380f30262042c41288531e2604642a78d4b1109042e09880990a461b7c0858377025604b4092410b80fa01ec410810b10bd04c63138416825b19841e6807d00f604746a586f310761eec39f8bfa82571564789412580fa01ec41988fb021705c45fd40f380f226042928067021621f204cc0670a4a026443e80f3021720d408b812b117503ce033852504e6042a04cc27300ce148c29286610132049441291ff06f2156c0e680f2824b148c033809904e6149408e812b1056042e1bc855b039a4e04079c07f082e0bcc30e409981321cec90387b501e6047c3cf40f39d3e220204cc07d00f604640c84079821601e44c0801b024a0264449808100fa04b42a08639235214fc03d81310a5224c47188ed301e620e2098c08100fe148448f84fb1176184c21f87770e421814488412d8f921f3c3b48751087e3ac44b4812d117a148445d412d89ae158c91d88b8813301f4040807f172213d46a587cb07da1c8404c8119104a0de409688790ac225c459886a90c0e225c4448967089a25a2096c08100fa13d41f88876824b221409289230a42242c08e88c30257356421f4125910a1b7403e807f024a242c47788c3087e075c3ba87770ef2077c903871d0e5629b410f810d107604ac40f89390c0e24da095c55f010201ec47e84b108ee0fb4a3286550a15049672488c2821701e44a789350216249426b807d0102006c2a08b210f9e1d4421f8bfc8217019c2908b211986026608e8d4a80f3026403c898081e727d445240798dba19843558079130e252c46780f31156006c08589170a420112085c07d00f6224c21f81750ef2302442340f380fa01fc178839306e61dd43a8920710321e9c49680670a42224c9988916813301f403d801b0132225446b843f0ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x236046816082cb05640b281c31c4239c484883511b2102360a687228103020411b815902ca1ae435d86610cca199c12081c3039a0a7461182b5064636ac6d7827d15610206040808c825b330c08e8b2081031994040823702b2059435c86bb0d66199c2c780ed285609041268235038606b401a829d0f520d1c2469367025a26546d78db5063636ac6d68f810b560d82163c0ed299508de11b8e9308ea0b1c2158e8c858f059473881590cc619841638e98846f05640b28e710cc6198411b82c7848a17dc71082390b8242441a881c31b2108de0ac8237053e3a2211bce9908ea109c746422f803a081c396843c82b311d41958237045e059433186610cca05646b88d5506ca35941b782531aa217dc0e285c129b20d443a98d41263a25ac6b48d6d092a0f74163436f82b208bc6b88d690856535a1b2c22f02b235c42128d6882b308bc0ac83651d6610a47604365845e0564760842f1dba0d941218e9286cb198c330822f1dba17dc2e08ec1046e392c19586651c5e536c1a887531b3e4c744b58ed107ba126c163c52d0a1a108a0acc237085a39142168159182e090c7464159865608dc11781650cc61984129824f0bee0dbc2e0842d02ca5374a6d874d0dca1c0495186630cca199c203821b247e119437a8db71b3205644b58dcf1d7a386c2498ec504323a8215ac6650cce04d211bc22f056a0b1c1b8823706c90dbe7148e2e86cb0dbc23a42b5858e0ad2195c22f02ca39fc6ad8e7905e310b423a42c7858e08bc23a842f086e3b02163c22f1ae211d42158d68825b05940968d8d1b0609d46c4422f845e353215acd77046e357a117c475045e10a4704422f845e38140b286bb0cc619942038485053a49da117c6b31bfe08a432082430c8a177c330822f1a6a0ad401d84a90c560b1c36742b5926625ea117cdff045e08a432082430c8a01642ef82b507da198c33286670102001c01d8ec91dae35dc773849b07ba167c178840721ae1ffc23284850eae1ecc6d28273061e112c314422f9bfe11d4121822e856b198c33283e108f2103a143c42f08e90a0e21a8474850310a423a422f850208bc4548d68845f109c2178d6483c711d435c86630cca3b746bb84251d72101c10d81b3009a122a0b2d4e1050e078c171822f04663a6401981650506190435d86b30c8e0cac1e74287850e09246ff428782ca191432085de85071904359852a83c7078c33083651bfd0236330808c83c7078c0a780cf02ca1ae432286490d6619843328223125e45cc124935f0a62495c2c741e382ca198411181e3011a1ae4359858e83c71ae4331866501de078c06388db098d078e322864117da178a0b2c1650cc2198c2fb41658cc619840f1816503c60a0c15a866100760a1a15ac6610cc607a2143c2611dcd0a0e330866503c61904359866719a20a343c28c5c83c7199404086630cce001c01d8ee706e60a0c15a8e35070e0e2c44c83211d3218343038b3103c608bc1ab82471ca235dc15888a70e9a1c043148da5050e2bba1c5cd290c2a34c21c3c6631a4a181c69943738cca0204003803b1dce167c0038e6b0bf6199c8538b3086e3539c23a436f9d2610b474643679d6a3f1c0c642d98cea0e4c90d41ff803601120eed36d164106e697e81dd253906b60e1942b1591038e36f80dd05b10206182820710121d54403874b035a020401283551856330c0038ccf1996244c305866d0776262c1528475288a16240dc849701c607fa1aac01b214e04521a7c2070ffe1d8c08a897d0f2d071e00d8fb2835b1a4c00d828d08ea0204012830502e2081c4048755100e1d2c00381c7069e06b48148c2b0b0e0eec1de858903720a9425a84af1226333c30581fe869f001c51f860b088e1fca051c0a3041509c61388a6e838f006c08d818f02e3006c349828d214e1fda040c081038e0c14354855b0dae4ad478380810036071c354855b0dae4ad40b8837f0436101c9ef8db082e31aa4040855b0dae071c95a869300360dfc1a7801f1f8605c419885f7253e2abc04a81c3285606aa1a7c55b2695071e00d8081258215a45284081869e1b5c01281c700361aa4040838129f50d3e18282070ffe006c0e38115069e40d4307845f15210d3e349953c810302040e3854a8103006c0e387a903be020410387ff0ec626d41834081838e02043d4431d848604ea0e3c01b060a007494f85fd0fca0e9401b8fc30dae156453b809f17de163a04fc55911b500f693586d7007a3f0c00f833117de027c58581c68103077c04043098dae0192182c02500c50bde00d811483b71aa417b86f882eb076c04a412b8cfe4bd41a6412394ba292c54084a113250246742812b12ee3eba012c0250db206fc769809082371a4c960828c8123048c4348e3901221b642ac92a711f10246434802502ea046c3318091024613ec18291fb10450c16255832482eb048c0ba94cb09f505d6048802510d2190c349830502ea14c2182c0910db2009406080bf0b3228aa091c02510d2190c08d8ed30246077c18e4123803602a409141758cc6006c35487f5026607bc9bf85012725048e003801b0612214418e40a9a9fe1fd42ae8aff07fe02a2048c01b02361a2c00386690d2a1ffc3d9864d004a0bf4959809103be04343fa812281231ffc3d9868b0c9a009400d82fd10d2077c321881f0b7a0fb41824025a4ee) (q (ReplayFast.packedGroup 6 0x4d40974081803e19fc040848c81b7036c23a41e7848e092c7724087810e19fc14b85230a4a211400f81e684e726dc50f89fb1399079e35481d683b71aa46ee408788ea021c2c585230ab615640f3855703b6099a129c37f0251021e04385250a46070c0ed821904e5076e00f867f0db617d4539844703b6094a139c4750386099e2038174810f021c20881c30a4a148c00f867f0db6099c35285f3049e076c104858e84cf11d40e1918b28120aba132c01b0a4a04d44d742378a4a3eca10cc0e9163a131a03dc97d14da077c03d4215803e0112040c0810649076e04081da83af02040eb420f810243ca102c08122f907d6040831283e7020418b41e58102267a0f1c0811be1075604089ea839f020443a41c981020c2a0dcc08103e906d60408266835f020428d41ad810226220d4c0812239069e0409500833702041a1419981020f120cac0810fa5064e0408dd4832302043cd418d810217520c5c08118790616040941882f70204a4b41738102471a0b4c0812731059604087f082bb02049bf415b810249320acc08110b505260408ed8828b02040ea414181021f0a094c0810d7d046e040865e82270ccc1e440c5962e045c51040b591ea054c271850a804b020442d80c50b6a280a007c00f003600940ef81fb05f9003e01280ff001e02d43fa8b2310de286205ac02501fe003c0f980418036046a007c02501fe003c003869300360a3409481b91699003e00d800f0d260a34509877b16f9003e00d8025000e03fc232893d060a4b8c34a88050e3e1ffc3f38693051a12cc51f89cd1476291442182e925fa4a742ca80b50c2a17346fd80410226172c73281c509aa134c102800f0eb2182c97b8604822b154c0224025804a018a088c08123321c12012c02524ed026e04091fe804b00940338264804b00943498531004614ba012c11500fe156c36f80250222043404d82dd176e27fc263858e8223001c0a08111110e37d4602407f81021b7c1bb807f238e029c79b927924c234b40ae4141910e009469841158222221c0128007022a2e8c1708a36822b001c088811505c20204088811506ee050418580450ab23b643138887000e2d1c0b483d31be609346f24141910e0cd208ac007110e272451982e918b21ffc3fe91b701021dcc33583770616276c0228e652a520e4c1b586010a69044644380671651043e34286a681e705ec08740bb88ea03cc26186ee8153228423a40938dba0de418c864b25e901c645386e5043101be584835b0d5a20b419e4045832a0112030c2e9071a0c0a022cd01008a018454d81f31f99018613992b280bf0fd423a404588ea011402f8d10808b28a40ac81170152160c8118093008a3c9458f8eaf0d321deca0b941503be0a943ff87fd100e0bb417783470e721ef4393806102c2056c05d806f00e206d40c581730e5e1ccc39892b1040a0854107814908260e642bb9112812702a42c190231452056408b86710bda081c6e887ff100e1ce43b1860f0bc21c9c08881df03ca0d1c0b0815b00e2064c0c68093035e061437f4045808a30fa02fc159015214940b2801b026a148c7ec86a500be32dc0a6872302c20d6c5c082e9212a10d47f3405f808a006c0548525026a05640b28fd90b06064402f806f00e20d6c08a87230f0e1efc0ad8147028205145ac8b7b138a3924771902d1c9a13443d887bb0c760bb439f818d02e61cbc39a8731040a1c5420983ef07be144424e857d041e0e3c1dd4191803602a4292813502b205947ec86a50db605843918ca9022b05943b1921d0f663b8c5bd40a9808a006c67c8c3f163628a449d8bf7015234448148cbd022a077c3d48129033234041398671040e00ac403880919b21d2c3aa84751bc616241dd83bd0ade15ac25a82f28253001ca63881e822b0bac4be83030e9e0e144048207172502a600d8b1b17ee011461f8a29175a0722022d2b3032a045405480451a2200946898129003a066a054c0451a2202a413487a903be0094689866b025200740c8419b97e2289408b8df4815333e40548583008a34440128a0b02520114688801d004a344c33584cc822b011417b8d1081530114688801b022a04a40cd802b0332011468880251a2619ac094801d003606440ef80a90f51066e02281a71a21011609486dd02b20114392847517ee28a465e890d1a0101160948521008a0d6436e87251da624fc5058e9706bd011600d8b1b0252149423a81cf0d821b743928b090076006c09a852306b205946d9900d008a33fc65e883d121a23120b2c117023a2822094c12902ca34443388d0082cb04a46888159172628a400381b90335056600d8b1a8253006c58d81290a4633640ac89fb172505660948525197904a609485210d06006c58d815925ea34020acc475172632f417483f5260d04a666c81591a26270468981a90cfe04a497a8b8e8253344c0d4867f08ea051c758836325ea04a467e4159803605940ac8ac1028e541c569415982ca056408b89c52a1a275a0acc56d0cea11d40d689c5028e48743b087bd0a2e10640ac41ada1f635cc3ed876314da2d0a0b2c01b1642288c5c682e91cda1d843b582d917f905667588a26810305643318661010217dc1268239048a17040b240818102056403686b90cc61aec35986610cca199c0e1909d03d23b2474c824103c622fc18d81ab1f65) (ReplayFast.packedGroup 6 0x3c111868f011604dc579805b09be0c34a4340a1800e003c34981f70036022c4e980d7008201ec111868f040e1ff4039813b016202840228183007a0614066863307c6144c0bc413b800e003c34981f70036022c06b804100f6037c111868f00e600f4079827b019a0f8c337813b02f31bdc51b413b800e037c007869303ee022c271803d00e6010406b807b0d1e088c079827b019a0f8c10387fd0a2603fea438044819b01ec10387fd003a001c07f80cd008a144c0bc40f38052022c0038041001e088c347855d0b9e4e2c2f18591030a011407994bd0b1e27b423c812281ff010403d8c4e81bf037c356800701fe0fe4200800f0f1a035c165818b0b22088c3478be10d6e022c039869303ee069c09d93cb019a01140c2c07b02f2081c3fe801b00f619bc28983ca82b7421c8bd853722e904ee003800f0f1a03fc20083f917c2142435b86ad01be035c165839d02b6088c00e892f1b860e0c9e08295049204ea06fc00f01fe1adc06f86ad01ae11d434985f7030a07dc0ac83ea830b001c20091dc81ff1adc06f813701fe1adc356847502b20c4209bc0070aba50ac7a08a3d03862bca07fc007001e022c039945481af001c007808b00e611d42ae8693037e0ffc06e80d70d6e14bc28080df02b22b34188408b81fe061493b8137000e003c00e801b05b6022a0c2c0ff00f630120bcc86319c505d60bc804482e30e2c692416d86fe029c54c416b89be011207fc137000e003c00e801b01fe0ffc0ef81ef0402048c0868f210115050603d8140829301ec00e8141800e006c6028865011504de1a6818f10d104be003801b0d2604da020c00f040e1ffc3b18041000e006c3498271025e49da020c00f0082001c0158ad080830d5c559400786aa001c17b804110ca2f7a020c04102e2063c0e3413784e204be0fe828c8257545402240ff82da03fca7f887f05a1038e51e804480f71fa417b8899040e1ffc3b987631556181c071807b181d038e07185a51081038e30382f71132081c3ff8aab01c600ac22f8cce81c7181c67788990256081c0718607100e1d2c4048aab181e1f5c46c8377039235cc68f412b8a1a038c34982c31015038e17b8899040e1ffc3b187fd008a0efc4be812b0b4e038a095c12b11322aac01582108257226410387ff008a1ecc23a93231021048e2ae93ff0011047e32a81e481fb151402240f7819a0112071c66f0c61037e40e87a8813f0fc423a407f81c601fc1a64099805231c2043c657011e3972041ce0d008901d608f8b7e80d315640a44051a292451429b907e803f01a4028847502ea007c2fa806924ba3b92034c01f0bea3b9402884750a4a01a42ac83eb009a09049f7406980a2009636d858e803f014429286db004a05ac028867f06c63b1c23a801f15aa092c1d8401f908a2a8c33f87e1074601443898363141e007c9ab84890255009602885250db605ac02886db1daa014423a802500d24a440ba4069804a006c292813501063b94291806913822a8c33f87e100a211d400f80450db62c1c06f8247048208d42c78559010e01d407b870d1b8a177c55d80db1f66260c81589fc80eb006c09a8995151601d44c180fd0245021e02886db0b1e156404c408380a211d4292801b0db61a942c78ed50ab2101c09a8fb315b901a61ad8aa300d23b942e885230cfe014423a86db0e4a22cc041823910b205d2041c0690cb63f0c29185250cfe0d2ca4088f50436020a034c6db00a21494034872502d501a6354801b0cfe1494028806906b6020e02884750cfe1f840ba81c3004a1b6c00d85251dca2b74122824b24da024476a899480d311d40ae93df291a05d2028c0690db62c240284069803e01a4291852500363bac8f08aa3095219fc35486db0106196c043819525721362043c01b026a12a43f0858b0d52021c07d83e90b16056404d819d063e12342634087803604d43f0801f058a4c341f48339091a11ba041c15d023604dc00b82fe80d301a455188450cfe1f8423a8025010e130404f80830f3a070c1cb933d0d4a0aba043caa3095201a400f808704321e540d081bb06b64cf2043c67f154612a40348087043234e204fc1a11c6602145f740879cd230bc07493ea80eb006c5498cc7149e3924535406980d2009433f801b0d523b1c1c0815880d32a8c25485f309b100960438025048209147724025810e07ec292801b010e00942c586a90db60504040801f0a4619fc0f98475013e01d43528068813f006c35484070436078c04f820905fd02061bf93e080eb01d400d823680eb149400d813508ea01d4787901b0852407a03ac033004a1b6c043858b154612a43548141069a08240404051954612a426c40258a4a021c00d86a90db600942ad837f02824f82012c0870d52149423a86db00ea05040288293051e0a2c2ac91af0182099c33f84750a4a021c3548175004a26140b282290792136203ac0870d52007c291867f0a4a07cc23a812f02ea101c02c821b00e904be0fd8087810e0b7c043812f003e1494291855b0b161af4093867f0d5206140eb829a830b11d40e1871b02e904be0e8812f052206120e8c6db018e03440e8858e825f11d429286db025e004c013831503b61024263817483b7019404f412f824e03547e181e103b60dfc0f3801b0a4a04d429189c108ea04bc13287c104e6284a097c01b0a4a))) (q (ReplayFast.packedGroup 6 0x193c2ab810d00160de416281a480330d5c086852509fe00646bd800e80331b7c2ab858f2942089c04d8018800f001c2b9802e80e74334799810d05020db2037c06f219643641438f3080df01bc17881f71e6901be79681e7219d00ce120824d0b76003a00cc01b0a4a044a005c01b00161494146400b8a4a043428f801b000e1aa42ab811701e607fc0398147001e243c0a086a90aae243c9e9852501e6147c0ff82150dbe006409980df03ae110c0198687001628e4045825f209500ce29280f30d5204dc064813b090e418a017c095022e01ea016d15b0a6e420a008c03309fe166434083fd080a17947f0821d005e004408d815d020649d43ee822b2679004635692b8801b08a42928a7d045207a4292817f001a057c037400d845205fc117823b0abe17940f48681053e00cc00680d3018212a46a28653016233b404c8eb1090a51c46dc82e500590036114817f045e08ec2af81e90d020a7c2928033001a194c2d080b119da026424284cb055a004405f83791b7209ac016c5210abe04440628a7914c629bc6ab8a94801b08a40bf822f047617940f48681053e149401985d90bbe003401640c592ca0a1c062402d828a11a4113802d023505161fc84c2805b157c017810702ba026424281a0801b00b40a281d303964b3c006928e847707a41148681006617945bb8bcc83034b0c227417f82fe0a7c07b85b30476060414390c90a6e41da0c0cf1b0a6e3cba0bfc2290a4a11a40c0817e84773ccc14390cc82ff08a4292846902fe279c0ce422f8452149420084c28453003c1ff81e9088e00f2113c6a925860ecc001419d833a03f210fc6590bbd07a6113821f14fa07a2113c21f0986157453e89e708d2089c19084ad0bca08bc763836309fe14840ab867f045200ec77d80fd09ae15cc2c2849f136508be10f8a7d045e08ec113821f14fa3bec261855d13ce13fc290822901fa135c2b987068477089c190821f08d219fc36a87a2845f314c1cf8c4c845333ac1cf8ce4844f087c1138a7d17420e7c5d38227843e00cc14f84c307ae0ffc1af421f8a4a07a41ff801c84330bc48ae42118a5a1b6c035c52d00d61a9a104c1630089081e0ca8044840310ec23a41fd887211d20fcc42508e907de215847483e712d423a41eb886611d20f3c43708e90796218847483c7109c23a41df883211d20edc53309dd075e2998460830314cc0c041d18a6646f20c1c533030501162a380448393152402241bf8a9a01120ddc4550089069e2aa8044833b1544022419589ca01120c7c6ab0089062e0de8448824b0f8409241858ad240ba072c55d27ad02ce07280b28263182c00c40c5818a04c47d582751f6104c60988a2c82f30abc23a4167a856142c294414980361aa40a4415985fe168c08d414982f61032062d0e31f4609dc8744007800e03120a0c0070839025e00380968277001c3d04137800e34d2097c0070e31048e0038c228227001c7fc40ff800e0982079c007109903c60038cf081bf001c50340d7800e290a066c0071a4102960038d3e8143001c6094095800e2ce2045c00713bd01ee0038a4680e7001c4e74063800e334202dc007003a09a4495404182c6087a01ec007151100c60038afc803b001ca054019800e34ea007c0071255002620f80078082018c00482070ffe1d8c003812e8013010403d820710121d54003801b14ce0d3c13f8aa4800f001c2ff87a8800f001c045800f00e600640fd9455007a1b5c35b81f90036274c2ae800910622f840f58bcd0062090c11d8241045211d404a86030a12016c0528545008a007434793f70b22061200ec24100f6007402087d501420c742b983e2814b12049b3829880b70904121822900f600742ee84bd0faa0284361831c807b001c007808b0aba0024039858f28a9002600c81fb0062090c003808b001e01cca2a822903f207ac26084bf00121a3c68393f70226256c2ee83310b224e2c0c2827b01fd0026003800f003a5154045801b13a601ec121824108ea077c10388050e2e1ffc3b1855d0faa04dc5e68be10412028401e80090f5e17ac0868045060e15cc589403d8482090c1148007001e081c3fe801d0aba010403d850908f20c744d7854507c60cec2898044806300c4007801d217100c6018801903f60cb2018c007001e00640fc801b0116274c2ae805b10622f8403981fb28aa07ac018812311a608b4347905326fa00f49e583830199016e003801903d607e4045800f00e607ec0188123045a091425c823f28aa006c4e986930b1a50240ac85f70512256c7c189d517c20824079819e806308b4007808b0d261bf407885f68033001c2ae80d7001e081c40287170ffe1f1c00e808b00e611d423284f100f61a4c00c813701be00540188401014a07dc247848d095a130422085f7218e016c036942b0cf608bc83c8045030609441ec84cf1e8642e41fb8541046a1e4c0b3822712dd016e0038401001e016c0868148826f4ffc4938831076e254a06fc007001e035c00c855d01be1a4c0fb81370b1e1a4c2fb800f003a01ec104817121b904de34980d70032001c2fb800f03ee037c39482550c55028603d808b003605e200cc00701ae003c045801b12b6006405089d317c10286003800f0032197406b801d20f204340a04019801e035c4ad8693014202940fb80070aba100424784c10032) (q (ReplayFast.packedGroup 6 0x3f49fa80eb28562b2412592fe820f06cc16040fd8012024c00186dd00924bfc2fa8407098602a2049c0090ac20de436e83d5079e006c0248003039a4bfc11980930d52063c19b83951e1a27fc0d28eeb1b7d024e00480930dba543c7588049000614a4341801b06f215849a580fd0ac20de400d8049034a081498740fd80121b741e783d5057206f406a810703a206540dd80fc820f002436e83cf037a06a408381b5110503fe758800881e7002497a85f5202903c60788049000614a2078c00900361a0c97a8782816b3c0c178900480a31abc25c8e9503860142033c5670329014614f80ed0345012e00486830a390126004836300121b7470b80090092012c14f8023097214142848525098611a471584872679012e0288067009602d40788a53022e268205ac05100ce008c5318a9514a643ec4d0404b8012014403380b527ca03c402580de81e3008c0248509200e36cc80281ff05e20c5478140dfa06a28d205ac009009214240288067016a17d41ff800714a2045c46340b58012019c0118eb100a202d45968b1501b7077c85840b58c1e2e8451a90fb19c9012e08b860f16510126004805100ce036c34e85f3009602d435880df01e2038c024820e81e3002406d86a5016a1ac4292804b062a019c06f8023000a0ddc028824b15aa17cc12280f10a1613842718183016e070c53d80f301220afc3848217002e130c8ee80c108b6119c50240f39336263c4c68997133a2664174859303d903c600480db016a012c06f86a506ee092c56a81c3117e04f206fc00901b61a7497a40b58012036c025824b0d4a2be2025c00901b61a9429280230096037c26184690aba02d499e40df8012036c35280a88097002403380510096008c06f833703fd037e004806700a21b7406d86a51c2e17d43d685f30a0e22b429280df05c649040d180a881bf4cb405b40db801201440338ead06c63ac47638ee50c9e193406f80db016e2b542db850b24b61eb445681c081b70024763864f06c63ac402880670a4a0b8c0788d0f047a50ac83c85bf0986001c85a81dd022e036c85c40f180120d8c756802301e2520c99e800901e20f04763864b148103c600480df1d8e19343278eb106c63ab4028806712ae142c2db88ad0f5a0aca06fc00906c62782028c00906c6014206ec28303c63dc203fc07f03ce07940fb8f6880ff01fc7b781f91ee9035e8ca82811ef5033606681e703ca3db2066cf790506461a03fc1eb05e2460a028c0090abe0de436e8051104e1a9a028c0090dba1a9403f9464806300c402840c981923db47bc81f91ee5032606481eb05e24602064d1870502464a03fc0090192157c36e86550a16543c03f40c98012157c1bc86dd12e20324352950f006a12e2064c0090abe0de436e88271d8d031604a80691ea902c60588069812a01a48aa40b19eba3d5400680948157045478940a5803600ca046c11d0119028658a8ae9166e205c565401180120044226409980123b9469b8c5319d616b46054097832e002203ecceb173215b45d4406983ce4542027c287216100c61ae8281013100762f9800980360022007c1df0ae64332004c0090d820a34034804e80130024011852f001e00c40528309003901d633a86c90ae603da034c0030012008c297406382d60672020c1150391002600e800f00fa002406b806300821b1405040418162010400481150142065406b80630156025c1048074808300c400d828d0156029406e8069019a006c146800901ae018c05880a1284a14f43b38115032a1cac02080448163028400480f100c6006c14681231cad02ae2988063014204745758214805b00b404dc35d05e202668a990810a6e453a04ac095050e07dc7ac409584323d72045c0731ea60bc48a1407383f207ac7aa405580e6400a027c009011500f689d82812279008e2908023001d00ae7859027050e4072011c521004648ac00e40238046015401e886f07fe00ac8e585b701f20252015c02300561bf401e83ff0a4213742d882450f1e090c25c857f026e00ec07f822d00f61b2a01ec521007a07ec011c023009e357404ac64d2201013e290801c8057148400440238a0e00ac26e8e1f004600dc142804f07fe0e4438182d51d9603446a3848c809f008c01b80948047141c02783ff080a00ac38182d5017a006c8f680231d85013e6c3802b1c3e03e42838623035e30ec0278ac305aa1c0c07b80d10b3636fc24680958a4200f2015c5210055023e04781d904dd00ae015803081170c040974087834e081a016c02d22b1016e09f80448007000c02d803080ff50ac25c405b8006016a03dd14d0502455a003c0072015000e29283630036000c2ad8379039a29a47c384b9033101ce78182812009000e29283630036000c019c1351fb100be0fc9004800f001c8019005050e07dc781829f200d001e0f190048007000c00d80071f6500660558e2c8017065407e4003821a4fac03f86df0ab6163c1bc81a50136058c354864b04ba49cc00181bd072a0e6c376808724ae12da003c10d0a4a001c005801b0225002e28f855727d60de40e18a14800f006c292810d0a3e155c36f858f06ae001c9e5948b027e055c07b850b017a0344a5081810326073c0988140800f1494086801b0a3e00645e0865902d6002c0178007006601ca017cbc10dbe1954a32400b89c6) (ReplayFast.packedGroup 6 0x347a012c0a7106e02040b6401780ce012a003c025014203cc00d801700660b5c00f88e7000e02ac048909101d642c2048c1c300361bc4115823101220a5c4ca40eb91d6077c2e49343038d00ce00d80f3002e00ca050c01b01e6005c0b740078036007c0798017009e04d40038fc9267a070c7c08245049608e47f68ffb04264242027c8e705ae0e3405681190381005e01280ab002e09c4050804f0036048c99e404f802e028406280ab01e6006c99e82fb2172049407d8175009e0d72050c0250156005c13880f303b2006c05081790c9a09442db933d2632248415940a1804a040485780f3003e00ec035c1312175011e0e180f3053e01aa00bc047002e070c079801f053e00d485a925b227a07dc89f810100d704cc2034047815600940e1855b01e6007c00d8017006a02fc075814b06fe089c1408ef5051209aa012c0f3025d005e18a80f30156007c0ec81b3002e092c687806b002a1c4401290b505260a040509142804b343c05580f303b2092c03580470462007c0d9855b04a608641c482292159005e00f81b30386156c079801b004a03b40a591dd1bfa0dfc00b90ad044e09bc0484293a27607e489e403d807a3d4204cc0991a390a468a180351ea90a3e8a991570d8644f20d1c23d01a209d209ec13d176a068a144c107113900262f2828905e20022146c5630ae6348a083c10103de041a145c1cb003a2dda082c101020903760e38b890c6e2faa06bc28b01ba035a145cf6b23120a1c8bf422f954a05cc655405780ae0522050c21500be08ba001c003014102660018098815b000c056400991ba0022144c9490011007e00f8008824f049c0044237846e0022087c10f00110a1617380088503000c1be41e183c2002213fc0030b9d05de0bb8008815f000c057427d86be002213dcb3b001109de1a4800884eb1364004427380061e42138c003055509b654b8008807300e400442698bb60022133c00312bd099600182d284c7000c3e6426180060dd212fc0030c310976001865084b71bec0044255a5fe0022128d42f0011093639280088493000c97d4243800621aa11fc003059108f600187a284772c24004422f80062992114c00314b1089e0018a568433000c99f42158006165a108c0032769083e96d800884132a8c004420791c60022102ceff001107fe772800883db000c3ef41e9898a00220edc6d50011076636d800883af1a7c00441d38d0a00220e7c6830011072e3408008839319fc00441c7800630da0e0c003185506f60018c248377000c1d741b380060eaa0d7c003189906a600182e48347000c576419d8006315a0ccc0031891065e0018c528327000c5b141818d4a00220bcc6a7001105860018a7882bf000c5ad415d8006317a0acc00318a9051635180088283339c2b38cdc8057002485a802b0d4a409a015c5e5005642d411a8ff304823fbc0e281411ffa0a8c126902703863e043af8b8b2039050685a8247049200aa049c093142504ee00480030276002485a835b003642f409ec003156a4dba02dc00906b61c0c02d40258012156c012413ba16a0d6c36083aa8273024c4d54133937a013410d889d184e39f2098c17100be167a097c0090a4617cc108412391a2511c004869d0b5e057208dc1a11f65042607c948d004623d405e942a81ff00240bc85e50d4a23744a48281215d03ce292800881b300240ef80d881e3000c57440d991ba433a049c0d916fa006c58690fb012503660018c2b003603645868fb306d22f7a06cc009003603c409a835b003e036458840f18126143429440d9822e3f62049c009012603641ad8b7c81b3006c02440ab8a460022049c003001230ac049924f1cda32e43b1868319a61b5465f409380362c32038c35b001101267d980a4800700241b1800900e2012400180ff0246024c078801b0dba04d497f85f51f6604c45098a3514762734522860f00be19cc2c982e9134236cc801863f080e134c05540d382f622c2038c00927ca01c41df8c0480e3002400d8093009204d403880d3200e4f940978db301e229b43b387270e7a0364079900309fa183c203813301562a42079c1eb02c103660788049198e3e14046c1eb0119034e0248093038d02de3f58ef103c613247f3407180060024091809300921b74261846901e6120c23c807111062b14358880d03924bfc0048eb1016e024c00d80490d3a092c2fa817b043622742d182ff02b2076c0d7816e80e3002426180f3090638ac242846901261a14756813b066e3c4c03882ad016e034c2d78a11023649b40a0810902f9034e05b80930092086c44e817d0e1204f2038c0090036024c26180f3090604ec19b8f131d5a1a141908479090a11a402480d3092212a4136880d03920d7406c8141033208fc75893e50466086c8488139055229ec68d89e323f201c4a2b41418126006c024813d0b6a16bc048826314f6268209ec0930036012410d889d0272529c53d8091134104ee0048ead0dba092c58186a081e7002436e8e1701e649da09bc0090cfe096c77f41338b5203c2091c1230263024c078801b0092045c019412f81e2006c02489dd146a284c175805f1f664252091c1150126210208ad2a10011044e339867519d5044608e805f212904062fa800881fb074427481010a39024e00483790dba0f5416e800901261b741bc83d50092)))) (q (q (ReplayFast.packedGroup 6 0xa1c0fb81e31ebe42d414f914c802333cc67581c7022633bc30a934517d5003e00880070036003c673896103be3a3c002400f8022001c00d8015001e001474b828d0281003e0078926802b14a4003801b031e03dc0428004802333ac68b81991a4e16b46014009805a06fa003c007003600440048109002a005c0e78179038638f40334017800e522c00440158496070c1228945291500260038009002a07fc0ed81c914e21aa409f83ad02a20824081818d0369002600a8011000e006c00480ab01e61c0ca42948302aa086c3e28055009e00f2004c007002e008c0ab80bd08d242d40048048802f001c38180150022006c2948037002e0b5407c8135288e11a479b930f034e032404e85671945005e0088529006e001c381801500ce06942b081a71542027465184c30ace032200ac011000e0054a45820704f607ec0118037009a00d42cd881d0811005600881fb127a040417c4011800e00440ec80ab291605540ab8029019e098493b8269044a040412b4011800e0054a45801102ae11a400b40158022001c0118703002a040400d80ff0212070c7ec81a116b9005600380230022005410d8151017a11a401a8017801242d200ac1010023001c008948b02ae02f423480488023001c381813f0046095435a8045255607fc85b85672575001e008850d0042040400380170b3216dc00a8a7d0a5100560108101002e005404b822b0189005e010801503f604040038025006601241fd80168093025485a807300d20a42019c025002214340038529004200540fd8101017e2d1407590b50162022a012c0110a1a001c2948015004204040ff8dfd038603b49d4925b01ca42d404e804b051d00560108101127a485c0194011804200440e38015127a012200bc0eb1689005601081fb04ca00460108101002a16642db893d0396005c00885091fc24154805822b0241005e0108015127a07bc08082690b32171c35b86b50d5a001c00d809100ce1fbc05d81ad1cf6041200ac01b002a33ac011801719962e9c0858b2c802f008408081ff1a6d0056010810103fe005c6798021020207fc0038023039e041c0bc809d0d6a1adc7158105002a0094024805300b201741fd80c480b307fc12b82670711014e0ff91dd04564ea41c44049804204040118107006716fc68a82b3044a02fc01a4025804204040fd839d0565005e3398033003600840118007004a2df45658b9b029a005c3ed8586804b04041c6805300920092029c01b00b22c82024c10103fe020400b849e80670084080801b17122c54012861519dd0096174838d23ca439423d86e68043001c0128b9b004a01240298021002e161c3ed87b300362df45658ba100be483a012c02500a6012433b838d0066016600b932e804b014c03381af0c1e058430680250379014e00385290043008c02486c1000e014c01088bf053e038c85b857303e2071c1c68ac52159008685a80210141012e0fb90b8804342d40258053038601243608239049609148488057216242848578f93211200d401093a92175015e0fc8fb7225e43bc23882a308e5014e00d933d288e02a4025801b267a511c02486c1000e0fec562862f007a42ec36190b68093001c02980af0036012402b80a72169015e0118b150046337c67285f90c1e327454a8277143e045c06e4053815e028c85a801b03921aa402980d3216207e48574053815e028c85a80d90392012c02c808b00ae014a02cc1db0392049c3a2824f011601640a44053a16a072400d8209011602d410d814900a633ec0e8811a8147001c05180ae81b302bc00385290392065428e40cb858e0822024c0af009207fc2f280d8815f02bc0658bb2815f34c4003809d19e602bc229802580460092057c023003604d44738fd8813b348c261938921690096003801b0ac20092024c0490096006c04e8ba91a4e2cbc17480af19d6008c0888ccc815f355c606409d8092012c057809c8197051c81b40af804633ac5d38d5718150276024804b1996006c59681db03921e12024c09d038e057401181af03b61aa400d860f0c1a058402481730379029e00380a387f611a40ed81c9009609ca04ec1930096051c82781df032d0206174838d265247c423d847e80970d340e5801d02f21adc35a80070102027405180a700961c3c28481aa8097007404e8081000e028c0ff83fb24ae012a051c1cb003a05e435b86b50036028c1fd80eb051621241058259117e032a051c01d245e02bc8ee80a3035207b415b85dc815f072c00e8179245e1adc35a80bf21f2142406580ae813b02040e5801d02f2006c07784ad01f6046404e90f9288e38f2057c0af0145046625681cb003a05e400d8119113a51f401a8d15288e028c11080ae823312b40e5801d02f241b40e1807e8147007400d825704b2087405140fb839600740bc86b70d6a029c387939507c250b40d540ef8102001c0e5801d02f21ad400d8025000e42d41fd8081039600740bc86b70d6a006c07581cd04ae096410e881a81d703bc0d44081806600740ff801b014203ac03380810126017c07d8d53162a287c7d68b8881f7291459b827919e503ae85a90b9216205fc0f190ae814342e40fb90b0810302040d74091800e14a2040cba119ca205c69840678036008c024404b839600740bc86b51c56006c6dc802519da096a019c0071026) (q (ReplayFast.packedGroup 6 0xde282800d22e245ec146850f0002416a019c0f3057603cc9bb8bfd036600846918033006e19d426b828d0ede45ec8bb86c903ee276440a403797fa03dc0b18a008067057c76d8e5b01ee12643b640318062001c30a8baa806300c430a88e8806300c430a819c806318542e086c1006200cc40b9331093e03cc2cf4031a40e00c2019ccef2662008c2cf4031871a1e241dd400180b60002017c1b7000100b611a80008053075c0004027848e0002012c241000100860c08000802f05140004015805600540fb81e71e11005678782f1203d004e005800f801e07940f1916c801f459c0fb91648017441c7df90f506a244d2004c009001607940f58f6680173d9414191788013459c7b081e722d5001e0388000800b00040c0807f01ad000600081ff0202001400980150002001c007824f06820812002c001000e074c00a80050016086c44e80090d52064419f820480270054002800b0002007c3548007116214a410283e503a9003e00081db000e074c00a8a71000a006c2018013001e00240938e6701aa039c0d08a7b01bd00560008209000e000400a8039074a004c31540158002001c00981e92a060d12009c001041e003c002800b080e01040008209095203041078005006a00b2007c0050016086c203800103b61aa40f0817d02e649da005c0090002001c00d8023050900260028001003e1aa40428013004e022405c80c70996002c165840d0046005c004400b822a0002002c00b00460014005808501120c540188062800b000400f81db0d52001c00d824d0009002e000801f000e003c086802101520fec0058015004a0d0499e4025800207fc0f485d70c55005600082050002007c29480070e86005401080a90016132c074800f021a006c012818b02350096000801f0016132c0748469098607fc0ed86a9000e074c00d81f504c6068461c851d04ea17440cd40218002007c294800103fe091412581c3004208e484840218002007c06590b500ae000400f806721da44b40c38036801f000400f852903fe001c00d80ff019642d4007948d04721d0a007c02f2005002e25482088003003c003800103b20934541800103b2001c11d803b0036000400380f304da002c7d9813508ca0084012822d046640347fd8fed00520a9c2398f808053015405a8485216900960058021001e009412782610036000400380f3026a076412680ab1f66015410d815302dd009600580210036000400380f3026a003c05581d311660764126947d1f660152010c01b0002001c079813504da070c1258245047242447d980328017001c00081d9049a08ec136800b0472011c0148345004a0082014c1c30156006c08493cb03410086003800103b2093411d80f300d642ba005c00b0042017c1f6800700020764126823b007605c403d8f5e804312e4010800103b2001c11d800f0016093400d87ed08ca02ac0ec801b005208bc54a8aa90b260474537949b05ea1d82014c0ab022611941f9800704da17940558583023a183c4aa81af19ca13440ef84f90f6e1ec43dd87170f7a1d540fe82010a22125c070857900f20b341de4021801e001c00081d9049a37e2007c0010036003c11b800101e60292007c00b000e00040ec824d0042017c0148e8b001d00a607981d9008e101c25c8172804300040ec8007047600ec005824d01e602ac0b88e9d02e6101c8a6809f194e326c0ef915680170004079800b012600040ec8007047603cc126803b0b3e3a74007c1730699002e00081d9000e03cc1268a8c800300040038223003a002c1e4892e8017001c0008223003a003c44684b900160924010400b800e006c061814f0015008600381d31e990056003811f0a320f1a007c001001e0044003801b062a0054011823b0d5a001200ac01d0386001c08789751c79003e007800100ce03b426580c70022001c700886704fa024a007c00100ce003a008c93d0456025a007c00700360c542948021001728c40024001800e006c0078023001600040e18245021e1ad435b814b00cd002e0008029001e002c32d803d007e092c0e1800704724244a1f819f029e00cc10881bb006a0fec0088015216900fe00381d3003604244bf403d801e070c01180070036043c35a86b7005206c471e400b801e070c01180070036002c3a1948d007a043c71e8028807b003c01181c3020200f4203829f026600a201ec00f0386001c00590910046006c3a1948d049600cc0148011225e44b40fc90b509860fec8e78217266500460c381c3000e0c8401b90ef21da3e840fc804300ee42d487084c3057a004201bc2a3038614340038321114e1d3438080f51f6e3ed40fc84a3216a0b1c7de4033800e0c847fd8f81007e3fb2014c067001d002e1188239001e070c01180070036043c35689450b7205a4a468e3d16ba0292000cf27001e42c41788287216a0004036800703a6006c07f90b9098611e4241812321664cf40a790b7001614dc07e9072804b09fc3dc4015a25a07e48974011800e074c047400f802214a401090b5001e1694003801b000a00540428089062a026a010c6550d5e12e40598acc802f001c00d831500090046294800f0b4a001c00d84ad098601442ae8e2b0009003e008800f01b634da007c011001e005c0ef81010131005e00880170ada454a00bc00f0076127c080817722ae) (ReplayFast.packedGroup 5 0x98c00e801500ca005c008401580121aa400d8007039200140bd88b10029007635481db090604a200ac009001e006c09a8fb30029003e004801f0a520014005940503921aa40ed800f0ac247d40b2802f2549003e004800703920014005801f0a52021ca02814903b61aa495a83ed001e005e18787b3197e0992007c00925d1001600f800508d2001c0ed81c904790016004801b003e14a400281c30016003c0d08011000e00b40128027002e2c84096802b1f02007402f81e51fea3fc47ff809f06c100760d087eb212a0ba44e340178012006c00f8205070614a400281c30016003c0d080170056062456780ac802f002400f8529000a070c005800f0342006c7d98fdd03ca3f9a008c0090125003e004801b03923684a46400d804a2514434400b800e076c0e481e104790026004800d003e003c00580111cea004e261806e801f0404006c00f00120724006804d002e070c0128d0f09fe06e4779400d8012001c0e4800f0016005c01183ad003a1424009800d135d004e005801d00dd003e0058009000e007c0e48017003a004c0078b068027002c0048007003a170400f8027038600940168029002604dc3a440299f3e42648558351211d004e00481c9002e002c00e802d043e06e401281c3004e170401481e5212e3e74854908d0026427a014c0090392002c01680250386009c2e080170372424c84d908b214a3e5c009d1eb05421d7a007c4690479002e00481c9002e001c0d14009800e00cc00484ad0046002c0e3825d159d002e004800b00420a7c45f80e30066158c86690db03c64312005c0090046008401981b301fe1424282800d135e000438185b302b609742b190da8013008c01080330366002427f8501027e138c0b5800b04ba158c00981c3001e060c05b823e802703344d7400f804606cc01980210052002432c84ff0a0205ac270800b038600b49a989bd0bbe034422d8503050217e446f400b801e42fa004c021003600cc0d9800b0abe157428385050026002401381c3004a0dec2df8a82802704f411f8503022e17e47f1400b804201bc0058023004200cc2c1802d0bba004c4a381668027251c01a400b8042004c285806f0046008401981b32916009c01a81c3004a00b405f80c10c5a00dc167800b007245dc0fb916e807333ac2c1856d00fa30346ab81588027008c01080330b0606cca428509000a009c0b38025038600b405f80c10c5a00dc1678012806f09741148281221a0cbc0a3856d176500ce01980f304bd00ce079802319be00cc0798bfd0366006c6918b21004200dc01c810d01c60a348b4917b03c645ba01ccb7f14da058c3b091b700e9))) (q (ReplayFast.packedGroup 4 0x2b3a006c0090016000408e8ee10381000e004800100160474002821480030004002800e800300240068321000a002c0018011028e3ecc59b855b003215cc00081b32071004600180ab1629000e006800b021a004400181c30342058c078877115ad00460048fb280072c84006800500160c8459b80030cee4cbc2b381a7032a01140d987030b8900360038aca8017002c003801b1596002400d800b161a0034055801b000e002c0028b31027a2cdc55f8011028e48f43d891b70ed61b1c1938613041a320a008c00d0156006c0058b14801b0014005800d0036003e003813c801b002400380050026002c00d8b2100222b140068aa702720d4c59b80f1001e26dc3b2812b06cd0036004800b0036001400681dd1dd604eca108b111602027c86140138016006c0c28012801b07740064013801204d47ed40118036002c45b400f8012006c5908b37161a3f5c58a400b801e002c0038192801f003c1b4800b000e2d32007c00b000a001c5d9400b8012002c0e082e9212a0fb4132820704850036261802a80173294004800519a648743b3873d0e960ba47719095000a002c055800d0216348a006c08d0b11002e002810b19e5001600f800b000a004c004800b000a007c294802703860032002c009003e14a4041801b001e00141f681db0392) (q (ReplayFast.packedGroup 1 0x2c000811d000a334c0048001001604740e0800316fa0ba43cc8e830cee489c01884a5001a35ac8d88329028632e4158806101560714096820303e6) (ReplayFast.packedGroup 0 0x8400d80070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38017 : (runProg 6 (evenMask 217) (s38017,get4 s38017 0) p38017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s38017 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R Z7128 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z5007,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1756,(R Z5571 u93 93),Z1756,Z1756⟩,⟨Z2732,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4279,(R (R Z7355 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1092 54),Z5258,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1957,(R Z5692 u100 100),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z6516,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4542 u56 56) u120 120),(R Z7595 u28 28),(R u65 Z424 65)⟩,⟨Z1288,Z5372,Z1288,Z1288⟩,⟨(R u108 Z2166 108),(R (R Z5825 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3373,Z6736,Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4723 u56 56) u120 120),(R (R Z7800 u99 99) u111 111),(R Z649 u93 93)⟩,⟨(R Z1547 u93 93),Z5473,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2427,(R (R Z6044 u16 16) u80 80),Z2427,Z2427⟩,⟨Z3611,(R (R Z6886 u16 16) u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,(R Z7157 u99 99),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5027,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1790,(R Z5597 u100 100),Z1790,Z1790⟩,⟨(R Z2850 u56 56),(R Z6362 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z290,(R Z4322 u100 100),(R (R (R Z7434 u16 16) u28 28) u80 80),Z290⟩,⟨(R u7 Z1132 7),Z5298,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5731,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3114 108),(R Z6574 u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z465,Z4590,(R Z7647 u28 28),Z465⟩,⟨Z1341,(R (R Z5400 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2271 108),(R (R Z5850 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3430,(R (R Z6779 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4934 u56 56) u120 120),Z7848,(R Z699 u80 80)⟩,⟨Z1588,(R (R Z5496 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u121 Z2548 121),Z6084,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R Z6949 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R (R Z7197 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R Z5053 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,Z5630,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6416,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4390 u93 93),(R (R (R Z7461 u16 16) u80 80) u99 99),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5319,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,Z5767,Z2071,Z2071⟩,⟨Z3211,(R Z6634 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z497 12),Z4642,(R Z7740 u28 28),(R u12 Z497 12)⟩,⟨Z1384,(R Z5422 u93 93),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z5954,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3488,Z6810,Z3488,Z3488⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4954 u100 100),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1634,(R Z5515 u93 93),Z1634,Z1634⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,⟨Z3719,(R Z7017 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4230,Z7270,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5218 u117 117),Z1038,Z1038⟩,⟨(R Z1922 u117 117),Z5652,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4450,(R Z7502 u28 28),(R u7 Z341 7)⟩,⟨Z1222,Z5345,Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z5802,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3315 u120 120),Z6688,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),Z4692,(R (R Z7767 u28 28) u111 111),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R Z5439 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2394 126),(R Z5992 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,Z6848,Z3563,Z3563⟩⟩,⟨⟨Z881,(R Z4978 u93 93),Z881,Z881⟩,⟨(R u65 Z1692 65),(R Z5549 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u99 99),Z6248,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3763,(R (R Z7076 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R (R Z7134 u28 28) u111 111),(R u1 Z15 1)⟩,⟨Z910,Z5013,Z910,Z910⟩,⟨(R Z1760 u100 100),(R (R Z5577 u93 93) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R (R Z6322 u16 16) u80 80) u99 99),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4291,(R (R (R Z7401 u16 16) u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨(R Z1971 u118 118),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3056 121),(R Z6538 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4547,Z7604,(R u65 Z431 65)⟩,⟨Z1317,Z5377,Z1317,Z1317⟩,⟨(R u108 Z2177 108),(R (R Z5829 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3380,(R Z6741 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z657,(R (R Z4728 u56 56) u120 120),Z7810,Z657⟩,⟨Z1556,(R (R Z5478 u56 56) u120 120),Z1556,Z1556⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6054,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3616,(R (R Z6902 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,Z7166,(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R (R Z5033 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z5610,Z1822,Z1822⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6374 u99 99),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z294,(R (R Z4358 u56 56) u120 120),(R (R Z7439 u16 16) u80 80),Z294⟩,⟨(R u7 Z1141 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z5739 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6592 u111 111),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z483,Z4602,(R Z7671 u99 99),Z483⟩,⟨(R Z1363 u28 28),(R (R Z5405 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3439,(R (R Z6784 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z703,Z4939,Z703,Z703⟩,⟨(R Z1600 u93 93),Z5502,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u54 Z2573 54),(R (R Z6112 u16 16) u80 80),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3670,(R Z6972 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4112 u56 56) u120 120),(R Z7228 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1014 84),(R Z5196 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1888,Z5638,Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6428,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4402 u93 93),(R (R (R Z7468 u16 16) u80 80) u99 99),(R u71 Z327 71)⟩,⟨Z1177,(R Z5323 u117 117),Z1177,Z1177⟩,⟨(R Z2080 u120 120),Z5778,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6646 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4662 u56 56) u120 120),(R (R Z7745 u28 28) u111 111),Z519⟩,⟨Z1390,(R Z5426 u93 93),Z1390,Z1390⟩,⟨(R Z2345 u111 111),Z5964,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3495,Z6816,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z823 1),Z4960,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1650,(R Z5519 u93 93),Z1650,Z1650⟩,⟨Z2632,Z6192,Z2632,Z2632⟩,⟨Z3737,(R Z7043 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4244 u56 56) u120 120),(R Z7277 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5227 u93 93),Z1049,Z1049⟩,⟨(R u54 Z1927 54),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3018,(R Z6484 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4464,(R Z7515 u99 99),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R (R Z5349 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5807 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,Z6712,Z3320,Z3320⟩⟩,⟨⟨Z609,(R (R Z4699 u56 56) u120 120),(R Z7773 u111 111),Z609⟩,⟨Z1461,(R (R Z5450 u100 100) u117 117),Z1461,Z1461⟩,⟨Z2405,(R Z6002 u99 99),Z2405,Z2405⟩,⟨Z3570,(R Z6856 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R Z887 u20 20),Z4984,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5553 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,Z6264,Z2669,Z2669⟩,⟨Z3806,Z7083,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7140,(R u65 Z19 65)⟩,⟨Z935,(R Z5017 u117 117),Z935,Z935⟩,⟨(R Z1764 u100 100),(R (R Z5583 u93 93) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R (R Z6340 u16 16) u80 80) u111 111),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z269,(R (R Z4301 u56 56) u120 120),(R (R (R Z7413 u16 16) u28 28) u80 80),Z269⟩,⟨Z1116,(R (R Z5274 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1977,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1977,Z1977⟩,⟨(R u121 Z3060 121),(R Z6548 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z446,(R Z4575 u117 117),Z7625,Z446⟩,⟨Z1326,Z5381,Z1326,Z1326⟩,⟨(R Z2210 u44 44),(R (R Z5835 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3386,Z6747,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4925 u100 100),(R Z7821 u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨Z1563,Z5483,Z1563,Z1563⟩,⟨Z2507,(R Z6062 u28 28),Z2507,Z2507⟩,⟨Z3621,(R (R Z6933 u16 16) u80 80),Z3621,Z3621⟩⟩⟩,⟨⟨⟨Z35,Z4072,(R (R Z7188 u16 16) u80 80),Z35⟩,⟨(R u84 Z1002 84),Z5042,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1830,Z5619,Z1830,Z1830⟩,⟨(R Z2877 u117 117),Z6384,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4364,(R (R (R (R Z7446 u16 16) u28 28) u80 80) u99 99),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R Z5748 u117 117),Z2041,Z2041⟩,⟨(R u126 Z3199 126),(R Z6604 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4619,(R Z7692 u28 28),(R Z487 u76 76)⟩,⟨Z1368,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1368,Z1368⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5861 u56 56) u120 120),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3446,(R (R Z6788 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),Z4946,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1604,(R (R Z5506 u56 56) u120 120),Z1604,Z1604⟩,⟨Z2590,Z6128,Z2590,Z2590⟩,⟨Z3707,(R Z6985 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R Z7252 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),(R Z5204 u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1897,(R Z5643 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6442,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R (R Z7473 u16 16) u80 80) u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5330 u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),(R (R Z5786 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3261 u111 111),Z6654,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z540 u76 76),Z4674,(R (R Z7749 u28 28) u99 99),(R Z540 u76 76)⟩,⟨Z1421,(R Z5430 u93 93),Z1421,Z1421⟩,⟨(R u126 Z2380 126),Z5974,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z6839 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z4965,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u80 80),(R (R Z5530 u93 93) u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2640,(R Z6208 u99 99),Z2640,Z2640⟩,⟨Z3752,(R (R Z7068 u16 16) u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4263,(R (R Z7295 u16 16) u80 80),(R u12 Z159 12)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5234 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1937,(R (R Z5676 u100 100) u117 117),Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z6494 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4484 u100 100),(R Z7526 u28 28),Z387⟩,⟨(R u57 Z1248 57),(R Z5357 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R (R Z5814 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3326,Z6717,Z3326,Z3326⟩⟩,⟨⟨Z623,(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z7780 u99 99),Z623⟩,⟨(R (R Z1472 u30 30) u61 61),Z5455,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2412,Z6010,Z2412,Z2412⟩,⟨Z3589,(R Z6864 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z895,Z4990,Z895,Z895⟩,⟨Z1723,(R Z5560 u93 93),Z1723,Z1723⟩,⟨(R u84 Z2696 84),(R Z6284 u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3830,Z7093,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,Z7147,(R u65 Z23 65)⟩,⟨Z943,Z5023,Z943,Z943⟩,⟨Z1773,(R Z5590 u100 100),Z1773,Z1773⟩,⟨Z2838,Z6354,Z2838,Z2838⟩⟩,⟨⟨Z285,Z4312,(R (R Z7421 u16 16) u80 80),Z285⟩,⟨(R Z1126 u118 118),(R Z5288 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z5717,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6562 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4580 u56 56) u120 120),(R Z7633 u28 28),(R u12 Z453 12)⟩,⟨Z1337,Z5390,Z1337,Z1337⟩,⟨(R u108 Z2219 108),(R Z5839 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3422,Z6762,Z3422,Z3422⟩⟩,⟨⟨Z686,Z4930,(R (R Z7831 u99 99) u111 111),Z686⟩,⟨Z1579,Z5489,Z1579,Z1579⟩,⟨(R u121 Z2535 121),(R Z6074 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R (R (R Z6939 u16 16) u80 80) u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R (R Z7193 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),(R Z5047 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1839 u44 44),Z5624,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2945 57),Z6400,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4375 u93 93) u100 100),(R (R (R Z7451 u16 16) u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5315 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),(R (R Z5758 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3205 126),Z6622,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z491,(R Z4635 u117 117),Z7732,Z491⟩,⟨Z1375,Z5417,Z1375,Z1375⟩,⟨Z2313,Z5868,Z2313,Z2313⟩,⟨Z3452,Z6795,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z725 7),Z4950,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u118 118),Z6152,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3713,(R Z6995 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4212,(R Z7262 u111 111),(R u65 Z71 65)⟩,⟨(R u84 Z1022 84),Z5209,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1908,(R Z5648 u117 117),Z1908,Z1908⟩,⟨(R u121 Z2961 121),Z6450,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4416 u93 93),(R (R Z7481 u16 16) u80 80),(R u7 Z335 7)⟩,⟨Z1210,(R Z5338 u93 93),Z1210,Z1210⟩,⟨(R u57 Z2097 57),(R (R Z5793 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3294 126),Z6672,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4683 u56 56) u120 120),(R Z7754 u28 28),(R u12 Z548 12)⟩,⟨Z1427,Z5435,Z1427,Z1427⟩,⟨(R u126 Z2388 126),Z5984,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,(R Z6843 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R Z4972 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5541 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u99 99),Z6232,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3758,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,Z4271,(R (R Z7301 u16 16) u80 80),Z194⟩,⟨(R u54 Z1080 54),(R (R Z5244 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1951,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1951,Z1951⟩,⟨(R u57 Z3032 57),(R Z6506 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4510 u100 100),Z7572,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5362 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5820 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3337,Z6732,Z3337,Z3337⟩⟩,⟨⟨Z632,(R Z4715 u117 117),Z7789,Z632⟩,⟨(R u126 Z1542 126),(R (R Z5461 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2420,Z6024,Z2420,Z2420⟩,⟨Z3595,(R Z6875 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z902 84),(R Z5000 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,(R Z5564 u93 93),Z1743,Z1743⟩,⟨(R u54 Z2722 54),(R (R Z6300 u16 16) u80 80),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3840,(R Z7108 u28 28),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R Z7129 u28 28),(R u1 Z6 1)⟩,⟨Z907,(R Z5008 u117 117),Z907,Z907⟩,⟨Z1757,(R Z5572 u93 93),Z1757,Z1757⟩,⟨Z2735,(R (R Z6316 u16 16) u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4280,(R Z7357 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5262,Z1103,Z1103⟩,⟨Z1961,(R Z5693 u100 100),Z1961,Z1961⟩,⟨(R u121 Z3047 121),(R Z6524 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4543 u56 56) u120 120),(R Z7596 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5374,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2171,Z5826,Z2171,Z2171⟩,⟨Z3375,(R Z6738 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4724 u56 56) u120 120),(R Z7801 u99 99),(R Z650 u93 93)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨Z3613,Z6893,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4057,Z7158,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5029,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1791,Z5601,Z1791,Z1791⟩,⟨Z2868,(R Z6364 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z291,Z4331,(R (R Z7435 u16 16) u80 80),Z291⟩,⟨(R u7 Z1135 7),(R Z5299 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3116 108),(R Z6576 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z472,Z4591,(R Z7651 u28 28),Z472⟩,⟨Z1358,Z5402,Z1358,Z1358⟩,⟨(R u108 Z2274 108),(R (R Z5851 u56 56) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3433,(R (R Z6780 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z700 u80 80),Z4935,(R Z7852 u111 111),(R Z700 u80 80)⟩,⟨Z1589,Z5498,Z1589,Z1589⟩,⟨(R Z2556 u117 117),(R Z6092 u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,(R Z6952 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4109 u56 56) u120 120),(R (R (R Z7199 u16 16) u80 80) u111 111),(R u1 Z44 1)⟩,⟨(R u84 Z1011 84),(R (R Z5054 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1879,Z5631,Z1879,Z1879⟩,⟨(R u121 Z2950 121),Z6420,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u93 93),(R (R Z7463 u16 16) u80 80),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5771 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3231,(R Z6636 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z499 12),Z4644,(R (R Z7741 u28 28) u99 99),(R u12 Z499 12)⟩,⟨Z1386,(R Z5423 u93 93),Z1386,Z1386⟩,⟨Z2339,Z5956,Z2339,Z2339⟩,⟨Z3489,(R Z6811 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z811,Z4956,Z811,Z811⟩,⟨Z1637,(R Z5516 u93 93),Z1637,Z1637⟩,⟨Z2619,(R (R Z6176 u16 16) u80 80),Z2619,Z2619⟩,⟨Z3722,(R Z7020 u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4234,(R Z7272 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z5219 u56 56) u120 120),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R Z5657 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6468 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4458 u56 56) u120 120),(R Z7505 u99 99),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5346,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),(R Z5803 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z6704 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z599,(R Z4694 u117 117),(R Z7768 u28 28),Z599⟩,⟨(R u84 Z1438 84),(R (R Z5440 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2402,Z5996,Z2402,Z2402⟩,⟨Z3564,(R Z6849 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z882,(R Z4979 u100 100),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5550 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2665 u99 99),Z6252,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3764,(R (R Z7077 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R Z7135 u28 28),(R u1 Z16 1)⟩,⟨Z915,Z5014,Z915,Z915⟩,⟨(R Z1761 u100 100),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R (R Z6324 u16 16) u80 80) u99 99),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z247,Z4292,(R (R Z7403 u16 16) u80 80),Z247⟩,⟨Z1108,Z5268,Z1108,Z1108⟩,⟨(R Z1974 u118 118),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3057 121),(R Z6540 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,Z4559,Z7610,Z436⟩,⟨Z1320,(R Z5378 u117 117),Z1320,Z1320⟩,⟨Z2187,Z5831,Z2187,Z2187⟩,⟨Z3382,Z6743,Z3382,Z3382⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4730,(R Z7815 u111 111),(R (R Z673 u16 16) u30 30)⟩,⟨Z1557,Z5480,Z1557,Z1557⟩,⟨(R u108 Z2491 108),Z6056,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3618,Z6915,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4067 u93 93),(R Z7170 u111 111),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5034,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1824,(R (R Z5614 u56 56) u120 120),Z1824,Z1824⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6376 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z295,(R (R Z4359 u56 56) u120 120),(R (R Z7442 u16 16) u80 80),Z295⟩,⟨(R u7 Z1143 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z5740 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6596,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R (R Z4610 u56 56) u120 120),Z7687,Z484⟩,⟨(R Z1364 u28 28),Z5407,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5858 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3441,(R (R Z6785 u16 16) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z704 u80 80),Z4942,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1601 u93 93),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2576,Z6114,Z2576,Z2576⟩,⟨Z3675,(R Z6975 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,Z7232,(R u65 Z64 65)⟩,⟨(R u84 Z1015 84),Z5197,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1893,(R Z5639 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6430,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4409 u56 56) u93 93) u120 120),(R (R (R Z7469 u16 16) u80 80) u99 99),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5324 u56 56) u120 120),Z1182,Z1182⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5780 u56 56) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3258 u111 111),(R Z6648 u99 99),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z531,(R (R Z4663 u56 56) u120 120),(R Z7746 u28 28),Z531⟩,⟨Z1391,(R (R Z5427 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2346,Z5968,Z2346,Z2346⟩,⟨Z3498,Z6817,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1653 u80 80),(R Z5520 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2634,(R Z6196 u28 28),Z2634,Z2634⟩,⟨Z3738,Z7048,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4246,Z7285,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5229 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,(R Z5671 u100 100),Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z6486,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4468,Z7520,(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5350,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R (R Z5808 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨Z615,(R (R Z4700 u56 56) u120 120),Z7774,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5451 u56 56) u100 100) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2406,(R Z6004 u99 99),Z2406,Z2406⟩,⟨Z3572,Z6858,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z891 84),(R Z4987 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1706 u99 99),(R (R (R Z5556 u56 56) u93 93) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2674,(R Z6268 u99 99),Z2674,Z2674⟩,⟨Z3821,Z7084,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7143,(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R Z5018 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1767,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1767,Z1767⟩,⟨Z2825,(R (R Z6344 u16 16) u80 80),Z2825,Z2825⟩⟩,⟨⟨Z270,(R (R Z4303 u56 56) u120 120),(R (R Z7415 u16 16) u80 80),Z270⟩,⟨Z1119,Z5279,Z1119,Z1119⟩,⟨(R u7 Z1981 7),(R Z5707 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z6550 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z450,(R (R Z4577 u56 56) u120 120),(R Z7630 u111 111),Z450⟩,⟨Z1328,Z5384,Z1328,Z1328⟩,⟨(R Z2212 u44 44),(R (R Z5836 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3388,(R (R Z6749 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4926,(R (R Z7824 u99 99) u111 111),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1566,(R (R Z5485 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R Z6064 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4079,(R (R Z7189 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),(R Z5043 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1831,Z5620,Z1831,Z1831⟩,⟨(R u57 Z2939 57),(R Z6392 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4368,(R (R (R Z7447 u16 16) u28 28) u80 80),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2043,(R (R Z5750 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u126 Z3200 126),Z6610,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4620,(R Z7696 u28 28),(R Z488 u76 76)⟩,⟨Z1369,(R Z5414 u117 117),Z1369,Z1369⟩,⟨Z2295,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2295,Z2295⟩,⟨Z3447,(R (R (R Z6790 u16 16) u80 80) u111 111),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),Z4947,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u93 93),(R (R Z5507 u56 56) u120 120),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2596,(R Z6132 u28 28),Z2596,Z2596⟩,⟨Z3708,Z6990,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R (R Z7254 u28 28) u111 111),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R (R Z5205 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1898,(R (R Z5644 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6444,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4413 u93 93),(R (R Z7474 u16 16) u80 80),(R u71 Z332 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5332 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),(R (R Z5787 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3263 u111 111),Z6656,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z541 u76 76),Z4676,(R (R (R Z7751 u28 28) u99 99) u111 111),(R Z541 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5431 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2382 126),Z5976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3506,(R Z6840 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z4966 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u80 80),(R (R Z5531 u93 93) u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2643,Z6212,Z2643,Z2643⟩,⟨Z3754,(R (R Z7069 u16 16) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4264,(R (R (R Z7297 u16 16) u28 28) u80 80),(R Z164 u20 20)⟩,⟨Z1076,Z5238,Z1076,Z1076⟩,⟨(R u54 Z1940 54),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3029 57),(R Z6496 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4486 u100 100),(R Z7530 u28 28),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R (R Z5359 u100 100) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,(R (R Z5815 u56 56) u120 120),Z2145,Z2145⟩,⟨Z3327,Z6719,Z3327,Z3327⟩⟩,⟨⟨Z625,(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7781 u99 99),Z625⟩,⟨(R Z1473 u61 61),Z5456,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2413,Z6012,Z2413,Z2413⟩,⟨Z3591,(R (R Z6866 u99 99) u111 111),Z3591,Z3591⟩⟩,⟨⟨Z897,(R Z4995 u100 100),Z897,Z897⟩,⟨Z1724,(R Z5561 u93 93),Z1724,Z1724⟩,⟨(R u84 Z2701 84),Z6288,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3833,Z7102,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3939,Z7150,(R u65 Z24 65)⟩,⟨(R u84 Z945 84),Z5024,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1779,(R Z5591 u100 100),Z1779,Z1779⟩,⟨Z2839,Z6356,Z2839,Z2839⟩⟩,⟨⟨Z287,(R Z4315 u93 93),(R (R Z7426 u16 16) u80 80),Z287⟩,⟨(R Z1127 u118 118),(R (R Z5289 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),Z5719,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6564 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z454 12),Z4583,(R Z7636 u99 99),(R u12 Z454 12)⟩,⟨Z1338,(R (R Z5394 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u108 Z2225 108),(R (R Z5840 u56 56) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3424,(R (R Z6764 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z687,Z4931,(R Z7832 u99 99),Z687⟩,⟨Z1584,(R (R Z5491 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u121 Z2541 121),(R Z6076 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R (R Z6940 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4091,(R (R Z7194 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R (R Z5048 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1842 u44 44),Z5625,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z2946 57),Z6404,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4383 u93 93),(R (R (R Z7452 u16 16) u28 28) u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5316,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5761,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3206 126),Z6628,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4637 u56 56) u120 120),(R Z7733 u28 28),(R Z492 u76 76)⟩,⟨Z1377,(R Z5418 u93 93),Z1377,Z1377⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,Z6806,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),Z4951,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5512 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2610,Z6162,Z2610,Z2610⟩,⟨Z3715,(R Z6996 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z87,Z4214,Z7263,Z87⟩,⟨Z1023,(R Z5210 u100 100),Z1023,Z1023⟩,⟨Z1919,(R Z5649 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4420 u93 93),(R (R (R Z7486 u16 16) u80 80) u111 111),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),(R Z5339 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2099 57),Z5795,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),(R Z6680 u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R Z4684 u56 56) u120 120),(R (R Z7760 u28 28) u111 111),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1429 84),Z5436,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2390 126),Z5986,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R (R Z6845 u28 28) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),(R Z4973 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5543 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R (R Z6236 u16 16) u80 80),Z2661,Z2661⟩,⟨Z3759,(R (R Z7073 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4272,(R (R Z7302 u16 16) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨Z1952,(R Z5685 u100 100),Z1952,Z1952⟩,⟨(R u57 Z3033 57),(R Z6508 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4519,(R Z7588 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5367,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5821,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,(R (R Z6733 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z638,(R Z4716 u117 117),(R Z7794 u111 111),Z638⟩,⟨(R u126 Z1544 126),Z5465,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2424,Z6028,Z2424,Z2424⟩,⟨Z3596,Z6876,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z903 84),(R Z5001 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1744,(R Z5565 u93 93),Z1744,Z1744⟩,⟨(R u54 Z2723 54),(R (R Z6304 u16 16) u80 80),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3854,(R Z7118 u28 28),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R (R Z7130 u28 28) u99 99),(R u1 Z7 1)⟩,⟨Z908,(R (R Z5009 u56 56) u120 120),Z908,Z908⟩,⟨Z1758,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1758,Z1758⟩,⟨(R Z2745 u61 61),(R (R Z6318 u16 16) u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4283,(R Z7367 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5264 u117 117),Z1104,Z1104⟩,⟨Z1963,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1963,Z1963⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4544 u56 56) u120 120),(R Z7598 u99 99),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2173 108),Z5827,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3376,Z6739,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4726 u56 56) u120 120),Z7806,(R Z651 u93 93)⟩,⟨Z1554,Z5476,Z1554,Z1554⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6048,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3614,Z6895,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4059,(R Z7164 u111 111),(R u65 Z29 65)⟩,⟨Z969,Z5030,Z969,Z969⟩,⟨Z1819,(R (R Z5605 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2869,Z6368,Z2869,Z2869⟩⟩,⟨⟨Z292,Z4335,(R (R Z7436 u16 16) u80 80),Z292⟩,⟨(R u7 Z1137 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5734 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3117 108),Z6580,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z473,Z4595,Z7654,Z473⟩,⟨Z1360,Z5403,Z1360,Z1360⟩,⟨(R u108 Z2280 108),(R (R Z5854 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3434,(R (R Z6782 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z701 u80 80),Z4937,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1597,(R Z5499 u117 117),Z1597,Z1597⟩,⟨Z2560,Z6094,Z2560,Z2560⟩,⟨Z3663,Z6957,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4110 u56 56) u120 120),(R (R Z7200 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z1012 84),(R (R Z5055 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1882,Z5636,Z1882,Z1882⟩,⟨(R u121 Z2951 121),(R Z6422 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4392 u93 93),(R (R (R Z7465 u16 16) u80 80) u111 111),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5321,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),(R Z5775 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6642 u99 99) u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4646,(R Z7742 u28 28),(R u12 Z500 12)⟩,⟨Z1388,(R Z5424 u93 93),Z1388,Z1388⟩,⟨(R Z2342 u111 111),Z5958,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3491,Z6812,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),Z4958,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,(R (R Z5517 u93 93) u117 117),Z1641,Z1641⟩,⟨Z2620,Z6184,Z2620,Z2620⟩,⟨Z3733,Z7036,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),(R Z7273 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5221,Z1046,Z1046⟩,⟨Z1924,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4459 u56 56) u120 120),Z7510,(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),Z5347,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2121 121),(R (R Z5804 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,(R Z6708 u111 111),Z3318,Z3318⟩⟩,⟨⟨Z603,(R Z4696 u117 117),(R Z7769 u99 99),Z603⟩,⟨(R Z1443 u76 76),Z5441,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2403,Z5998,Z2403,Z2403⟩,⟨Z3566,Z6851,Z3566,Z3566⟩⟩,⟨⟨Z884,Z4981,Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z5551 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,(R Z6256 u28 28),Z2666,Z2666⟩,⟨Z3789,(R (R (R Z7079 u16 16) u80 80) u111 111),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R Z7136 u28 28),(R u1 Z17 1)⟩,⟨Z917,Z5015,Z917,Z917⟩,⟨(R Z1762 u100 100),(R Z5580 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6328 u16 16) u80 80),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z267,Z4294,(R (R Z7406 u16 16) u80 80),Z267⟩,⟨Z1113,Z5271,Z1113,Z1113⟩,⟨(R Z1975 u118 118),(R (R Z5703 u100 100) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),(R (R Z6542 u28 28) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,Z4570,(R (R Z7615 u99 99) u111 111),Z440⟩,⟨Z1322,(R (R Z5379 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2189,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2189,Z2189⟩,⟨Z3384,(R Z6745 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4921,Z7817,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1560,Z5481,Z1560,Z1560⟩,⟨(R u108 Z2497 108),Z6058,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3619,Z6930,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4068 u93 93),(R (R Z7173 u16 16) u80 80),(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),Z5035,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨(R (R Z2875 u117 117) u120 120),Z6380,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z296,(R (R Z4360 u56 56) u120 120),(R (R (R Z7444 u16 16) u28 28) u80 80),Z296⟩,⟨(R u7 Z1145 7),(R Z5308 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R (R Z5744 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u126 Z3195 126),Z6600,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z485,(R (R Z4611 u56 56) u120 120),(R Z7689 u28 28),Z485⟩,⟨(R Z1365 u28 28),(R (R Z5409 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5859 u117 117),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3443,(R (R (R Z6786 u16 16) u80 80) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z705,Z4944,Z705,Z705⟩,⟨(R Z1602 u93 93),(R Z5504 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u54 Z2579 54),Z6118,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3689,Z6980,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R Z7248 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),Z5198,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1894,(R (R Z5640 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6432,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4410 u56 56) u93 93) u120 120),(R (R (R (R Z7471 u16 16) u80 80) u99 99) u111 111),(R u71 Z329 71)⟩,⟨Z1184,Z5326,Z1184,Z1184⟩,⟨(R (R Z2082 u100 100) u120 120),Z5782,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3259,(R Z6650 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z535,(R (R Z4664 u56 56) u120 120),(R Z7747 u28 28),Z535⟩,⟨Z1392,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1392,Z1392⟩,⟨(R Z2347 u111 111),(R (R Z5970 u16 16) u80 80),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3500,Z6818,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4963 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,(R (R Z5524 u93 93) u100 100),Z1654,Z1654⟩,⟨Z2635,Z6200,Z2635,Z2635⟩,⟨Z3739,(R Z7050 u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,Z4247,(R (R Z7293 u16 16) u80 80),Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u54 Z1930 54),(R Z5672 u100 100),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3020 57),Z6488,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4478 u100 100),(R Z7523 u28 28),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),Z5351,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z5810,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6715,Z3322,Z3322⟩⟩,⟨⟨Z620,Z4702,(R Z7777 u99 99),Z620⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5452 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z6006,Z2407,Z2407⟩,⟨Z3574,(R Z6860 u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4988 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,(R Z5558 u93 93),Z1712,Z1712⟩,⟨Z2680,Z6272,Z2680,Z2680⟩,⟨Z3823,(R Z7085 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7145 u99 99),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5019,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1768,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1768,Z1768⟩,⟨Z2836,(R (R Z6348 u16 16) u80 80),Z2836,Z2836⟩⟩,⟨⟨Z271,Z4307,(R (R (R Z7416 u16 16) u80 80) u99 99),Z271⟩,⟨(R Z1124 u118 118),(R (R Z5282 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),Z5711,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6552 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z451 12),(R (R Z4578 u56 56) u120 120),(R Z7631 u111 111),(R u12 Z451 12)⟩,⟨Z1331,(R (R Z5387 u56 56) u120 120),Z1331,Z1331⟩,⟨(R Z2213 u44 44),Z5837,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3390,Z6751,Z3390,Z3390⟩⟩,⟨⟨Z683,Z4927,(R Z7825 u99 99),Z683⟩,⟨Z1569,Z5486,Z1569,Z1569⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R (R Z6937 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R (R Z7191 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R (R Z5044 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1834,(R Z5621 u117 117),Z1834,Z1834⟩,⟨(R u57 Z2940 57),Z6394,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4371 u93 93),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5313 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R (R Z5751 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 Z3202 126),Z6612,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4623,Z7703,(R Z489 u76 76)⟩,⟨Z1372,(R (R Z5415 u56 56) u120 120),Z1372,Z1372⟩,⟨Z2308,(R (R Z5866 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3449,(R (R Z6791 u16 16) u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),(R Z4948 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z5508,Z1606,Z1606⟩,⟨Z2602,Z6138,Z2602,Z2602⟩,⟨Z3710,(R Z6993 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,(R Z7255 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1020 84),Z5206,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1899,Z5646,Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z6446,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4414 u93 93),(R (R Z7477 u16 16) u80 80),(R u71 Z333 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5334 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2091 57),Z5790,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3291 126),(R Z6664 u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4681 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),(R Z543 u76 76)⟩,⟨Z1424,Z5433,Z1424,Z1424⟩,⟨(R u126 Z2384 126),Z5978,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,(R (R Z6841 u28 28) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R Z4969 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1658 u80 80),(R Z5534 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2644,Z6216,Z2644,Z2644⟩,⟨Z3756,(R (R Z7070 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4266 u100 100),(R (R Z7299 u16 16) u80 80),(R u84 Z179 84)⟩,⟨Z1077,Z5241,Z1077,Z1077⟩,⟨(R u54 Z1943 54),(R Z5679 u100 100),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3030 57),Z6500,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4502 u56 56) u100 100) u120 120),Z7537,(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5816,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3328,Z6720,Z3328,Z3328⟩⟩,⟨⟨Z626,(R (R (R Z4712 u56 56) u117 117) u120 120),Z7785,Z626⟩,⟨(R u126 Z1539 126),Z5458,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2415,(R Z6020 u111 111),Z2415,Z2415⟩,⟨Z3593,(R Z6867 u99 99),Z3593,Z3593⟩⟩,⟨⟨Z899,(R (R Z4998 u100 100) u117 117),Z899,Z899⟩,⟨Z1726,(R (R Z5562 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u84 Z2707 84),Z6292,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3835,Z7105,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R Z7153 u99 99),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R Z5025 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1787,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1787,Z1787⟩,⟨Z2840,Z6358,Z2840,Z2840⟩⟩,⟨⟨Z288,(R Z4316 u93 93),(R (R (R Z7427 u16 16) u80 80) u99 99),Z288⟩,⟨(R Z1128 u118 118),Z5291,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5722 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3105 108),(R Z6568 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u12 Z456 12),Z4586,Z7641,(R u12 Z456 12)⟩,⟨Z1339,Z5395,Z1339,Z1339⟩,⟨(R (R Z2241 u99 99) u111 111),(R (R Z5844 u56 56) u120 120),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3425,(R Z6769 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z695,Z4932,Z7835,Z695⟩,⟨Z1585,Z5493,Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6080,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R (R Z6941 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R (R (R Z7195 u16 16) u80 80) u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5050,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1843 u44 44),Z5626,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u57 Z2947 57),Z6408,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4387 u93 93),(R (R Z7456 u16 16) u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5317,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),(R (R Z5765 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3209 126),(R Z6630 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,(R (R Z4638 u56 56) u120 120),(R (R Z7734 u28 28) u99 99),Z493⟩,⟨Z1378,(R (R Z5419 u93 93) u100 100),Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,Z6807,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4952 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5513 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6164,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3716,(R Z7000 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z4218,(R Z7265 u99 99),Z88⟩,⟨Z1025,Z5211,Z1025,Z1025⟩,⟨(R Z1920 u117 117),(R (R Z5650 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6456 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4422 u100 100),(R (R Z7488 u16 16) u80 80),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),Z5342,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2112 121),Z5796,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3303 126),Z6682,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4687,(R Z7761 u28 28),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u84 Z1431 84),Z5437,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2391 126),Z5988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,(R Z6846 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z859,(R (R (R Z4976 u56 56) u93 93) u120 120),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5544 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u99 99),Z6240,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3760,(R (R Z7074 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4275,(R (R Z7305 u16 16) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5249 u100 100),Z1088,Z1088⟩,⟨Z1954,(R Z5686 u100 100),Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z6512,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4523,(R (R Z7590 u28 28) u99 99),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5369 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5823,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3351,Z6734,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u93 93),(R Z4720 u117 117),Z7796,(R Z646 u93 93)⟩,⟨(R u126 Z1545 126),(R (R Z5470 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2425,Z6036,Z2425,Z2425⟩,⟨Z3609,(R Z6881 u111 111),Z3609,Z3609⟩⟩,⟨⟨(R u84 Z904 84),Z5003,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1746,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1746,Z1746⟩,⟨(R u54 Z2726 54),(R (R Z6308 u16 16) u80 80),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3858,Z7123,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R Z7132 u28 28),(R u1 Z10 1)⟩,⟨Z909,Z5010,Z909,Z909⟩,⟨(R Z1759 u100 100),(R Z5576 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6320 u16 16) u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4284,Z7368,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5265 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1968,(R Z5696 u100 100),Z1968,Z1968⟩,⟨(R u121 Z3055 121),(R Z6536 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4546,Z7603,(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5376,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),(R Z5828 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3378,Z6740,Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z4727 u56 56) u120 120),(R Z7809 u111 111),Z652⟩,⟨Z1555,(R Z5477 u117 117),Z1555,Z1555⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6052,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3615,Z6896,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4060,Z7165,(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z5031,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,Z5609,Z1821,Z1821⟩,⟨(R (R Z2872 u117 117) u120 120),Z6372,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z293,Z4350,(R (R (R Z7437 u16 16) u80 80) u99 99),Z293⟩,⟨(R u7 Z1139 7),Z5301,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5738,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3119,Z6584,Z3119,Z3119⟩⟩,⟨⟨Z476,Z4600,Z7659,Z476⟩,⟨(R Z1362 u28 28),(R Z5404 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5856,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3437,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z702 u80 80),(R Z4938 u93 93),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1598,(R (R Z5500 u56 56) u120 120),Z1598,Z1598⟩,⟨(R u54 Z2567 54),Z6100,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3668,(R Z6961 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4111 u56 56) u120 120),(R Z7220 u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z5056,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,Z5637,Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z6424 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4396 u93 93),(R (R Z7466 u16 16) u80 80),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5322,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5776 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6644 u99 99) u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4648,(R Z7743 u28 28),(R u12 Z503 12)⟩,⟨Z1389,(R Z5425 u93 93),Z1389,Z1389⟩,⟨(R Z2344 u111 111),Z5960,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3493,Z6813,Z3493,Z3493⟩⟩,⟨⟨(R u1 Z817 1),Z4959,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1643,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1643,Z1643⟩,⟨Z2623,Z6188,Z2623,Z2623⟩,⟨Z3735,(R (R Z7038 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4242 u56 56) u120 120),(R Z7276 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z5222 u93 93),Z1047,Z1047⟩,⟨Z1925,(R Z5661 u100 100),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6476,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4460 u56 56) u120 120),(R Z7512 u28 28),(R u71 Z363 71)⟩,⟨Z1235,(R Z5348 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5806,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z6710,Z3319,Z3319⟩⟩,⟨⟨Z606,(R (R Z4698 u56 56) u120 120),Z7771,Z606⟩,⟨Z1458,(R Z5446 u100 100),Z1458,Z1458⟩,⟨Z2404,Z6000,Z2404,Z2404⟩,⟨Z3569,Z6854,Z3569,Z3569⟩⟩,⟨⟨(R Z885 u20 20),Z4983,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5552 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z6260,Z2668,Z2668⟩,⟨Z3803,(R (R Z7080 u16 16) u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7138 u99 99),(R u1 Z18 1)⟩,⟨Z932,Z5016,Z932,Z932⟩,⟨Z1763,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1763,Z1763⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z268,(R Z4300 u117 117),(R (R Z7409 u16 16) u80 80),Z268⟩,⟨Z1114,(R Z5273 u117 117),Z1114,Z1114⟩,⟨(R Z1976 u118 118),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),(R (R Z6544 u28 28) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4574 u117 117),(R Z7616 u99 99),(R u12 Z443 12)⟩,⟨Z1325,Z5380,Z1325,Z1325⟩,⟨Z2207,(R Z5834 u117 117),Z2207,Z2207⟩,⟨Z3385,Z6746,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4922,(R Z7818 u99 99),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1562,Z5482,Z1562,Z1562⟩,⟨(R (R Z2504 u80 80) u111 111),Z6060,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3620,(R (R Z6932 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4071,Z7179,(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R (R Z5039 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R Z2876 u120 120),Z6382,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z297,Z4362,(R (R (R Z7445 u16 16) u28 28) u80 80),Z297⟩,⟨(R u7 Z1146 7),(R Z5309 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2035,Z2035⟩,⟨(R u126 Z3198 126),(R Z6602 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z486,(R (R Z4612 u56 56) u120 120),(R (R Z7690 u28 28) u99 99),Z486⟩,⟨(R Z1366 u28 28),Z5411,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5860 u56 56) u120 120),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3445,(R (R Z6787 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4945,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u93 93),(R Z5505 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2589,Z6126,Z2589,Z2589⟩,⟨Z3696,(R Z6982 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R (R Z7250 u28 28) u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z5202,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1895,Z5642,Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R Z6440 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R (R Z7472 u16 16) u80 80) u99 99),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R Z5327 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨(R Z3260 u111 111),(R Z6652 u99 99),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z538,Z4667,(R (R Z7748 u28 28) u99 99),Z538⟩,⟨Z1393,(R Z5429 u93 93),Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R (R Z5972 u16 16) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z6820,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2637,(R Z6206 u99 99),Z2637,Z2637⟩,⟨Z3741,(R (R Z7053 u16 16) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4256,(R (R Z7294 u16 16) u80 80),(R u12 Z156 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1931,(R Z5673 u100 100),Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z6492,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4483 u100 100),(R (R Z7524 u28 28) u99 99),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R Z5355 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2131,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2131,Z2131⟩,⟨Z3325,(R (R Z6716 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z621,Z4704,(R (R Z7779 u99 99) u111 111),Z621⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5453 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2408,Z6008,Z2408,Z2408⟩,⟨Z3575,Z6861,Z3575,Z3575⟩⟩,⟨⟨(R u84 Z894 84),Z4989,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1714,(R Z5559 u93 93),Z1714,Z1714⟩,⟨Z2694,Z6276,Z2694,Z2694⟩,⟨Z3824,Z7090,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7146,(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5020,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1771,(R Z5586 u93 93),Z1771,Z1771⟩,⟨Z2837,Z6352,Z2837,Z2837⟩⟩,⟨⟨Z272,Z4311,(R (R Z7418 u16 16) u80 80),Z272⟩,⟨(R Z1125 u118 118),Z5286,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6560 u28 28) u111 111),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4579 u56 56) u120 120),Z7632,(R u12 Z452 12)⟩,⟨Z1336,Z5388,Z1336,Z1336⟩,⟨(R Z2214 u44 44),Z5838,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3417,(R Z6754 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z684,Z4928,(R (R Z7830 u99 99) u111 111),Z684⟩,⟨Z1574,Z5487,Z1574,Z1574⟩,⟨(R u57 Z2524 57),Z6072,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,(R (R Z6938 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R (R (R Z7192 u16 16) u28 28) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1005 84),Z5046,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1837,(R (R Z5622 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u57 Z2941 57),Z6396,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4372 u93 93),(R (R (R (R Z7450 u16 16) u28 28) u80 80) u111 111),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5314,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5753,Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R Z6620 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4627,(R Z7716 u99 99),(R Z490 u76 76)⟩,⟨Z1373,(R (R Z5416 u56 56) u120 120),Z1373,Z1373⟩,⟨Z2310,(R (R Z5867 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3451,Z6794,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4949 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5509 u93 93) u100 100),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2607 u118 118),(R Z6142 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3712,(R (R Z6994 u28 28) u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4199 u93 93),(R Z7256 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1021 84),(R Z5208 u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1902,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z6448,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R Z4415 u93 93),(R (R (R Z7480 u16 16) u80 80) u111 111),Z334⟩,⟨(R u84 Z1209 84),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),(R Z5792 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3293 126),Z6666,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4682 u56 56) u120 120),(R (R Z7753 u28 28) u99 99),(R Z544 u76 76)⟩,⟨(R u84 Z1425 84),Z5434,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z6842 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R Z4971 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1659,Z1659⟩,⟨Z2646,(R Z6224 u111 111),Z2646,Z2646⟩,⟨Z3757,(R (R Z7071 u16 16) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4267 u100 100),(R (R (R Z7300 u16 16) u80 80) u99 99),(R (R Z189 u76 76) u100 100)⟩,⟨Z1079,(R Z5243 u117 117),Z1079,Z1079⟩,⟨(R Z1946 u46 46),(R Z5680 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3031 57),Z6504,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7568 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5361 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5817,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3333,Z6731,Z3333,Z3333⟩⟩,⟨⟨Z629,(R Z4714 u117 117),(R Z7788 u111 111),Z629⟩,⟨(R u126 Z1541 126),(R Z5460 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,Z6022,Z2418,Z2418⟩,⟨Z3594,(R Z6868 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z901 84),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1737,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1737,Z1737⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6296 u16 16) u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3837,Z7107,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3963 u56 56) u120 120),(R Z7156 u99 99),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),(R (R Z5026 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,(R Z5596 u100 100),Z1788,Z1788⟩,⟨(R Z2848 u56 56),Z6360,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z289,Z4320,(R (R Z7429 u16 16) u80 80),Z289⟩,⟨Z1129,(R (R Z5295 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3107 108),Z6572,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,Z4587,(R (R Z7645 u28 28) u99 99),Z459⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨(R u108 Z2269 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3428,Z6773,Z3428,Z3428⟩⟩,⟨⟨Z696,(R Z4933 u117 117),(R Z7846 u111 111),Z696⟩,⟨Z1586,(R Z5495 u117 117),Z1586,Z1586⟩,⟨(R u121 Z2547 121),Z6082,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R (R Z6944 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4099,(R (R Z7196 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z1009 84),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1844 u44 44),(R (R Z5629 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6412 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4388 u93 93),(R (R Z7459 u16 16) u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5318,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z5766,Z2058,Z2058⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6632 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4640 u56 56) u120 120),(R Z7739 u28 28),(R u12 Z496 12)⟩,⟨Z1379,(R Z5421 u93 93),Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5872 u56 56) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,(R Z6808 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),Z4953,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,(R Z5514 u93 93),Z1633,Z1633⟩,⟨(R Z2612 u118 118),Z6168,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3718,Z7007,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4219,Z7267,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5216,Z1032,Z1032⟩,⟨(R Z1921 u117 117),(R (R Z5651 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2964 121),Z6460,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4436,(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z5344,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),(R (R Z5799 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),Z6684,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),Z4688,(R Z7762 u28 28),(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44)⟩,⟨Z1433,Z5438,Z1433,Z1433⟩,⟨(R u126 Z2393 126),(R Z5990 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,(R Z6847 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z864,(R Z4977 u93 93),Z864,Z864⟩,⟨Z1680,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1680,Z1680⟩,⟨(R Z2663 u99 99),Z6244,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3762,(R (R (R Z7075 u16 16) u80 80) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4276,(R Z7354 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1089 54),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1955,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1955,Z1955⟩,⟨(R u121 Z3045 121),Z6514,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4540 u117 117),(R Z7592 u28 28),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),(R (R Z5370 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2164 108),(R Z5824 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3372,Z6735,Z3372,Z3372⟩⟩,⟨⟨Z647,(R (R Z4722 u56 56) u120 120),(R Z7798 u99 99),Z647⟩,⟨(R u126 Z1546 126),Z5472,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,Z6040,Z2426,Z2426⟩,⟨Z3610,Z6883,Z3610,Z3610⟩⟩,⟨⟨(R u84 Z905 84),Z5006,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1755,(R Z5570 u93 93),Z1755,Z1755⟩,⟨(R u54 Z2729 54),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3859,Z7126,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38017 ok38017)
