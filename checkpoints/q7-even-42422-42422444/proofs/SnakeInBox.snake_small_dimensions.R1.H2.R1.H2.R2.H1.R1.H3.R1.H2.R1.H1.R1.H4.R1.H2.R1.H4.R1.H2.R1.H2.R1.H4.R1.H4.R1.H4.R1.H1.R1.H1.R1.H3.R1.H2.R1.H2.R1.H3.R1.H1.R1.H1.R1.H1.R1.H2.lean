import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s17859 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138000520839200) (lf 155653) (lf 155653)) (node (lf 12819218590) (lf 114359544365082) (lf 12819218590) (lf 12819218590)) (lf 3162371) (lf 981879282807029804)) (node (node (lf 1695883) (lf 76967156219912) (lf 1695883) (lf 1695883)) (lf 114912724033677) (lf 3506485) (lf 119852807749686)) (node (node (lf 4228128799) (lf 882809985133166600) (lf 4228128799) (lf 4228128799)) (lf 9224371956933029675210) (lf 3441023) (lf 983104)) (node (node (lf 97318390292621) (lf 122052099178516) (lf 97318390292621) (lf 97318390292621)) (lf 135255904026855) (lf 85765531271196) (lf 16844636168))) (node (node (node (lf 1597603) (lf 138000118136870) (lf 1597603) (lf 1597603)) (node (lf 125907571876035) (lf 13958955040) (lf 125907571876035) (lf 125907571876035)) (lf 3195149) (lf 116553870131252)) (node (node (lf 14026940557) (lf 93461307097096) (lf 14026940557) (lf 14026940557)) (lf 16040714443) (lf 3547567) (lf 126450951569462)) (node (node (lf 10625756950164884652048) (lf 76970511728652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69825498701915) (lf 11543863340) (lf 8265123246295321624660)) (node (node (lf 7449468971) (lf 1044931877552914452) (lf 7449468971) (lf 7449468971)) (lf 876589) (lf 981870486714007580) (lf 137998104838156))) (node (node (node (lf 319495) (lf 1130525563669954602) (lf 319495) (lf 319495)) (node (lf 98531217785703672605851654) (lf 122052099489824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3227927) (lf 524340)) (node (node (lf 10256777031044682629126) (lf 111055640641544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 186922681647124) (lf 3359063) (lf 116555346772026)) (node (node (lf 15369281669) (lf 882782497342226444) (lf 15369281669) (lf 15369281669)) (lf 193520556818464) (lf 9060679744) (lf 14362280022)) (node (node (lf 3691421747) (lf 1044957166320730132) (lf 3691421747) (lf 3691421747)) (lf 1666396739890462770) (lf 8265042150715703230492) (lf 16846028820))) (node (node (node (lf 81000833945388945089052676) (lf 138002669535300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58829979607107) (lf 936856486444302384) (lf 58829979607107) (lf 58829979607107)) (lf 3260709) (lf 123153758814260)) (node (node (lf 981870491076804746) (lf 765702099425329160) (lf 981870491076804746) (lf 981870491076804746)) (lf 1761493) (lf 3506547) (lf 983098)) (node (node (lf 90068884478223274941366282) (lf 999913475881549836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6778806309) (lf 15301640199) (lf 15301853284)) (node (node (lf 1414162721943142426) (lf 882802288551657494) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7986798647) (lf 1008892085552283676) (lf 137999044313114)))) (node (node (node (node (lf 548875) (lf 138002265882656) (lf 548875) (lf 548875)) (node (lf 175926223028272) (lf 909811792090808346) (lf 175926223028272) (lf 175926223028272)) (lf 3252619) (lf 112161729380396)) (node (node (lf 1433759) (lf 738667307118723080) (lf 1433759) (lf 1433759)) (lf 990906280989720716) (lf 3522871) (lf 13422362678)) (node (node (lf 6375596059) (lf 1044939574134423560) (lf 6375596059) (lf 6375596059)) (lf 14832853205) (lf 112159246352395) (lf 116561655005256)) (node (node (lf 103915728511117) (lf 114360215437332) (lf 103915728511117) (lf 103915728511117)) (lf 66527500738633) (lf 85769960456220) (lf 134703328296968))) (node (node (node (lf 1409359877) (lf 16844898342) (lf 1409359877) (lf 1409359877)) (node (lf 125908377215173) (lf 882802288551657504) (lf 125908377215173) (lf 125908377215173)) (lf 3162383) (lf 8053506100)) (node (node (lf 1812111379) (lf 111055640625160) (lf 1812111379) (lf 1812111379)) (lf 941365585509941392) (lf 3293511) (lf 8456585270)) (node (node (lf 2617548835) (lf 1044912086343385100) (lf 2617548835) (lf 2617548835)) (lf 69825364451407) (lf 117656804573238) (lf 1008922872817385556)) (node (node (lf 11879702699) (lf 114362363183124) (lf 11879702699) (lf 11879702699)) (lf 1957999) (lf 10469457948) (lf 137998105100300))) (node (node (node (lf 9740205138888510980100) (lf 1130514568956166192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 40136939708425) (lf 936845490522554404) (lf 40136939708425) (lf 40136939708425)) (lf 3162395) (lf 13690830900)) (node (node (lf 50029859676187) (lf 84664543035400) (lf 50029859676187) (lf 50029859676187)) (lf 14832804037) (lf 3318163) (lf 14362001466)) (node (node (lf 10846928735012479320070) (lf 1044912086343483404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 17248821471) (lf 13422911560) (lf 126458467762266)) (node (node (lf 3959873587) (lf 96760244731926) (lf 3959873587) (lf 3959873587)) (lf 2023651) (lf 918820094346887196) (lf 16844636182))) (node (node (node (lf 6346382602072256233604) (lf 16846028870) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 99740291233317385788735498) (lf 1044949475510779966) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3227943) (lf 868404)) (node (node (lf 18143888236557) (lf 104457765699592) (lf 18143888236557) (lf 18143888236557)) (lf 1843413) (lf 3408249) (lf 981901273039798336)) (node (node (lf 783720904639398026) (lf 90162369576980) (lf 783720904639398026) (lf 783720904639398026)) (lf 1099005867797004484) (lf 15435874315) (lf 1032298)) (node (node (lf 35738356244535) (lf 114362363183126) (lf 35738356244535) (lf 35738356244535)) (lf 25233924200) (lf 1026906485403975708) (lf 1130500273828397082)))) (node (node (node (node (lf 77978150488493595035746308) (lf 137999715450916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 5033730115) (lf 855774093314916384) (lf 5033730115) (lf 5033730115)) (lf 3547567) (lf 117659287601196)) (node (node (lf 1187857) (lf 909804095508938760) (lf 1187857) (lf 1187857)) (lf 7449731147) (lf 3522875) (lf 14227767350)) (node (node (lf 12819095707) (lf 122052099489800) (lf 12819095707) (lf 12819095707)) (lf 15101305037) (lf 85765799510027) (lf 13422641224)) (node (node (lf 846773498580074636) (lf 4697931796) (lf 846773498580074636) (lf 846773498580074636)) (lf 15638241481) (lf 954848888547098652) (lf 16846028808))) (node (node (node (lf 2483134469) (lf 138004279394342) (lf 2483134469) (lf 2483134469)) (node (lf 8412634141899923931268) (lf 114361960480800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3293455) (lf 119852807700532)) (node (node (lf 29139004465171) (lf 130849265844232) (lf 29139004465171) (lf 29139004465171)) (lf 6107603027) (lf 3195211) (lf 119852807749690)) (node (node (lf 2886000675) (lf 882782497342144524) (lf 2886000675) (lf 2886000675)) (lf 1008928926708973774) (lf 9060728886) (lf 126458065109076)) (node (node (lf 16040452267) (lf 122052099489812) (lf 16040452267) (lf 16040452267)) (lf 13503584176538181550126) (lf 954848888547180572) (lf 1130534357749841932))) (node (node (node (lf 352267) (lf 1130511271360757822) (lf 352267) (lf 352267)) (node (lf 14027399365) (lf 114361020842022) (lf 14027399365) (lf 14027399365)) (lf 3440925) (lf 116556286296116)) (node (node (lf 85231410240267290920763402) (lf 2550398984) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 65427317907527) (lf 3490145) (lf 15033172026)) (node (node (lf 88859811120685952352403462) (lf 909804095509151756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1859683) (lf 116557293273172) (lf 14630764634)) (node (node (lf 30239992635415) (lf 13958905878) (lf 30239992635415) (lf 30239992635415)) (lf 2007269) (lf 116558702215196) (lf 134703328296982))) (node (node (node (lf 385055) (lf 1130525565817438282) (lf 385055) (lf 385055)) (node (lf 981896882577490058) (lf 8560289157077627813956) (lf 981896882577490058) (lf 981896882577490058)) (lf 3244331) (lf 4295442486)) (node (node (lf 1279038238836817932) (lf 13958955016) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1794139) (lf 3506553) (lf 116556286296128)) (node (node (lf 1417261) (lf 4697800724) (lf 1417261) (lf 1417261)) (lf 1892455) (lf 1138794) (lf 16441835528)) (node (node (lf 69823350956087) (lf 122052099489814) (lf 69823350956087) (lf 69823350956087)) (lf 2105533) (lf 85770363551772) (lf 137999044624410)))) (node (node (node (node (lf 1335431) (lf 1130514568150859812) (lf 1335431) (lf 1335431)) (node (lf 42336097181763) (lf 1044925280483049504) (lf 42336097181763) (lf 42336097181763)) (lf 3227913) (lf 11543593004)) (node (node (lf 2214731785) (lf 84664140333064) (lf 2214731785) (lf 2214731785)) (lf 14027448523) (lf 3408193) (lf 119855223881782)) (node (node (lf 53330676293663) (lf 1071978764487606280) (lf 53330676293663) (lf 53330676293663)) (lf 14832738461) (lf 954857688062918700) (lf 125358016593996)) (node (node (lf 4228259887) (lf 882802288551657492) (lf 4228259887) (lf 4228259887)) (lf 7181262891) (lf 85769960472604) (lf 137998104707084))) (node (node (node (lf 13221601413) (lf 1130511270018580522) (lf 13221601413) (lf 13221601413)) (node (lf 47834058006599) (lf 999906875724562464) (lf 47834058006599) (lf 47834058006599)) (lf 3277077) (lf 8053538868)) (node (node (lf 10182836931262867980292) (lf 2550317064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 14698602707) (lf 3391829) (lf 8456241210)) (node (node (lf 10773348923200854310916) (lf 1044912086343401484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1008928926440472734) (lf 9060728890) (lf 14228111444)) (node (node (lf 11215908654132681342992) (lf 1044946171204288532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 131407076245678) (lf 85769021030428) (lf 138000118136852))) (node (node (node (lf 1400971) (lf 1130525565012131902) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 122059750096934) (lf 1663051) (lf 1663051)) (lf 3244321) (lf 119854821228596)) (node (node (lf 120407060603027) (lf 111055640723464) (lf 120407060603027) (lf 120407060603027)) (lf 12618104419007622332438) (lf 3309935) (lf 15435874362)) (node (node (lf 1400875) (lf 7231916387398939181068) (lf 1400875) (lf 1400875)) (lf 15369789635) (lf 117656804851798) (lf 15033368672)) (node (node (lf 34638576050203) (lf 107756703236118) (lf 34638576050203) (lf 34638576050203)) (lf 8121147479) (lf 8265123215508996046876) (lf 16846028822))) (node (node (node (lf 1302673) (lf 138004280246376) (lf 1302673) (lf 1302673)) (lf 114912724082885) (lf 3309873) (lf 7114014774)) (node (node (lf 120958896808076) (lf 882802288551657480) (lf 120958896808076) (lf 120958896808076)) (lf 1558297154224275482) (lf 3416479) (lf 15033172032)) (node (node (lf 3020251173) (lf 999883785980035092) (lf 3020251173) (lf 3020251173)) (lf 61029808136231) (lf 774704901707366428) (lf 137999044263944)) (node (node (lf 96114251527134608856825886) (lf 738675003700281370) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1720444884563640414) (lf 1026915279751774252) (lf 1130531060154433562))))) (node (node (node (node (node (lf 286725) (lf 138001460477984) (lf 286725) (lf 286725)) (node (lf 12819218590) (lf 765696603746287642) (lf 12819218590) (lf 12819218590)) (lf 3187075) (lf 11543199788)) (node (node (lf 1302663) (lf 76967290437640) (lf 1302663) (lf 1302663)) (lf 121510062301325) (lf 3522869) (lf 7114063926)) (node (node (lf 6375612447) (lf 104458302767112) (lf 6375612447) (lf 6375612447)) (lf 9224371956933029675162) (lf 3506559) (lf 8456699968)) (node (node (lf 95119232770189) (lf 127550328406036) (lf 95119232770189) (lf 95119232770189)) (lf 135255904018658) (lf 85765799706652) (lf 138000118136840))) (node (node (node (lf 7158066364012550996100) (lf 138000520839206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 117111747289283) (lf 122052099227680) (lf 117111747289283) (lf 117111747289283)) (lf 3244301) (lf 119852807667764)) (node (node (lf 14027202705) (lf 96760244633608) (lf 14027202705) (lf 14027202705)) (lf 16040845519) (lf 3162439) (lf 15435874358)) (node (node (lf 87046201075363972919820304) (lf 909804095509004300) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69825498701911) (lf 9060728884) (lf 981901275053113428)) (node (node (lf 4228243495) (lf 104458302767124) (lf 4228243495) (lf 4228243495)) (lf 827469) (lf 1008892084880883740) (lf 1130496974353940492))) (node (node (node (lf 581639) (lf 1130534359763107882) (lf 581639) (lf 581639)) (node (lf 98531217821735768159698950) (lf 127550328717344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3277079) (lf 8053588020)) (node (node (lf 10256777044239291965446) (lf 13958823944) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1531270608053633044) (lf 3359067) (lf 14227767354)) (node (node (lf 125905692565637) (lf 76970511826956) (lf 125905692565637) (lf 125905692565637)) (lf 23623114784) (lf 9060728896) (lf 8412724223781565628506)) (node (node (lf 3959857203) (lf 882790193923571734) (lf 3959857203) (lf 3959857203)) (lf 2056437) (lf 109961632350236) (lf 138004682096660))) (node (node (node (lf 81000834017446539126980612) (lf 1130525565414785092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99739700883462732043010058) (lf 8191237171017337569328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3309861) (lf 125351439925300)) (node (node (lf 981871590588432522) (lf 792723697592205320) (lf 981871590588432522) (lf 981871590588432522)) (lf 1843415) (lf 3539315) (lf 1032250)) (node (node (lf 90068884532267570048622602) (lf 1044949472155336716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 7047258149) (lf 15301640203) (lf 15435907174)) (node (node (lf 12684992669) (lf 114361020842006) (lf 12684992669) (lf 12684992669)) (lf 206716307161192) (lf 1008892086894460956) (lf 1130493676758532122)))) (node (node (node (node (lf 286739) (lf 16846028832) (lf 286739) (lf 286739)) (node (lf 175926223028256) (lf 114359544627226) (lf 175926223028256) (lf 175926223028256)) (lf 3318163) (lf 8412670155297269645356)) (node (node (lf 1695903) (lf 76968364179464) (lf 1695903) (lf 1695903)) (lf 1695823) (lf 3359035) (lf 13690830902)) (node (node (lf 4228112407) (lf 114362363183112) (lf 4228112407) (lf 4228112407)) (lf 14832853197) (lf 116557292929035) (lf 981894678385999944)) (node (node (lf 103915460010125) (lf 999889283538255892) (lf 103915460010125) (lf 103915460010125)) (lf 128108608659657) (lf 85770363109404) (lf 16844898312))) (node (node (node (lf 2483101701) (lf 138002265882662) (lf 2483101701) (lf 2483101701)) (node (lf 125907571875973) (lf 96761721258016) (lf 125907571875973) (lf 125907571875973)) (lf 3211535) (lf 8456159284)) (node (node (lf 1812127763) (lf 13958807560) (lf 1812127763) (lf 1812127763)) (lf 1008921229322158224) (lf 3342663) (lf 1032246)) (node (node (lf 2885984291) (lf 76967961608204) (lf 2885984291) (lf 2885984291)) (lf 105784551419033653416149022) (lf 126452897726518) (lf 1008922873220038740)) (node (node (lf 12819243183) (lf 999906875724562452) (lf 12819243183) (lf 12819243183)) (lf 69826438324327) (lf 85769960505372) (lf 1130514566540247052))) (node (node (node (lf 1188989885118226438) (lf 138002669371440) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 57729259986953) (lf 936853187104063524) (lf 57729259986953) (lf 57729259986953)) (lf 3195163) (lf 981901273039798324)) (node (node (lf 50029725442067) (lf 909811792090447880) (lf 50029725442067) (lf 50029725442067)) (lf 1098999269653364932) (lf 3342687) (lf 1035947767908483130)) (node (node (lf 10847144907794593103878) (lf 738667307253137420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15101305041) (lf 109960223506504) (lf 1035947769519194202)) (node (node (lf 3691405347) (lf 104457765650454) (lf 3691405347) (lf 3691405347)) (lf 2056419) (lf 8043735265026314502172) (lf 138000118136854))) (node (node (node (lf 7526974222789667537028) (lf 138003608223814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8043708269824413548682) (lf 936859786321412164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260711) (lf 983092)) (node (node (lf 15944730714125) (lf 107756703236104) (lf 15944730714125) (lf 15944730714125)) (lf 1745097) (lf 3424633) (lf 1026937269984591936)) (node (node (lf 95669055742090) (lf 2550317076) (lf 95669055742090) (lf 95669055742090)) (lf 1099005867797004452) (lf 15436177510) (lf 1032312)) (node (node (lf 35738356244527) (lf 999906875724562454) (lf 35738356244527) (lf 35738356244527)) (lf 2056411) (lf 126454307012636) (lf 1130507970409906202)))) (node (node (node (node (lf 1106053) (lf 1130500274499485732) (lf 1106053) (lf 1106053)) (node (lf 5033746499) (lf 882795691481792544) (lf 5033746499) (lf 5033746499)) (lf 3383707) (lf 123156845821996)) (node (node (lf 1140957193) (lf 114358604627976) (lf 1140957193) (lf 1140957193)) (lf 6375989319) (lf 3244351) (lf 116556688949302)) (node (node (lf 14966579355) (lf 114362765885448) (lf 14966579355) (lf 14966579355)) (lf 15101304989) (lf 981870486713761799) (lf 116561923440716)) (node (node (lf 1433647) (lf 13958955028) (lf 1433647) (lf 1433647)) (lf 7449960523) (lf 1008892084880850972) (lf 138003608223752))) (node (node (node (lf 2483200005) (lf 138004682096678) (lf 2483200005) (lf 2483200005)) (node (lf 8412670170696942895236) (lf 1044939574134423584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3178773) (lf 123151745237044)) (node (node (lf 46732801122323) (lf 84664140349448) (lf 46732801122323) (lf 46732801122323)) (lf 14698586323) (lf 3244363) (lf 7114063930)) (node (node (lf 6644097059) (lf 909804095509020684) (lf 6644097059) (lf 6644097059)) (lf 8265145767599913156766) (lf 4295442443) (lf 14227947604)) (node (node (lf 16040583343) (lf 127550328717332) (lf 16040583343) (lf 16040583343)) (lf 16040902862) (lf 981870486714056732) (lf 16844505108))) (node (node (node (lf 614411) (lf 138001460543550) (lf 614411) (lf 614411)) (node (lf 128107132035269) (lf 114362363183142) (lf 128107132035269) (lf 128107132035269)) (lf 3490077) (lf 116556688949300)) (node (node (lf 85232590831888008332066826) (lf 96760244731912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 52232641372183) (lf 3514795) (lf 123153356161082)) (node (node (lf 1450149) (lf 114358604840972) (lf 1450149) (lf 1450149)) (lf 7181492323) (lf 981902375571374166) (lf 125359358771296)) (node (node (lf 34638307581975) (lf 122052099178518) (lf 34638307581975) (lf 34638307581975)) (lf 2007253) (lf 954848890963263516) (lf 138001863180310))) (node (node (node (lf 647215) (lf 1130531063375659082) (lf 647215) (lf 647215)) (node (lf 981897982089117834) (lf 1044949476316086346) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178801) (lf 116553870164022)) (node (node (lf 103914386186381) (lf 122052099227656) (lf 103914386186381) (lf 103914386186381)) (lf 52232909905995) (lf 3539321) (lf 116556688949312)) (node (node (lf 26941055131685) (lf 13958823956) (lf 26941055131685) (lf 26941055131685)) (lf 61029942616135) (lf 1106040) (lf 16844488712)) (node (node (lf 34638576148527) (lf 114362765885462) (lf 34638576148527) (lf 34638576148527)) (lf 1810621) (lf 10469965852) (lf 1130514567479771162)))) (node (node (node (node (lf 1597575) (lf 138002669273124) (lf 1597575) (lf 1597575)) (node (lf 46734143692867) (lf 96760244781088) (lf 46734143692867) (lf 46734143692867)) (lf 3260681) (lf 11543707692)) (node (node (lf 3288473609) (lf 2147647496) (lf 3288473609) (lf 3288473609)) (lf 14966989007) (lf 3440961) (lf 123153356161078)) (node (node (lf 53330676293661) (lf 76967290503180) (lf 53330676293661) (lf 53330676293661)) (lf 1826911) (lf 963864887317676076) (lf 126457528238156)) (node (node (lf 7449485359) (lf 96761721258004) (lf 7449485359) (lf 7449485359)) (lf 61030076604459) (lf 85770363125788) (lf 1130488178260787212))) (node (node (node (lf 1105927) (lf 138000118366250) (lf 1105927) (lf 1105927)) (node (lf 56630151028807) (lf 1044942872669356064) (lf 56630151028807) (lf 56630151028807)) (lf 3293461) (lf 8456192052)) (node (node (lf 10182981046450943836164) (lf 96760244649992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 14698569875) (lf 3424597) (lf 13690830906)) (node (node (lf 15369281699) (lf 693631313126834188) (lf 15369281699) (lf 15369281699)) (lf 1004422578034032798) (lf 109960223064128) (lf 116556689244244)) (node (node (lf 1369121227842879504) (lf 122059750096916) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 974931) (lf 10469507100) (lf 138001460477972))) (node (node (node (lf 1663115) (lf 1130531062570352702) (lf 1663115) (lf 1663115)) (node (lf 50032947060803) (lf 127557308317734) (lf 50032947060803) (lf 50032947060803)) (lf 3277089) (lf 119855223881780)) (node (node (lf 711654513434574986) (lf 13958905864) (lf 711654513434574986) (lf 711654513434574986)) (lf 135254830145746) (lf 3482023) (lf 126452293746746)) (node (node (lf 32438747504683) (lf 936845488911941644) (lf 32438747504683) (lf 32438747504683)) (lf 15369789603) (lf 119855828156506) (lf 123153759010912)) (node (node (lf 1414164371814629418) (lf 13958955030) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8121147447) (lf 981870489130188828) (lf 138003608223766))) (node (node (node (lf 1433745) (lf 138004682899566) (lf 1433745) (lf 1433745)) (lf 121510062301387) (lf 3375413) (lf 475190)) (node (node (lf 1302559) (lf 909823886718533640) (lf 1302559) (lf 1302559)) (lf 1558297154224209946) (lf 3359103) (lf 15301640256)) (node (node (lf 26941055082509) (lf 1044919782924828692) (lf 26941055082509) (lf 26941055082509)) (lf 108203214755541699262988326) (lf 8412490002516081475612) (lf 16441933832)) (node (node (lf 12819218590) (lf 84667093221402) (lf 12819218590) (lf 12819218590)) (lf 1720444884563640382) (lf 94565113954348) (lf 1130534358689366042))))) (node (node (node (node (node (lf 548869) (lf 16442245152) (lf 548869) (lf 548869)) (node (lf 12819218590) (lf 882790194058133530) (lf 12819218590) (lf 12819218590)) (lf 3195139) (lf 11543248940)) (node (node (lf 1433735) (lf 693631310173929480) (lf 1433735) (lf 1433735)) (lf 121509793800333) (lf 3359031) (lf 8053588022)) (node (node (lf 2080595991) (lf 909831583300042760) (lf 2080595991) (lf 2080595991)) (lf 9224362949183415074970) (lf 3539327) (lf 112163608428616)) (node (node (lf 103915460059277) (lf 90162503909396) (lf 103915460059277) (lf 103915460059277)) (lf 1908841) (lf 85766202359836) (lf 138000520839176))) (node (node (node (lf 1089541) (lf 138001460477990) (lf 1089541) (lf 1089541)) (node (lf 117111747322053) (lf 127550328455200) (lf 117111747322053) (lf 117111747322053)) (lf 3260685) (lf 123151745204276)) (node (node (lf 1204243) (lf 107756703088648) (lf 1204243) (lf 1204243)) (lf 123709085556937) (lf 3211591) (lf 126452293746742)) (node (node (lf 10625756967207516225552) (lf 114358604693516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 69825498701903) (lf 4295409675) (lf 981901275455766612)) (node (node (lf 7449468967) (lf 114361960480788) (lf 7449468967) (lf 7449468967)) (lf 827437) (lf 1026906483658801180) (lf 1130500272888872972))) (node (node (node (lf 1188959098322862084) (lf 1130507971886301232) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1646665) (lf 114362765885472) (lf 1646665) (lf 1646665)) (lf 3293463) (lf 8456241204)) (node (node (lf 84023517546408279781031942) (lf 122052099096584) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 186922681532436) (lf 3391835) (lf 116556286296122)) (node (node (lf 30239724199971) (lf 114358604791820) (lf 30239724199971) (lf 30239724199971)) (lf 15101321437) (lf 8456241163) (lf 1008926171352268890)) (node (node (lf 3557187619) (lf 84667093172246) (lf 3557187619) (lf 3557187619)) (lf 2007251) (lf 900805695837372444) (lf 137999044263958))) (node (node (node (lf 81000834017453136398098442) (lf 1130534361507938372) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 99740291179273090748661770) (lf 936859784979234864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3162407) (lf 15301640244)) (node (node (lf 1286173) (lf 855774093314916360) (lf 1286173) (lf 1286173)) (lf 1761481) (lf 3252619) (lf 8456699962)) (node (node (lf 90068884532267569981440010) (lf 8560289126291302236172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6778560549) (lf 15301959780) (lf 15436071014)) (node (node (lf 12684984476) (lf 104458302767126) (lf 12684984476) (lf 12684984476)) (lf 206716307161192) (lf 1026906484061798428) (lf 137999044362266)))) (node (node (node (node (lf 548883) (lf 138003608223776) (lf 548883) (lf 548883)) (node (lf 1597507) (lf 90162503909408) (lf 1597507) (lf 1597507)) (lf 3449251) (lf 954857686116761644)) (node (node (lf 1695919) (lf 765688905285599240) (lf 1695919) (lf 1695919)) (lf 5302214727) (lf 3391803) (lf 112158642372662)) (node (node (lf 6375596055) (lf 999906875724562440) (lf 6375596055) (lf 6375596055)) (lf 14832853149) (lf 117656804573195) (lf 1008916276150272072)) (node (node (lf 846773498580123812) (lf 96760244781076) (lf 846773498580123812) (lf 846773498580123812)) (lf 15638257893) (lf 85765799723036) (lf 134703730999304))) (node (node (node (lf 4630585349) (lf 16846028838) (lf 4630585349) (lf 4630585349)) (node (lf 125908377247941) (lf 114361020842016) (lf 125908377247941) (lf 125908377247941)) (lf 3244303) (lf 4295442484)) (node (node (lf 5570256915) (lf 122052099080200) (lf 5570256915) (lf 5570256915)) (lf 1728595) (lf 3457353) (lf 8456699958)) (node (node (lf 3422855203) (lf 76968364261388) (lf 3422855203) (lf 3422855203)) (lf 105785658223678075989245982) (lf 1105974) (lf 1026937270387376212)) (node (node (lf 16040468655) (lf 1044942872669356052) (lf 16040468655) (lf 16040468655)) (lf 69826438324303) (lf 85770363158556) (lf 138002669076492))) (node (node (node (lf 106507) (lf 1130525564072607792) (lf 106507) (lf 106507)) (node (lf 57729259970569) (lf 936856485638996004) (lf 57729259970569) (lf 57729259970569)) (lf 3244315) (lf 1008922871206674484)) (node (node (lf 50031738724379) (lf 114359544266760) (lf 50031738724379) (lf 50031738724379)) (lf 1761367) (lf 3408225) (lf 119853881704506)) (node (node (lf 10847144912192639614982) (lf 936838891842076684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 17248821457) (lf 13691347020) (lf 14630600794)) (node (node (lf 169328347856932) (lf 107756703186966) (lf 169328347856932) (lf 169328347856932)) (lf 2056403) (lf 8265096193911231774748) (lf 138000520839190))) (node (node (node (lf 7527046280383705464964) (lf 138004682096710) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 927853687049044106) (lf 999913479639646276) (lf 927853687049044106) (lf 927853687049044106)) (lf 3309863) (lf 1032244)) (node (node (lf 18143888187405) (lf 4697931784) (lf 18143888187405) (lf 18143888187405)) (lf 1843401) (lf 3449251) (lf 116555346772032)) (node (node (lf 94569476931722) (lf 96760244650004) (lf 94569476931722) (lf 94569476931722)) (lf 1099004218327990436) (lf 126452897923174) (lf 134699569741832)) (node (node (lf 69823350956091) (lf 1044942872669356054) (lf 69823350956091) (lf 69823350956091)) (lf 2056413) (lf 1035913684658733084) (lf 1130511268944838682)))) (node (node (node (node (lf 1204357) (lf 1130507971080994852) (lf 1204357) (lf 1204357)) (node (lf 13624713411) (lf 90164651393056) (lf 13624713411) (lf 13624713411)) (lf 3178761) (lf 125355869110316)) (node (node (lf 2214731789) (lf 999876089398525960) (lf 2214731789) (lf 2214731789)) (lf 7449731143) (lf 3350935) (lf 981902372551442486)) (node (node (lf 14966841503) (lf 122059750096904) (lf 14966841503) (lf 14966841503)) (lf 14832804045) (lf 10470088732) (lf 954875279644983372)) (node (node (lf 3288719403) (lf 122052099227668) (lf 3288719403) (lf 3288719403)) (lf 7449960491) (lf 1035913683047727132) (lf 134705744510984))) (node (node (node (lf 4630683653) (lf 1130500274902138922) (lf 4630683653) (lf 4630683653)) (node (lf 47833655337027) (lf 107756837699616) (lf 47833655337027) (lf 47833655337027)) (lf 3195157) (lf 125351036928052)) (node (node (lf 46732801187861) (lf 2147663880) (lf 46732801187861) (lf 46732801187861)) (lf 14295916739) (lf 3260747) (lf 524346)) (node (node (lf 11476967587) (lf 114358604709900) (lf 11476967587) (lf 11476967587)) (lf 1008928926708973726) (lf 119856096297018) (lf 116556689129556)) (node (node (lf 1071961176731410602) (lf 114362765885460) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 16040902830) (lf 1026906483658850332) (lf 16844587028))) (node (node (node (lf 1155211) (lf 1130514569895690302) (lf 1155211) (lf 1155211)) (node (lf 15638077641) (lf 999906875724562470) (lf 15638077641) (lf 15638077641)) (lf 3178785) (lf 14362001460)) (node (node (lf 85232590957989897477251082) (lf 104457765650440) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12618104422856248672326) (lf 3457383) (lf 125352379449402)) (node (node (lf 1908901) (lf 999876089398738956) (lf 1908901) (lf 1908901)) (lf 6913024035) (lf 1035945568885194763) (lf 1026943868799320160)) (node (node (lf 11437512784544503578662) (lf 127550328406038) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8523817079) (lf 954848891365916700) (lf 16844898326))) (node (node (node (lf 81605370723245044590002182) (lf 1130534361910591562) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1679437) (lf 3211569) (lf 119852807700534)) (node (node (lf 120958896808090) (lf 114360618139656) (lf 120958896808090) (lf 120958896808090)) (lf 52232909840411) (lf 3187075) (lf 119855223881792)) (node (node (lf 26941055131661) (lf 127550328324116) (lf 26941055131661) (lf 26941055131661)) (lf 61029942616103) (lf 1138808) (lf 16441851912)) (node (node (lf 69823216705591) (lf 122059750096918) (lf 69823216705591) (lf 69823216705591)) (lf 1153058959936684220) (lf 10470015004) (lf 138002669191194)))) (node (node (node (node (lf 1335443) (lf 1130525563267301412) (lf 1335443) (lf 1335443)) (node (lf 46734412161093) (lf 107756703236128) (lf 46734412161093) (lf 46734412161093)) (lf 3293449) (lf 3892756532)) (node (node (lf 3288604689) (lf 90162369560584) (lf 3288604689) (lf 3288604689)) (lf 16040730831) (lf 3506497) (lf 125351439925302)) (node (node (lf 53330676293649) (lf 76968364245004) (lf 53330676293649) (lf 53330676293649)) (lf 53332690034775) (lf 1026915282100977708) (lf 13691076684)) (node (node (lf 3154468903) (lf 909823886718533652) (lf 3154468903) (lf 3154468903)) (lf 876645) (lf 85766202408988) (lf 137998104789004))) (node (node (node (lf 73735) (lf 1130514568553513002) (lf 73735) (lf 73735)) (node (lf 56630687899719) (lf 111055641034784) (lf 56630687899719) (lf 56630687899719)) (lf 3162391) (lf 116553870213172)) (node (node (lf 10182981059645553156114) (lf 107756703105032) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1744981) (lf 3490133) (lf 1008922871206674490)) (node (node (lf 125905692565667) (lf 76968364343308) (lf 125905692565667) (lf 125905692565667)) (lf 1843297) (lf 116557292929088) (lf 119861129461846)) (node (node (lf 1369129474381430800) (lf 127557308317716) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 974899) (lf 85769960554524) (lf 134703328296980))) (node (node (node (lf 1155085) (lf 1130534361105285182) (lf 1155085) (lf 1155085)) (node (lf 58829979623499) (lf 1044957166320730150) (lf 58829979623499) (lf 58829979623499)) (lf 3195173) (lf 15033172020)) (node (node (lf 8043492070650799079562) (lf 122052099178504) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 15101255893) (lf 3359091) (lf 868410)) (node (node (lf 58827831877675) (lf 8191147079233580695564) (lf 58827831877675) (lf 58827831877675)) (lf 1876069) (lf 119856096591962) (lf 15301689444)) (node (node (lf 1414164371814629402) (lf 122052099227670) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8523800663) (lf 8412724189696705167388) (lf 138004279394326))) (node (node (node (lf 1302667) (lf 1130534363252768862) (lf 1302667) (lf 1302667)) (lf 114912724082829) (lf 3391797) (lf 8053538870)) (node (node (lf 2214846491) (lf 114361020841992) (lf 2214846491) (lf 2214846491)) (lf 1558295504352788506) (lf 3383707) (lf 15435874368)) (node (node (lf 3288703013) (lf 4697882644) (lf 3288703013) (lf 3288703013)) (lf 130857454854370) (lf 774704904928591900) (lf 16844587016)) (node (node (lf 1564846) (lf 738675005982015514) (lf 1564846) (lf 1564846)) (lf 1720444884563509310) (lf 11543150636) (lf 16844636192))))) (node (node (node (node (node (lf 286731) (lf 16844898336) (lf 286731) (lf 286731)) (node (lf 35738356162593) (lf 936856484967907354) (lf 35738356162593) (lf 35738356162593)) (lf 3227907) (lf 109962706092076)) (node (node (lf 1695879) (lf 76967961526280) (lf 1695879) (lf 1695879)) (lf 990904631520952460) (lf 3424567) (lf 8456241206)) (node (node (lf 4228112411) (lf 114361960480776) (lf 4228112411) (lf 4228112411)) (lf 15101305051) (lf 9060220939) (lf 8265096218100487585864)) (node (node (lf 97318390243469) (lf 792723697592205332) (lf 97318390243469) (lf 97318390243469)) (lf 66527500755017) (lf 10469408796) (lf 138001460477960))) (node (node (node (lf 872488965) (lf 138001863180326) (lf 872488965) (lf 872488965)) (node (lf 125907840344261) (lf 1044928579017981984) (lf 125907840344261) (lf 125907840344261)) (lf 3293453) (lf 442420)) (node (node (lf 1543675923) (lf 4697784328) (lf 1543675923) (lf 1543675923)) (lf 8265082710607389065360) (lf 3227975) (lf 868406)) (node (node (lf 1335331) (lf 999876089398591500) (lf 1335331) (lf 1335331)) (lf 69825364451415) (lf 109960223064118) (lf 123159530176596)) (node (node (lf 7449600047) (lf 107756837699604) (lf 7449600047) (lf 7449600047)) (lf 630829) (lf 85769020981276) (lf 1130507969470382092))) (node (node (node (lf 9740205138888510980100) (lf 138000521019440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57729259987013) (lf 127557308317728) (lf 57729259987013) (lf 57729259987013)) (lf 3326231) (lf 13422362676)) (node (node (lf 1269787) (lf 127550328324104) (lf 1269787) (lf 1269787)) (lf 14295916741) (lf 3277151) (lf 116556688949306)) (node (node (lf 56628540203047) (lf 999876089398689804) (lf 56628540203047) (lf 56628540203047)) (lf 15101321425) (lf 13422878792) (lf 1035947768177016922)) (node (node (lf 3557187603) (lf 2550398998) (lf 3557187603) (lf 3557187603)) (lf 2056439) (lf 112160655638556) (lf 16844587030))) (node (node (node (lf 112711552966797) (lf 138002265882694) (lf 112711552966797) (lf 112711552966797)) (node (lf 99740291233317385855918090) (lf 1044949474571255856) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3211559) (lf 15435874356)) (node (node (lf 18143888236565) (lf 96760244781064) (lf 18143888236565) (lf 18143888236565)) (lf 15101239497) (lf 3375481) (lf 13690830912)) (node (node (lf 783720904639398026) (lf 2147663892) (lf 783720904639398026) (lf 783720904639398026)) (lf 128108474179749) (lf 15435874311) (lf 983146)) (node (node (lf 1564735) (lf 999903577189629974) (lf 1564735) (lf 1564735)) (lf 25233924214) (lf 125354795368476) (lf 1130496975293464602)))) (node (node (node (node (lf 548899) (lf 138004682096672) (lf 548899) (lf 548899)) (node (lf 4765294659) (lf 792723697592205344) (lf 4765294659) (lf 4765294659)) (lf 3514795) (lf 116559775957036)) (node (node (lf 7600842271574581133446) (lf 792710503452475400) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 6375989323) (lf 3440955) (lf 1008922871206674486)) (node (node (lf 6375858207) (lf 13959217160) (lf 6375858207) (lf 6375858207)) (lf 15101305045) (lf 85765799510023) (lf 125357748158536)) (node (node (lf 846773498580123788) (lf 107756703236116) (lf 846773498580123788) (lf 846773498580123788)) (lf 15638257865) (lf 85766202376220) (lf 138002265882632))) (node (node (node (lf 1409392645) (lf 138003608223782) (lf 1409392645) (lf 1409392645)) (node (lf 7822338331541218279556) (lf 1044931877552914464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3260687) (lf 116553870164020)) (node (node (lf 14161240211) (lf 127550328307720) (lf 14161240211) (lf 14161240211)) (lf 5839167571) (lf 3162443) (lf 116553870213178)) (node (node (lf 6644080675) (lf 792710503452557324) (lf 6644080675) (lf 6644080675)) (lf 123710025195735) (lf 9060679734) (lf 125358553464916)) (node (node (lf 12819226795) (lf 13959217172) (lf 12819226795) (lf 12819226795)) (lf 69826438324271) (lf 900805692213428252) (lf 1130525561656688652))) (node (node (node (lf 221195) (lf 1130534360165761072) (lf 221195) (lf 221195)) (node (lf 1477237857281671176) (lf 1044949473765949476) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 3277083) (lf 14227767348)) (node (node (lf 50031738740763) (lf 90162369658888) (lf 50031738740763) (lf 50031738740763)) (lf 52232641470535) (lf 3440993) (lf 119855223881786)) (node (node (lf 10847144912193109417990) (lf 882782497342275596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1153045214564942032) (lf 14227767307) (lf 14630715482)) (node (node (lf 169328347856916) (lf 4697882646) (lf 169328347856916) (lf 169328347856916)) (lf 1859795) (lf 8486457122796149047324) (lf 138001460477974))) (node (node (node (lf 647185) (lf 138002669584458) (lf 647185) (lf 647185)) (node (lf 981897982156300426) (lf 1044949475913433156) (lf 981897982156300426) (lf 981897982156300426)) (lf 3195179) (lf 8456699956)) (node (node (lf 1279039888305635348) (lf 111055640772616) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 123159665344712) (lf 3473785) (lf 14227767360)) (node (node (lf 95668988559498) (lf 107756703105044) (lf 95668988559498) (lf 95668988559498)) (lf 1099005867796758692) (lf 126452293746699) (lf 137998104625160)) (node (node (lf 35738356211759) (lf 13959217174) (lf 35738356211759) (lf 35738356211759)) (lf 2056381) (lf 10469851164) (lf 134700509741082)))) (node (node (node (node (lf 1204359) (lf 137999715713060) (lf 1204359) (lf 1204359)) (node (lf 1613893) (lf 114360215437344) (lf 1613893) (lf 1613893)) (lf 3211529) (lf 126455380754476)) (node (node (lf 3288473613) (lf 1476558856) (lf 3288473613) (lf 3288473613)) (lf 7449862223) (lf 3375425) (lf 117656200593462)) (node (node (lf 122058542669978) (lf 127557308317704) (lf 122058542669978) (lf 122058542669978)) (lf 14832803997) (lf 10469212171) (lf 123158993305676)) (node (node (lf 3288719399) (lf 127550328455188) (lf 3288719399) (lf 3288719399)) (lf 7181459499) (lf 10469425180) (lf 138004682096648))) (node (node (node (lf 11074117765) (lf 1130507971483648042) (lf 11074117765) (lf 11074117765)) (node (lf 56629748359235) (lf 114362363183136) (lf 56629748359235) (lf 56629748359235)) (lf 3227925) (lf 475188)) (node (node (lf 46732801122309) (lf 90162369576968) (lf 46732801122309) (lf 46732801122309)) (lf 14295916691) (lf 3375445) (lf 8053588026)) (node (node (lf 1351717) (lf 999876089398607884) (lf 1351717) (lf 1351717)) (lf 1008928926708908190) (lf 7114014727) (lf 14228062292)) (node (node (lf 1450033) (lf 999910174259494932) (lf 1450033) (lf 1450033)) (lf 16040706222) (lf 1035913683047809052) (lf 16844636180))) (node (node (node (lf 1269899) (lf 138002669486142) (lf 1269899) (lf 1269899)) (node (lf 127557309112516) (lf 114362765885478) (lf 127557309112516) (lf 127557309112516)) (lf 3211553) (lf 14630469684)) (node (node (lf 85232590957989897410068490) (lf 107756703186952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12618104422856248672278) (lf 3285391) (lf 126450951569466)) (node (node (lf 1908913) (lf 1044912086343532556) (lf 1908913) (lf 1908913)) (lf 15504023779) (lf 14362402902) (lf 15033253984)) (node (node (lf 11437512784544503578646) (lf 114360215437334) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8121147495) (lf 117658213859356) (lf 138002265882646))) (node (node (node (lf 1187975) (lf 138003609157726) (lf 1187975) (lf 1187975)) (lf 5167996941) (lf 3260721) (lf 126450682773558)) (node (node (lf 990895282651873420) (lf 855780690384781320) (lf 990895282651873420) (lf 990895282651873420)) (lf 1558297154224275530) (lf 3219847) (lf 1026943867054456896)) (node (node (lf 24741897609229) (lf 84667093172244) (lf 24741897609229) (lf 24741897609229)) (lf 57731273252903) (lf 9060728952) (lf 16844505096)) (node (node (lf 96111964126363120197550110) (lf 127557308317718) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 69826438225983) (lf 85770363666460) (lf 1130525562596212762)))) (node (node (node (node (lf 1597587) (lf 1130534359360454692) (lf 1597587) (lf 1597587)) (node (lf 55531042054213) (lf 4697931808) (lf 55531042054213) (lf 55531042054213)) (lf 3178765) (lf 4295409716)) (node (node (lf 11879456909) (lf 2550300680) (lf 11879456909) (lf 11879456909)) (lf 14966972619) (lf 3522881) (lf 15301640246)) (node (node (lf 10625612834976808796176) (lf 792710503452540940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 53332690034767) (lf 94567328989228) (lf 13691191372)) (node (node (lf 4228243499) (lf 114361020842004) (lf 4228243499) (lf 4228243499)) (lf 876621) (lf 954848888547131420) (lf 1130493675819008012))) (node (node (node (lf 188423) (lf 138002669322282) (lf 188423) (lf 188423)) (node (lf 98530627489893313900199942) (lf 13959217184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3211543) (lf 119852807749684)) (node (node (lf 10256632915856606773254) (lf 4697800712) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 186922681647172) (lf 3539285) (lf 1026937269984591930)) (node (node (lf 15369347237) (lf 792710503452639244) (lf 15369347237) (lf 15369347237)) (lf 23623114846) (lf 126452897726528) (lf 1035945570495938646)) (node (node (lf 97318457409680) (lf 130855843250196) (lf 97318457409680) (lf 97318457409680)) (lf 679987) (lf 85770363207708) (lf 16844898324))) (node (node (node (lf 80999653353768227677749252) (lf 138001863196740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58829979639883) (lf 1044949474168602666) (lf 58829979639883) (lf 58829979639883)) (lf 3227941) (lf 123153356161076)) (node (node (lf 981871590655615114) (lf 127550328406024) (lf 981871590655615114) (lf 981871590655615114)) (lf 14430150857) (lf 3391859) (lf 8456585274)) (node (node (lf 90067113590792198824411146) (lf 8560172032700990390284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7047258211) (lf 15033491552) (lf 15301804132)) (node (node (lf 1414164371814563866) (lf 114360618139670) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8523800631) (lf 8486511165991677591580) (lf 138004682096662))) (node (node (node (lf 1433739) (lf 1130534363923857512) (lf 1433739) (lf 1433739)) (lf 112713566560397) (lf 3424565) (lf 116553870213174)) (node (node (lf 2214846487) (lf 1044931877552914440) (lf 2214846487) (lf 2214846487)) (lf 121510733373595) (lf 3408255) (lf 868416)) (node (node (lf 97318390292645) (lf 13958905876) (lf 97318390292645) (lf 97318390292645)) (lf 135255501365474) (lf 94568469331996) (lf 137999715434504)) (node (node (lf 1564830) (lf 84667093270554) (lf 1564830) (lf 1564830)) (lf 2105568) (lf 11543167020) (lf 138000118136864))))))
set_option maxRecDepth 524288 in
private def p17859 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f525bac111007a074c5ae88030132011420a84f5087a2dd25bbc0e501c12dd6088811310b203ec01e87bb014e0304169885296e721140e987cc95b72bcc2264813902620d402c8ada82ff04d40bf4b7183522082255c49509552dbe02a818102d52cc61458b3110662db60d683b6962f2c5c03a4b6b885601d25b4c0990ff92d9e05387c8963b20d40ec884482ff01640bf816c95732cfc211485b815602fa3b4c1ed0411123627c848c830f00f404c80ff023e02fc5798458806f015404f8187006d126e24b849a8a3f022c08983b70fb60fdc3ef44eb80ea2ae4023440f881e12f2262c3d507c912e627c84c4892f13b427543c389f212e20adc1c3039d037e1f5815b078607f428f84970ed221143e7803f1006027407f80df0112022c089885910b620dc0b78021104a09cc0cb885500a60a3c55d485b90b60edc42e485b852e216a06fc7690f9e200c07f803f108a147c1f783ed07d6038c06f801d003e03e45b38837163a2da442e885b05160a44139885490b70654028809d00ea10ac27b846f10b52da61db829d10ad2c764228837032a02340da8825086a2c725b3c7cf01fe027401f83eb0d5205bc033808d032606c4137885d10aa014c1488aba90b7058409888248ed31a74341c68316ce1b7a34ec6830d65147e1f7805900aa063c28f449783fa1fac3b486df16ce1aca245c29d0fe90f0e0fe86dd0d060f2c1e1815302ae0dac40a885b0dfe122c1b1869c89171b740db81c903ba082424b848a96cf07c433c4aab955607320adc15b0db92d960b2847109ca11a45b0cb07086b0dc41d941df87ba0c8c1fe415b83fa056c34187eb02e21aa45b0883682ef070c0e6415b8d06077c24584fd08f605c40e4876903fa1aa441b815b104a07f40b886a9106e01443e7843502e605dc42287a70f0e2d9404580fb022621644018ae7051e0a4c599885496cb027c3e7805707d6038c00b801f100603fc573828b011e09cc0d68b5f90aa0a4442e46a980ae1aa221ac05702e220540e681530f0e211421a87a702ea20dc09a816c886b026c5ae87cf0f76029c59e843516bd1da634181fd0fd51aa60b6816b003a022424441df83be1a0e34181f50ed11a0e35481ed0d052d8e24184a109e60f9a0efc1dd03be07245b0c15b16c207f43c34b6183fa200c04c8b5d007a011420a84f508ca2afc4124b5f80ae0fac3dd80b901ca037c0708079002a01a25aec0290f752d6e0d9820096b307240fa81dc96af0a741db4435886a13dc20b4b558fce0e6c3f94a85950a1de25a9c195032e20821dac37107692d461498828969f2ccc5a6c02700892d2e1f5826f166609d45a4c02700c12d1e098837902a12c860208abf1642053a5a2c4e508d12d0e05f87ca9683116459fc4e508312cf60208b2a967700fc03a8af101892ce61f582cd05a60cec4174b37958e20b259ac4fd09152cce1f5805b04de1ea413e886896630a544144b2f95560f92596c09d01361df2595c02900892ab655683e4965320ac1bc886688eb11d40314b2789ee108255dcabb03752c964168ac70f412c8e3f283790fe12c861bc883a963f028401bc03700d12c76028804102622c1c0b08467163713dc2374aef95de11a258cc0fd01d201d40308b17885213d420f46d987d61d2436c80cd0bd52b1e14c8ac688170a4414a88668807119423684030816105425480048813102458ac42d00e92c4e03a8429085a100c2048415094e00160028048962313942534b0f88f206ea586c041008620a2585c14b1613049c0b74b078262052a582c21304852b1e02a83eb158d2c0e04c8800960302ac544ca8908d52bfe10982d304852bf60d7820095f700740b74af9852a211a57bc045000202fa23ac42109ee11d257acaf100e92bb6576807495e713942204af188822bbe272842c95db10bc544ca89017d11e6205847895d7041408487da800b00141204ae989ea10f2573c03f00560264572c04515c701d455ccab90829113e26b844e95c313d42324adf8356080256ec19115b704d40b74ad984fa21ea56bc4f5094512d622784d709692b5622a812095a70fac568c05701bd2b3e22184d708d52b3605f8045159710f427a8414959313dc21a4ac784fa09ba562c44502620524561c40b08d92b062368075081610c255fc13102912af60dc8abb80ea11cc55cc4f508512ade149886c89130fac0ffc05701c507f60ff808903f9104620884889537073c54d848a956b12f41f3840f881e13c227dc3d5155e104e20984fa877f07741df82f895670f5c1c383e2956303340774aaf87aa0ff254aca9509152ab60e78aab89d211f627c847c955313a41f344138826139c1f34aa7855e0b02552c4fb082611ec0e74aa3877e073a550c3d507cd2a7e08d8340892f104c24b4a9d85620be2242c3df07f911fe27e8484881b11fc105840d09352a6e27e847a953307040e744bb89da12ea54bc4b7098713f42614a9589fa139a549c40d090e075a260c4fd09812a46276847e82cf06bc0b34a8f867e13ac27684ce86d30f441b44a8d87be07c40ea4a8b855e0afa544c4d708852a1e040808700452a163c782f50f250cd602d821515090cc619a808b06612a1613c829904d52a0e1fd8a8189ce29fe27e84fa94fb0f641f34a7b87b60f9a53cc2b5056e008a53bca77074219a253bc13f0bf929d60e481e903b5) (q (ReplayFast.packedGroup 6 0xf401281150f9e03843e287c90f8e026407a81a308ca13d42398117037a2dca08bc0250f8e026407087c5009e1f2408a87cf034603ec01e846d099210c403a846909ca124c23884270116022408b87cb026207640fc8165075a2e0208bc0e10f8a013c3e38099011201f40b58b6f02e211ac3cc40f5809e068c07d808b011201f41f5814908da11a426484e50862124c03a81f703b21f2c0b7802104e61f5c1488b80804b009407a81870346074c08b80e10fc1061e0fe80251005060e0458089076d053e0fe8802829b13e426f83c0822f00f407d8b01151103d601287fc80f30fac5bf81e903e21b3a025c3eb0d021bd40fa86b0804b07f40124037807a1492012c04b0132038407d803d004a01e440980f50fd62114055885b030e10f407280e909ea11343d38415008e00dc015881481eb03ec012807901322ada03cc02501c2012c3f280ab029e061a012c0e1022e00943f28825029e03d43d080e10fca012c04c80fb011201f401e811f00f2116c0f981d909ae208423b816b16de05c40dc882281eb03843f2804f0096026407d808900fa00f4074811f00f2116c0ec84d7104210940b58171004e017a03cc0ab009e060c068404b829a07f407a802583a6012c42b844d01c21fac0558117013203ec01e83eb004a011c20a84f5087a03041668331067a1062012c07900fa0094013802d0f4e1edc428441981c21fac04c80fb007a011c20c84e508b22d34090444d848a215c22688510492214a226c0e10fd602ac0278117013203ec0458079007a1134060843d09ea107c22a8b4d02420cf4153827505022d243d34b4d81ce1eea3dbc28100d511361f582cd068e0cc2025c0e103fa074c3f580ab022e026407d803d07d60394025812108b2139422080c1059a0cc40f7c34710ad012e1f783ed01c203dc0fe81d30fd602ac08b80fb011601e401e83eb067a0cc416680c1087a13d420a804b048a214c124885110ae0a04153404b813200f4025418387d6113422584e509ee110422b80c102420b3419e833081eb05340fe80e107de0fb441281e903e203d407087e50b5a053e07387b6829b026407080fb007a053c0a687e5009e216c21e844309ea135c20a842f03de01d40c18b319022149601580448307026403c807d007a011401280270f4200dc034882303062d4a235c02716cd07be5a8882f022a20941038b311045053604c80e101f6204c0f787e9029a1f8c0bf85250fcd053604c80e101f6022c044803d025215143da81a509921fec236814c83df03ec40981ef013200f442d843d09ea10542358b4d0f49204e04c81970a8911ae01e80fb10b6110c26b846b087a13d420a8099011602244098545008a0694001802b166e05360a68b6986e20ee25b3c0e900bd2cde421817f103d204e07d80990a4b06742a2414f829e0fbc1f680e101ee07be01e80fb03de216c21e84f5082a110c26b846b013203ec0458089007a15140228197033a0694001802b102605345b783710772210a0f7c09901c203ec0448545032e06743f48b6f0fcd053e1f783ed01c203dc072809901f600f43f2804f0156216c221844109ae1394217844d01a2034c0a78b371055053e02780fb05ea20bc08a88250d0607ac12f807481c3022c044807d07d60444089814f0a4a07bc5b48825105e1ff45ae8b7510421aa40b78171003a0084070827301ca20ac0298b67040e2dfc4118b7716de135c3d0842500bd2d9e0c38b670f6d10860cf8195108907be0a78113105e053c08880fb0116022403e803d07d62da441287fd16a22d745ba88210d5205bc0b8801d0042038413980e51056014c0f784f70842017c3d08b6f1046081c0cc8abc83df10ac22b807503de047a5bac14f16ba2d44088882516d203ec01e8051033e2b925aec0290f6d2b360d388428a67081c0de4525829e1f2228fc2490481053e089811101f6022401e8533029e1f1c3e787db0132068c5bc851f16fa01d421684e508d20526044807d157e052458487ca8a3f04440a787cf03461f1c04c8533018e037c01e87cd040e149428f414f829e2b3457bc099165a2002566c53301f62d7455bc1a30a892a26044807d157e052458487fe8a8b00f43da84c908da052400580031599053e299811301f6022403e803d16ba068c2a2814f0f6a13242368abf02922c2442047b5807a10742228af68a8b2d740d1853301f6022401e809901261e745b787b50ffe029c5448abe829f2d740d1853301f6022c044803d0a8a135c217846b0292053c003837100ea0ee4355c297156d15165ae85330a8a2ddc5ba86aa95df2bbc0a74b75811602241fb8b748a8b116c2218b5d0a66022c04483eb0d322dfc1fb854516eb0edc4074b5d8a66044408980fb00fa00f41f58b5d1006216404c8045082a106420d84f509ca135c21e845916ee02fc0618699014a0c8c5ba4b7f87d61a640f6867496ef116c22180fb00fa00f41f580bf0186029418e8b7581c20394090454581f601f401e83eb017e047c0528b768a672dd406380df022200f43e387cf0132068c5bf8b73040e147c29981f50a89147e3e381110f9e081c08987db16f203ec0448abd02e21aa43e5815d0a3e1ae25c0c3b70fbd2dfe08987db16f204443e781a30f8e026407d803d01122df403a842909ea105459587b296fb014402687cb16f72dbc3cc4b798526) (ReplayFast.packedGroup 6 0xf40f381d9036a07dc03a8093166605241fb86db06f22c920fbc4eb085a139425383c707960e0c355803d106621b443281f704920c9c11f44d98366009426c809901360ca436cc40910151366032807f09b21b64355804f02120ec40d0803d00ea10b42728469022a07f441246d983fa214a204c05b07d61022102c20510ad136603f81b300ca042402781d909b213ae1fb86e289b31364049814889b320cc098819f07d6016c355803d00ea10a421584f509ee1054237815f09b2213c1328175042a1ec413f827089b30fac02d802510f6102614c80a3158209ca0fbc6db035f0ddc0ab887e80cb01fc03283b10366016c3558109009e0fac0fb8409011a064c0d781a904e6214c4128845042a0de404d8ab710a110260fb807f00ca0ec40d9802501221024252c20103e510261f5805b02de0084138827504e60a640b58171078e0f2c1c186ab0212013c01e8075085213d420f84310f5a019c36c882d06f221a21d8c1fd10b907de032883703ee01fc4218821034a06cc02d83eb011a09cc10a84ea83ef009410240658366016c1f581f7011a09cc0108193076206a40b6806501360ca63d28ac7109501960b8807f07d606cc02d8273042a09bc3558109009e00f403a842909ea105413283f708122b1c371804f007a01d421484f5083e016c1f5826f04ea03340328b4b0f420de4194440987da0a2403384d90be9099601e886d04ca21921d8c07f10860ec404984a483ef06cc0fb809180b60094048809b012612940b78019011e0a644258b6f0f5907de03f81e703e60fac0d9805b0d560424027803d00ea10a427a841f03ee0fdc1d8816b02de008413982710532102426cc0cd0dc510c60138062881309d40b8803d00ea10a427a841f00ca1eb403385f487630fdc03f86ab009e04240f381f3007a01d421884c909b220ec4108379076107de02d804f07d6210c0b5816f02e2008409a8271103e09d456c802b00c61ec20d9c2f503ee0bd40d9883d00fe03820d9c07f0d56013c08481b3032600f417a81a91092026c43a81af10aa0fdc594832980ea10c426484d9076106ce03f82f5036620f401280e1040a21520d9c07f05ea21d43558109009e06cc04d809310922dbc3d541f783fa21520d9c03d00b205bc4158127034a2ca40c340e181c221d203fc04f007a0fac0fb807f0366016c15087d304e621ac420821510c600b41248877158e1ebc049885b032606b4426882f02ea04c40af8049167e11c20d9c07f03ee013c01e887106520a742048193035a06cc0d8884d105e2164420809b0262041c544825f16c92a2614e851f807a2a22204cb57065321dc03fcacd0a3e06c40d68193011a01fc17a810903ee013c1f58b1304de2b1c13c8273041a13ac3d2803d07660dc420483291051102601e829308122c623d2c09b01261e9258cc03d094e11a41208249160e209a275c109009e00f4252883b1072024c013829309d52c4e0d881ad0326023401e883d109220ac04d83289603026c149837708310ca609883b306e2061c19486e2959b147c0d68193011a01fc17a83eb10de09cc10a8435159913ae12484ea959b0424027884b10d2218404d8293156f09242054a89886a061a3eec05902de00643ee451f96ae147a3eec3ef00b205ac0b7808f026a1f7228fc85b05ea21ba0fbc1f70a3e06cc54488588a3f0094544820510b107de06680cf009e00f428f8ab7032606b40d981b1066220dc0fb88450126009c0ba8b1700bd2b0600d808e956f216c28f82f5004a2d6c42a4a8983b221040d88b5710ed216e15083b6902706cc1db451f85ea076428f883b0fa6219a3eec0a103211f4e02c81b102de00841f582a104e51f161b881868a3f076414982f5009e00f41f5851f053a1a0441e87ff094a016c1378099004e09d458c87b783260eda340c29d0a4b06c41db451f85ea0fb41f5886f00b60a84137827300420854144805d094a06c40b744f990fa0b4c3ef44df8f5e2b1c43b433190b2215c3d382f50661129642087a3107e0bd4563883c8927201c1ca80e91665058e1cd826102c511de2728406884f109c41b81a110b911ae01e80c0889b037c5aa87fa84d30e6c1344427833e2b32132c02d0492011a0b1c163074e0992130c19f03b2003400780d704c2059220cc24b081700f45894395881621b4146887486eb10a403a4331958e2152133c131030d07e614987f083ef0a4c42941f383e606940d3882483e720cc0d1885c82931ec4563887a822f0fac41b883d07ee0bd43a5411586f22c1a07ac3790a3d03861fb81d9072a1b7a012c0f5004a038407d8089007a1f143e487db009e045c5bc81150f96060c3ef81a50292061c04d809316f61f320c3cac102950456012808b01122e0401287c9033a03d43ed8b79022e03843e2804f01f600f408a87d705ea0e6c3e3809900ea10ac27b846f096205841d38266822b045c07087c5009e022c03e803d07d609cc3ea820d042a0de43e9802d0492090425284f7080a004405487b281eb00943e481150f9e1f1c045808901ea1a0c03c8b81040e1f3408b80e10f8a013c0d1809901f6022c01e818708da1324218841d00ea097c14a8b4f0fad061e0d1814b06ea055c3ee40f5804a1f2408b81150f9e068c0458089007a03d40a5837107721f7c0a4c3790fa9045e044807d024e04c40b787ca81eb))) (q (q (ReplayFast.packedGroup 6 0x1b8a0cdc025011a0084032829b040901fe0cd81a510450086010809900fe201a23ac1d3073619e2152c29b10d101fe010809901261e7404d880104de076403f81f7158e202a03fc065053e01fa0fbc3cb078e2db41c18809101e1ff41cd81f684df1ffc0d9879c84b71eb40d9883e82c7210c0d987b080ff0084049809b00ca0a6c15180cb10de212c3d681b3107e07641cd807e8293112c23784b102c501fe1e583c704b620b2010c02103b2052403f826f00ca0a7c0ac80c707de0fb41528b6d108e2ccc02e8175031e201c07b80e90af10ee61d0815e854b0a7c06383ef07da2ccc02e849301ee16a2137c0650292008411fc05b07d60a7c1398215041a009419b8347009e00f44168861026200b41248049082a13d4200801101521f0203fc3eb00ca00940a4829f066e0cec166805b04e608541068021033e041c027803d00ea10b427284a7047e20a40a4805b07d6019414f8273042a009419b820d06760b34010819f009e041c01e8075085a1394253823f00fe1f5211fc03d047e09241a38860829301940a481b510ce01940108149036a076412f828b04de2db41ca426f908e201c133c2070d6506d61f5802505160cdc14681e6829300840cf8107009e00f403a842b09ee112c23784b1029206d40b18866836b052403281b50042067c0278107105204c428f886c84c300f43e2407f820e013c03f41b5854621b20a4c021033e013c083803d00ea10ac27b84b108de112c032802507d605240b181b5066e079e1a3886e836b00840cf804f020e00f403a842b09ee112c23784b10292058c032829b10dd0686594826682c707640cf8107009e058a0b2c0f5066d05260b28021033e013c083803d00ea10b42728469085613dc23781d9029220ac424813102be2c1c0b983771032055443941498042067c0278107007a01d421684e5094e10ac27b846f089605640f38065004a0fac13080cb02920cec0da82cd086a090a0b2c06502ca024443a41658042067c0278107007a01d421684e5094e10ac27b846f0896019401283eb04c2032c0a48337035a03d20a4c025007a0fac065833b066e0b341218371077203d61a3887a81970a6c151887a8043041c032804f07d6032c02d829f04de09cc13a8021042a03d409a87d302de05b40d48171029221b4423885f005a2ccc23a879e82930a54432814904ca00b455c8062826b016c1f5829f04e60854012833704de031c1f783ed107620e414a8249108620fc563885b054a1e8c07b81ad0ffe03a441a82070b5d03d61f58025053e0cec166805b04e60854106802103ce00f407a87d302de07cc0d48075085210b427a84e5082a129c1328135007a08fc121824906f2209a07ac29f01e9032e03281a1072a032a07ac02507d6059419b40cb8a8a069c08380650dae032c07a8107009e069c01e8075026b016421484f508e61054423879f02e205b409a8037102d1e7e0d381b9040e201a07ac1a7009e041c01e8075085a1394234842909ea105407a882b1652052c001804481eb013c01e8075004a0fac07a86db011a0cdc371c34710591b6e02c842909ea105401e816f026a2cc207ac21300b200f403a842d09ca129c01283eb06f2090c166833b011a05bc093818681970164027803d00ea06a40bf81b302d605bc0b881270196219c21584f7080a10a427a841f009e00f440b87a9005603d2065c04f007a01d421584f7080a10a427a841f0db600ac193882b0f42084c0654327807a0c9a36dc42b09ee101421484f5083e013c01e88190f3e084c01380cb8196017a36bc1a7009e041c01e8075085a1394253883d104220ec012803d07d6084c1bc8243059a20fc14d833a8a8b01940d0802507d621ec14d84eb868e0cda26cc42909ea105401b8b368343024419484d90341137e0e9854489b30cc4205c83b0d0221a2198c28d02110ca60cc81a3104506861518107009e00f403a842d09ca129c23481a110760ca40d88b68865300f4414883b00b206c458541a187d60094151833b059a0cdc01e81090426090c1b883b9036205961a3883e821320f4340886e81230a8c5b6407f8156074c59d406580fe0194084886b01220594575887d105e068414a804f007a04c4193c379030d00160b2804f020e00120b2c09309bd0016193887d10d60a540d0803d00ea10a427a8415085a1394253887d10d60a5401e882f06f20012048c07f00ca21f4084886b052a013c420882f034a0de4048816510b2041c194409180ca2104084809b012206a44264329864e102c435432787d621ac1248863066a21da084c06502120264406425b870607de1bc86d6836706a45b7410980ca21c408481fd10b105f60128ade82cb009457e410980fe019443e8291009e041c01e81a700ea10ac27b846f105e0424420839b03b204c40b2410980ca01fc43e8291009e041c01e81a700ea04244268059034e2aec0b8816d026a05f440e410980b210ac27b8405085213d420f8065009e00f40d48b6f02d605bc3d78171024e009c07ac43100be096c065c0cb0021019603281b300fe13640fb80f50136024c19881ab065103d603f81b300ca13640fb805b07d602341398215041a064c3558109009e00f403a842d09ca129c0fe807f076200f4429882501ea21420fbc05b07d602341398215041a064c1e383cb070605643558109009e) (ReplayFast.packedGroup 6 0x96c0ec81ad07d60f2c1e383b50d96055c1bf400583fa0012006c2070d61001600288530042012a002c0cf00f20034002828b004a0fac14980d709d6216206bc00505260a34070802103b2035c11f81b481af05641f783eb10e22b1c0c787af02ea1802067c00d10d20014146829310de08fc43b407981c200340678846809701e402540cf800a03841468293109208fc426400d800a0a2c00686ab019e035414a826e81ab00941f584eb10f9033e00286ab10f621dc14a80ce80f72be4427400d800a002c41b883b05260cc409a884080170a2c292400583fa0424027803d001607cc03a8429085613d427b84150896001400688530212013c01081d901ae00060008045807a0112006c00510a6001441480050212013c01e800b03e601d421484f508e6069c01083eb00f60034436875107d60eac0de86cc80f7001441d400d80b201d421484f508e6061c093807902da05c40dc40058212013c01e800b03e601d421684e508d210ac27b844b000a00340ec8825022a0ec2006c3c707960e0c010804f07d61b3436780d70d9602a41d587c2800b002c0f98109034e013c01e8005104a20dc1d8805906f2061c093816d02e22aea002c021001600341e383cb07060424027803d03e601d421784d7098e10b427284a707d60014419882100f6079c0a8882e80f7023436d400580420384005800d078e0f2c1c18109009e00f40f98075085a13942348025000a03543ee807b078e0f2c1c18021054a0084006804f007a01d421584f7096210a427a8415034e0fac0b2826510fa0cd4580887510fe084c129855c81ab0fac4218b2106f21b2c0fa874a800b0084005800d078e0f2c1c18109009e00f40f98075085613dc25881a70102023414d8299000a10d40b54005908600141bc8116801b0f1c1e5838307d620b40cd887a80170424070804f001a09541b984210816002c25188248017013c01e8075085613dc237844b04aa069c01083eb03b214d406b80d5001603940af817102ea05cc28f84d88817042402780e106e610840068255094620b21b9c109001a102a084c10701fa200a006c00d0212038421081a70042013c01e83eb00ea10ac27b844b08de0dcc41281d90a6a035c06a800b01ca057c0b8817502e613663d08b1f10210dce21684e508d20a7401e8b608213038421081a7009e00f441688570262041c26c818702e60ddc40d815510f10036010804f007a0fac2ad829d0d021edc41b810700ea0dcc2158245049213dc41c844b09620cd400683b7021201ec2aec26304ea0aa22adc1a7105a20fc42b81a300b206c40b58107086b05c426c41a783fa038442380e1108a041c027803d0ab6213c0d38075085a13942538021109e212c21a829b03cd156e0708845020e013c01e832900ea10ac27b844b01c22114083884b0042013c3408b1d01ae02ac3e6454583b2074c33a41bd83da06f226cc04f007a008403c8abc894704c428f4435878e0f2c1c183eb108a208c427884d07730fdc1bc874a86e7013c410843500050cb642682d30f990a961f587510e9a0eac3a4426f819e21aa134c86d04ab0a74434420585460a7443b41f78736219a002c021009e21f4420800510e2084c134419385a60302070c17d01c1053e577807481eb067455f40e181c2008407a8b6d10a60ec441283eb07960f1c0c940f581c2215c412802107d60f2c1e3829d10a60e0c0cd83b081c30084070828b029e2db407a80cf87d60a2c01280ce81eb0fac1458025066e0a5407a414f83ee1aac43e8295029d07de1458b6c81c303840fb8107009e00f40128b6d03e601d421684e5094e05940f383eb019d05961f5802502c907de01083eb07960f1c14d82a301960a9441681938706066a070c021004a0fac0708b6d032620bc416883307ee028c367855b0aba023c0ec8b708327041c027803d01c22db40f9807503e600841f583cb078e0e0c0a7819303370de43a44193885613dc2378021009e0fac26c81d902620ee436640e183ee07cc0c98107009e00f403a842f09ae131c01083eb07960f1c1c180e1105e20b4419815187ee066c3a5823d06e61c2c12a883081c3041c027803d00ea10b42728469011a020401083eb01c20de4365874b03b207d41fb884116120542070c107009e00f403a802107d621f443d84d9053203840ec83990d9907de0468107009e00f4150829d10de21dc4168869034601d421684e5094e07be1da8aff0fb106ae27b84b0800700f403a842909ea10540248003030d066e1fb832c832700840a7c3eb10d621b41fb875080ff20840d987a080cb1e9c0d98836801b041c010804f001a084c06b81d902110086012802100ca026404d880315be2002032c07f07d60194012819b019f0cdc1a38868819301d457880c080ff03240cd802100ca013c01e80cf07620a540f3807f094e1394216807501fa053a067c06507d600940cd83370042204c0f740c983360084032804f004a00f45b683b1052a064c0f384a709ca10b403a80fd0192202440181ab0db10326010819b16da0ec414a804f004a064c01e806503ce129c272842d00ea032406780fd094613d420f80c707de0fb412c81f704de0174013806104ba03dc2d341e787d6009419b8205041a084c0f384a587d6124e02d82728327064c2524205852a0fac012833b059a0cdc01e824306f2)) (q (ReplayFast.packedGroup 6 0x1401e87fb0fd21f9459182950136020425282150fda09240018403000e052a040c00505321fd2024c005004a00f415087d3094a007c10a84890fda1fa43f887e50fce00b4124809b0092105427a846516c10086040802102161f52010c09f004207cc57b817d004207cc04f808102be015c57b83eb004a038c00e80a5022a035c08b828f0522035443d41178d52014c1f58057004a038c0528af7007a01d421684e50882045c029816482a305c40dd4117807a1f340a8882281af0fac02b802501c602940d38162818b212441a839b109d0206067809f004207cc06283eb00ae009407180a5003a2bdc08a819b004207cc04f80c500ae2bdc1f5802501c600740528115072a00f40cf8075085a139422080d70042027c0f980c5033e0fac02b802501c6029457b83950102045c354816582e205920cfc3cd078e0b6c1e5838300a621d43eb887116520b4c2aa4165807a2aea08bc84916e61f34196805316750206062805715ee0fac01280e3003a029408a8395007a020408b819f00a2068208ac08d02de0592062c395000a1fec3f987e5018a04043f040c586f2014c00287e9013600f40c3841902521fe40aa87e28043033c04f8021035a015c0128af707d6038c1db81b1014a0ca401e811506760b3406288210f9220ac02880c10886135c21781b900e9031601083b300420fac012811506760b3404f81ad00ae2bdc07183b703620294194803d06e206bc5838051026211b413084c9088a06e43eb81d3018906e600280df04be012a08ac09f00422bdc1db81b1065200f408a882116ba20bc0288b5115c9045604f802115ee0edc0d88329035e0ecc08a813100a200f41b88261160e0a3c23687db0992074c3da41b589be1f520d7c4df0f9506b600287f3000a14940c7c7e70732037a0bec82b022b137c3eb40cf821604043e3408184260a34029832907d6015c01280e3014a00f403a8429085610b427a84f709ca1054202844108d2020406780d78f922ce406040cf87d6015c01280e3014a00f4098801100521ecc0e98abe81031ee459e88208043023404083eb004a027c06b80e3003a05bc05282a300420a7408a828b007a0ca4067805100ea10a427a8415022a20b459e87c081af0014245409f800a037c01283eb01ae027c3f583b100ae038c00f817d07362154139829910ad05f604f8079035220da04fc17d000a00941f5818f013e016c13987f1003e038a04fc18f01ae07cc0be800501be00941f5815f00ae038c04f80a50352058c0fb883d0f96042c0d34163807a1f7c42188330216074c5628162834f0fac02b802501c6029400280df007a014c148839b10421f2c0e980bf0886135c217807501321ffa0cfc02107d6015c01280e3014a00f4421887d02c60144355844309ae10bc0cf8074831f05f41f58025031e066e19d82e3066d063e1e380d707960e0c0f9817d000a009401e83eb0042063c02d8273003e083410a84890fda1fec3fb8b2304920a541fb82410ade129c272842d00ea024c08a8ac70f35063e1e380d707960e0c0f9817d000a037c01283cd072a066c04f82db0352045c02881a707362ca443887d707ee063a0d3c3eb00ae009407180a500421f7c27c883303a62cec0cfc099101d066e1e383cb0706001401287f50ff61f943fb819b01460fdc1bc8059035215b4047409f87de0fb41f5809e83370014226417d800a066c046808101be00941f5817d04d21fc4071801d02de20ec1cd8867081221a20cdc08d0102001406f802507d60a6c065829f0fea21bc071839b003a05bc41f417d878e035c1e58383011a00941e6817d081221ec416887706f20fdc3ec82db031f0b4c39f417d800a008406b81f3011a020406f802507d605f4071801d014a05bc0b28099022e203c1cd8808822f0f1c1e58383108204d408b417d85160234040800501be1fec3f287f316aa014c0d9816f0f36049c049832682db074c57641658516001406f803d019e014403a842d09ca11040b1839b105605443eb4163807a1f7c0a88832819f0a2c0468081007a033c41087cb00a6074c03a8af11685057e00287f082a3074c05f413590860de44104117908620843e583f703a61a9206bc0e101ae215a04fc05715a6038c00b809f011d035e0d680e1022a035c1db41158132202a06bc00505460084145808101ae067c02880e1004a00f41f58075085210b427a84e5082a110408b87f5040a038c08a87d8822f00f459587be822b02940c940d781c2035a04fc09f01f1042656b841481c30a745b64079800a00941f587eb106e015c03c40d796da04540d6808105420a8c06b80e1019e00840d18108822b024c12d410980a60a2c0d6803d00ea10b427284a703de0812070c005004a0fac3f880791075035e002802507d61f9403c8820819f001401283eb0fe620f403ccafb01c50086085810f0fb500160028099013620040be80050136026440080d70042001404d809300f2033c07087a707622b1c42a839b104a0ec41f583cb078e0e0c42983790e8d03861f5802101ae076403c86cf0d9a0f2c1e383830d960eac41981af10d9035e002809b16060014049807902c6008403c83cb078e0e0c15240cf87d60f2c1e3884b10ae21ec12d81d90d9a1b3c1d583830d9501e603c829d16da001404d80210096211203cc0050126026c010884b10ae) (ReplayFast.packedGroup 6 0x108a0d0cacb0089067e0b8806883372cfc022416982d211c20c9c135067d01260268048830f01040c3414f8082053a0c7c0ff15cd060e1478afe804303fc010417f81fe11aa0bec04d0861011e0018a84807b00f40234063809a018a0b0c05102c1034e02780d280bf013402f40438086090a060c03f0181030e01f80c2817f00fc05f416f80a6098a030c04d00c105ae276848680231394008416989ca117a0b3c4e5086d059627a837481b713d406d416389ea12ba0afc4a1093d052e250849082931284241413589a61342093c4d30979045e2698452822b136c26a411389b612b206fc4fd01bd041e24a84ca81f7132423140f789ae116a06ec4f701b903d627b845c81c7138c1e040e189c20f0206fc4dd07810046203801081bb101400840db8802004206bc04101e9019607e806480b301640b340d580b609aa036c05500d903461e8836a819f016c13640cb80b609c2062c05902d102961f5830281470fac182409f87d60c02035c05500d501a602a806881230f441b7408f87a20db2046c3d30595015e02b80dc8117015c06d408980061e3a03fc0030f1501f6001877680f7000c3b9407580061dba032c04f0152039c068404b85020aa2018c09b167900960fe800a801b13d4224400b801a002c001878f00061e1c3c2819900a6000c3c28b2d0eee1df401f810b040e1dcc053802502261e4c1478075085210b427a84e508aa110409280c1063a012a012c0030eee00fc02983eb15a6039408f845908b6139426b8441085e030403a82cd05160a3c19d87928043029c05f400d80061e1c00580c701be015c00183eb0f021e3c3be87770082068c029810103a602443cb829107361e0c354817f036606a40b781710efe1dbc00e809500620124244825d02261a641fb87928017002c3f280410fe6014c01287eb06521fa43f08101013a019400687fb05220082006c7eb0fca003414687f0801b0274080804100a601d421684e5094e0a8c1f583b7076602241b8833b001a1fc2032c02500161fac3f283290fd21f8404e87f300a6040402087f703f2008603a842909ea11cc299400b80160192006c2cd1609002e00580250652041c027802100fa0224006882b109221d44048041040e02743eb869d03a619c434381d9075a027c41e400d8042022403e80250016012c006816b00fe022c3fe880f0f8e074c052868304ba01ea045c17100960ca4083804f0116081c04e869d04be0e4c41980411579022e411884f16e60294341839f00f719ec02580cd03da028c033868c804300940058329020e013c1f58021105621244048041040e027403d808b10e2066c145808c8117202443a8107009e0fac35583f700ea1bd435c8429019a13d422a811e80f721244048207107a076435a4021804a0fac03d80210116023c0cd829b101502961c9869c811f0ca41f5808f03360a6c416408f813a081c083804f07d6023c148819b011b010402c808d013f05ac0b88abc811f0fac065819a8117002c00183eb0f2e1df45428793040e0fdc37a40818082052a03fc05907de2b740b5407b804a002c006c00d00061e5c3c1877d07360764133400d865203144118835163a01ec42785370dbe1acc0f8814909ee119c5a38846801700940068059036205ac0b8800b0652041c027802100061e043be8b2d0082081c55e402180061e12006c18300420a741f584eb001901e62178074801b009400183eb0f061e143be8a8503b20032012c0030ef20094032c0030f0d00961e3802501162db41e5838300ca20ac43a8b2900f10196012808b16da07cc1e383cb07060e54586804f01f6022403e83ef07da023c032815902fe06cc0b5816f01ee05c4093809f014a20a43e487fd00fe204410980ab01d200c404a80110102017a052c1d30faa1f1c3cc8379012a061a04fc0030f02000c3c5876f0efa0de40748594811f000c3cb40798fae074c3514065800601e43c14025804a000c3bc4025804a0564047806502fe20540188825008202445af8855009e07cc02c81a902de049c42982130f9e02ac0828011080a13dc2158075012a200a047c02500b206a40b7801901220084047809e8147166c2c681ed0b1d023e051829b011d027e1e383cb0706000c1f587810f2e1e2c54283b90f2502460708020810311dc2114049962e018a012c0030f0e0f1c01283cb0706012422681d9010220ac3eb88751652074c33b408180920094226807983b2000c3c0877708ea1e5a024c025106e20f441087cb03a6210c1e583c710760e0c09a83930d410096012818f0fe50096012809100060fac3c087770f0e2a142a24025906e20f441087cb03a61f2c1f583c7079a024441d82db10820b4c17a86948043000c3c8400589ae10e2001c1fd000a009401e83eb013e000c3f587cf00ae038c57b801d003e0294024885504e6214c046828b05420a6414f807902de109c42c8051021a008403a40498006209400187cf009203fc4014049813e000c42280050f9e1fac1f58057004a038c3dd8af7167a105427a843d0852065c02980a5007a01d4060828b051e0b3419d8858804300f421684e508821f640c988768007033c04f83290006211c414809b0369000e04f8021065201241f5805b004a0f1c1e6800301c6007c1398299053e1f64416887b10ee0b6c0e983f705a61a5a001c3290092)))) (q (q (q (ReplayFast.packedGroup 6 0xfc41a78293020601dc00988af0212055c050827d0226040c01d8393114622a404e80531575044e042801902e2227445180c502e62282084c38b013a065c19d88a50106005c08481e30116220444c804d04c9042628d838105ba023c28c821f0a3903a644f80af815e2644074824d015e00ac4be810313660264042808312e20ec426f81fb1345041e0d8804481d300044d380af805609140008249049625bc4c789ad015e0b8c0ab81a31331030e0ab8a60815f0bfc4d440498656041c2234001848a021c03b801b00260dfc000822f0092030c12580af1379030e122801b002608bc0438077115602be17482a68093091400d8013000208bc1bf802b010e01dc17482e1054e22ac4b9899303460cfa013c103021a22d2000c27500560dfc149831b010a020c03b803b06ea0c44024810d05a6009c061824b137a265c13c8281137224a44c1805301d200044bd89a1037e019c05740c3821a0a4c0438085007622ac44f83b3115e09e414083771152220444d8183012a2c4458a81a5076e22c2013c217070a009c127811309de0fa42b9402780560dfc02482d3021a0a4c0ab802701860a0413f8993133e0ee44da40c38076249448e891f04f2248c0298000804f0a4c13a8049021a055c169803b009a024c1b6827902aa009c4c68987021200dc0a380c2804f024c013804d007600040228985082e05ec5938062821300ec4ce89870306042401b436d86da267a024c275112e25cc125828112ea246c4b381030092055c4b64049912e024c013824b12ea25ac01d804902aa25a21bac37f048a00ac1ba82d305fe25ca1bac02b06fe0a4c122839504960dd417f8973132604341da892504fe26d40ab899f0773014c01d8000876b091417f8275067e0db60498027132600ec024836c86eb021c03b837487670134029888104fe22a21bfc37f135d0ec64c8819702ae266a1d3c15d14e90e6e20783e887030f3c1e482da86ff00ac12283350696006c009897d03ca229c4b88099021a0cf418d808304ea09e41408921004e03a44bb80af01ca06e21b5c11b068503a604c80e883470a4c01d810d05a61434000c09b032e05940648415000105f60bd81a302f908ee188822e8093065c094817b0092018c11d8423168a020219dc085003205c4062833b111205cc446433b82ea05ec47043318036004c1e983d104650096043801b094a0092163cb6302b507ae0ab8a6280f713a423e8a98805700ac03d89ae83cb0ba4117407b805626c41a383348057091404380770702092c01589bd035e2702015c381048a0dac122838104920cec03d837f0036004c0f5834712e6264c4d48345069225fc04c80ff05d2069c119898907ea0d740158129006e105c20d80f501ee04e4090817101ca07920f5c9bb13560d2c4c08099055209d413c8331136e25e4146821303d60bc404f816f058e12cc0d38b3f006e262a154c08700ee0aa2198c09904ea0a0449380e981d20cc21c0c38105c609141cac2ff11550e4e44f81970717055c451438387c6037c2734381915a0e041a388aa87030c64456437f848a021c03b833d06df0dbc15588aa86fb091c485437186ae03421b7c245010e01dc1b7837104960dd615589bc86e30914043807706e10dce1c083c906f90dbe122808700ee0dbc1b8c2ab135d0dbe122836b85fe0dac1b6c15513110dae19f8993032e026c0948973010625fc07f803709be10544d28ae116b602041bc89be867f055c4cf433b8036004c1e983d104661ef219ac24505fd069e00d8013034d0cc601381a300c106ce07681b2865b0cb44fd80eb12850cb607680e712750ca6166833883ff04a40c341eb8106005c0ff406585620afc25b84c3166a0be40738065023e07ac0ed4203810a020c101429d853a0fa2193c327110e03ac464432781da039c44241b380c206cc05d4319810e020c19c4147806e10540a38164860b14fc0f8856c83270ff40c985028607057c282406783c6019a17fc08700ee0aaa13dc087003609ec17f80d481872b2c0614187832e061a082c1050156039c0d64301873e1a2a165c71d074e1862159c39f0e350a961cf871285430e7c2e3428b87760ef4145422b86ae0a82110c2210456008a151c1f104150a861c5836881c3038409382be853b13a423e815a85372d8c0e74295870a0342148c2b105810a3e2408127154d0a2e1608273839e052425f42718ae20e84290426f8aca0e742b8426b87b609aa136ca930a0109ae0eb83e7082213ca134c4b904cf13341a040a18142078c0354041808204a406d42658156032204bc097013a221a088c111011507e60fc8a7a81f3037420b40c9807e0322033c31900ce03e2131c2b90149098610b82be814302840364039807209fc10a822e84bb0c841a0425b8566023212ac1c103e2075a129c22d011d090e2478a9102b5090618d80a4847f133426783c3092e0b041dd83e6841b0d6c1ac8022840b0f441fa41f98936082a0fbc1c303c107ce24b83e683df0ac417e41e7808212a45888ac3000f2c54003808083b32ba420f41b580be06d4090410b8216074c05f40af81162b44057809e81af074c05380d7159e02fa0decae915a905a6095816102d204e20dcc12100c206d659384568367059c21141b1968204820d7c347055506b60608adb01a506a60b8806c834f0d9c11941a38336) (ReplayFast.packedGroup 6 0x15e0188417164e00a402b806280b3092c01480a7007624fc517803902aa283a02bc171014e00c420a8ae90216105c593824b005200ec00b8019007201840ba80e501d6015c0aa8a3300b2289a02bca11022227e2022c00700fe092c12480010052029c01d8a3b1282024c01c81551425001e001807f049609240008245010e01dc01d8045000e0aac07f80990052029c00d8013067a0d1c174806b00d208bc13a810900ae03a44b2815712b901a607f80a700d22bcc22c812101da257c0ab895880d7026402581a100d303a40f58a70808b0264001807f049609240008029014e091417f834705d20b8c022805701d2012c52a405781320682022c347067a03fc00080a700fe01144a78a5501da06f40744045868e0cf407f8001014e01fc122803b0036004c117827504f2011402b81a7021225444aa894b051a084c16980e90ab210fc22383e90356037425584e902de04bc096818305e60f5c0a64057814e255c52e814703b203a2022c04d00a62542020c2c90175000e03f80010052000c02b809900d20104022824914a600a40538245010e020c20a841715d2058c56480e902fe01ac52c82cd046a08e413a827f0666295c178816e8083026412480290076001c038806d008a030c036803b000e091401480a7082a105c5748ac902fe01ac11a827f02ae29945248053008101b604c824b049200a40538245007629bc52780450252105420b806d15d209fc0bf8a73046a014c06e40718076001c125815502a6299a003c0ff0132029c0188197082a2cfc5748ae102fe08f411c800680d3092c038806902aa258a034c099005209140344071814e01c404c80870106253401b841515d203a40bf832912c101c604c82450052029c0768045082a0b6c20b4069808a03b41324039809a00e202bc2450492092c01480a7007628dc5108a4700ae2514026809302aa285c01cc129007200dc11a80f880af015c0aa8a1680af2884014803b025201b413f8157148a28b4029821301f200c201cc129009a024c01b841515d22b8402080c1046e01c404040038492091404380830036005c00183070622044c189834500ae035451b8a6d140e29ac16982f50209000e174833d048a0924125800301f600e40ab8a6e8073091412580770026055c52d8a4702f603940768963007201a40a98a730302293c029828d031e297a0bdc0ff013200a408340fb805201dc00d8013145a299c5308a51013203fc11981a706ba292401b8129020e105c07280ed01ea256c0cf81388007026c1258029014e011420a8ae90006296c085820314d1000e1748155013600a4022841515c22ba4053824501f60cc400140fb8492294c51b8a4d032e03ea001c0a7013600a4022841515d203a420b8b2715c20cf400182450036004c117827502f6288452c80ff020e051c1a480e712a60fd40798a0082f7065c08582031462292c07dc17f025208f404040bf805e013405380ff028e0254211841f15e600440b28145017d012e0438077009501b603b801b002608c4036806b06ba05c421d80fb0271054600d8013050a0842074c10d05a60302035c0770036004c035822f01ca08ea02fc17b00bd01fe0748001030a0544515818b043206240cd880500fe09140438077147e06e4153421980ee004c036819b849a055c521418b939e029c50f8029048a00ec00d801312860134049818b0336108c030827502a6285401b8129082e03745648219017628d415e822e8337250c049819a8317039419680170106022a0a8c001030a03a40418017043603940c5800101d2061410d80e5143e00c420e8479032e026c03b801302a201a2126c24d147e0a0451a421b939e029c50f8031082a105c5648b27013600a412280bb057a28fc1278a35049a087410d8a4300c2250c0aa8a150082014c284827d1479093e00d8013045e09d41408061128508ee15e80ba830b08ec0c280e9000227bc07f80a7013200a4122824f00890b6e5748ac902fe02ec16682c9857a0bba132c0ff014e0264014824f882a105c20d8ae9159203dc0bf80bb02420b3415e833d05dd08ee0c280010106005c07280e70116282a108c2c9045d079e018819715c5063e0ce818e81e7020c00b80f3011506160428083030a03fc080820113c90616122808700ee0614155419b8052066a0d8cab9006106160748001013200a40d8818483730d2c01541b1833611620c2c33d01d2000404c8083002e048407281850317022c196418581ce03940418077002e004c0358311050209f40c2818b00ae01dc009806b04fa0c4403f81b1078a0d1c04f41b180ee004c03583110055062e03f87ef0055061603b80e5002601a407380990052020c01d8017030a062c0458a0913fa280c50289ff138a084401b80a70362105a0a3c0ed028d06c6028813101b9068e0178147812a0182089c01b00260c3c11d410981da06e2074c8ed117e14b40e98203120502be1b4800f879e0232000c245010e01dc000836e80130ddc0cb809d03ce010c004800f030d011e487837d122d0006057889b015e0004453402b869a0fd2000c0af00020d2c4554001800202bc3b8802b008e03a408483f5069a22aa023c31b010e020c00d8017079a0f1c1f5807d094a122416d82d3008e154a084c1130212225a089c247114904260848155115d0426169831b07e6)) (q (ReplayFast.packedGroup 6 0x92c04380830076005c4ed89f704fe055c4f989e300a60a341098197006210540b1816502de040c178833713e9004e1228099049600a404380770036004c153801713b627dc118835d06ce055c4eb89e3025200dc20b8b2701ea006409c81a9126900960018009066a230a00cc0ed00bd0026001807f0002091400c800904920094013834b069a01f41fa402786621f42012c347010a020c01280270202040c0fd89e6804f021404189d3021e07ec4e54025849609240148347048a00ec01289cd138e27544e9804b02ae0a4c49589c9009a024c0cb8ae4804b092c1248347048a00ec04c80250552009c4f589d913da24c4149815701e627844e181970062013c57140278076012c13c8939125a24dc49981570526014c0f3892e804b0264014833d01da041a004c019068e000c03e807f000209143ba88b5118a009c0dc802500b200244414025852601dc009804b014203cc45e827504fa22cc10788c10152039c17a816f096a034a004c003003201fc1a388c5004e0a4c45a833d000200bc04a80ed004a231c00481710369002600188b900fe0ddc149808500ee002445b81ff037e22ea004c003117201fc1bb82930076054c45d8009032e061c16882cf00f2053c0e5813301c603dc2088123040e075a012c8b90076055c45d819716d62c9c02f8155116d006600188c3048a01fc00180170002021400d8013003200a412589f713b6274404c82e90466069c1ae89d7025200dc20b80f5027205c40ab89e302e603144ef4017918609244f4401185620afa006c3c3099a0d0a003c41307f1000e000807f0006009401580a7048a00ec00d8013006a01340178007122623c446d828d042603fc0768095008609d411782bd05d202ec020843315d2036c0a28020800f00d41228331042e018c13a8007005e0134053803b002e234447388ef01fe03b404a8147051a084c0d98423083e10940b38af3002200340b1816501ee02e407481c502de0654032401780ba091401d804311a6236404b8197051a005c0868074802f00ec021802f00ba0134053801715da00e40e98b2711aa01840728111064d010e017804d014e03fc04a8047028d00d60538245010e020c01d80350096018c4488887111609d4029828d042603fc021888f013a065c0388039059a0b4c0d5889502de0d1c1788332808709141988006806b0914053891311e2236c449828d042603fc01a88fd008a030422384ab00860ddc0ab8916808b01a416682d3122a0c640a888db01fe23c41988085010600641a483f5031203140fd88f501ae241a01ac0ff12260a3402988f1014e00ec04e819715da074c02b402b81020914012802b00060004053807f007609d413f8035008a23c446d80ff01da02540d1804788462c9c5798039018201cc11a80be808b000c4494035809a224a015c27900c50096001800100fe00940238045066a00ac03580a7067a0d1c044820f006a020407f827504fa01b4037829302122252036c03b00da239c05f888e80db03fc053809d0212222c0368894811303fc47588f9121a065c04e82d305260322040c0870036033a035c0a7048a01dc009877b11a2234c0cb806b05fe0d1c46e810d05260b4c064809704fa0282035c01b010e129403b806a80eb23741a382fe808b01fc00180470056009400080a70076080c03a828d0426011447588d711f224040cb80ff013a05b2022c0a7007600d4123804511a2237c46a810b087e03740948155119d01161238035014e00ec02288f711ce23fc085843f01ba04a40aa88e2808b03fc1238035014e0914043808300ee00ec04e808111d2081c0cc8071008a0b341698125023e23cc19e80ed054e0bbc199888b0506096a040c09d01fe029c01d8197162a2bb400881d3025224240aa88e480eb091401d88d911de23ec48280ff013a065c1038045024a0cf417f407181fe0274064406d821a0b4c04e8197019101a604280830402002a015c0870036014c01584a5011100ae015805900a60914043807700d209f43c6806b83720aaa034c059048a021c03b82a70a120ba40dc850b043a1e22015c059009e014c0268245010e01dc3b68075110a224413d802b05550166027804d00a20214041801700320164442888d018a078c0454059809e014c03b801301e6028413e88ca807310fc01c8b6a808f01fc001802511fa000402c88f1032e236c04e80ff014e020c00b804702162bcc22c811f01ca039c04588cc808f236c48380ff014e00ec2838045008e047a02cc003004a23f446d820700af080c4834047802e039407381111199010605380c902ca0b342198040808b116422a8af302ca00e611c80c0804b000c03f8001004a055c023402582ae0094003c245010e01dc155834b069a001a012c795048e1e22003c025010a020c03b801707ea06fc0f1818901160c9c28a400380fe000412282490496000c0038039009628ec0228157145101160258a1d014e021c03b8031082a2ba407481af147100e6003800300fe092c12480010052091401c8a25143a24f40aa80630126283413a815702fa286a01cc00700fe000401480a7008a092c01d81571292024c01c815314310116003800300fe000402280570126026c49f4057848a018c13a80a7010e01dc02c8031082a2ba40748057035e251a031c08700ee006c00981e5054d) (ReplayFast.packedGroup 6 0x14c0f4803903f203b42c5811b05c6198201cc66f00c6078c170805303920fcc171865f0b12046c01c831b04c6031c09980d880c7018c32180630c3e19140f182e100a603b61ef81f507e613ec1f3831b09d2098c246811280c7078c17080530386018c3818685020e03dc076831b02e903b617081e3020e1a140e183f304c6031c54d802c80c7078c170805307e60ae4031858f00f619fa031c3db07ce0b1c27484e7029a123453f81f516b2058c242405380a61abc316859d016a009435b405385c6014c31d85830c6618740f8811b03f218e2029c2cd00c6014c05a80ec80a7009436980530dc9018e031867281db167c2c680ed02f1014e08681c107be014c14d85aa821b19cc012867c80c71b1c362859f00c61af2076c1c1016a16b428885a30b56143c0f8826b01da13ec030810d01fe0eb41d7811d15e9006e36185a9016a18da00cc1e90392006400d41798b4e02d43604175954a12120b9c69f073a1a9a0b7cb0f088900d63ac80350be505a60ca8168817f02fc399416d83da13ea0b3c5b5016a1baa0b2c5e70cca1cbc03d875e82c7031c120415983da00f2077c6350d7e169403d86d480e701cc2f3401d87b60f5434b4015803a005204fc31501dd005600a809e8093012406041558146126c550415389d212340164039823600e204bc391012d054611380438722010a0a7c751019a17d20a6c6f3016a16fa0a3c1c90299006600c84ff0a0a11f4246815f02b6028c08280d8828b07b40ef413d844e0242096caaf09fe123425c83be80df0da41ac806e820303dc35640dd864209a417c40978202025c106822101b9048e1ea8750823f027455d4111827e00a205cc27f0171043e0b981ba8217090c01e41078de216f405a8642800b001423040df8d261b1c0f486f2816f046c55840b184de09c41c280b1027e02441138571073e1532058c5490aea0e141c381070ad5026e53d8a9514e9015618a822d00a900e601c801a801f0c54116800f04a502661ad813d04a5021e0e380b1039d005e0f680170145020e1ed8b2f00f901e638380b50b8101de0f48a750412056403b4065832a01e2026c317011900e618182a2805b07240ee402986ae013200cc3df04da121200bc1230931001e147815a800300042af81110aae148c53e8323151d00062ab8111010e020c19c855f005a000408780170a6100062af8001021e14c4293852b000e0ea401c4017823e000419180070032277451188f3002e265200cc37901be29044f889b1002f026400c8029002d00b608885570abe29f42738a7f0002021c0418339016e0c8c0ef809b000e0ea41ec8065005a00e418240b78222155c53e84e708fe13a41e1848d08fa00041ec854b05d615441578aa7016e150c03e8539021629d4049819d072e05e41b08168822315642af857702220f7409685408267123424c80a2825f0c0c051412d8a5e07c40c9412983d200f2092c4f1007704d41a1402d8a0e139c26084e9078600ec175853d154e0abc54580b305ae0b5410781d3005a23ca091c48d0079037e48883791231036e05a8a98807b070c0ee402d89d2139c27883c3026a2a2c1a0802d013200f420a80db03960d5406f411f8752001a089c0c716b104462bb83230ab1043e29483230a61042e0e481e903a90426007808e81f30c1c07c40ff81fe0302083c13f06e104061b48097044103ee05a815a80b71d9c1cf871e80ab015402d828681f30cbc13140e982e6082206cc1ed03b9030605380c0819f0f7c12a40a383da082a04fc30d0576036404f80e90145027e186809f014a033c06c8a8681ef03dc07c40ed87aa03b2003c3d5000d03e635b81f50d0903de0f881ed0cf9027e186809e81eb0ac4157873c81e707c410440ef84460232049c3db0125028605083a1073a1852076ca8307cd03ae000854681d30a7c06740e387b62ad400840dd8282024206bc7330742183a037c06f050d03561dd82fc81970b2c1cf83a10c1103263b383a10c3503161d085fe81870ab404640bf8bde01ec3b340b9842a032a054c75d07121c42050c75d074a186204dc1f103bd025e1ad813b01a1025610f82be812707040a68aa880a7046c029408b84e60b12044c1c107c2037a042c08501120e94396408987420216305839d0c190206040839d0109020604085e480eb01d453d4085874a15f2040c3a10af501fe03f85fb074a198a03fc39d074217e203ec1c1039901ee05a802480ef06dc0c6402585160092029c1f100a501d60e08aaa80e70e242e1406f89260a64144406d891e0f540f9406b8e220e74387404b80961d9a034c1e903f10196000853a80c7046c030c1f103f1017e1ef81f107f501661a983d7070500961f384e908fa0f0c012405795560fa2029c40d153101361c680d080970e743af404780f629ea022c5f3016a1cda021c13f0121010609f80d0807f046c0774039871e0dca01bc0310dfd00d608d870080630e7437d402f873a179a015c39d0ea5009e33383ab0cd9009655182c0804319941ce866880070f64001401b83e2121200cc03f0041005e565803c802700243ae83a30e3900261cf839d0e31000e15782d88003000c0048001048a021c03b82ab13a10006004800300fe000412280250052092c0098275002e0bfc4ed89f7126a055c0a381b113c5005e0098245010e01dc15582750132))) (q (q (ReplayFast.packedGroup 6 0xb405a8290802f00e408d801100320b8439186c5019a004401c86c5005a005c39d403980221c02016c2e30032078c008802d0b12190c32f811b04ce18e42c48659019a12e454e82e10ca100b617180110032196432f83210cdd00960ac803f0eb5006e17087288023009401c801b005a004414e838707121bf408886fa804b078c00c8011003600b4012803b02b611ec59a84c305c60b1c1dd8123019a07dc17e83990ead00ee0ad814909e6120408b8aa1029e00fa012c01b002200b40ad814909e600e40f182e1004a0fa455983890b9e0444051403985c2006c008802d0072056c2408117007600640f18049016e00f2024c0110036078c01285d0807b00940ad847d0932172c0298724807300640f1803b003600b400882e1004a056c23d8b350986070c37485b1019a00e201dc03b05c61be201dc01b005a070c0088019007a00ec06680488077006c008802d02b61204093803b05c600640f185c10bb20b7c2e682b10586085c021403d80360044016815b08f62cd417181e302b2014401e85e280a3006c008802d03860064024c123053500f600d8011005a056c23d8b3502b2120408b84c300760b8c078805d0e1a0b7c01e827703de1caa01ec01b002200b40ad847b166a070c0ac84c30032078c16f803d07e6089c0378287070a096406a8aac8077006c016801105c600640f1803b0dee17743a180cd02b611ec59a81590ea900ee1ce82e30ead00b617186d100760b84008801b03c60094016859e80770b8400d801100d900b608d812507ce0ef40e7803b0901006e00882e30032012400d86330c5a18c401682e10c5d00b608d823f04ba18ea00dc2e30cba012400c801b0c7e046c016401b80920b8c00c8011019a006c08d805105c218f41488a971539014608d83210c89006e558845109760a4400d82e10c79006e170801a8093078c2c3402d82aa196a00dc65303da03dc0604011802200b40f1858105c2188400c862305c6187c312811b0036033415880dd0c550046170801080730784028804905f5004601c80110ddd01461cc86ec80930c8437940118032078c01c80b50b660ac4028801b0386012409b8057070a0fa427483c30022085c04783570b7201642db405781220dc406882170b6e0d441eb80e0809300640f18039016a16cc028835d003605dc2408149024e13cc00883e907ce085c03983d7009216da028c0390032078c02882bd016a059c2d982b1012a0b942d7405185c200e4377404f854a1cca01cc2e50071012611580a28073006c0e1801903c60b840288079016a02cc02481ed02aa05b455083250072027408c811d09d213cc02780d30a2612340af844f03b601943b440498b8a176c15880950bd201241c381110bd9012615883e900ae13a409b83c30022085c0478357009201642f6409587120e6c04a40a383c60592039c07303c6170a039c1e3070e17ac088807280f30144170801b0032078c03c85cb0baa0276190816c80f3006c02882e10236055439c405185c2006c171801903c6014403c8721019a173203cc2e305c2078c03c80190036070c05a85d9056202741f484e90786004402b8217026e0d942ee808f0bc20d5c02c85de813b0e241c385dd0222177a028c2e303c6006c01c8051016a178a028c01b05c60b8401c872a80370b840f1801a805b028c15e81e3005a014417180a7016a027431940a7857a00640f185a10b06038c1588075042e0d94049813701de0d4404740a383c600b405182e10b3d028e0f1802d00a20b8c17086bd013b046c03080a280a3167431680b505c21aba016c01903c600b41ed8051013a16cc2c282b100ea024c1f3813706c20d4427485b507860984047409d816a1902028c02d05c21bba016c1c907b60b340b881e901f229ec0fc826b09d2139c27980a701fe123425c847f02be10fc2228a75005a07541048b1b159211e402880e7020a0674098809d00e2058412f82f70562043c03a80bc81f30b340f481c914f607e413584e909e6040c05380ff091a057c5798a75005a082422c8051032a039c082809d00e20c7c09040f78c9a0c8432540ed8416126c26240df873e192206cc39f0d750306066812c814718ec2d680b50d8d01b601286ae80c707a401640538236028a024c5f100f61cd201ec5c900f61c5201cc06d02b1006617081e300a6018c01c801903d207b42cd80df016a0094080401985c6036403181e305c2014c00c803d00921a3c07687288093078c170806301b2006401e80530236164407685d2807b1cac08d85d48033036401c806303c60b8402982f1059a006401e80b5023600943ad403d838617dc2cd802504d629ec08281528033036401c806303c60b8402982b905e20b341f980490236047408c80c1007a031c052831b003213ec2cc40c182e2078c17080530072070c03182cd091e125c0608aa10b310306246849902961414247816b1522033c546805f039e082406081a502dd01260e182f1059a03dc00c831b0206098c0638129091e052c548816b0a0a073c067805f052e012207bc593016a009434d40d983c60b8402980390386018c15c82f1059a0fcc1058499093a11f42468135039e00f406380f9014a0c6c1a080d9016a178c00c859281b31cac00c868e8073018c0f182e100a600e4315858105c6189408d81550c5100e603181e305c2) (ReplayFast.packedGroup 6 0x1b8200fc0010e6d007600080c88037000402d40198002012a008c0010021005e05a810a802b0c2c009c0010e9d004602d80670191003e000866a80171dac0f6870080130114335400587960fac1f7813f0082023c0fe800b0172055c0c84003825e0512000c0030d4e002400186270006001400080670041002600180c48003000c00480c5000a01541168315013200040844009800605ca002c3010007000c3348013000a0d7437f86dd07b60f94274847d00fa13cc0af848d00720022002c005014100261ed83e509e6057c274848d01060704556803303d229d40b48208800b000c33481c1000a0f6c00986ff155a00242f780b50e6500262f782e9003a1d5a002c003000a0f6c00983e509d213cc0af848d03c619a4041813700ee1b72000c1430001001637f800380060b8c002800907b600c400983e509e6057c274848d0742005c30180110c25001600182e1001200c416680d701ca0f6c00983e509ce11fc27483a1000a180a004c013000600c400482e1001e0f6c1f284e714fe006416680150222009200ac3db07ca13cc0af84e708fe29fc274847d1532036c05985170bea07c407980ed00be033c1d7801480330b342e883db07ca13cc0af84e708fe29fc274847d0a9e1ce432781f101e603b402f80cf075e021c00ac3ad00e1004608d802c800b12340f4806300d203f424683db0392018c00281d7015a0ac40d6400f80ce032c06f80130006009c0068a7b09e6057c274848d010604dc007400587b6026c1cb81468007000c02b80090032000c00281110026193c176801a800700540048019000a00c40098083026e004417680d7005201ec0014011802201ec176811100070f6c1f284e7098213bc08a85d70b86000c2f540118222004200dc3db07ca139c26084ef022a195432380030ccd00660188013002a00641ed83e509e204d42c3836b0cb9006600a8005001200c4009804307b60f94273811100a20d4c044801900f6006a00cc5d1003a1c9a00ac0150032019c04a4019802a0014018806707b6004c1f284e9091a0e8406b80370c060abc04d839701250056002801501be0e7c027807b0b8d005606581e300120f6c018801307ca13cc0af84e9091a04fc007c07701b10016174800500120f6c018801307ca13c409a80df045a003c2c3865d0caa2a7c18e803b0cad003e06f822d00aa01340078019004500161748031002600240418137001e001400983db07ca13c409a839f0b8e0dac38b40058062004c0048083026e003c15e835d01ca036404183db07ca13a423e8a9900660704273847f091a01e40f480630136075c055812b0272001405d4009803e00241ce8015007d002617480a100620024015801d005d00c601e80130062011c32083db07c613a423e807d026e003c01340478c820f6c1f284e908fa16ec06d86ee807b009c033803c80231ce40088730804b009402f866c807b0e843024003855e0f6c1a98059047a0dec0e88002806f18441d386c880330ad404f40158eba1cbc03986648027004c0b980130d4e00641cf83a10d1605442ff40138026005400fc08d0141005600c801307b60e1400a813d026e01d453b4015803202c401e801f05d600dc027801507ce085c27483c305ca0192013c39f0dcd00461d58010804b009c33440178b2e17bc2bf85bb074e16a2009c0190026009400b8229070a095a01bc05d0031005e0128019070a005c01b8a77027900de0378017804a006400b815100a5005e01b8047009e02d400b40378d160e7c353402580320bac024401b855e175a009c01b006e0e14012801b003200dc1c2813d002629dc029c0bf0087010c1d0857e8087035c1d080b5008e17fa01bc01301950086030869080370284009c01900860b9c00c801302a2010c009801905be006c1128315004200dc1f384f1026a030c029839d06be024c35340538ea60dac2f340138026010e00c804300a5019607a82be80c301ec2cb404382a20122009c019002608a402140538032004c1288042809300840b28363073a01d4353403f8102021403d807e803300641c2804900c201ac01f813f00da0242024c019007e01840328709003201ac09f83850122085c02485c300ce014a024c68903820122030c03f02e200641c385690d461d8c2b386fd00c21d92024c0b5011500fe0248387003200fa028c0510e61025633485fd0c8201e431b408d80ce004a00eca7b09e204d41b54019803a044400c8137003a29dc03a80c50d4d006600c801d80d600741c487610d3e158c2b080a102e21bec030c1f10022018427d407982ba026a039c07b0bce0026033800880c30ebc53d84f302be004414b806101e6040c08f406f81be19a2036c22d00a701b41c3805280db0acc3b140658c8e0e1c333405d8086032a029c0530e21008e15b802280af0e842fe4053873e1c12028c07b0bd5012638883a10c0d008e0a0813b004500fe3b183a10c2d00661ab82948003000400c403d8002025a011c001004500ee184825a807307a40748a7480030004075402d83d2082a000c2e505da0002012c22d062a02ba00ec0a90ecd006e1ec801c803329e40464017854217ba008ca7b1502017a006c1e3002217cc1718011003200e4016800d0da6006c3a280cd016a03ec23d8481166a045c012400d801a004400c874e801b00e408d800d002e)) (q (ReplayFast.packedGroup 2 0x3340008016800b001c00e800d000a004400a82050042002c013801f00020ffc00b802f0025001e01080110056007c0078009000d004e06380a5002500be197801280170ae400940018002002a004c001001100b60008034805700043a0402980021c02013c0010be500960008758804700043b540218002) (ReplayFast.packedGroup 1 0x1400d801d0046000417080030055001617480018036000400c4003804200940148067005a000a000c00f0022009c00f80050042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17859 : (runProg 6 (evenMask 217) (s17859,get4 s17859 0) p17859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h56 h64 h76 h83 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u92 (R u76 Z582 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z588 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z591 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z592 76) 92) 108)
  have u20 := (R u84 Z970 84)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s17859 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6308 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z7327 u40 40) u83 83),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z3317,(R Z5227 u93 93)⟩,⟨⟨(R u71 Z326 71),(R (R Z6713 u68 68) u74 74),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1963,Z3569,(R (R Z5435 u91 91) u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z6848 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2342,Z3883,(R (R (R (R Z5650 u56 56) u96 96) u120 120) u124 124)⟩,⟨⟨Z1105,(R (R Z7079 u74 74) u80 80),Z1105,Z1105⟩,(R (R Z2664 u83 83) u99 99),(R (R Z4937 u90 90) u91 91),(R (R Z5980 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6404 u83 83),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1741,(R (R (R Z7418 u40 40) u80 80) u83 83),Z1741,Z1741⟩,Z3373,(R (R Z5317 u90 90) u91 91)⟩,⟨⟨(R u71 Z364 71),(R (R Z6736 u68 68) u74 74),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z2019 71),Z3620,(R (R Z5499 u91 91) u117 117)⟩,⟨⟨(R Z780 u12 12),(R (R Z6894 u74 74) u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2404,(R (R Z4244 u56 56) u120 120),Z5761⟩,⟨⟨(R u7 Z1145 7),(R Z7126 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4971 u93 93),(R Z6052 u83 83)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6484,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1788,(R (R Z7471 u80 80) u99 99),Z1788,Z1788⟩,Z3425,(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120)⟩,⟨⟨(R Z515 u12 12),(R (R Z6758 u68 68) u75 75),(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3716,(R (R Z5547 u93 93) u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z6938 u80 80),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4462 u96 96) u124 124),(R (R (R Z5814 u56 56) u120 120) u124 124)⟩,⟨⟨(R u57 Z1239 57),(R Z7170 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4995,(R (R Z6152 u40 40) u74 74)⟩⟩,⟨⟨⟨Z269,(R Z6612 u40 40),Z269,Z269⟩,⟨Z1888,(R Z7707 u40 40),Z1888,Z1888⟩,Z3493,(R (R Z5402 u90 90) u127 127)⟩,⟨⟨(R Z650 u93 93),(R Z6794 u68 68),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u108 (R u76 Z2272 76) 108),Z3840,(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124)⟩,⟨⟨Z1046,(R Z7028 u40 40),Z1046,Z1046⟩,(R u54 Z2567 54),(R (R Z4681 u56 56) u120 120),(R (R (R Z5861 u56 56) u120 120) u127 127)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R Z7240 u75 75),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z3033 57),(R Z5038 u117 117),(R Z6236 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6328 u80 80),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7377 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3322,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u71 Z330 71),(R Z6717 u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1976 u118 118),Z3579,(R (R (R Z5451 u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z6854 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 Z2380 126),Z3931,(R (R Z5669 u56 56) u120 120)⟩,⟨⟨Z1116,(R (R Z7090 u40 40) u74 74),Z1116,Z1116⟩,Z2680,(R (R Z4950 u90 90) u124 124),(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6424 u83 83) u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1752,(R Z7436 u80 80),Z1752,Z1752⟩,Z3382,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R Z6742 u68 68) u74 74),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z2079 u120 120),Z3649,(R (R (R Z5505 u91 91) u117 117) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6899 u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2415,(R Z4334 u91 91),(R Z5772 u124 124)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7147 u40 40) u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2825,(R (R (R Z4976 u56 56) u93 93) u120 120),(R Z6076 u99 99)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6512,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1822,(R Z7517 u40 40),Z1822,Z1822⟩,Z3441,(R (R (R Z5370 u56 56) u90 90) u120 120)⟩,⟨⟨Z603,(R (R Z6764 u68 68) u80 80),Z603,Z603⟩,(R u108 Z2173 108),Z3756,(R (R (R Z5556 u56 56) u93 93) u120 120)⟩,⟨⟨(R Z938 u20 20),(R Z6944 u80 80),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 Z2486 108),(R (R Z4504 u56 56) u120 120),(R (R Z5829 u56 56) u120 120)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7191 u75 75) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2955 121),(R Z5011 u127 127),(R (R Z6184 u75 75) u83 83)⟩⟩,⟨⟨⟨Z294,(R (R Z6636 u40 40) u99 99),Z294,Z294⟩,⟨Z1897,(R Z7789 u40 40),Z1897,Z1897⟩,Z3501,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120)⟩,⟨⟨Z654,(R (R Z6809 u68 68) u83 83),Z654,Z654⟩,(R u108 (R u76 Z2281 76) 108),Z3859,(R Z5609 u96 96)⟩,⟨⟨(R Z1072 u117 117),(R (R Z7039 u74 74) u75 75),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2607 u118 118),(R (R Z4699 u56 56) u120 120),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127)⟩,⟨⟨Z1554,(R (R Z7267 u40 40) u75 75),Z1554,Z1554⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5046 u127 127),Z6252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6352 u83 83),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z1666 1),(R Z7402 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3339,(R (R Z5282 u56 56) u120 120)⟩,⟨⟨Z334,(R Z6725 u68 68),Z334,Z334⟩,(R u7 Z1993 7),Z3596,(R (R (R Z5470 u56 56) u91 91) u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R Z6866 u68 68) u99 99),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u126 Z2388 126),(R Z4067 u93 93),(R (R (R Z5702 u56 56) u117 117) u120 120)⟩,⟨⟨(R Z1128 u118 118),(R (R (R Z7100 u74 74) u83 83) u99 99),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u84 Z2708 84),(R Z4956 u91 91),(R (R Z6012 u40 40) u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6444 u83 83),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1761,(R (R Z7456 u40 40) u80 80),Z1761,Z1761⟩,Z3388,(R (R Z5332 u90 90) u93 93)⟩,⟨⟨Z446,(R (R Z6747 u68 68) u74 74),Z446,Z446⟩,(R u57 Z2089 57),Z3663,(R (R Z5513 u93 93) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z6909 u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2448 u127 127),(R (R Z4366 u91 91) u127 127),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7155 u74 74) u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2850 u56 56),(R Z4981 u96 96),Z6100⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6572,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u108 Z1855 108),(R (R Z7583 u40 40) u83 83),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3454,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨Z620,(R (R (R Z6780 u68 68) u80 80) u83 83),Z620,Z620⟩,Z2206,Z3762,(R (R (R Z5569 u56 56) u93 93) u120 120)⟩,⟨⟨Z943,(R Z6965 u83 83),Z943,Z943⟩,Z2507,(R Z4586 u127 127),(R (R (R Z5836 u56 56) u120 120) u127 127)⟩,⟨⟨Z1355,(R (R (R Z7197 u40 40) u75 75) u80 80),Z1355,Z1355⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5018 u56 56) u120 120),(R Z6202 u75 75)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6664,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1922 u117 117),Z7815,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3521,(R (R (R Z5418 u91 91) u93 93) u96 96)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z6813 u40 40) u68 68) u83 83),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2295,Z3863,(R (R Z5615 u96 96) u124 124)⟩,⟨⟨Z1076,(R (R (R Z7046 u74 74) u75 75) u99 99),Z1076,Z1076⟩,Z2613,(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z5958 u68 68) u74 74)⟩,⟨⟨Z1560,(R (R Z7275 u75 75) u99 99),Z1560,Z1560⟩,(R u126 Z3203 126),(R (R Z5053 u117 117) u127 127),(R Z6268 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1713,(R Z7409 u80 80),Z1713,Z1713⟩,Z3353,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩,⟨⟨(R u7 Z339 7),(R (R Z6732 u68 68) u74 74),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z2007 71),Z3615,(R (R Z5487 u91 91) u127 127)⟩,⟨⟨Z768,(R Z6882 u68 68),Z768,Z768⟩,(R u126 Z2394 126),Z4214,(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z7120 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u54 Z2729 54),(R (R Z4964 u91 91) u124 124),(R Z6036 u75 75)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1770,(R Z7465 u80 80),Z1770,Z1770⟩,Z3417,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z6751 u68 68) u75 75) u83 83),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u121 Z2121 121),Z3708,(R (R (R Z5520 u93 93) u96 96) u127 127)⟩,⟨⟨(R Z887 u20 20),(R Z6915 u75 75),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2452 u127 127),(R (R Z4418 u93 93) u127 127),(R (R (R Z5787 u56 56) u120 120) u127 127)⟩,⟨⟨(R Z1203 u20 20),(R Z7161 u74 74),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4987 u96 96) u117 117),(R Z6124 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6592,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1871,(R (R Z7624 u40 40) u83 83),Z1871,Z1871⟩,Z3471,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z632,(R (R Z6787 u68 68) u80 80),Z632,Z632⟩,(R Z2213 u44 44),Z3824,(R (R (R Z5578 u56 56) u93 93) u120 120)⟩,⟨⟨Z1023,Z6984,Z1023,Z1023⟩,(R u121 Z2541 121),(R Z4614 u124 124),(R (R (R Z5850 u56 56) u120 120) u124 124)⟩,⟨⟨Z1461,(R (R Z7219 u75 75) u83 83),Z1461,Z1461⟩,(R u57 Z3021 57),Z5029,(R (R Z6216 u40 40) u75 75)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6684 u40 40),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1951,Z3550,(R (R (R Z5427 u91 91) u93 93) u117 117)⟩,⟨⟨(R (R Z704 u74 74) u80 80),(R Z6831 u68 68),(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,(R (R Z2318 u46 46) u61 61),Z3875,(R (R (R Z5635 u56 56) u96 96) u120 120)⟩,⟨⟨(R u54 Z1083 54),(R Z7065 u74 74),(R u54 Z1083 54),(R u54 Z1083 54)⟩,Z2632,(R Z4923 u93 93),(R Z5968 u68 68)⟩,⟨⟨Z1577,(R Z7293 u80 80),Z1577,Z1577⟩,(R (R Z3232 u61 61) u64 64),(R Z5202 u90 90),Z6288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6316 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7336 u99 99),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,Z3318,(R (R (R Z5232 u56 56) u93 93) u120 120)⟩,⟨⟨(R u71 Z327 71),(R (R Z6714 u68 68) u75 75),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1965,Z3570,(R (R (R Z5439 u91 91) u96 96) u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R Z6849 u68 68) u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2344,Z3885,(R (R (R Z5652 u96 96) u124 124) u127 127)⟩,⟨⟨Z1108,(R (R Z7080 u74 74) u80 80),Z1108,Z1108⟩,(R (R Z2665 u83 83) u99 99),(R (R Z4938 u90 90) u93 93),(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6408 u83 83),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1743,(R (R Z7420 u80 80) u83 83),Z1743,Z1743⟩,Z3375,(R (R Z5319 u90 90) u91 91)⟩,⟨⟨(R u71 Z370 71),(R (R Z6737 u68 68) u74 74),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z2023 71),Z3642,(R (R (R Z5500 u56 56) u91 91) u120 120)⟩,⟨⟨Z782,(R Z6895 u74 74),Z782,Z782⟩,Z2407,(R (R Z4310 u90 90) u127 127),(R Z5766 u124 124)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7138 u74 74) u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4972 u93 93),Z6056⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6492,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1791,(R (R Z7472 u80 80) u99 99),Z1791,Z1791⟩,Z3427,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z6759 u40 40) u68 68) u75 75),(R Z518 u12 12),(R Z518 u12 12)⟩,(R (R Z2161 u46 46) u58 58),Z3733,(R (R (R Z5548 u56 56) u93 93) u120 120)⟩,⟨⟨Z909,(R (R Z6939 u80 80) u99 99),Z909,Z909⟩,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z4466 u96 96) u127 127),Z5817⟩,⟨⟨(R u57 Z1242 57),(R Z7180 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2950 121),(R (R Z4999 u56 56) u120 120),(R Z6168 u74 74)⟩⟩,⟨⟨⟨Z270,Z6620,Z270,Z270⟩,⟨Z1893,Z7709,Z1893,Z1893⟩,Z3495,(R (R Z5404 u90 90) u117 117)⟩,⟨⟨(R Z651 u93 93),(R Z6795 u68 68),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u108 (R u76 Z2275 76) 108),Z3841,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127)⟩,⟨⟨Z1047,(R Z7029 u40 40),Z1047,Z1047⟩,(R u54 Z2573 54),(R (R Z4683 u56 56) u120 120),(R (R (R Z5863 u56 56) u117 117) u120 120)⟩,⟨⟨(R u126 Z1546 126),(R (R Z7243 u40 40) u75 75),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z5041 u127 127),Z6240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6332 u40 40) u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7378 u40 40) u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3326,Z5271⟩,⟨⟨(R u71 Z331 71),(R (R Z6718 u68 68) u83 83),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1977,Z3589,(R (R (R Z5461 u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z6858 u40 40) u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u126 Z2382 126),Z3935,(R Z5686 u127 127)⟩,⟨⟨Z1119,(R Z7092 u74 74),Z1119,Z1119⟩,Z2695,(R (R Z4951 u90 90) u127 127),(R (R Z6004 u68 68) u99 99)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6428 u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1754,(R (R Z7437 u80 80) u99 99),Z1754,Z1754⟩,Z3384,(R (R (R Z5326 u90 90) u91 91) u127 127)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z6743 u40 40) u68 68) u74 74),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z2081 u120 120),Z3651,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z6902 u75 75) u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2423,(R Z4350 u91 91),(R Z5773 u127 127)⟩,⟨⟨(R u71 Z1163 71),(R Z7149 u74 74),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2836,(R (R Z4977 u93 93) u124 124),Z6080⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z6516 u40 40),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1828,(R Z7534 u40 40),Z1828,Z1828⟩,Z3443,(R Z5374 u90 90)⟩,⟨⟨Z606,(R Z6773 u68 68),Z606,Z606⟩,(R Z2187 u74 74),Z3757,(R Z5561 u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z6946 u83 83),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 Z2491 108),(R Z4510 u127 127),(R Z5831 u127 127)⟩,⟨⟨(R u57 Z1250 57),(R (R Z7193 u75 75) u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2958 121),Z5013,(R Z6188 u75 75)⟩⟩,⟨⟨⟨Z295,(R Z6644 u99 99),Z295,Z295⟩,⟨Z1919,(R Z7803 u40 40),Z1919,Z1919⟩,Z3503,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124)⟩,⟨⟨Z657,(R (R Z6810 u68 68) u83 83),Z657,Z657⟩,(R u108 (R u76 Z2283 76) 108),Z3860,(R Z5611 u96 96)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z7040 u74 74) u75 75) u83 83),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R Z2608 u118 118),(R (R Z4700 u56 56) u120 120),(R (R (R (R Z5872 u56 56) u120 120) u124 124) u127 127)⟩,⟨⟨Z1555,(R Z7269 u75 75),Z1555,Z1555⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5048 u56 56) u120 120),Z6260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z1672 1),(R Z7403 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3341,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u7 Z335 7),(R (R Z6726 u40 40) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1995 7),Z3609,(R (R Z5472 u91 91) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z6869 u40 40) u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u126 Z2390 126),Z4089,(R (R Z5714 u56 56) u120 120)⟩,⟨⟨Z1129,(R (R (R Z7102 u40 40) u74 74) u83 83),Z1129,Z1129⟩,(R u54 Z2722 54),(R Z4959 u91 91),(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6448 u83 83),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1762,(R Z7459 u80 80),Z1762,Z1762⟩,Z3412,(R (R Z5333 u90 90) u93 93)⟩,⟨⟨Z450,(R (R Z6748 u68 68) u75 75),Z450,Z450⟩,(R u121 Z2115 121),Z3665,(R (R (R Z5517 u93 93) u96 96) u117 117)⟩,⟨⟨(R u1 Z827 1),(R Z6911 u75 75),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2449,(R (R Z4371 u93 93) u96 96),(R (R (R Z5783 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7156 u74 74) u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4983 u96 96),(R (R Z6104 u74 74) u75 75)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6576 u99 99),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1856,(R (R Z7607 u40 40) u83 83),Z1856,Z1856⟩,Z3456,(R (R Z5381 u90 90) u127 127)⟩,⟨⟨Z621,(R (R Z6782 u68 68) u80 80),Z621,Z621⟩,Z2207,Z3763,(R (R Z5570 u93 93) u124 124)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z6966 u40 40) u83 83),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u57 Z2518 57),Z4590,(R (R Z5840 u56 56) u120 120)⟩,⟨⟨Z1358,(R (R Z7199 u75 75) u80 80),Z1358,Z1358⟩,(R u126 (R u121 Z2997 121) 126),(R Z5019 u124 124),(R Z6204 u75 75)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6668,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1923 u117 117),(R Z7835 u40 40),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3545,(R (R Z5421 u91 91) u93 93)⟩,⟨⟨Z686,(R (R Z6815 u68 68) u83 83),Z686,Z686⟩,Z2306,Z3864,(R (R Z5616 u96 96) u127 127)⟩,⟨⟨Z1077,(R (R (R Z7048 u40 40) u74 74) u75 75),Z1077,Z1077⟩,Z2619,(R (R (R Z4722 u56 56) u120 120) u124 124),(R (R Z5960 u68 68) u74 74)⟩,⟨⟨Z1564,(R (R Z7278 u40 40) u75 75),Z1564,Z1564⟩,(R u126 Z3209 126),(R (R (R Z5054 u56 56) u120 120) u124 124),Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6384 u40 40),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1714,(R (R Z7412 u80 80) u83 83),Z1714,Z1714⟩,Z3355,(R (R (R Z5310 u56 56) u120 120) u124 124)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z6733 u68 68) u74 74) u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z2012 71),Z3616,(R (R Z5492 u91 91) u124 124)⟩,⟨⟨Z774,(R (R Z6884 u74 74) u75 75),Z774,Z774⟩,Z2401,Z4218,(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7121 u74 74) u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2735,(R (R Z4965 u91 91) u127 127),Z6040⟩⟩,⟨⟨⟨Z88,(R Z6468 u99 99),Z88,Z88⟩,⟨Z1771,(R Z7466 u80 80),Z1771,Z1771⟩,Z3418,(R (R (R Z5339 u90 90) u93 93) u127 127)⟩,⟨⟨(R Z462 u12 12),(R (R Z6753 u68 68) u75 75),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u121 Z2128 121),Z3710,(R (R (R Z5539 u56 56) u93 93) u120 120)⟩,⟨⟨(R u84 Z894 84),(R Z6925 u99 99),(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z2453 u127 127),(R Z4422 u96 96),(R (R Z5788 u124 124) u127 127)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R (R Z7164 u40 40) u74 74),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u57 Z2940 57),(R (R (R Z4988 u56 56) u96 96) u120 120),(R Z6136 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6596,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1876,(R (R Z7625 u40 40) u83 83),Z1876,Z1876⟩,Z3472,(R (R Z5396 u90 90) u127 127)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z6788 u40 40) u68 68) u80 80),(R Z646 u93 93),(R Z646 u93 93)⟩,(R (R Z2241 u75 75) u99 99),Z3830,(R (R Z5580 u93 93) u127 127)⟩,⟨⟨Z1025,(R Z6987 u40 40),Z1025,Z1025⟩,(R u121 Z2542 121),(R Z4646 u127 127),(R (R Z5852 u124 124) u127 127)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z7222 u40 40) u75 75) u83 83),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z3022 57),(R Z5035 u127 127),(R Z6224 u75 75)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6688 u40 40),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1952,Z3563,(R (R (R (R Z5428 u56 56) u91 91) u93 93) u120 120)⟩,⟨⟨Z705,(R Z6833 u68 68),Z705,Z705⟩,(R (R Z2319 u46 46) u61 61),Z3880,(R (R (R Z5640 u56 56) u96 96) u120 120)⟩,⟨⟨Z1088,(R Z7066 u74 74),Z1088,Z1088⟩,Z2637,Z4931,(R (R Z5970 u68 68) u80 80)⟩,⟨⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R Z7300 u80 80) u99 99),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5204 u90 90) u117 117),Z6292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6322 u80 80) u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z7370 u99 99),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,Z3319,(R (R (R Z5244 u56 56) u96 96) u120 120)⟩,⟨⟨(R u71 Z328 71),(R Z6715 u68 68),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1968,Z3572,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z6850 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2346,Z3886,(R (R Z5660 u56 56) u120 120)⟩,⟨⟨Z1110,(R (R Z7082 u74 74) u83 83),Z1110,Z1110⟩,Z2666,(R (R Z4939 u90 90) u96 96),(R Z5988 u68 68)⟩⟩,⟨⟨⟨Z35,(R Z6416 u83 83),Z35,Z35⟩,⟨Z1749,(R (R Z7421 u80 80) u83 83),Z1749,Z1749⟩,Z3376,(R (R Z5320 u90 90) u91 91)⟩,⟨⟨Z387,(R (R Z6740 u68 68) u74 74),Z387,Z387⟩,Z2067,Z3644,(R (R Z5502 u91 91) u127 127)⟩,⟨⟨(R Z783 u12 12),(R (R Z6896 u40 40) u74 74),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2409,(R (R Z4319 u91 91) u96 96),(R Z5767 u127 127)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7140 u40 40) u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4973 u93 93),Z6060⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6500,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1818,(R (R Z7474 u40 40) u80 80),Z1818,Z1818⟩,Z3428,(R (R (R Z5351 u90 90) u96 96) u127 127)⟩,⟨⟨Z519,(R (R Z6761 u68 68) u75 75),Z519,Z519⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3735,(R (R Z5549 u93 93) u124 124)⟩,⟨⟨Z928,(R (R Z6941 u40 40) u80 80),Z928,Z928⟩,(R u108 Z2481 108),(R (R Z4467 u96 96) u127 127),(R Z5821 u124 124)⟩,⟨⟨(R u57 Z1244 57),(R (R Z7181 u75 75) u99 99),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2952 121),(R Z5001 u127 127),(R Z6172 u75 75)⟩⟩,⟨⟨⟨Z271,Z6628,Z271,Z271⟩,⟨Z1894,(R Z7718 u40 40),Z1894,Z1894⟩,Z3498,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨⟨Z652,(R Z6797 u68 68),Z652,Z652⟩,(R u108 (R u76 Z2277 76) 108),Z3854,(R (R (R Z5586 u93 93) u124 124) u127 127)⟩,⟨⟨Z1049,Z7034,Z1049,Z1049⟩,(R u54 Z2579 54),(R (R Z4684 u56 56) u120 120),(R (R (R Z5867 u56 56) u120 120) u127 127)⟩,⟨⟨(R (R (R Z1547 u90 90) u93 93) u96 96),(R (R Z7258 u75 75) u99 99),(R (R (R Z1547 u90 90) u93 93) u96 96),(R (R (R Z1547 u90 90) u93 93) u96 96)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5043 u117 117),(R Z6244 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6340 u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1659,(R (R Z7398 u80 80) u83 83),Z1659,Z1659⟩,Z3333,(R Z5273 u117 117)⟩,⟨⟨(R u71 Z332 71),(R Z6719 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1990 7),Z3591,(R (R Z5463 u91 91) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z6860 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u126 Z2384 126),Z3939,(R Z5692 u127 127)⟩,⟨⟨(R Z1124 u118 118),(R (R Z7096 u74 74) u83 83),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u84 Z2696 84),(R (R Z4952 u91 91) u93 93),(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6432 u40 40) u83 83),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1755,(R (R Z7439 u40 40) u80 80),Z1755,Z1755⟩,Z3385,(R (R (R Z5327 u90 90) u93 93) u96 96)⟩,⟨⟨(R u1 Z405 1),(R (R Z6745 u68 68) u74 74),(R u1 Z405 1),(R u1 Z405 1)⟩,Z2083,Z3656,(R (R (R Z5508 u91 91) u124 124) u127 127)⟩,⟨⟨(R u1 Z819 1),(R (R Z6904 u75 75) u83 83),(R u1 Z819 1),(R u1 Z819 1)⟩,Z2427,(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z5775 u117 117)⟩,⟨⟨(R u71 Z1165 71),(R Z7150 u74 74),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2839,(R (R Z4978 u93 93) u127 127),(R Z6084 u40 40)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6524,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1834,(R Z7541 u40 40),Z1834,Z1834⟩,Z3445,(R Z5375 u90 90)⟩,⟨⟨Z609,(R (R Z6774 u40 40) u68 68),Z609,Z609⟩,Z2189,Z3759,(R (R Z5562 u93 93) u117 117)⟩,⟨⟨(R Z941 u20 20),(R Z6954 u40 40),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u108 Z2497 108),(R (R Z4544 u56 56) u120 120),(R (R (R Z5832 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z7194 u75 75) u80 80),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2959 121),Z5014,(R Z6192 u75 75)⟩⟩,⟨⟨⟨Z296,(R Z6652 u99 99),Z296,Z296⟩,⟨(R Z1920 u117 117),(R Z7809 u40 40),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3505,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127)⟩,⟨⟨Z663,(R (R (R Z6811 u68 68) u83 83) u99 99),Z663,Z663⟩,(R u108 (R u76 Z2286 76) 108),Z3861,(R (R Z5613 u96 96) u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z7042 u74 74) u75 75),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R Z2611 u118 118),(R Z4706 u127 127),(R Z5954 u68 68)⟩,⟨⟨Z1557,(R Z7270 u75 75),Z1557,Z1557⟩,(R u126 Z3198 126),(R Z5050 u127 127),Z6264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6368,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z1692 65),(R (R Z7404 u80 80) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3351,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u7 Z336 7),(R Z6728 u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1996 7),Z3613,(R Z5473 u91 91)⟩,⟨⟨(R u71 Z751 71),(R (R Z6875 u40 40) u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u126 Z2391 126),(R (R Z4110 u56 56) u120 120),(R Z5716 u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7104 u74 74) u83 83),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u54 Z2723 54),(R Z4961 u91 91),(R Z6022 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1767,(R (R Z7461 u80 80) u99 99),Z1767,Z1767⟩,Z3413,(R (R Z5334 u90 90) u93 93)⟩,⟨⟨Z459,(R (R (R Z6749 u68 68) u75 75) u80 80),Z459,Z459⟩,(R u121 Z2117 121),Z3666,(R (R (R (R Z5518 u56 56) u93 93) u96 96) u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z6912 u40 40) u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2450 u127 127),(R Z4392 u93 93),(R (R Z5785 u117 117) u127 127)⟩,⟨⟨(R Z1177 u83 83),(R (R Z7158 u40 40) u74 74),(R Z1177 u83 83),(R Z1177 u83 83)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4985 u96 96),(R (R Z6112 u74 74) u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6580,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u108 Z1861 108),(R Z7609 u83 83),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z3469,(R (R (R Z5387 u56 56) u90 90) u120 120)⟩,⟨⟨Z623,(R (R Z6784 u68 68) u80 80),Z623,Z623⟩,(R Z2210 u44 44),Z3789,(R (R Z5575 u93 93) u124 124)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R Z6968 u83 83),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,(R u57 Z2522 57),Z4603,(R Z5842 u127 127)⟩,⟨⟨(R Z1363 u28 28),(R (R Z7200 u75 75) u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z3019 57),(R Z5020 u127 127),(R (R Z6208 u75 75) u99 99)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6672,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1924,Z3546,(R (R Z5423 u91 91) u93 93)⟩,⟨⟨(R (R Z701 u74 74) u80 80),(R (R Z6824 u40 40) u68 68),(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,Z2310,Z3866,(R (R Z5631 u96 96) u127 127)⟩,⟨⟨Z1079,(R (R Z7051 u74 74) u75 75),Z1079,Z1079⟩,Z2620,(R (R (R Z4724 u56 56) u120 120) u124 124),(R (R Z5962 u68 68) u75 75)⟩,⟨⟨Z1566,(R (R Z7284 u40 40) u75 75),Z1566,Z1566⟩,(R u126 (R Z3210 u118 118) 126),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z6276 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6392,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1723,(R (R Z7415 u80 80) u83 83),Z1723,Z1723⟩,Z3357,(R (R (R Z5313 u90 90) u91 91) u93 93)⟩,⟨⟨(R u7 Z342 7),(R (R Z6734 u68 68) u74 74),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z2013 71),Z3618,(R (R Z5495 u91 91) u117 117)⟩,⟨⟨Z778,(R (R Z6888 u74 74) u83 83),Z778,Z778⟩,Z2402,Z4230,(R (R (R Z5747 u56 56) u117 117) u120 120)⟩,⟨⟨(R u7 Z1141 7),(R Z7122 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4966 u93 93) u96 96),(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1773,(R (R Z7468 u80 80) u99 99),Z1773,Z1773⟩,Z3422,(R (R Z5342 u90 90) u96 96)⟩,⟨⟨(R Z463 u12 12),(R (R Z6756 u68 68) u75 75),(R Z463 u12 12),(R Z463 u12 12)⟩,Z2136,Z3713,(R Z5544 u93 93)⟩,⟨⟨Z897,(R (R Z6933 u80 80) u83 83),Z897,Z897⟩,Z2454,(R Z4430 u96 96),(R (R Z5793 u56 56) u120 120)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R (R Z7165 u40 40) u74 74),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u57 Z2941 57),(R (R Z4989 u96 96) u124 124),(R Z6138 u74 74)⟩⟩,⟨⟨⟨Z247,Z6600,Z247,Z247⟩,⟨Z1879,(R Z7630 u83 83),Z1879,Z1879⟩,Z3489,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩,⟨⟨Z647,(R (R Z6790 u68 68) u80 80),Z647,Z647⟩,(R u108 Z2269 108),Z3833,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120)⟩,⟨⟨Z1032,Z6989,Z1032,Z1032⟩,Z2560,(R Z4648 u127 127),(R (R (R Z5857 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R (R Z7224 u75 75) u83 83),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z3030 57),Z5036,(R Z6228 u75 75)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6708,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1954,Z3564,(R (R (R Z5429 u91 91) u93 93) u124 124)⟩,⟨⟨(R u7 Z707 7),(R (R Z6834 u40 40) u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z2320 u46 46) u61 61),Z3881,(R (R (R Z5644 u56 56) u96 96) u120 120)⟩,⟨⟨(R u54 Z1089 54),(R (R (R Z7075 u74 74) u80 80) u99 99),(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R (R Z2662 u83 83) u99 99),(R Z4933 u117 117),(R (R Z5972 u68 68) u80 80)⟩,⟨⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R Z7313 u99 99),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z6300 u80 80) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6324 u80 80) u99 99),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1614,(R Z7372 u40 40),Z1614,Z1614⟩,Z3321,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u71 Z329 71),(R (R Z6716 u68 68) u80 80),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1975 u118 118),Z3575,(R (R (R Z5442 u91 91) u96 96) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z6851 u40 40) u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u126 Z2377 126),(R Z3923 u96 96),Z5665⟩,⟨⟨Z1114,(R Z7084 u74 74),Z1114,Z1114⟩,Z2674,(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6420 u83 83),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1750,(R Z7432 u80 80),Z1750,Z1750⟩,Z3378,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z6741 u68 68) u74 74) u99 99),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2078,Z3645,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120)⟩,⟨⟨Z811,(R Z6898 u74 74),Z811,Z811⟩,Z2413,(R Z4322 u91 91),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7145 u74 74) u99 99),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4975 u93 93) u117 117),Z6068⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6508 u99 99),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1821,(R (R Z7481 u40 40) u80 80),Z1821,Z1821⟩,Z3430,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨⟨Z599,(R (R Z6762 u68 68) u75 75),Z599,Z599⟩,(R u108 Z2164 108),Z3754,(R (R Z5550 u93 93) u127 127)⟩,⟨⟨Z935,(R Z6943 u80 80),Z935,Z935⟩,(R u108 Z2485 108),(R (R Z4502 u56 56) u120 120),(R Z5828 u117 117)⟩,⟨⟨(R u57 Z1245 57),(R (R (R Z7189 u75 75) u80 80) u83 83),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2954 121),(R (R Z5009 u56 56) u120 120),(R (R Z6176 u75 75) u80 80)⟩⟩,⟨⟨⟨Z293,(R Z6632 u99 99),Z293,Z293⟩,⟨Z1895,(R Z7725 u40 40),Z1895,Z1895⟩,Z3500,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨⟨Z653,(R (R Z6807 u68 68) u83 83),Z653,Z653⟩,(R u108 Z2279 108),Z3858,(R (R (R Z5605 u56 56) u96 96) u120 120)⟩,⟨⟨(R Z1070 u93 93),(R (R (R Z7038 u74 74) u75 75) u80 80),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2602,(R (R Z4697 u56 56) u120 120),(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124)⟩,⟨⟨Z1553,(R Z7262 u75 75),Z1553,Z1553⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5044 u56 56) u120 120),Z6248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6348 u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z1663 1),(R Z7400 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3337,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u71 Z333 71),(R Z6720 u68 68),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u7 Z1992 7),Z3593,(R Z5466 u91 91)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z6864 u40 40) u68 68) u99 99),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u126 Z2386 126),(R Z4065 u93 93),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R Z1126 u118 118),(R (R Z7099 u74 74) u83 83),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u84 Z2702 84),(R (R Z4953 u91 91) u96 96),(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6440 u83 83),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1760,(R Z7442 u80 80),Z1760,Z1760⟩,Z3386,(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u65 Z431 65),(R (R Z6746 u68 68) u74 74),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z2086 57),Z3661,(R (R Z5511 u93 93) u96 96)⟩,⟨⟨(R u1 Z821 1),(R Z6906 u75 75),(R u1 Z821 1),(R u1 Z821 1)⟩,Z2428,(R (R Z4362 u91 91) u124 124),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R u71 Z1169 71),(R (R (R Z7153 u40 40) u74 74) u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2840,(R Z4979 u96 96),Z6092⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6532,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z7559 u40 40),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z3446,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨⟨Z615,(R (R Z6779 u68 68) u80 80),Z615,Z615⟩,Z2200,Z3760,(R (R Z5565 u93 93) u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z6963 u83 83),(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2504 u80 80),(R (R Z4579 u56 56) u120 120),(R (R (R Z5835 u56 56) u120 120) u124 124)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z7195 u75 75) u80 80) u99 99),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2961 121),Z5016,(R Z6200 u75 75)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6656 u40 40),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1921 u117 117),(R Z7810 u40 40),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3519,(R (R (R Z5417 u90 90) u124 124) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z6812 u68 68) u83 83),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R u108 Z2289 108) u124 124),Z3862,(R (R (R Z5614 u56 56) u96 96) u120 120)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z7045 u74 74) u75 75),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R Z2612 u118 118),(R Z4707 u127 127),(R Z5956 u68 68)⟩,⟨⟨Z1558,(R (R (R Z7273 u40 40) u75 75) u99 99),Z1558,Z1558⟩,(R u126 Z3199 126),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z6266 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6376 u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1712,(R (R Z7406 u40 40) u80 80),Z1712,Z1712⟩,Z3352,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z6731 u68 68) u74 74) u75 75),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1997 7),Z3614,(R (R Z5480 u91 91) u127 127)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z6876 u40 40) u68 68),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,(R u126 Z2393 126),(R (R Z4111 u56 56) u120 120),(R (R Z5735 u56 56) u120 120)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7105 u74 74) u83 83),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u54 Z2726 54),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1768,(R (R Z7463 u40 40) u80 80),Z1768,Z1768⟩,Z3415,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120)⟩,⟨⟨Z460,(R (R Z6750 u68 68) u75 75),Z460,Z460⟩,(R u121 Z2119 121),Z3707,(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨⟨Z864,(R Z6914 u75 75),Z864,Z864⟩,(R Z2451 u127 127),(R (R Z4405 u93 93) u117 117),(R (R (R Z5786 u56 56) u120 120) u124 124)⟩,⟨⟨Z1182,(R Z7160 u74 74),Z1182,Z1182⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4986 u96 96),(R (R Z6120 u74 74) u83 83)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6584 u40 40),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z7618 u40 40) u83 83),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,Z3470,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩,⟨⟨Z625,(R (R Z6785 u68 68) u80 80),Z625,Z625⟩,(R Z2212 u44 44),Z3823,(R (R Z5577 u93 93) u117 117)⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R Z6969 u83 83),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,(R u121 Z2535 121),(R (R Z4610 u56 56) u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7210 u40 40) u75 75),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z3020 57),(R (R Z5026 u56 56) u120 120),(R Z6212 u75 75)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z6680 u40 40),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u54 Z1934 54),Z3548,(R (R Z5426 u91 91) u93 93)⟩,⟨⟨(R Z702 u80 80),(R Z6830 u68 68),(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R Z2316 u46 46) u61 61),Z3868,(R Z5632 u96 96)⟩,⟨⟨Z1082,(R (R Z7061 u74 74) u99 99),Z1082,Z1082⟩,Z2623,(R (R Z4730 u124 124) u127 127),(R (R Z5964 u68 68) u75 75)⟩,⟨⟨Z1574,(R (R Z7285 u40 40) u75 75),Z1574,Z1574⟩,Z3231,(R (R Z5056 u124 124) u127 127),Z6284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6400,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1726,(R (R (R Z7416 u80 80) u83 83) u99 99),Z1726,Z1726⟩,Z3372,(R (R (R Z5314 u90 90) u91 91) u96 96)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z6735 u68 68) u74 74) u83 83),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z2018 71),Z3619,(R (R (R Z5496 u56 56) u91 91) u120 120)⟩,⟨⟨(R Z779 u12 12),(R Z6890 u74 74),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2403,(R Z4240 u117 117),(R (R (R Z5750 u56 56) u120 120) u124 124)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7123 u40 40) u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u54 Z2780 54) 62),(R Z4969 u93 93),Z6048⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6476 u40 40),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1787,(R (R (R Z7469 u40 40) u80 80) u99 99),Z1787,Z1787⟩,Z3424,(R (R Z5344 u90 90) u96 96)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z6757 u68 68) u75 75) u99 99),(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3715,(R Z5545 u93 93)⟩,⟨⟨(R u84 Z903 84),(R Z6935 u80 80),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z4450 u96 96),(R Z5810 u127 127)⟩,⟨⟨(R (R Z1232 u96 96) u120 120),(R (R Z7166 u40 40) u74 74),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u57 Z2947 57),(R (R Z4990 u96 96) u127 127),(R (R Z6144 u74 74) u99 99)⟩⟩,⟨⟨⟨Z268,(R Z6604 u99 99),Z268,Z268⟩,⟨Z1885,(R Z7680 u40 40),Z1885,Z1885⟩,Z3491,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨(R Z649 u93 93),(R (R Z6791 u68 68) u80 80),(R Z649 u93 93),(R Z649 u93 93)⟩,(R u108 Z2270 108),Z3835,(R (R (R Z5583 u93 93) u117 117) u127 127)⟩,⟨⟨Z1044,Z7014,Z1044,Z1044⟩,(R u54 Z2561 54),(R (R Z4662 u56 56) u120 120),(R (R (R Z5860 u56 56) u120 120) u124 124)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R (R Z7233 u40 40) u75 75),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z3031 57),Z5037,(R Z6232 u75 75)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z6712,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1957,Z3566,(R (R Z5433 u91 91) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6837 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2330,Z3882,(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120)⟩,⟨⟨Z1103,(R (R (R Z7077 u40 40) u74 74) u80 80),Z1103,Z1103⟩,(R (R Z2663 u83 83) u99 99),(R (R Z4934 u56 56) u120 120),(R Z5976 u68 68)⟩,⟨⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R Z7325 u83 83) u99 99),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z6304 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17859 ok17859)
