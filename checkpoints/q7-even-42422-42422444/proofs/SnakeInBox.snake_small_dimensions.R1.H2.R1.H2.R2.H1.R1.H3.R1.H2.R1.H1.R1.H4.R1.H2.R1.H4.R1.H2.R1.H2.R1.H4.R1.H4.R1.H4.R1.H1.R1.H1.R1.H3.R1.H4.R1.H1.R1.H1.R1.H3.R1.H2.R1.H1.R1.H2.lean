import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35454 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943604235) (lf 7969849200743446724620) (lf 90117)) (node (lf 1008911880453062808) (lf 1116976278525132824) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13490495621) (lf 1035953270835429476) (lf 13490495621) (lf 13490495621)) (node (lf 69826438291535) (lf 134700107169812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13490004101) (lf 1026919677798285323) (lf 747685503771656224) (lf 13490004101)) (node (lf 90068884532267569981440010) (lf 125356540657764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 9150485886046581620800) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 1103478676735262756) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 136348770959418) (lf 130849266335814) (lf 1204243)) (node (lf 11879702701) (lf 9150548925446248644652) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930377) (lf 1080987070233444438) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 134703328313412) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507029) (lf 1080990363735162982) (lf 119307280507029) (lf 119307280507029)) (node (lf 2039989) (lf 8634103146174271488052) (lf 2039989) (lf 2039989)) (node (lf 9003074083391570215076) (lf 1103464381204840456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 7010510420318724866056) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597573) (lf 123155503964184) (lf 6493992585651732906004) (lf 1597573)) (node (lf 1351717) (lf 9150485864056349065240) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 119859652853818) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 1130500273559961622) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 12214919226) (lf 7969849213937586257956) (lf 1206973497100812292)) (node (lf 1351104630041640972) (lf 1116998271174115392) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 680003) (lf 1080987068757049408) (lf 680003) (lf 680003)) (node (lf 2105581) (lf 1103489671985922086) (lf 2105581) (lf 2105581))) (node (node (lf 1677893637) (lf 123158725189704) (lf 1677893637) (lf 1677893637)) (node (lf 1466419) (lf 9150666019036560490540) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 1080989269525135460) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 1130534361910591562) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 131950456062064) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 117659958689850) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 134699301781512) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408215) (lf 7453277314084833198088) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 109961632899144) (lf 81369229738004) (lf 4630585349)) (node (lf 125906229436549) (lf 8486529178191163850776) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490487432) (lf 117656200593466) (lf 13490487432) (lf 13490487432)) (node (lf 811091) (lf 1130496975293464602) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 125356540485732) (lf 7010555475006696325162) (lf 385055)) (node (lf 8707709976289488437388) (lf 1035953269090599012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 1116998269160849472) (lf 48934106488855) (lf 48934106488855)) (node (lf 1157561459784024256) (lf 134701583564842) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 47830836387863) (lf 15034171531) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170917) (lf 1035926877187293236) (lf 12148170917) (lf 12148170917)) (node (lf 141302345490593) (lf 125359358984292) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440941) (lf 6124985639985762959368) (lf 3440941) (lf 3440941))) (node (node (lf 103914654638229) (lf 7379472332187444281368) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 1080969475899916352) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098570) (lf 1103472078054785036) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391851) (lf 999873890375745544) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 747680006884605974) (lf 13221798021)) (node (lf 11208532105) (lf 1116987276057837612) (lf 11208532105) (lf 11208532105)) (node (lf 129207314768067) (lf 125352782102586) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 1103478676466827296) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 105557411708939) (lf 882809985938522174) (lf 2214731789)) (node (lf 11745452199) (lf 119858982649900) (lf 11745452199) (lf 11745452199)) (node (lf 5973401673) (lf 8855464086054305038408) (lf 5973401673) (lf 5973401673)) (node (lf 3227913) (lf 138000521101360) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 131956428857456) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 8855337974269622157364) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789603) (lf 9150666049822886068324) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7969669054559328321544) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 900819991233363992) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 1080981570527821910) (lf 1597507) (lf 1597507)) (node (lf 15906726117) (lf 1103464382010146836) (lf 15906726117) (lf 15906726117)) (node (lf 3375481) (lf 7453151215494289850380) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548871) (lf 774702701744422923) (lf 6272568606372032331796) (lf 548871)) (node (lf 2885984291) (lf 8486367048604578218008) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 125356540412004) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192090831) (lf 1103512760522489876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379382255801213173892) (lf 1035926879670681652) (lf 855771895499833376) (lf 7379382255801213173892)) (node (lf 783720904639398026) (lf 12215091326) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 8855401031261475225664) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 1103489671851704356) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 119859652853767) (lf 1071975465952673872) (lf 3422740499)) (node (lf 132504104607919) (lf 1080983768879988780) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008925627905540248) (lf 8855464093750886432854) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293463) (lf 138002265882694) (lf 3293463) (lf 3293463))) (node (node (lf 10268893321) (lf 126452293746699) (lf 10268893321) (lf 10268893321)) (node (lf 1116998272919437464) (lf 8634112153373526245428) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6913024039) (lf 1130491476527284232) (lf 6913024039) (lf 6913024039)) (node (lf 3260747) (lf 747672310303211528) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 1053925884748972056) (lf 8191102047635353419796) (lf 1597575)) (node (lf 10773348927598900822020) (lf 8486466127796380549144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286983) (lf 1116998268757737530) (lf 5973286983) (lf 5973286983)) (node (lf 7583965233) (lf 137998776188950) (lf 7583965233) (lf 7583965233))) (node (node (lf 9731940485) (lf 105565330604043) (lf 999889283538534436) (lf 9731940485)) (node (lf 103915460059301) (lf 1117002669220626504) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 8634103152771341254720) (lf 14430134419) (lf 14430134419)) (node (lf 1941693) (lf 1130514568285077542) (lf 1941693) (lf 1941693))) (node (node (lf 86321931657363) (lf 1080973870792310856) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289668610479358230546) (lf 900819993112412212) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12913288357382309134366) (lf 1117019166055792742) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195173) (lf 138004682096720) (lf 3195173) (lf 3195173))) (node (node (lf 10404224882845061103626) (lf 810733705034629144) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956091) (lf 126456051843130) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121098343) (lf 134699301863432) (lf 8121098343) (lf 8121098343)) (node (lf 3293535) (lf 7453340364479616499720) (lf 3293535) (lf 3293535)))) (node (node (node (lf 2483200005) (lf 126454307012619) (lf 7010456384819777716246) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 8634112137980363456536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 131956025983034) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1130511268944838682) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 126456051843083) (lf 7969849217236121141290) (lf 1187979)) (node (lf 4228259887) (lf 1080990364876013670) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 9150548940839411433544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 1130525563669954602) (lf 3219847) (lf 3219847))) (node (node (lf 10256777031044749778950) (lf 131956026204272) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12148056213) (lf 98964502691892) (lf 12148056213) (lf 12148056213)) (node (lf 1153045214564909216) (lf 126458870612070) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211569) (lf 666607516339306504) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413228684) (lf 8855211858086892765208) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926222913568) (lf 119860190691400) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407546245347) (lf 1103475376589717516) (lf 131407546245347) (lf 131407546245347)) (node (lf 3162479) (lf 972852292208951304) (lf 3162479) (lf 3162479)))) (node (node (node (lf 188423) (lf 100067638829108) (lf 855766397941694486) (lf 188423)) (node (lf 1450149) (lf 123157383184436) (lf 1450149) (lf 1450149)) (node (lf 15906414733) (lf 126452293746746) (lf 15906414733) (lf 15906414733)) (node (lf 2040053) (lf 134700912394272) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 15033491514) (lf 972881979022819390) (lf 3288473609)) (node (lf 16040452263) (lf 1053942379906416684) (lf 16040452263) (lf 16040452263)) (node (lf 48934106505241) (lf 8855473093253559795784) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 1130525564072607792) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233367) (lf 1035953265466703883) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953510069) (lf 8855401024664405458996) (lf 12953510069) (lf 12953510069)) (node (lf 15772442819) (lf 1053968765098475622) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 693629114103578632) (lf 3522875) (lf 3522875))) (node (node (lf 10625612834976808763408) (lf 1026920780799967256) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 125358956789860) (lf 14161584323) (lf 14161584323)) (node (lf 1974509) (lf 1103472078591655956) (lf 1974509) (lf 1974509)) (node (lf 3506553) (lf 8781316788803793485836) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 83571943882776) (lf 675621313334919188) (lf 286739)) (node (lf 11208532131) (lf 864774699795087384) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 126456052039782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994831) (lf 1103469879702585366) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 352267) (lf 1080962874132037639) (lf 882793493264105504) (lf 352267)) (node (lf 1053937981793255562) (lf 125354795368506) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130856783569098) (lf 1026940574693621824) (lf 130856783569098) (lf 130856783569098)) (node (lf 17249018073) (lf 1103500666968145956) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161191059) (lf 1053947875249963072) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 8634103141776224976940) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 9150621006130030886998) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 138003205521478) (lf 3522841) (lf 3522841))) (node (node (lf 10805780629) (lf 1117021359777448042) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371814629418) (lf 8855491096656953032756) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808136231) (lf 1130494775062216712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 7010528434717234380808) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 1116976279532273688) (lf 7010555462912068419604) (lf 1335443)) (node (lf 125905692565667) (lf 1035947771264024600) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 1026930672914726970) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753663541484) (lf 137998776270870) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293049477) (lf 117659959091286) (lf 7969849215037097885734) (lf 95118293049477)) (node (lf 130304007577741) (lf 136354072854648) (lf 130304007577741) (lf 130304007577741)) (node (lf 680005) (lf 8855473088855513284672) (lf 680005) (lf 680005)) (node (lf 1720444884563640382) (lf 1130525563401519142) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339626117) (lf 119861129830486) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 1026920782679015476) (lf 12282388627) (lf 12282388627)) (node (lf 122610245099727) (lf 128657491214442) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260711) (lf 1130534363252768862) (lf 3260711) (lf 3260711))) (node (node (lf 981870491076804746) (lf 123155772538904) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823216705567) (lf 12214845498) (lf 69823216705567) (lf 69823216705567)) (node (lf 7584129097) (lf 1103503963624030216) (lf 7584129097) (lf 7584129097)) (node (lf 3375461) (lf 8781505937789120135176) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 136349911933048) (lf 720658408449245206) (lf 10000343173)) (node (lf 15503515811) (lf 9150638986443679940632) (lf 15503515811) (lf 15503515811)) (node (lf 1486246156383641610) (lf 126458870415418) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2007219) (lf 1130522264061280282) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 131953610252400) (lf 1071950177185087530) (lf 1433739)) (node (lf 7449468971) (lf 136349911859320) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631447) (lf 1117012567778066504) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 1130507971886301232) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 125359358771207) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292327) (lf 8486367063997741006900) (lf 12819292327) (lf 12819292327)) (node (lf 6913040483) (lf 131956428750960) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 5903633718300100444168) (lf 3326257) (lf 3326257))) (node (node (lf 2214846487) (lf 7379508360984463310872) (lf 2214846487) (lf 2214846487)) (node (lf 12953559217) (lf 1053952276182155336) (lf 12953559217) (lf 12953559217)) (node (lf 131407411962027) (lf 1130507969470382092) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408241) (lf 5903624713299868942348) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 864790093561856052) (lf 82468741365782) (lf 1237127)) (node (lf 96768164659336) (lf 1080962877085319220) (lf 96768164659336) (lf 96768164659336)) (node (lf 129755929673868) (lf 1117024657037197370) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523817079) (lf 137999447359520) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 128649974464523) (lf 1071961172301447230) (lf 5436219409)) (node (lf 35737416605713) (lf 119858310627372) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120901657) (lf 9150639012831959007304) (lf 8120901657) (lf 8120901657)) (node (lf 3326221) (lf 138001460543550) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 1117018060974129252) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953510041) (lf 1117012566435889204) (lf 12953510041) (lf 12953510041)) (node (lf 6778806309) (lf 9150666053121420951658) (lf 6778806309) (lf 6778806309)) (node (lf 3408193) (lf 720650711867850760) (lf 3408193) (lf 3408193))) (node (node (lf 123705863938201) (lf 1116992773347541016) (lf 123705863938201) (lf 123705863938201)) (node (lf 1017928978064244931) (lf 136354073067640) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1941677) (lf 1103478675661520916) (lf 1941677) (lf 1941677)) (node (lf 3416479) (lf 7010501415318493364236) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 864774695634010123) (lf 720657308937617428) (lf 1106053)) (node (lf 11476983971) (lf 8412616101106624823320) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1117024661198012528) (lf 1646665) (lf 1646665)) (node (lf 8855513644349823500462) (lf 1130494776001740822) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1400971) (lf 1116991671687872523) (lf 7010528450110397169700) (lf 1400971)) (node (lf 24741897609229) (lf 119859653607488) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052884099088) (lf 1117012567241195584) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2105595) (lf 1103478676869480486) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 1116998268757737483) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 9150620983040286703660) (lf 16174817457) (lf 16174817457)) (node (lf 1126021967331868826) (lf 125359359737956) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277083) (lf 138004682096710) (lf 3277083) (lf 3277083))) (node (node (lf 119307817394313) (lf 1117024658043895920) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953559213) (lf 1080962875072053300) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720846502) (lf 1130500272620437512) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 8191120055436793167880) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 12215091335) (lf 855765298430066708) (lf 1089541)) (node (lf 12148056197) (lf 1026943870544150552) (lf 12148056197) (lf 12148056197)) (node (lf 5436416009) (lf 119861129429050) (lf 5436416009) (lf 5436416009)) (node (lf 140753663541424) (lf 1130534358420930582) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 6346382602072256233604) (lf 15033876615) (lf 8781559997477323096102) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 128657894113386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 565269) (lf 9150639008433912496192) (lf 565269) (lf 565269)) (node (lf 17249018081) (lf 1130500274902138922) (lf 17249018081) (lf 17249018081))) (node (node (lf 810731505810817156) (lf 1035945568885194763) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347856916) (lf 1116992775226589236) (lf 169328347856916) (lf 169328347856916)) (node (lf 123160269340878) (lf 1035953273654001764) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195179) (lf 6493884492663606050824) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638235) (lf 1116978479696379928) (lf 103914654638235) (lf 103914654638235)) (node (lf 12886466734) (lf 123158188703808) (lf 12886466734) (lf 12886466734)) (node (lf 1621361844068073544) (lf 1103463281961631756) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3178857) (lf 8191237149027105013768) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074117765) (lf 100067101990956) (lf 6272631657866327261206) (lf 11074117765)) (node (lf 127005875298467) (lf 1116976278928293912) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 1035953265466703930) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 1103473178908606496) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 136351656640523) (lf 96762392526896) (lf 1695919)) (node (lf 11879702699) (lf 100067101327404) (lf 11879702699) (lf 11879702699)) (node (lf 1108004270019068054) (lf 1117015866312949832) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 138000521019440) (lf 3514795) (lf 3514795))) (node (node (lf 7896026202252887867526) (lf 126458870685798) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16577388711) (lf 1008916279773954100) (lf 16577388711) (lf 16577388711)) (node (lf 7181459523) (lf 1035953267077333092) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 7010438362724686807048) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 8855247886883911794712) (lf 4228112411) (lf 4228112411)) (node (lf 17248559281) (lf 123159665098838) (lf 17248559281) (lf 17248559281)) (node (lf 9224444023324234301610) (lf 134699570298892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424627) (lf 6493920523659648335884) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9739988966106397196292) (lf 963869285364187188) (lf 8781623039076013375510) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 109963377868872) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1008916280579260480) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 1103473179177041956) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 131950724382778) (lf 999906875724660804) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 9150449846254446313516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709622509721) (lf 1117002667207360584) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 1130522266477199422) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421454856) (lf 1053968763756265483) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711606425) (lf 1080987067951743028) (lf 16711606425) (lf 16711606425)) (node (lf 130307497435301) (lf 1103458883646619656) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 6493992579054663139336) (lf 3162439) (lf 3162439))) (node (node (lf 123705863905425) (lf 119856968450072) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490495683) (lf 128657894326378) (lf 13490495683) (lf 13490495683)) (node (lf 69826572574823) (lf 1103489670777962516) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441023) (lf 7010528436916257636364) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 12214919179) (lf 76971183226892) (lf 155653)) (node (lf 1008911880453030032) (lf 7379562404179991855128) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907571875973) (lf 1053967669344944228) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291503) (lf 137998642053140) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268844169) (lf 1026919680415924276) (lf 747685504442744864) (lf 10268844169)) (node (lf 129204361732267) (lf 126456052285542) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 1008923977160769600) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 1130500274499485732) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 8456192011) (lf 999917870841004102) (lf 1543675923)) (node (lf 132503030849709) (lf 963864886713696300) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622395033) (lf 1117015867252473942) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162391) (lf 138001863278660) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929289) (lf 1117019160485757030) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581209) (lf 8855464075059188760628) (lf 1581209) (lf 1581209)) (node (lf 1099008066820014244) (lf 1130485978969063432) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342663) (lf 7231871349203642138632) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138823) (lf 1026904286984699928) (lf 738671708118220820) (lf 1138823)) (node (lf 55528894341157) (lf 900803496814116888) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1026926274868150330) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211025) (lf 1103486372377247766) (lf 7584211025) (lf 7584211025))) (node (node (lf 9887652990688889487364) (lf 12214288395) (lf 882795691616272420) (lf 9887652990688889487364)) (node (lf 1351106279510409228) (lf 105563586281536) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839151123) (lf 1117015865776078912) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 134701315047462) (lf 2105533) (lf 2105533))) (node (node (lf 3556974613) (lf 1026930675263766600) (lf 3556974613) (lf 3556974613)) (node (lf 3959857203) (lf 1116987274044571692) (lf 3959857203) (lf 3959857203)) (node (lf 69825364418591) (lf 1117018066544164964) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244321) (lf 134704670638160) (lf 3244321) (lf 3244321))) (node (node (lf 10404224882845061103626) (lf 136348502573176) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864795044384964764) (lf 14631223354) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7584145509) (lf 137997836664840) (lf 7584145509) (lf 7584145509)) (node (lf 3490135) (lf 792708306576998408) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 117658214260822) (lf 7969903248337021779988) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8855464059666025971736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118760746287240) (lf 15034171450) (lf 118760746287240) (lf 118760746287240)) (node (lf 811059) (lf 1103478676064174106) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 125356540198923) (lf 792726997603581994) (lf 647199)) (node (lf 1433647) (lf 1080989265364385892) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1008923977697640520) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 138000118448170) (lf 3162371) (lf 3162371))) (node (node (lf 10256524826167014998022) (lf 125358956437604) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170901) (lf 1053941275965210676) (lf 12148170901) (lf 12148170901)) (node (lf 141302345441441) (lf 1053968771675144294) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457325) (lf 6493920521460625080328) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638221) (lf 7895981166252251250712) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 1116998272918945856) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098538) (lf 1130493675819008012) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441003) (lf 1071931485487415304) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7231862348606289805445) (lf 1080958477897957420) (lf 6494019608349008805910) (lf 7231862348606289805445)) (node (lf 1450151) (lf 100067639001140) (lf 1450151) (lf 1450151)) (node (lf 8634058124478159274122) (lf 1053968763756265530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 1130500274231050272) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 109960223064122) (lf 7969876249829001691198) (lf 3288473613)) (node (lf 12819226795) (lf 123157517533228) (lf 12819226795) (lf 12819226795)) (node (lf 8120901719) (lf 9150611991234194735176) (lf 8120901719) (lf 8120901719)) (node (lf 3260681) (lf 1103500667773452336) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 136354475335800) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 9150485879449511854132) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772475619) (lf 1080989263351119972) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 8191029983444245594120) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 963870386016665624) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1117010367546851414) (lf 4765294659) (lf 4765294659)) (node (lf 1941739) (lf 1130485979774369812) (lf 1941739) (lf 1941739)) (node (lf 3408249) (lf 666609716033650700) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 810731504870522904) (lf 6493929535256949604372) (lf 155659)) (node (lf 2886000675) (lf 8633941001194523066392) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1053968768856572006) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090799) (lf 1130534358286712852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1138699) (lf 1053941277911760948) (lf 7969849211738563002400) (lf 1138699)) (node (lf 8633859947400709554314) (lf 109961632350266) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 9150548936441364922432) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 134701180829732) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 1117012565899018284) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454570648) (lf 9150611998930776129622) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326231) (lf 16442327110) (lf 3326231) (lf 3326231))) (node (node (lf 119307280507017) (lf 1080992562758418538) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576115755) (lf 8855473082258443518004) (lf 34638576115755) (lf 34638576115755)) (node (lf 7449927751) (lf 1103472077786349576) (lf 7449927751) (lf 7449927751)) (node (lf 3342667) (lf 8191102041038283653128) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 1080947482513244184) (lf 6494019607249497178132) (lf 1204363)) (node (lf 11611185315) (lf 8855401009271242670104) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 105561572507706) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792661942320) (lf 1103492969447112726) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 95118293082253) (lf 105565331218496) (lf 8781415882289246978086) (lf 95118293082253)) (node (lf 95119232770189) (lf 109961632792648) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 9150611986836148224064) (lf 14698569923) (lf 14698569923)) (node (lf 1153058959936815292) (lf 134701315129382) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 99516339626131) (lf 1117002667811340360) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 963870387895713844) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195735) (lf 126458467958886) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 1103503968992739416) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 100066028355608) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 128655075131450) (lf 69823350956079) (lf 69823350956079)) (node (lf 7584145481) (lf 137997836746760) (lf 7584145481) (lf 7584145481)) (node (lf 3318163) (lf 855758701360300040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 126454307315814) (lf 8191048005539336503318) (lf 4630683653)) (node (lf 1324114368157466630) (lf 8855473066865280729112) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829174300739) (lf 136354072559674) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056437) (lf 137999044624410) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 126456052146278) (lf 8781505956480817807402) (lf 1187975)) (node (lf 7449485359) (lf 1117019161895043174) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 123159933681736) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 1103512761998884906) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 136354072559627) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140752589668512) (lf 1080992568462671978) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244337) (lf 666607517010395144) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 9150359763266782461976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575601) (lf 123158725574728) (lf 12953575601) (lf 12953575601)) (node (lf 131407546245323) (lf 1130496974353940492) (lf 131407546245323) (lf 131407546245323)) (node (lf 3244399) (lf 999873890375827464) (lf 3244399) (lf 3244399)))) (node (node (node (lf 319495) (lf 100067638149131) (lf 8191210135125922136086) (lf 319495)) (node (lf 11879620745) (lf 1026919681556774964) (lf 11879620745) (lf 11879620745)) (node (lf 15839346884) (lf 1080992560946430010) (lf 15839346884) (lf 15839346884)) (node (lf 2007269) (lf 137999447277600) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 125351036928011) (lf 909831583702794302) (lf 5435957257)) (node (lf 16040583343) (lf 1080963977670688812) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 9150620998433449492552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 1103512762401538096) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 1080989263955099748) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499317) (lf 123159933517876) (lf 1499317) (lf 1499317)) (node (lf 15772442787) (lf 9150666050922397696102) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 7453178234893030866952) (lf 3277119) (lf 3277119))) (node (node (lf 1297054836638023696) (lf 1035927980054724632) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15235326147) (lf 126458468417638) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 1103473178103300116) (lf 16175177901) (lf 16175177901)) (node (lf 3539321) (lf 6051207673089068548108) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 83566776221707) (lf 7969669061156398088212) (lf 548883)) (node (lf 11476967587) (lf 7896107267041817853976) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1080992565644099690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411994799) (lf 1130491477466808342) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 614411) (lf 1080962874132037643) (lf 87966299504672) (lf 614411)) (node (lf 1417261) (lf 136349911810106) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 1035947773948379200) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153058410315284696) (lf 1103512761596231716) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403111059) (lf 1080969472745799744) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 9150611975841031946284) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066907) (lf 1035945570495938646) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 134705073340486) (lf 3162395) (lf 3162395))) (node (node (lf 10268876937) (lf 128651317035019) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629402) (lf 9150639001836842729524) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143526567) (lf 1103475376321282056) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 765686708141637640) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 1116976279800709144) (lf 792714903646765076) (lf 1597587)) (node (lf 12148121765) (lf 1080983767537811480) (lf 12148121765) (lf 12148121765)) (node (lf 4899512329) (lf 1035937872303685690) (lf 4899512329) (lf 4899512329)) (node (lf 1153054011731837104) (lf 1103500666028621846) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537246853) (lf 117659959124054) (lf 909818389160575014) (lf 10537246853)) (node (lf 103915460010125) (lf 14631010430) (lf 103915460010125) (lf 103915460010125)) (node (lf 679957) (lf 9150620994035402981440) (lf 679957) (lf 679957)) (node (lf 1720444884563509310) (lf 1103512761730449446) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6641530511650192507012) (lf 123159664713814) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 819754100241744018) (lf 1035927981933772852) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1008928926708973774) (lf 1117024663613931632) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309863) (lf 5460866824533992112136) (lf 3309863) (lf 3309863))) (node (node (lf 119857170497674) (lf 1026906487148806168) (lf 119857170497674) (lf 119857170497674)) (node (lf 11732417495893935505438) (lf 900825490804768832) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8121000009) (lf 1130525561388253192) (lf 8121000009) (lf 8121000009)) (node (lf 3391845) (lf 882780298453483528) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 136349911810059) (lf 720658409120333846) (lf 11074084997)) (node (lf 12282355879) (lf 1053925884144992280) (lf 12282355879) (lf 12282355879)) (node (lf 12175328513094792527882) (lf 128657893703738) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056439) (lf 1130525562596212762) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 131953610063883) (lf 855780690921766960) (lf 1695883)) (node (lf 4228243495) (lf 819754099771080748) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621101266) (lf 119860190232648) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3318163) (lf 1103489672657010736) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 125359359058020) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292311) (lf 8633941016587685855284) (lf 12819292311) (lf 12819292311)) (node (lf 7181475939) (lf 136354475262072) (lf 7181475939) (lf 7181475939)) (node (lf 3195187) (lf 6124994647185017716744) (lf 3195187) (lf 3195187))) (node (node (lf 4228128799) (lf 1008905282778464280) (lf 4228128799) (lf 4228128799)) (node (lf 12953559201) (lf 1080973873946427464) (lf 12953559201) (lf 12953559201)) (node (lf 131407411765419) (lf 1103489670241091596) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 6051198665889813790732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 864790088797028363) (lf 999881586957139990) (lf 1368199)) (node (lf 1400875) (lf 1116991674104348724) (lf 1400875) (lf 1400875)) (node (lf 15839297676) (lf 131949851967546) (lf 15839297676) (lf 15839297676)) (node (lf 8121147495) (lf 1130525562998865952) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 128652189450298) (lf 8781650082664010203198) (lf 9731940489)) (node (lf 62126769446957) (lf 1053936877918699564) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426767385) (lf 1053952272424058952) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 1130514569895690302) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 1117018059967332363) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711688375) (lf 1026943872423198772) (lf 16711688375) (lf 16711688375)) (node (lf 6778560549) (lf 1080992561886003306) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 720650712538939400) (lf 3440961) (lf 3440961))) (node (node (lf 106113677893777) (lf 100065759707160) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 14631223422) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1130500273425743892) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 738667309400621068) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 900803497418096664) (lf 720657309608706068) (lf 1138821)) (node (lf 12013887651) (lf 8486403077401597247512) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 131953610178672) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913600174) (lf 1103475377260806166) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1663115) (lf 1116991672963498036) (lf 765702101304426532) (lf 1663115)) (node (lf 26941055082509) (lf 123158188490816) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540187664) (lf 119859653361728) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056429) (lf 1130500274633703462) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 1116998270033264704) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 8855491092258906521644) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331803290) (lf 128657894621290) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293467) (lf 134703731048522) (lf 3293467) (lf 3293467))) (node (node (lf 14563942553) (lf 1117024657037197323) (lf 14563942553) (lf 14563942553)) (node (lf 12953559197) (lf 1116991672091082804) (lf 12953559197) (lf 12953559197)) (node (lf 130857387704486) (lf 1103486371437723656) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490133) (lf 8781415865796572561416) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 12215091211) (lf 7969849205141493235732) (lf 872488965)) (node (lf 15369412773) (lf 1035951069798907928) (lf 15369412773) (lf 15369412773)) (node (lf 5973286921) (lf 123159664312378) (lf 5973286921) (lf 5973286921)) (node (lf 140753663525040) (lf 1130491477735243802) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 253969) (lf 15033876491) (lf 999890383050244134) (lf 253969)) (node (lf 8707655931444491223180) (lf 131956428996720) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531272257321074708) (lf 1053947874377547840) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17248952545) (lf 1130507971483648042) (lf 17248952545) (lf 17248952545))) (node (node (lf 810733705035423876) (lf 1080981567373705302) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1387137825643986964) (lf 100067638755380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610177982670) (lf 1053967672163516516) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244331) (lf 630578719320277000) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 85772108546072) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550638) (lf 1026926280371372096) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925227) (lf 1130484879725854732) (lf 1925227) (lf 1925227)) (node (lf 3309929) (lf 909801896486158344) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221601413) (lf 94561892663307) (lf 6493992586751244533782) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 100067102130220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246211) (lf 1053967664244621370) (lf 15772246211) (lf 15772246211)) (node (lf 2056419) (lf 1130494776672829472) (lf 2056419) (lf 2056419))) (node (node (lf 927837190414745734) (lf 136351656796280) (lf 972874282441506864) (lf 927837190414745734)) (node (lf 11879702695) (lf 864791195556511788) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621101206) (lf 123158725115976) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3383707) (lf 1103492971191943216) (lf 3383707) (lf 3383707))) (node (node (lf 963870386017198214) (lf 126458870415371) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16577388695) (lf 8412616116499787612212) (lf 16577388695) (lf 16577388695)) (node (lf 15504023779) (lf 8855491123045232099428) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 675614715594063880) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 9150395792063801491480) (lf 6375596059) (lf 6375596059)) (node (lf 17248559265) (lf 1026938374999277654) (lf 17248559265) (lf 17248559265)) (node (lf 9224435015574619766954) (lf 137998105182220) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3473779) (lf 7010429357724455305228) (lf 3473779) (lf 3473779)))) (node (node (node (lf 79791760533807327459983364) (lf 963869282075574283) (lf 855768596964950042) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 117659959263318) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 8412616123096857378880) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 1130494776941264932) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 136347495383047) (lf 1071967769371164742) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 8486403088396713525292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136903762043081) (lf 119861129756758) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293455) (lf 1130525565012131902) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421438472) (lf 1053968765970890854) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581237) (lf 1117015864970772532) (lf 1581237) (lf 1581237)) (node (lf 1099008066820260036) (lf 1130480481410842632) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211591) (lf 738665110377365512) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454609) (lf 123155503333400) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 131956429209712) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324327) (lf 134700107087892) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473791) (lf 765688907164893196) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 85772108619800) (lf 5903633724897170210836) (lf 286725)) (node (lf 1335331) (lf 7896071238244798824472) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 1080989267109216356) (lf 15369543813) (lf 15369543813)) (node (lf 110620845065368920025317422) (lf 1103500665894404116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13490069641) (lf 1035926879402246196) (lf 7010555469509138186272) (lf 13490069641)) (node (lf 129204227498147) (lf 131953610424432) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 8412679173491640680512) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 1103486373316771876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 900825487650652224) (lf 1071975465952673862) (lf 1812111379)) (node (lf 12953460911) (lf 123159933452332) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930329) (lf 123159664640086) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 1130522266879852612) (lf 3227927) (lf 3227927))) (node (node (lf 10805780631) (lf 1117019159478976523) (lf 10805780631) (lf 10805780631)) (node (lf 2040001) (lf 9150611980239078457396) (lf 2040001) (lf 2040001)) (node (lf 1892455) (lf 1130488177992351752) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 747672309632122888) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 1026904284635267083) (lf 747678906701889556) (lf 1204359)) (node (lf 10773132750418740527108) (lf 1008923974476415000) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436416071) (lf 1053947873035026490) (lf 5436416071) (lf 5436416071)) (node (lf 7584210993) (lf 1130507970141470742) (lf 7584210993) (lf 7584210993))) (node (node (lf 1206988890464952330) (lf 12214951994) (lf 882795692287361060) (lf 1206988890464952330)) (node (lf 97318390292645) (lf 1035937875927810120) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 123158188245056) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 137999849930790) (lf 2007277) (lf 2007277))) (node (node (lf 3556941829) (lf 1035937874518523976) (lf 3556941829) (lf 3556941829)) (node (lf 3959840803) (lf 100067638198324) (lf 3959840803) (lf 3959840803)) (node (lf 1576312102153994270) (lf 1053968771272491110) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3277089) (lf 138003608223824) (lf 3277089) (lf 3277089))) (node (node (lf 1270031589404983306) (lf 136347898544139) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1564735) (lf 15033876538) (lf 1564735) (lf 1564735)) (node (lf 8121016421) (lf 1103492968507588616) (lf 8121016421) (lf 8121016421)) (node (lf 3244383) (lf 7231979435594699227144) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483134469) (lf 125354795688036) (lf 972858889278717972) (lf 2483134469)) (node (lf 1368103) (lf 9150611964845915668504) (lf 1368103) (lf 1368103)) (node (lf 14497161352) (lf 126458467762234) (lf 14497161352) (lf 14497161352)) (node (lf 679987) (lf 1130500273828397082) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 125356540518500) (lf 8781442906086034505770) (lf 647215)) (node (lf 3288719403) (lf 1117018062383415396) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 8486466154184659615816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1103500667370799146) (lf 3187075) (lf 3187075))) (node (node (lf 84023517438318590189256710) (lf 126458468032614) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058213) (lf 1080962874132086836) (lf 12685058213) (lf 12685058213)) (node (lf 140752589668568) (lf 1080990369439416422) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522861) (lf 7010429355525432049672) (lf 3522861) (lf 3522861))) (node (node (lf 720662262378037388) (lf 981879286967664664) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 105565331112000) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545428901930) (lf 1103473177566429196) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457387) (lf 909801896888844296) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 1116987273641295883) (lf 7010528442413815775254) (lf 1105927)) (node (lf 11879637129) (lf 900818891990171700) (lf 11879637129) (lf 11879637129)) (node (lf 15906463941) (lf 1080990361923141690) (lf 15906463941) (lf 15906463941)) (node (lf 1728691) (lf 1130507970812559392) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 117656804573242) (lf 8781532989073698357310) (lf 5435957261)) (node (lf 16040452267) (lf 1026920782142144556) (lf 16040452267) (lf 16040452267)) (node (lf 5973401625) (lf 1026930674659786824) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 1130522265537675312) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 15033491582) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968320663) (lf 1008923976355463220) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007363) (lf 1117018060370149476) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 8781325793804024987656) (lf 3440955) (lf 3440955))) (node (node (lf 35736342749209) (lf 119858982486040) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 117659959017558) (lf 5033746499) (lf 5033746499)) (node (lf 15906726061) (lf 1103469879568367636) (lf 15906726061) (lf 15906726061)) (node (lf 3424633) (lf 7969660049559096819724) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 100065759780888) (lf 675621312663830548) (lf 286731)) (node (lf 3422871587) (lf 8855301930079440338968) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 1080990366620844134) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192058063) (lf 1103466581167652886) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 106507) (lf 1053941275965161483) (lf 8781505950983259668512) (lf 106507)) (node (lf 1053937981860438154) (lf 14631010362) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714443) (lf 963875881829974080) (lf 16040714443) (lf 16040714443)) (node (lf 17249018103) (lf 1130514568150859812) (lf 17249018103) (lf 17249018103))) (node (node (lf 10403094675) (lf 1035933474257109003) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 119858311184428) (lf 11879686289) (lf 11879686289)) (node (lf 1117012018962432152) (lf 1026938371241181270) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3408153) (lf 16844980294) (lf 3408153) (lf 3408153))) (node (node (lf 14563877015) (lf 1117021359509012586) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 9150620987438333214772) (lf 34638576050203) (lf 34638576050203)) (node (lf 7449927719) (lf 1130493675550572552) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 8781397851398063046664) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 1080947480969019403) (lf 7010528441314304147476) (lf 1335435)) (node (lf 12148056227) (lf 9150548914451132366872) (lf 12148056227) (lf 12148056227)) (node (lf 4899528713) (lf 119860189790266) (lf 4899528713) (lf 4899528713)) (node (lf 132507192107185) (lf 1130514567211335702) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537279629) (lf 109963377696840) (lf 855775193363628070) (lf 10537279629)) (node (lf 97318390243469) (lf 1117010365802020950) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1026926276613275712) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 137999850012710) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86321931657349) (lf 1117002668079775816) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 119858982715444) (lf 12148170899) (lf 12148170899)) (node (lf 123710025195727) (lf 1080992568060018794) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 1103512765085892696) (lf 3211559) (lf 3211559))) (node (node (lf 85772310036618) (lf 900805697582202904) (lf 85772310036618) (lf 85772310036618)) (node (lf 69823350956063) (lf 131953610063930) (lf 69823350956063) (lf 69823350956063)) (node (lf 8121016393) (lf 1103500665089097736) (lf 8121016393) (lf 8121016393)) (node (lf 3342687) (lf 7969849198544423469064) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 131951865454704) (lf 6051252714582900473878) (lf 4630814725)) (node (lf 1324114368627269638) (lf 9150620972045170425880) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1486230763019452426) (lf 14630764602) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007267) (lf 1130514567479771162) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 128655075131403) (lf 882798990822244394) (lf 1433745)) (node (lf 3154468903) (lf 1117021360918298730) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 1035947774485250120) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 1130534359763107882) (lf 3252619) (lf 3252619))) (node (node (lf 100615582834835) (lf 136354072715384) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388647) (lf 1008911881727377460) (lf 12282388647) (lf 12282388647)) (node (lf 140752589619360) (lf 1117021365481701482) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260721) (lf 7969660047360073564168) (lf 3260721) (lf 3260721))) (node (node (lf 846764701413179532) (lf 774702707247513624) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575585) (lf 1026930678417883208) (lf 12953575585) (lf 12953575585)) (node (lf 130307900137643) (lf 1103478675124649996) (lf 130307900137643) (lf 130307900137643)) (node (lf 3285391) (lf 5534689831825006821388) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 98965106671668) (lf 882787995034877974) (lf 581639)) (node (lf 1351817) (lf 1035926880811532340) (lf 1351817) (lf 1351817)) (node (lf 13557596300) (lf 1117021358502264890) (lf 13557596300) (lf 13557596300)) (node (lf 2007221) (lf 1130514567882424352) (lf 2007221) (lf 2007221))) (node (node (lf 3288604689) (lf 126450682773515) (lf 7969903271426765963326) (lf 3288604689)) (node (lf 1450033) (lf 1116992774689718316) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 1035937873914544200) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 1130534360165761072) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 1080989262411497483) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282405017) (lf 1053962171652587572) (lf 12282405017) (lf 12282405017)) (node (lf 8634112179769926238370) (lf 1080990362862747750) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 8191047997842755108872) (lf 3350935) (lf 3350935))) (node (node (lf 1297071879269629968) (lf 1053942378564239384) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161633475) (lf 128657491673194) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 1130494775867523092) (lf 1941733) (lf 1941733)) (node (lf 3187075) (lf 6272568601973985820684) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 864774695634010119) (lf 8781325800401094754324) (lf 548899)) (node (lf 12013838499) (lf 981894680130682904) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1117021362663129194) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080995317913796814) (lf 1103472078725873686) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155211) (lf 1080962875944468532) (lf 999887084515278880) (lf 1155211)) (node (lf 26941055131685) (lf 900825489059938368) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252492816) (lf 1053962172457893952) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056427) (lf 1130534359360454692) (lf 2056427) (lf 2056427))) (node (node (lf 12013723795) (lf 1116998268757737479) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 1026915281496997932) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 9150666042126304673878) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 138003608223814) (lf 3195163) (lf 3195163))) (node (node (lf 14563877013) (lf 128652189614186) (lf 14563877013) (lf 14563877013)) (node (lf 1414164371814563866) (lf 1053941277307781172) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135805726941351) (lf 1130496974085505032) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 7453250292487068925960) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 83571944439832) (lf 7231979442191768993812) (lf 1597603)) (node (lf 11611185285) (lf 1117012564556840984) (lf 11611185285) (lf 11611185285)) (node (lf 5973352521) (lf 1080973869248479290) (lf 5973352521) (lf 5973352521)) (node (lf 132507124990128) (lf 1130525562327777302) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11610988677) (lf 14631223435) (lf 91264834388006) (lf 11610988677)) (node (lf 130303739076749) (lf 125359359230052) (lf 130303739076749) (lf 130303739076749)) (node (lf 729157) (lf 1035933475868033088) (lf 729157) (lf 729157)) (node (lf 1720444884026638398) (lf 1130534359494672422) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 702645114753925252) (lf 123159664312331) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1482805) (lf 1053942380443287604) (lf 1482805) (lf 1482805)) (node (lf 123160269373654) (lf 131956026097776) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326247) (lf 6051162634893771505672) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397525) (lf 1035913686403563544) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550638) (lf 963875885588070464) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121098313) (lf 1103512759717183496) (lf 8121098313) (lf 8121098313)) (node (lf 3457381) (lf 7453367386077380771848) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 136349911965816) (lf 7969714098252183502870) (lf 13221568645)) (node (lf 15503581351) (lf 9150666008041444212760) (lf 15503581351) (lf 15503581351)) (node (lf 14698537163) (lf 131956428636218) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 1130534358689366042) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 131953610285168) (lf 7969849220534656024624) (lf 1433735)) (node (lf 7449468967) (lf 9150395803058917769260) (lf 7449468967) (lf 7449468967)) (node (lf 999917878962176150) (lf 1035951073020133448) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3350935) (lf 1130511270421233712) (lf 3350935) (lf 3350935))) (node (node (lf 819738705199775878) (lf 125359358771211) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16577454263) (lf 8855301945472603127860) (lf 16577454263) (lf 16577454263)) (node (lf 7181492323) (lf 8855473108646722584676) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 6272568599774962565128) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 8412526029114077249560) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1117002670965456968) (lf 106115557105825) (lf 106115557105825)) (node (lf 9224444023324234498250) (lf 137998105100300) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3359091) (lf 6124985642184786214924) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 900818890580885556) (lf 7969903249436533407766) (lf 1122313)) (node (lf 32438747504683) (lf 12215091258) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 136347898544186) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1103512761327796256) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 131948912001031) (lf 107757508804676) (lf 10805715085)) (node (lf 62126769446929) (lf 1116987273641410604) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709622509769) (lf 9150666034429723279432) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211535) (lf 134702925742142) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421454868) (lf 1117018061242564708) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499289) (lf 1035951071677956148) (lf 1499289) (lf 1499289)) (node (lf 1603336999258325028) (lf 1117021358905032810) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522881) (lf 7969714090555602108424) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 864774695634288664) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899512387) (lf 125359359443044) (lf 4899512387) (lf 4899512387)) (node (lf 62129856929895) (lf 1103486372243030036) (lf 62129856929895) (lf 62129856929895)) (node (lf 3383707) (lf 747674508655378444) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 963853892201398296) (lf 7969714097152671875092) (lf 1204357)) (node (lf 15235113123) (lf 8633977029991542095896) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 136351656689784) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317645164718) (lf 1130496975025029142) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155085) (lf 98965107228724) (lf 7010555471708161441828) (lf 1155085)) (node (lf 1351106279510458404) (lf 1035933477881299008) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 1026943873228505152) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 1103486373450989606) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 105562176995392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 9150638997438796218412) (lf 132504104607889) (lf 132504104607889)) (node (lf 1126020317460381850) (lf 136354476015736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326235) (lf 138002265931850) (lf 3326235) (lf 3326235))) (node (node (lf 14563877001) (lf 1117024658312331376) (lf 14563877001) (lf 14563877001)) (node (lf 12685058221) (lf 105565330604090) (lf 12685058221) (lf 12685058221)) (node (lf 135255434215590) (lf 1130507969201946632) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539285) (lf 7010555456314998652936) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 12215091339) (lf 8781505944386189901844) (lf 1409359877)) (node (lf 15369281669) (lf 1080987066072694808) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 1026938369496236090) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 1130493676758532122) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 15033876619) (lf 8781623047872106397734) (lf 253963)) (node (lf 8707709976289488486540) (lf 136354475507832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 138000118366250) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 1117010364392734806) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 123157382381620) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345490649) (lf 1080989269927788644) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 7453115184498247565320) (lf 3375405) (lf 3375405))) (node (node (lf 103914386186381) (lf 819749700382326808) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819284142) (lf 1035933479626129472) (lf 12819284142) (lf 12819284142)) (node (lf 61030076604459) (lf 1130488178260787212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342697) (lf 74772159971336) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 123156846174252) (lf 738672806958759958) (lf 11074183301)) (node (lf 11879637157) (lf 900814493943660588) (lf 11879637157) (lf 11879637157)) (node (lf 15772377291) (lf 1080989262411497530) (lf 15772377291) (lf 15772377291)) (node (lf 2056403) (lf 1103475377931894816) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 12214919294) (lf 8781623053369664536624) (lf 1187857)) (node (lf 12819243183) (lf 900819992575541292) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 8486529204579442917448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 1130514568956166192) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 128657893974122) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841255) (lf 8486403092794760036404) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772459235) (lf 9150639028225121796196) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 7453160220494521352200) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 100065759150104) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 1035945574254035030) (lf 141300197630113) (lf 141300197630113)) (node (lf 9224444022773874507946) (lf 1103500665357533196) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3539315) (lf 7231790286609372577804) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205138888510980100) (lf 119858847449099) (lf 8191210137324945391642) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 14631223452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 8486403099391829803072) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 1103475378200330276) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 136348502523962) (lf 118753162035270) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 9150485875051465343020) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441666201) (lf 1026943874704900182) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326223) (lf 1103512763341062206) (lf 3326223) (lf 3326223))) (node (node (lf 84122774184073) (lf 1080990363466727526) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688373) (lf 123157382938676) (lf 16711688373) (lf 16711688373)) (node (lf 1099008066820260004) (lf 1103463281693196296) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227975) (lf 7453223270889304653832) (lf 3227975) (lf 3227975))) (node (node (lf 864779649611399312) (lf 1026904284635545624) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15369543875) (lf 136354475720824) (lf 15369543875) (lf 15369543875)) (node (lf 69826438324303) (lf 137998641971220) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506559) (lf 7010555458514021908492) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 774702707851493400) (lf 6124994653782087483412) (lf 548869)) (node (lf 2617548835) (lf 8412580072309605793816) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1117018064128245860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192090855) (lf 1130525562193559572) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 13490135177) (lf 1035926877187244043) (lf 7231979448788838760480) (lf 13490135177)) (node (lf 129204361715875) (lf 136351656935544) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 8486466149786613104704) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 1130507971080994852) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 1071978764487606342) (lf 1812127763)) (node (lf 16174686383) (lf 1053962171115716652) (lf 16174686383) (lf 16174686383)) (node (lf 1117015867454570696) (lf 8486529212276024311894) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277079) (lf 1130534361507938372) (lf 3277079) (lf 3277079))) (node (node (lf 119307817394327) (lf 1117019160754192486) (lf 119307817394327) (lf 119307817394327)) (node (lf 2039961) (lf 1026919679543509044) (lf 2039961) (lf 2039961)) (node (lf 7449927779) (lf 1103469878763061256) (lf 7449927779) (lf 7449927779)) (node (lf 3195211) (lf 7453232278088559411208) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 1035911486239457304) (lf 747678907372978196) (lf 1335431)) (node (lf 10773348923200854310916) (lf 8412679151501408124952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1080969471201902650) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 134700241305622) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1206988890263601156) (lf 105565331185728) (lf 90165322760228) (lf 1206988890263601156)) (node (lf 97318390292621) (lf 1080973872201597000) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 8486529200181396406336) (lf 14430134467) (lf 14430134467)) (node (lf 2007229) (lf 1103492970520854566) (lf 2007229) (lf 2007229))) (node (node (lf 10182836929063844724740) (lf 1035937872303685643) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959840787) (lf 864791196093382708) (lf 3959840787) (lf 3959840787)) (node (lf 1576329145188204574) (lf 1080990369036763238) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3178789) (lf 134706147213392) (lf 3178789) (lf 3178789))) (node (node (lf 1270046982769172490) (lf 136348771008632) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 35738356244511) (lf 125356540198970) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040457) (lf 1130514566271811592) (lf 6913040457) (lf 6913040457)) (node (lf 3277151) (lf 855758700689211400) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 126454307283046) (lf 8781623037976501747732) (lf 4630618117)) (node (lf 1324083581831888902) (lf 1026904286380720152) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 118760746287240) (lf 128657491050554) (lf 118760746287240) (lf 118760746287240)) (node (lf 1666396739890462770) (lf 1130507970409906202) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 126456052113510) (lf 855777393057972266) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 125354795581540) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 8855401035659521736776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 1130522265135022122) (lf 3195139) (lf 3195139))) (node (node (lf 10256777027746147745798) (lf 126458467762187) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685058197) (lf 1116991671687921716) (lf 12685058197) (lf 12685058197)) (node (lf 123709958062240) (lf 1117019166458445926) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178801) (lf 7231790284410349322248) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413228692) (lf 1008900884731887640) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1441187619047604256) (lf 963880283634581576) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630361895557480490) (lf 1130494775330652172) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539307) (lf 8191264170624869285896) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 7969759134248457289750) (lf 73735)) (node (lf 1368201) (lf 119858848301108) (lf 1368201) (lf 1368201)) (node (lf 13624713357) (lf 1117019159478976570) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056518695862450) (lf 1103489671583268896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731785) (lf 14630207499) (lf 104458973921342) (lf 2214731785)) (node (lf 12819226791) (lf 1035927981396901932) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 8634112164368642523208) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 1103503966308384816) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768329) (lf 1035953267681312868) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 8634040095779488186420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 9150639029324633423974) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 6125012661583527231496) (lf 3473723) (lf 3473723))) (node (node (lf 35736342700049) (lf 123157517369368) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 15034171574) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 1130491477332590612) (lf 16175177957) (lf 16175177957)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 100065759813656) (lf 7453160227091591118868) (lf 548875)) (node (lf 6644097059) (lf 9150449835259330035736) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 1117019163639873638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192058031) (lf 1130488178931875862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221195) (lf 1053941278180196404) (lf 882793492593016864) (lf 221195)) (node (lf 1053936882281627786) (lf 15033663546) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040845519) (lf 123159933616192) (lf 16040845519) (lf 16040845519)) (node (lf 16712130777) (lf 134701180911652) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 1053947873035026443) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 1117015864433901612) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454455960) (lf 8855473100950141190230) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3490073) (lf 134704670638150) (lf 3490073) (lf 3490073))) (node (node (lf 88520954912905) (lf 1117021358502264843) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 1035926878798266420) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 1103473177297993736) (lf 6912794663) (lf 6912794663)) (node (lf 3211601) (lf 6494019600652427411464) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 1116976278524854279) (lf 7969759133148945661972) (lf 1597579)) (node (lf 15369281699) (lf 123159933288472) (lf 15369281699) (lf 15369281699)) (node (lf 5436416069) (lf 123158724673594) (lf 5436416069) (lf 5436416069)) (node (lf 141303419363505) (lf 134700241387542) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11611021453) (lf 109963377729608) (lf 855775194034716710) (lf 11611021453)) (node (lf 103915728511117) (lf 15034171548) (lf 103915728511117) (lf 103915728511117)) (node (lf 981902380672499858) (lf 8634112159970596012096) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1720444884563640414) (lf 1103500667102363686) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 99516339658901) (lf 109960223506504) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 123157517598772) (lf 12282388643) (lf 12282388643)) (node (lf 123710025162959) (lf 1117021365079048298) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227943) (lf 1130534362850115672) (lf 3227943) (lf 3227943))) (node (node (lf 119857237680266) (lf 119857237655576) (lf 119857237680266) (lf 119857237680266)) (node (lf 69823216705583) (lf 136351656640570) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121098341) (lf 1130522262853320712) (lf 8121098341) (lf 8121098341)) (node (lf 3514795) (lf 8191210127429340741640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 136349911810055) (lf 6493974572352735019030) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1035911485635477528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328513094792527882) (lf 125359358771258) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007251) (lf 137999044706330) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 128655075401834) (lf 93463857643562) (lf 1695889)) (node (lf 4228243499) (lf 1117024659453182064) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415255) (lf 1080983770759037000) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 1103486374122078256) (lf 3285391) (lf 3285391))) (node (node (lf 118207768879251) (lf 14630838398) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388631) (lf 8412580087702768582708) (lf 12282388631) (lf 12282388631)) (node (lf 1859683) (lf 1117024664016584816) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 5682272789415183171592) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 819754098428903448) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1035937877672640584) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411962059) (lf 1130500272888872972) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 5682263784414951669772) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122439) (lf 98959939239947) (lf 882787995705966614) (lf 1122439)) (node (lf 1450121) (lf 1053941279321047092) (lf 1450121) (lf 1450121)) (node (lf 15839346828) (lf 128651317035066) (lf 15839346828) (lf 15839346828)) (node (lf 2023543) (lf 134700912476192) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 128649974464519) (lf 972881979022901310) (lf 5436088337)) (node (lf 35737416622125) (lf 100067101884460) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973286937) (lf 8855491107652069310536) (lf 5973286937) (lf 5973286937)) (node (lf 3293453) (lf 134702925660222) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233365) (lf 1117018059967332359) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581239) (lf 1080983769416859700) (lf 1581239) (lf 1581239)) (node (lf 1876069) (lf 1117019159881777254) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 6125039683181291503624) (lf 3375425) (lf 3375425))) (node (node (lf 88521223381137) (lf 1080963976328511512) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 131956026556528) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 1130496974890811412) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 6493929530858903093260) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774700399067160) (lf 6125039689778361270292) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1008916277894905880) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 128655075295338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317913796782) (lf 1103473178237517846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 1116991672695062580) (lf 999887084515360800) (lf 1269899)) (node (lf 26941055131661) (lf 963875883843240000) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 1080983770222166080) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056411) (lf 1130496976098770982) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 1116998269764829248) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 8855473077860397006892) (lf 12953460881) (lf 12953460881)) (node (lf 1126021967331868874) (lf 1080981566769725526) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244315) (lf 134706147213382) (lf 3244315) (lf 3244315))) (node (node (lf 10805780617) (lf 1117024657037197319) (lf 10805780617) (lf 10805780617)) (node (lf 1414162721943142426) (lf 9150666023434607001652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135255904018658) (lf 1103478674856214536) (lf 135255904018658) (lf 135255904018658)) (node (lf 3391829) (lf 765686708812726280) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 98966516588596) (lf 855765297758978068) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 119856969007128) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 1117002666804314170) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011731837104) (lf 1103512760656707606) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11611119757) (lf 15033876487) (lf 999890383050162214) (lf 11611119757)) (node (lf 6936768500368374268044) (lf 126458870857830) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 729109) (lf 8855491103254022799424) (lf 729109) (lf 729109)) (node (lf 17249018097) (lf 1103478677137915946) (lf 17249018097) (lf 17249018097))) (node (node (lf 810733705035423890) (lf 1035945571099918422) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 169328347856932) (lf 1080963978207559732) (lf 169328347856932) (lf 169328347856932)) (node (lf 123160269373646) (lf 136354072608888) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162411) (lf 6272523563778688778248) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 1080949682677350424) (lf 88521223397517) (lf 88521223397517)) (node (lf 12886466742) (lf 119859653820480) (lf 12886466742) (lf 12886466742)) (node (lf 1621357445350457416) (lf 1130534357481406472) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3539301) (lf 882780299124572168) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 810742494416699403) (lf 6125057705276382412822) (lf 10000375941)) (node (lf 15503646887) (lf 1080947481909264408) (lf 15503646887) (lf 15503646887)) (node (lf 15772278987) (lf 136354475212858) (lf 15772278987) (lf 15772278987)) (node (lf 2023635) (lf 1103472079396962336) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 136351656763512) (lf 882802289357127728) (lf 1695879)) (node (lf 7449600047) (lf 810742499382820908) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 1080987069293920328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 134701986136112) (lf 3449251) (lf 3449251))) (node (node (lf 963853893275631750) (lf 125359359090788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282290327) (lf 9150449850652492824628) (lf 12282290327) (lf 12282290327)) (node (lf 6913024067) (lf 9150621013826612281444) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 6493929528659879837704) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 8486313005409049673752) (lf 2080595991) (lf 2080595991)) (node (lf 12953460897) (lf 109963377623112) (lf 12953460897) (lf 12953460897)) (node (lf 9224444023324234498218) (lf 1130514566540247052) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391859) (lf 6272559594774731063308) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40133852209157) (lf 900818890849321012) (lf 999881586957221910) (lf 40133852209157)) (node (lf 58827831877675) (lf 105565331357760) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 981894682815037504) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 1130534359092019232) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 131948912001035) (lf 999906875724578884) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 8633941012189639344172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930391) (lf 1080973870188331080) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 138001460625470) (lf 3244303) (lf 3244303))) (node (node (lf 10330573011789929414664) (lf 125353386295396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2039991) (lf 1053965470187470900) (lf 2039991) (lf 2039991)) (node (lf 125909316706469) (lf 1117024657439916144) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 6272631650169745866760) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454621) (lf 900803493190123544) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778593349) (lf 126458871070822) (lf 6778593349) (lf 6778593349)) (node (lf 69826572574827) (lf 1130507970007253012) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408255) (lf 8191102043237306908684) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 119856969113624) (lf 6272631656766815633428) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8855337958876459368472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 963875879145439290) (lf 4899528773) (lf 4899528773)) (node (lf 1076488969238724782) (lf 1103478675795738646) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9887652990688889487364) (lf 98964502642699) (lf 792723699068698660) (lf 9887652990688889487364)) (node (lf 1351106279510458380) (lf 1053947876390813760) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 712787) (lf 1035951072483262528) (lf 712787) (lf 712787)) (node (lf 2105589) (lf 1130507971215212582) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 119860190306376) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 1053936879261270060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 15034171518) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 1130525565817438282) (lf 3178785) (lf 3178785))) (node (node (lf 7969714099905612644488) (lf 131949851967495) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058205) (lf 109963377180730) (lf 12685058205) (lf 12685058205)) (node (lf 135255904018598) (lf 1103489669972656136) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359063) (lf 792708305905909768) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 105563586355264) (lf 882786896194338836) (lf 2483101701)) (node (lf 125905692565637) (lf 1117015863091724312) (lf 125905692565637) (lf 125905692565637)) (node (lf 14497161412) (lf 1117010363385823290) (lf 14497161412) (lf 14497161412)) (node (lf 974899) (lf 1130494776270176282) (lf 974899) (lf 974899))) (node (node (lf 253959) (lf 125356540198919) (lf 8781650069469870669862) (lf 253959)) (node (lf 8707709974640019669132) (lf 15033663614) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 1080969472141819968) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 1130514568553513002) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830433718291) (lf 117656804900950) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685058227) (lf 1026919677798334516) (lf 12685058227) (lf 12685058227)) (node (lf 123710025179297) (lf 1117018066946818148) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391789) (lf 630578719991365640) (lf 3391789) (lf 3391789))) (node (node (lf 88521223348365) (lf 7084324427007554584600) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1053947878135644224) (lf 1581121) (lf 1581121)) (node (lf 58830516477995) (lf 1130491476795719692) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359083) (lf 972852292208869384) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 1035922479140667403) (lf 747680006213517334) (lf 13221666949)) (node (lf 1368229) (lf 119858311430188) (lf 1368229) (lf 1368229)) (node (lf 129207314800843) (lf 1117018059967332410) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056371) (lf 1130496975696117792) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 12214952062) (lf 882809985267433534) (lf 1140957193)) (node (lf 16040468655) (lf 963870387358842924) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 8634103157169387765832) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 134701986218032) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 131956428824688) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 8633977045384704884788) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 1053967665586847844) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 675614716265152520) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 864791194214334488) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 1053959972763549782) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175177963) (lf 1130534357749841932) (lf 16175177963) (lf 16175177963)) (node (lf 3252619) (lf 666609715362562060) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143287027277830) (lf 123157383012404) (lf 6125057710773940551712) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 15033876636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 8855337980866691924032) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 1130496975964553252) (lf 16712130775) (lf 16712130775))) (node (node (lf 792721505079361672) (lf 136347495383051) (lf 122052099571782) (lf 792721505079361672)) (node (lf 11216124835161333661712) (lf 1008923975818592300) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 136903762043033) (lf 1053965472469172310) (lf 136903762043033) (lf 136903762043033)) (node (lf 3178773) (lf 1130534361105285182) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 1080990361923141643) (lf 10268893333) (lf 10268893333)) (node (lf 1482905) (lf 8486529193584326639668) (lf 1482905) (lf 1482905)) (node (lf 1099004218327990436) (lf 1130484879457419272) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 6272640657369000624136) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837687255184) (lf 1080947480969297944) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15369576645) (lf 15033876606) (lf 15369576645) (lf 15369576645)) (node (lf 69826438324271) (lf 1130514567077117972) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539327) (lf 792710504929165324) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p35454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46fc6d582fb818e189c37d82fb0e9f1b4c3a751c98b1618128e3c1d703b638d28e2c0070821470e2de8e2ca383023c0488e40a37f03c40748daaa37b39140eb8e20a2db02540df916ca35f1fb4381519f80d200fc073816722fb01e40639173a2e61b7238cc7cd0e31459e34a917c817f1a7434d8695017e46bc04a916706220b9c8da82b922fb08641484311a2ce3a5475a820700d602fc149869d0d360c4405d80c122fa39dc8cf8eed05720b8c1dc83bf22850c4605f83111dda0b7418583b88623459c74a8eb5040e46bc04a80bf0d3a1a6c34a82ed05720b8c148803122ca39540478311232e03b48cc8e7686230b8c34a91af012a0a44013831108ea036a8cbc2c700d6464606386f70d9a1cbc123517f85ce45be1a883bc84f309e43955167a2fe057c8d7916f1cee464c72a919104da36dc03380bf055a3bb41558ecd058a465c36287030e56297c75a835f1c72459c8ddc1d70285465e8bf815f235e02fc1568eed04da36dc074806722de39dc36e8079007a0644705517fa32246bc05f82ad1dda09b46db80e900ce45bc73b82ab1d9a0b141889197077207f417381bf1d6a382c52f803d0e561b1436e807902c645fa8cbd16f232d464e0db8b0ca32345bc8c08e76a2df464c8d780bf05563b348db82e71d6a082c06a82ad1dda0b14048916f076e0efc8c8516fa35e02fc1568eed05563b3410582c522de45fa8a1c2f72286091a8dcc7ed0e5546de1de836f077146d616e91b387960ee28d8c7ef0e2946be05f91ad05ba0ee405f83cb235b1a7434d8695234f0af4160809905c646a2188c0bf0d3a1a6c34a80c9019a0ee418891a7057a46ae16091a984260a428d3c0af017d14d634b853b0a6a03640fb83b8a34b1fb43bc51a38e2a46863f786f48013069438a87190d921b3c37a8789018e0024226519f85ba0f3c1dc519d8e3e07aa8cdc0c722e61c7a586c6970813025c0d740bfa30a3b3405f806f01aa36dc1dc9199079639dc2048eec817f46147668b0d233239dc05f8eed07960edc1a983511c723ad4034820b059a09a413782471d2a36dc395803f01ce059c36286dd00f146661e683b8817f461476680bf052a3a545868e7704da36dc204c2c501220ef41dc835306a20efc71c8eb502ce082c2044b0d817e4614766809105860b9c16e8eb51dda082c14a8e95161a0edc1df83cd1cee46448c9c26d1b6d4646204815f02da059c7058e3902160552204c0ed22fa01ac0f4871f0e461b1436686f30e561b84063824900fe102478c4b0d819a03448c28ecd017e0b7477682951d2a0a5c6ef805901720b9c75a820b05860d4c71c826d1b6e45bc73b81b7037e2c328b7c06b048e1cac36286dd01d245f48b78167000601e28b7c06b02ce050c12391158e0e1f343984b0d9caa041c0eb806b1c1609b46db8163007a03a4583c14300f2271638182798fda1b7205fc279076e0d4c34b8b0d04f20edc05f91851d9a0e9471c919106ee0dd433c8b0b138a1ac488a911084f3464c1df91851d9a1a5c5788695160e09e405f82dd1dda45bc8cbc3cd1ced461634a8099230946561a983bca32346448b3c101020e459a89bc09b226d464e1b783bca32301a41dc82c305ce052c75a918f8e12082c123918d8da61cca8c5c1f70a9546263fb87c18fe21f028c3c733018e1b4c37d517b8d2e45ea8c2c2e3051902fe8be8e77017e39540eb8e3923070d4c8c0c3cd076d02fe8be8e77017a02ec34b8097035e06d40db8e0b1bbe010c04f86eb0d921d248be8e77018202ec05f83b9077e0f3c17b8eeca2fb1a5c0e781d11caa38e4797c09722f5297e1058246817f030405f869701a2036417382e322fa3ad47668f31041614ec29b84bd14be0edc12387310d9e1c1c8c08e5503660404089810d1c72382c0e881471cee059429f8f2ea303075c8bfc3531c71297e34b917f1caa073c73b81f714bd45fe34b81af036607dc0898e7703a238e28bec69703be076c71c8e5522f7044c0d9517985ee45de06391758e8e45ce3f686f2a2e303c417b87470d8a1bcc06384791e3145be07682f70e9a1b3c39281eca2db015c05c516b890a3c628b4c51f0a95459e72a91658d2e458e04b81b2a2a345443b046db8db61fca8b0c0ad08e5457e33886b2a2bb0c8c8adc68b06721f8c3abc7f10ead1b5e3f286d70ee60f0a36dc6db0fc21a2a8acc39f0d55455e33486b70d254556338868a8eb31d641e286d70ee5454e3f991518fea1d523ecc08708891c3e3ec86468db31b64387514f8cd21a4a8a6c1f70a991e7e3fa879e863b1f9c3ac4309863a0c2406d514b815a07d40e451498cb6193488f514785c60a2217ac2f503ce0f228a2c2e105153f262f1845d08d50aa610982a9051110a62148fc9084a3efa214c43508523ef28a1c72b22831fb43a3513f87321aaa0c7c06f01f2063c044513d8efe44ee3e68706a273034c06b8036842f085410b8666a26f122c23151358c6218ec16f9133891e036a898c111095d44be07c806f033210f40444c6f8d2a31ba896c0fd063d44ae3bc91298fda1e32893c2df0c39136e26d865709a94496336823b0b05448e1d086aaa2431974327911f87361aaa88ec2e50519446e10c82888f671fc43d951198222046c0e351178d6244563f091138fea1fca888c67509d61a2a887c68b0c7e0cda886c21905c2096a885c2f30539) (ReplayFast.packedGroup 6 0x391465d82f30c7635ca6afcb95044615f46af52718b5e357a936d1e1012e0e2c1d2869d0d2e197c32986990d2a35a41d4926d04be09a41b38bbf07be06bc0fb8bf8a4db1a54936836b06f62efa936d1e11ad2192c32d869b0d2a49b459a8bbf070a0e0c60a89ed0ce249c4939c2230afa300a938c3370ebe1ddc3f584f10d1549b6325865f0cb6194c34d869506ce0dbc1bb8257197215f465785a5195135a6325865f0cb6194c34d8695182e0d9c1bb825f04ae35d42be8d690b4a357a380c393072a0c9c1918275024f1c048db81268dff09bc1368e45052a38f2093c2931c8e36748f08e2524da374407991fd036206dc6fb8e6502c2478471280f323fa06dc73281d1036237dc03481430e061c1c3f687cd0dfe1cc40938a5f00923a7c1308e86a4db0a6414b8e8704d63b42380c69724da391c04b91e11c4a49c473281b3232604346e88df701be058c3805271a3c2389407381670e0349bc03380790dba1b7c3f687ef0e561c0452f8e9f024e374414c82971d0e097476841278362049c6fb41b1812e1a5c0d8526f812e1a5c01d803d1ba237dc0d8c10d037606c2936d26907721a54935c36f06f62cd28dbd1b724d30bac16e8164a2db03d48b64de782ce058c6f391931b751fce3fa87f322bd499e72085bd1c99499631d861aa4c7041c91a52618cb6194c34a925f8b3a187a92ec2c5058e3a5a92dc4851d49496607991fca4af04348b25255877a0dc41dc525180e24942929c2eb236d49461a98154a49f065c1e680f903f948be191922ea39b473403586f90e62031c300824ea343031c8d087389cff1fb439b4dc39cfe370c6e5519781320b8c34a8291040a465a926c3bf05f9492e0639249a3a2297a923c7df0e5d491670e8def1b2a490e0b18142a48303a40718d7a9cff0a6c14b8e7ea47f1c8c91ec7df0dc1487e035921ea47716f4754523982ce07a291bc4871d4948d603480c723a6052a919c697097a130c29d8eb0a46303c4063522f866e45441c9522d8fea1d82915c3e708e548a6046829b0145489e07680e91b1148961ba83b6a447476417c4dc3852a370a0c7c051031d488634a8c17182617e4605521f807a01e290dc0ed23bd486675485911e1105960b29219243548763f786eaa2ef45dc17c521ba2fe02fc2c58ea4a43302fc2c68164a42f163471f521581e23ab2909d1130f6148462fc85f51a61483e02c80b8a41b0244035820b0a6a482e13e872d24131fbc39c51d1a3a21cba903c06b0a6948162fb8d2aa407031c05092018de61fb437451ff81c60a6c17c51fd812a013c05c4c698d2a31a42fb8c62a3f71a748fcc04f00a2072a362c03b0da601f412486dd002a1b143bc8410a3ef120c2438f08a38b1e0c36ac0c70daa1bf2369c72b0e661b1436986dd0f0247128fac6f7018d47ce1719194a2f71a5c8bd8ec28d9b031c37986f70d8a1b3436e877d238b471403e4165a2fe194c32d85a1017e059434d86990d2e18dc3128d26a3e31f7c3be51ef85560a328f6c7330f561e028f5c06b00da3a928bdc6271a4d3b56245853a8f970924367c205052114d6105824882cb45fc05f8e9b00d60b548f1816522f60374367807123d63ae410587cb009e3b840778e630306022420c85351dd2163412487330da61e0476c8411082a0f8c25f8ed5225e3b9229ac2d500d614d43c086d30e6609242c88ed88a6b478c035853509163b6476e859107ca10428f4c53b097a3b648dec59107ca105a3e5cd9901ce460c73146cfa2f6037405d8165017e45fc74d82d500d638848f58eb904161f2c6cc80e71cc6464c7228247020e1cc436787070286057c0b18df3079a06fc0fe47cba2fe02fc8f58e9b1d72082c8f182d500d61a7434d86990cb6194c13686330b320ae42c682490e5e1b343e58ee10c462c5c302827718c946161f284c3082d45ee0b2809522fe3a6c05f91e923d63ae48db80d922f646148de517b84160b5403591e723c239148f182d500d61cbc39986cd0da61bdc3c080c722f6076c7318ee90a6a3b828f5c2e3236d47a634a808f0122391475c916505c647960188290a37b478c16a806b018e1bdc366872f235b01ac34a824714be081475c82e30521461604a917b237a1b268c98e6282cb02fc8f1917f1d360b540358697235a373c8c2808d1d7205941db91e523d2031c1de80d101b245ec73186c91c4246f40ef8b0d1dd207dc29b46c984160b5403591e11c8a3b640ed85911dd209243648ee0a2f7073c0e88e4522f638828f4c20b05aa01ac37b86cd0e5e479e2c68248a3cb05941db8dcf01c20f347314165a2fe02fc0b28ee0a3c7121c76c41659d3646b48c28eb904160b5403582470e621b3c383872f0d9a1bdc6e7808d01ca11f4063816523c239140ed81cf1dd21b2473151e1812e45ea364c08d08fa1ccc36987810e5a1b243c3853509163b7476c844f8b7a0f94227453588fa01ac34b85370a7614fc25e8ee51db2108c2c8841482cb3a6c0358e21237a0dd41b781d103be459458683b91cc63ba4080810d0a6a03346f984bd0406051c29f81651dc9477e06386f30d8a1d1c31282f8a3bb01e4001814285f703c423e82faa397472c23e8daaa3b71bac8ecc7ef0e91473e8e780c6a3af1f7c3824cbf8d2a32fc65b85fb1961475634d86990c65474e38291d18fbe1bda8e7c6f9239b44ec0a151cb8596)) (q (ReplayFast.packedGroup 6 0x23be1d483c2919b0b6414847978d2a1e5a430c7f70ffb1fc43b147e580ce039c0e881e90286475c39141af8d3a025c34b81af22ca04340e6809d23c2379c6f1816d1c251bc63c9876d0de10ab604a80f7055a483a3d1c6cf0ee51b5636a87928f2f086417082908da31eac36847619c6a1ab471c473b884e1cde063917300f51bfe8cd81ec8df71f3437c46cf8fce1f921d3c6fb018d0bee72391e11c4909fe3d187af0ff9094e3f88796848b0c8c19c4127824e1bfc8db824523c2094c712827f1cca07440348ed10d9e1a7434b8695036606bc019810d039a0bec75d83a70e6e3bfc39d84750906118c779473b858a024490d47379c4a194c34c86950cba1c042478efb0a963bc426e84c319fd1c0634c869b0d2a49921d3ced11d760b1404880ed0d9e1a5c34a80d908c63bcc1d382e91d3e4834105858504fa185439c862124450e9e7688ebb058a02440768eff0906477a17dc0b71ad109fe36782531da21a5c34a81b3232600c40868dd11bee02340718043013e1bac37487ef0fda1d2439b827f05220b0c17282f91dfe189c77b427f9ba202347688ebb058a09f410582091d3e097c7434253a3c21b3c34e86970cb6194c34c869b0d2a0bec129827f074e0f7c1c281b3232600c415e82c10522097c11b82e50b321a5460a8c030b4a302a129c6cf0d3a197c329869b06ce094c8b3825f06de0ae447942fb8d9e1a7432f86530d360efc47982fb06ce094c8b3870085f70efc34a88ee848b46dc34a8e470ec209141df88ee848b049c8db8e470ec209fc37f8e4505921a7434d82451c82470439d82b91c7e09b41058d8504fa03a439b914105ed091637f91b71c8e1d841228e45024e1a5417082e51c7e39540358911182e0b2434a83b1119a0bec72743a78d2a0e9a3b0c2450dfe39148db8e470592049c1298e3f00d60dbc1b5837510c209cc1728e551c8a0b2434a89110ec232ec1d88e4f121e0bea488ce551c8a1a6434d86951c9e18dc3138c6a8ec31a541d48b9514a60c8c1cb87610fea1d54091833891e71a545798b1f07522bda430c06b1c824704105920b14bd09168db86ff024e21841228e3e90c3391c367869522ce1cec4308af3163e0ea41b78af690c31a7434d87008e771a7434d870104fd0e9e5888c2484ff1a545744245824e1bfc367824504fe0efc1d346cf8d3a1a6c34a8099012a0af443043a78dfe39148db8e470592049c367872b0fda1d1c48882f684ff38fc37f8e45236e391c16481270d3a1a6c34a8b1b1c760e9c57988f311e22eac367872f06ea1f7c39d827f1c820a4410982c101ea02dc0fe43a7a36e38fc37f8e451c8e049c1d3891181e2393a1d3c06b05921a5448883a9074e265436787330e561eac3f686fb0e8e0be43108bed1326031a5f6c69508ea186c72a847d1c9d1b3e03586950d9d2446035869512220bdc3a587df0e5e1b3e52f82470d9e390258dd1b71c7e01ac37f8e451c8e0b24093869503a60f04076890f19760bdc8bc874b08ea1f7c397824d24c2180472a48ef96222eaa380c25f05711bfe09386ff0796049c37f926907711bfe37f869511de391c58d830f06162c4438083a91ae6192c32d869b0d2a09a41bb857d24e235d258dc8ef1c8e1bfc34a8b1f07522bdc1b78ae896231a5460b83a9177d23be8f0865f0ca6098c1b386970d2a2fb2380c6950cb6192c134869b0afa1c04131865315ee32a41878cb70b461674657470186160e1418c8b1b162216bc58e46ff8d2a2bcc187869518d6192c32d86530d36098c134857d18b6168c2ce8c62824f46dc37f81270c96196c34d86950e0209a471e857d18b6088c5a1836b17551c068f0865f0ca61a54131836717551bfe093864b0cbe196c329869b0d2a46dc37f91e10e022eac1b3836b04be2d0c741857d0446316a380c6950e0230941b78baa8e031a6434d869505e618ec63546ff9c8a049c8db8e470d2a23cc63782930d3a1a5c34c8701019a036437f8e3d052a0a6c7208dbd051e0b9400f8e5501721ab4729853723aa31ac1798c2503ee0f7a37fc127236e1a54479829304be49ac71f8e471c8a0b2434a88f111de1bfc720470185921a5409388f111e623bc149828d1c820a5471e825f1c7e1bfe10582810e761f7c3978a5e84eb188430b4127a36e1bfc38087610fea1dbc0938ed104d23a1c1e19276824f1bfc72391e11c4a0a4c6b48ebb04ea1c043b087f50eaa0a5414b8dd1036237dc081812724db0c8c19b4d69812e1a546b4526b84260a3a6b4c28f1abf00c48b246ff8e021d843fa875524da1bfc1d4926a8dff1bfc1d282930d2a26546b491e11c82357c102828ea4d7192c32d869b0d2a49ac1b7836b16a60cdc110857d24e949ae325865b0d361a545df926b066e0884939526d8dfe0e9493647018e020e9437f839724db0c941918d5f23c235a41d4869524d61a545a9836b177d357e14986970d321a6c34a8e4101320a3c14680350432036416182d905ca118c71f8e451caa393403582470126120c39987ab0df6393c31b80f10c4e031c1d88d728dff09d49368d5f075249e437f825f04d2361471f8e4500ce03a452f872b0fda1d1c17e927b8c52393a93cce3d24ef192c32d869b0d2a15f493a8bbf1806088c935527586de0dac5a982231951357e325865b0d361a5460b92751c7a0dac6af52758d2a1a6434d826906de) (ReplayFast.packedGroup 6 0xf942068f1f1e4249a63568d2aa42311e4213925f0dee1f7c3be86f50fde1e1c38a86f30fda1e340ec86970d2a49a4982809b08c60f8424b921125594c162138479011e4c14956921908a617d424d52698d32152c34b92690f2d4c160479304a61b103c20a83e107ca4b9c90c8f2098ef109c23c808f00ce1a5c32d86530d2a31dc77d8e9f03b64c3405f921b0b424c3e2c880c71a56349437992838bee4a0a986c479011e123477983e52616163c955530b8ef64c263f78787089931de2138479011e019c0ec8c7724364c1e06386f30fda1e3424a530580260692981c5852603185c310849aa5f7019c37a86f70fde1f7c38a877d2532103a63bc48d03b211e404780670d3631dc06382cf05a63a5c635846e98ef123406b842708f2019c03a86970dea1bdc3f787df0e2a1df494c840f255a12f497f92fb25fa05740ab844506e230b466983a918ed4bfe2c78eb10986386297ec0d725f606340ab52fb83b2023c08081a4a5330764047801307ca06a41c69298a5f3494c05f52f7818e474c0a252f58d321a6c34a926585d64992979c09508dd4b2e34c869b0d2a4b2a978c42708f2019c97482c305d60b9475d8e9f04164bbc20783e107ca4b9c77952ef8d2a1de43c087ed0f561e34399849b049218842c28614a5db0d7c1de52eb963e3b0a974c4790d2a186c30f86212257161489552e3890e1a5c29d84bd00ce4b8c1f083e525ce48649688414a5cf1a5c34a92e58136118a971c4870d2e14ec25e8067082e1644756512b882a44ac24d52e18dee1f7c3be86f30fda1e3421392ab0b224b3c74d4c6998d23192112d2dd011e019c1128edd25bf189c8bb52dd85960b5474d517b9d723a5c2c8917aa5b700ec05086eb0fde1e3c96252d980e60b6c06d52859e3a3ca42de9284a5af376c6358ec2a50b196c3298695250a3ab296ac6990d361a5423e92cb1e313c0e04d86970d2a122c23183e71e053c1621584211e093c0e16780671d5a3c0c020842100fa1b743f6872b14bd3c46788843709294a6e033929aa4c707640479262a5a7123c78c52d1884e3c72967c627092d4b36033800700f94b2e1749264a593163c29a52c7891e3ca2962c42709291c9e75e84791d8508960478067018e1bdc3ef877d0d2e0f94961822501b214ec25e840f084e3ab2112c0990dea1fbc36386f30fda1c9c36e808f00ce1a5414682910526007c0188205042639ec01f801700f20894082815f066a04e46f652c387ca026403380c70dee1f7c3be86970d2a164420b84bd0a7603641488205230d4b0603392b4a3df0b5c04781d900ce031c37b87df0efa3afc74b8ebd0b224aac76151a987ca46a42138f28a353026403386970d2a103c03e84bd007600fc29d8ddf1d2a03648f747978dee1f7c3978ecd01321e5c75a83a52436019c8d48207048d4afe16482d31d354af617291d0a5771a6434d869505ca499295cc0670d2a3a9475e809905ca1f2a95bc48f24bf196c329869505be497a95ac591230d4a162d08c638b22318a635c2d918d53bfe1f380f708e502fe05f8efe9e0f019c78c92851e0d4ace2c886cca563019c52f52af81d211fc93f52ab88ee019c1f292aaa55b019c955c42708214aa652f872b0da64a7e3f685850e8e4a7c30b52a781d2037c6e752a581d212142c7927ea547103c03d92a1897a057c0ab529f8c420bf2925c2cd24954a7604c869505ca0a4401a8697091a118a94dc585230d4a6603386951d7e3c7404c879705ca03ac14884271d52084c1698e8d251f031c01f928ea52f3cc42618e38a52b197432984dd0d2e3aec70e8ec91d9a130c3568cfaa5271bf40634761a3363aec1688efe8a53470434b8529189a06a408387608a5332a41c68e1d1d921ab42618528a523031c947c6f30fda1b7403e528d884e058c03d528b82c60512944c06702ce0512943c12724ce39528cdc2cf23354a16020842100f94a0e3f6878d092d4a061c680130351310626186ad188149fe21686cd80ce1b3293ec4c324691f960b387e4a3ef47dc78c847f1e4149e637980c6a4ef371c1648ebaa4eb031c8bb86f30fda1d1c8b98ebb052a3a1a939d1c11c82082c8c35271890a392a935c0c7078245d68ba82fca4d30e346215223861e0a3290dd21b05aa0b5c74f521b9d6a0b4c77f5187a30e0922907c4871cd548363f887d70c8d482e34b8bb6a3bf019c8ef43b3871a0eca900d23d0e9501fe033807ea3bf00fc03c51dd82ce039c1638708a3a3161430f51a99d9a2c4474a49358ca61a6432e80911d7a130c26e854b1269468e033917c9b8f0b3c1628ed0836300ec01e8dc7036237b28cdc2d71d9945ce1e082fc960f10b4208470980ce1c243d58733048e00440028b068e13019c372870923b945ae244916aa2cf474412651418d2e2fcc712c3a91745378e24080c69ae7074434b8097036604040a18cbb8e061fb48ce4cb78d2a3a0c75c8099235132be16f861e995332a472a4b1184262c42654c38d1d9931be10982bc8f071db43c14c6b812a1a54153828c98b748040634c178dea031a605c38d018e468c0d14bed818e126c89486f296a70b7c3184b439d720e347684b1f81321e5a58dc7a307912c4634a8099054a0a3a57bd23f03d12bce32d86530b392ba603380df013e01ec4cad23d0dd9264e1c6827a92230b741dc490f812209ea479cb4316a6))) (q (q (ReplayFast.packedGroup 6 0x4b3c05f4cb7811e019c8f74c4d8d2e1a545a18eed188e31342fb8c4899531a6434d86370d2e1a5475d8eb91d9a189c69a8d2d0d5a17ec76492ab09163afa17fc18101b2123c17f8dd525da471a17fc18101b245bc17f46c39dd2130c71042ff891a03642138529011e019c34a92fb091a060458f8529011e019c75d8eb91d7e0b24112c3e525c5060621385290cb6194c34c869b030218dc2d082ff044a076405f86e10c4e1b0c76846e18d2e1a5469a8d2d0bf6349a361c0671d3646b42c886d2844b14a40c081650a52060417f822504e6023c03380c70ca6196c2d086990d3618dc21386e10d863ac474f8eb509160e34970921918d11b86139852905fe1b0c74f93091d691b0e0478067018e1bd43f787150de61fb436e81a1261e01f42c88003017e32a40d442ffa4364b7418842258d361a74294869501b2034c0c086c3051a0a4410982c10526023c03380c70de61bdc3f687df0dba1e343be82ff0dc2124411291a91e411b862138467092e189c78346c38ca6196c2d086990d3618dc8bd8ecc85ff3a6c65b8eed040e4b020c0c0d9084e14a40338695091e060406081db1baa3ac477483b9077e0bfc9548ec885ff0364069869505220a341028293228506062478529011e019c76381811d623ba416380c724924a7a0c0c529030209cc17f925d059a3a6a17fc18101b212340478067018e1bdc3ef872f05fe4ac475442ff811e09d603380c70dee1f7c3be86f30fda1e34213869526064aaa0c0c0d91d8e0ee41df848d01a6109c294808f00ce1a549478291051a00c4102821305264a7c0c082c71d5239ec01f807d0dba1b843f687df0ef21d2c95582ff0b0a09d20c0c0d901ae14a404780671dba32dc1f2803f00fa1b743f687790d86103c00b84bd098612fc0828e211dca37cc0c08156a53f1a5406c80d3084e0ee41df928f051a0a4c03380c70dee1f7c3979179235b034c8d68e9aa51f019c34a8eb91d2e0b1c063930f253e1bca763c48f084e023c7638eb11df60b4c2c7930e9d8f123406c80d3084e14a404780670d2a4bf4763829104264c2c74f8ed11d0e0b1c947530b8a52023c03386990d361a5495f80c7129e1614980c63b0c2d4bf624680d9084e14a404780670d2a4bee6e380c70de6253c3f685850f1a4c02763c48d0a52023c0338eb91d760b2406386f525f61fbc25e84c3097e1c5470e92fd1d8d4c2634b838d0d5a3132982c48f1e494b8e06393090de94b362de8f08a58b025404d846ea5330fe422052838d2e310a940c1d91de148461f2844ca3df06a4001807ca2cf031c37a87ef160f1c543c38b069bab07640ed8efa8a53098c294494f8dee1f7c3be86f50fde1c5495592ad25323bca294d1b50a5125168b380c68f2f0b3452f45298a523bdc294879708ea497c3e5cf0d090e3ca23cbc7970a521f2c0ec808f00ce497c90d80c70dee1f7c3be8f2925c63c323e5c6970cb6194c34a80d301b2123c24592c71e1a3ab478e85a10b2234946228d2b0b7a0ea42fb91ef1926349c189828c8f2f14a4756879724be14a434b865b0ca61a542d0894f1e5216444a28d25188a34ac1c686ad0bee3b249828d268f2f14a43cb921b24221a5c32d86530b421f2c7588eb50d5a162c69547cb83b2023c03380c70dee1f7c39780d901a61a5c34a8f290b223114695838d0d5a1f2c7644b07a50211323cbc1d90a52023c033848d1e3a3ab478683e505a6031c37b87df0efa163c58345299baa1e5c74f85290d2e4b1429d925f097a02fc77886970cb6194c34a842718ee16442d087791a564a0c69252c5811e123c2458ef1017e3bcc2c883e526164aaa959c77b25431fbc3c347978f2e375623a847908fa497c78c47978a521e5c92f921b1ba93c4604c82d901b5375634b853b097a497c04781d900ce031c37b87df0efa31dc37987ed0f1a498c71484cd1e2131de033842726191e5e0ec8529011e019c247921b018e1bcc3f6878d0f2e4b147524797811e076403380c70dea1fbc3c386f30fda1ba424580d901a61a543cb842725a63c24228844d0b7a001c63b4797811e076403380c70dea1fbc3c386f30fda1b74329848f0cb6168424580d70f2e3c24966844c8f2f023c0ec8067018e1bdc3ef877d0dea1fbc38a86f30fda1b7434b8797071a06a462281010026000c0838591081e01ec9508e388f2f023c0ec8067018e4acc3cb45298a523bc46ea852924be253a988c0fd01b5253e34b865b0ca61a5478a8f190b421ab46958c4d1a62253c2fa838d1a6a3af4982c2d926094c3e03380c70de61fb436e807d000a461a982c69501320a34911c31501b537562948ef10a52019c6ea921181b2034c34b865b0ca61a5478a8f190b421ab46268d311a560e342fa8ebd244634d26eac1d908ea0364069808f0d2a12347848ea505a6031c37986f50fda1fbc37487150f0e1134003928118ef3af4635828d1baa0a4c0514529811e019c34b865b0ca61a5423c842718ee497c90d85a10a523bec74f80bf03b64c3a294cc7724be486c2138479011e068403386970d2a076406386f50dee1be43f787df0f9a1c543be87a7261a12f490880fd260a026c23180290066036c16c8529030a055a982c6f70fbe1df437a87ef0f0e194c32d85a108f2023c98292ad2622113490c531188f2194c32d85a1260a1bd43f78787011e113479053058d2e) (ReplayFast.packedGroup 6 0x14a47908ea91a4a38b46ff820b012236f2781d1e101b21a540698697036600c4148919b084e03ac23a818100ce1f2c94a8091260d38d673b91931bbd381e0c087cb0ca6196c2d0919b00ce3cc47648eb11c6a381c0488591041636f60b191cd182133ee76685911d2d30e676686ad18211b1607584750302049c0338e5505ae1b1458f91c124ce122c3e58e53018e1ab437c87cd0f4e149a362c1811caa0b5c21380eb08ea049c34b865b0ca6168471f85910d8a499c24592691ca51b160c0806718d61b146de43af83021a7434b82df1bb60ebc7238ef7012e2c340d98025021a3c1c0c082fb1c8e1a5c04b81b3021a37dc0b1926f00ce11d4246848f1de63bec77883e51e050ebe1d78cfb0d2a0b7c30d8c3924bd33ee34d92c498730c6c96c43af9bb6060434b86530cba034c23a848d091e1f2c8b3912b1c9e4c1478e91e10366024c71884dd0202130c67d8c39075e48d28b3c181091e1f2c23a80d31bb60b7c0338e7b01220b3c06386f30fda1b748b3512b84c644aa8c8c4c3251544ae0c0848f0f96123423a80d31bb60b7c34b91911d5234947268f1f05a6024489551918302123c3e5847501a60b7c34b8695232247840d980310522465c16791a985a63a5a8cbc3e50126109c6ed80670a52031c37b87df0efa4bfc20751918302123c3e584751bb638fc169858f0a5145fe04b8b0d036600940868f079e0e036a6edc18101ce037c0758e711bb6464c727517b89864a2c70151678302019c34b8e4b23c206cc714810d1bfa450e01e914182c601e2895d1e1036638b4080927c9e0f03dc07e81cc9e07109c261807b1dcb103c763d1a50db931160c086970d2a391c75d8097188939ee0c086970d2a392c6228ebc9a4b060434b86951c9a3afc622d1e503651f2e0ee81e11c6a47847294275812609d2294c0670126471495541818302039c07485290f96398c0b282eb23311f2e8da85288e4f3a7c05f86970cb6194c34a85a11de216446924529830203ac06f80e91dc23bdc96b838d04c63c3434b865b0ca63ab42c782ff8b3a31120c0c5290302059465481818f961c9c0c08ef71e1a14a417f84752596060423f84851e3a3c0c7924d35a282482a393c7270f970bfc0c087ca9a5b478c776472785fe14a4393847525750bfe29482ff02ca0bfc654c5f3074a4be2624c4bd0a750c4635686330c4a34d217fc1811952023c03382ff0a520c4458f9277018e1bd43f7871525d63bdc047838d034d253e91d8eb48623253c778894f1d4a253c0c08ca9011e019c624921b018e1bcc3f6874705fe14a434b86990d361a544a28f19062234c42fa86331a690c4634b86950bf617e41888c46929f060462485290ca6196c2d086970d321a6c34a8ead0c6e3ca42c8894f1a4d31260c08c491e1932a60ec8ef6989331242948dc70302023c0338ead1dee082c0ec858f230d31260c086951d5a3b0c77b82d301320b9414881d9040a34b2579c5991a550bfe2948ee1030314a434c869b030211d423c92d50c7611e423e8f190d2a11d45798614830314a417f816503010c461d482fc83030c440c08ca91de22c7c29486990d360bfc31b81810d2e3c6475e8627071a3122654c3110a521a6434d82ff0c6e06046544d2d811e019c8c84cb78d2e189c3568d349953196c3298f19189b168476343118a52060476c42ff83020bfc17583bd06a214a476c92f5011e019c2478ea51e2a0b1c0ed9197018e492475e42ff830214a4047806705fe0c4458f92cb24ee123c2468dd51e123bc48b38ebc8623060494081811de214a434c869b0c76023c033818105fe0b2406386f50fde1c5418886950c2a31341c681a900224a6c7524c4d83020bfc18886950c360b9421c8d2c8623023c033869501a603642478dd51d4a3bc416980c70dee1f7c39783110b0a185c310917705260a3452f8ebc86233a94033853525710bfe2948ed8830314a434b865b0ca61a6434d869505fe18dc0c0917f0622168476386e11d3616444a7d2051a49060629486990d360bfc31b8181084e019c34b894f163e313465481d91baa02fc29d86271d8e12f48954ca985fe253c58f87610a521a6434d8637189a109c0478067018e1bcc3f6878d1cf60bfc4a78b1f0ec2023c03380c70dea1fbc38a86f30fda1e3436e85290d321a6c31b8c4d084e32a41c68cb699534b3c766494f8a521a6434d82ff0c6e060404780670cb6194c90d85a1129e031c0ec80bf1d8e3b424a7c6530cb6168490d86990d3618dc21386970de61bdc3f687df0dba1df43978c77097a14ec4a78ca91d8f189c3704ca980ce32a475a494f8ca6196c2d086971da23a6c7768ee90d5a164469542ff830214a434c869b0d2a4994294818125961a5c17f81d91baa14ec25e92f085ff109c294808f00ce0bfc6e380c70de61bd437b87ed0fde1f7c36e87150e5e32dc1c68a5f1d3d0bfe29482ff129e4afc1638e9e929f0604213808f00ce1a540638d2d253a0b948e8894e9a5b023c03380c70dee1f7c39786f30fda1b7474b8ca980fa001412342ff8a523b4475c929d05ca4c2a0c0c5290d2e1a6434d869503022c7c17f917f0c6e313465481d91baa02fc75d848b0c4e3bcc2de8d2c995314a40c08b1f05fe45fc34c869b0c6e31343b08427011e019c06386f30dea1bdc3f687ef0fbe1b743c687150efa32a465b838d1cf7)) (q (ReplayFast.packedGroup 6 0x13d427c81af13c2109c9688f291d5a024c9618c768e0f09d490d81470a52025c8f086c90d2e06cc0188101021a1c048fb80671a4a031c37b87df0e0a1cdc13a8147243614a48f08d250d9247dc3834d258cba194c26e865b0b42024c7908e2d1e3e486426189388e0f019c703859112891c0634a80d905223492294c6530cb616848fb81810d321a6c72a8e451c9a38fc2c885290c6e393c6348627076235b2294c5910126060472280e924fd0ebe04c818100ce1a5406c8291040a461c12487cb0da6109c8cb4275828e09d496583af04ea459c8f08d73028e09d41d79167012e478436486970366043438082e502024afc0338dfd0a7612f46e38e971c3237b4754809102c6051438187070fda1f3436e86f9018e11dc2944dfd828e09d41d79167012e478436486970366043438082e5257e019c6e38e97036238646f68eb10122058c92d917c9b8f051c1d79167012e478436486970366043495f87319c52371c6fe43af84ea051c96582750e6247846b981470d921a5c04b81b3021a4afc93082e5075e376e7548e2d1bfe371e0b187089ae7060434b86530cba07740e987cb1c2614ec29b853f09b11b2607380e90d924a9a1d7c47f01264afc34b80970366043408091e100ce031c37986f70fda1f7c36e87050e5e0ebc95887379c3237b4919928a875f1a5c04b81b3021a47846f78e1d075e3a5a398c275028e060472692cb07ca11fc0a381811c8a0b24074869d0d2e197c32986991c7e49841728e4104161cc429d85370e6e394426684f50a7e0d9c72783df1c76109c1e08bb28e6f1a5c29d84bd0302019c215840f25de393a398c1811c7e024c16487cb254a394a13ac1470302019c34b869501a6036423a848f1bb61f2c13a91e1036600c4086829118721cc47848e291bfa024c01e816322f91cc60a380d90d2a034c34b8275036600c41488c39021a47840c0848f0f961cc42c287369873371c93b8eb88e6f3c0c7618f1d1dc2024495747318d321a6c34a93008d8b376c0338def1c3a3b0c01e928c8a53376c7568e311c060ebe0b1921e84eb060424787cb1bb611d406c8e451c9a393c72582c904e9051e0c0812700ce1a5c34a83af028e391c17d80bf012e06cc9378033021a37dc0b1852901220b442de8ef308c63bc423a848b1bb63bdc77d842703be1cda294c147188a0b6475d4147875e1a5c34d86950d8a051c58f82db22fe46b404d84631dfe4b620a3c6c503021a5c34a8529028e026c2318e4b006606ca0a3c529075e486c3628181024e019c34b865f0ca6459c04b91e1036645fc1b38101021a0b6461c853b097a33ec6b985bd1d5238b46ff820b02c6051c38387cd0e62479a6b9d1e11d7e38740ee8c7699f7019c71c8ecd1d6a07748c78f0698730b6434b80970366043408091e10302049c03387cb187231dc75e8f151d5238b46ff820b0d5a058c5d8814304ee1c1c57787cd06061cc460d85f5049d31de34b80970366043408091e10302049c0338093090616f46f78e1d02c6050c38387cd0df2031c07380df1cbe464c6e54c3983021f2c34b80970366043408091e100ce3b347988f07012245ac38387cd0df231dc0634529875e486c362818100ce1a5c34a85290a7612f461c809b08c600d401983e122ca395471f9217090e105c3c087ab0e6623340c080670a6a390261cc6c50d2e14a429d84bd0a6e0ebc90d8181024e197c329865d187247848bf836709b20b6427c84f50a7e376c0d78cfb13c2109c96885bd1d8533ee0d791e100ce38e46b98e76987347dc0c080671caa38fc72691ad0b220f9458884171c7a1e0410387ab0e660922294c653075e196c2d0921b0d8a060403386970d2a1f2c294809b08c600cc1f083e722ca392472a8e53242e108424386ad082226243be87df0dee376c06345298ca60ebc32d85a124361b140c081270cbe19748fb85291cf647848bf836709ba0b6461c80911c0e16f490c8f1f1c5a1ab467d4e078d2e025c0d9810123c206043e58e39252e48d463bc0e701be38d2294c3af23ee06043e5921b0d8a049c03386970cbe194c0758529012e47840d9917f06ce040408682d91872381c04880c70dee1f7c3be870518ee3c1c26191c28a5303ac8fb81811caa38fc72685910a5145fe34e869722fd46b60c092868d8b098c3624e7b8302393a362c6c5232e39ec786519781b2034c0c081270d2e1a54963848b1c9e3c740d985bd00620a447614e7b8ca60ebc32d85a10d8a060432e8f291c9e3ab4792859123c21ab471884dd19f7130c6894c398ca6196c2d08ec919f630e2362c26303021b1473d87cb075e486c8cb4e7b81b2034c0c0812725a6122c9668e7aa32f03ac23a80d901a6019c34b869522ce47840d98031020204341488ebd1c5237f40488163239d349623a8181024e019c6928091018e1bdc3ef87051e0e16f471692431bfd3c1e0338f069a4b11d406c80d300ce01d46928093018e474c92251678302392a781c42701d611d406c80d300ce14a46928e2d1bfe024401e81630e6d1b161d786c504c6253e06c869501a61a5c0d980310522043408091e10302049c32f865306ce3c0c245894f2257077471c8e2d1b7b16f470e494fa33603ac23a8181024e019c6de8cfb0122031c37b87df0e0a253c03385911e0f38e49218e0a9b7b194c32d85a101d611d406c80d300ce) (q (ReplayFast.packedGroup 6 0x60413d83b30e0e1cc624787308e6f11dc91847318cb6194c34c869b0d2a18ec2ce86148e0f01ac0d987070e4f0e340d9804f0d321a6c235912f0a8a4a0a383c04f01f201bc95f81d9011e3ae47648ec301e2120406386f3032e1fb4044878d08321c0e31484968767060413d806f257e1a7434b869907be06cc079804f0766123c29b853b0a9a1b2627c84f501110ece03581d9011e0ecc1c686c90dea1fbc38a81a68d931b247708e711e4a03b46f146c988ee031c07880ef1cc50ece34c854b0d2e3ae472f83c1191d09ee95f81d9011e030c6c88dab1b2a366403580f108ee0e3410580c70dea1be43f787cd0e2a1ce43b5827b05260a5c6bd83b322da35fc0d1c10503450ece0ec80c31b120f041d943af8a0615320c0c18118d606ce34d846e8147316c0514181830206cc94381d91de63aec05f85bd0e4d06ce0d98e47256e1f2a0d9d2b71ba906060d98181075e4a1a362c6970d321a542a58d1a8d870c1406d4529860e036a1d7c26f075d0f869428f0c875f030c32d86530d2a36446ce8da71b6e0e342de85a118c6368a0c0d25f018606041d780c304de369a1d7c1b3035e47041d787ef0e5a09bc1f044638b3a185a1f0d1eb0186297c6c843af88ea1e1c1d792111de10ebe23a8b0684eb030c6c480ef1b5506ce061826f1b2906be0d782cf059a3a7a0d7d1a91d7506061378d8482cb09ec008c0110351051e1378d9c8187051c06181651952030a0a3d1b50187060403386970d2a051c0618e471da20bec04b91e103661b240188033020204340d78ef308c63bc406c8475091a122c62282910ec202fc77d809103be1cc406341af8302030c17d8e470d2e025c0d9810d1bee058c0a386c924de049c04981af1d3e2c7c75d8c390b7a02fc0d891a303be3bec24792ca836311fc77841af8126060406182fb1c8e1a5c04b81b3021a37dc0b181470d9249bc90f86df0fde1bac0d781d11cca464c0508dd0835f051c0618ed103020bec7238697012e06cc0868df702c61b2490f86dd0fda1c0c37982c70126040403380c7028a11d424084bd0a763bea061c1470302019c34b81af036201cc58f8c3904ea0ebc05d80c30f96122c29d92e71ae612f41f083e723c213347228e4b1caa3c142078e4f0ef244a438343af8d2a1a5c04d81810d321a6c1d78f191db2392c0d9803308c6122c7868637196e3c521d7c6950d2e026c03386530cba14a41d78b0d03661b240198101021a118c23a848b09ba1b0c3628731018e02440468e1d1d92372c8c989348e63019c37986f70fda1f7c3c687050e0e38c48bd8f248e0f109c96746c580ce3b3471c8e0b1e52024401e81630e751b0e0c081271dd238843618df31d723bb477086ad188200f40b18091084e09dc5748b03016e373a1d7c18100ce1a5c7228e0f238239540748487018e1bdc3ef877d075e4b9c1f083e71c92108420784bd098614ec72945298302019c8f08e45238239540748487018e1bcc37b87ed0fbe1b743be83af25ce00cc1f083e71c92010421092a2875f060472a8e450d321a6c2458e4f0c6e32dc7294275891a4b2a0d8c697035e060403381b10176030c3e5848b0a764b9c6b984bd07c20f9c8f084cd1c92392c78280411dca01f20d8c147257e1a5c0d7809b030206c476c8e4b1d4a03a48f081b3021a1cc20d8c147035e4afc0d886950d2e026c32f86530cba09d48f081b306ce00cc231894f091638c47948f2509ba1ab42618be484eb4afc0d8818100ce39547228e3f242e121c074927304ea4b9c1f38e4908424c3c369800d049109d60c08e55090e485c71f86970ca6196c2d08947075d06c60c08067091a4a74973803307ce45947248e451c9638fc7208041084203a403e86dd0fda1cac96441af8302049c13a81b1163e46b48f0912b035e3c2413a81b1163e46b434b8097036604340a386c923c2466c03380930a5247dc06345298302049c58f873700ce1bcc3f686dd0a5216f48a18dee8a531bcc3f686dd00ce450c70541b1835e1a6c8b391e1036207740e98e13232611ba0d8c14704ea06bc90d91670d2e025c0d9810d0d9247846ed82752436051c0d791670a5206c424184771e5106c66b480930d2e025c0d9810d02021b248f08067018e1bcc37b87ed0fbe1b743828f070d8a1c1c0d88e19228237b2383c09300ce031c37b87df0e5e1bcc3f687470526060409382f90bea0932362c0671c42490c6f945298d2e025c0d9810d0202478463b8cfa835f09d40a38181024e14a458f91ad23c21b24380912b235a1a5c04b81b3021a47848cd91f700ce1c1c0d78ebf1c5a37fc048803d02c6031c37987ed0dba4b4403d41af8d2e025c0d9810123c2466c0c0812700ce194c32e80930e6e031c37b87df0e0a1b1429d8537097a136429f81af02891b168cd80670126031c37987ed0e3e1b740c0812723c21cdc34b8097036604348cb86c525b616f46f38e35078207a2383d1ad0d2e025c0d9810d020247848fb8181024e019c3838093018e1bdc3ef87050e6e34942de92972516382a692c0671bde464476447379b7a38e2383c0671d7e38b46ff8f1f0122058c26192f68e033b7475c85bd1dd914a613a81470302486c29491e10e021f2c6b9894f232d1c060a38275243614a434b80970366043408080310cbe194c8f083670d9247dc32e87010e0e14ec29b84d90a7e) (ReplayFast.packedGroup 6 0xbf20b2c0111c9a060472392bf1c8a38ec7238e3f02ca11fc7254165812649ec07681d300d649aa05fc099223900460c086990d3600447798ed102ca06c477b8637017e196c3298c4c83633a7c76880c31b3a1a5c0d8848f1dee14dc29f8ef904f609b4743427b8d2e123c29d84bd01e211dc163806b040e3bc41f2842325de103a0d8ce9f011e375477d84811da2030c6ce826d1d0e081c163806b0d321a6c34a8ef701e2461c2c281b105ca4c020d8ced101e23a1c75d82950c5245da0b2c01103023bcc0b280bf1da2196c32986990d3618cc2cc86250dc105967688e651d3e05940d880c31b3a09b47438207091e03b40e782c700d6023c34a9187257a09ea192c2e50c3d09ee75d80ed039e0b1c035808f018e09ec07682c700d6030c1928d9c84f71bdc3ef872f091e09ea192c26d24e909ee163806b0d2a188430a85850a69059673281cf011e3b44076806b058e3bec24080c70df21f343d386f70fbe1cbc2f986990d2e152c3628c431a3e149433c86b10fee1fc43b187d702ca0e44192824682cb16fc1c7849f0c8d004604781810186076495f8165002209ec6d38ea91dba3c8478e806b08fa03c431380c70de61fb43a3878d07c2065c07c806f03fa47ec29343e1a49a3b7213dc18102ca0044231827b0e0e0f8424186990d3618dc95f81d9011e030c393871b1b224854756806f01f2065c31381fd23f6022420c849b0f261db437e873711ea0ea44cf471b8302059400884630d321a6c31b827b0e0e0f84393865b0ca61664312858d0e351c9e32d86530b32189465f4707a57e07640478eed1d6a3ca4035847701e2031c37987ed0f1a03c40618db70df703e4037819703fa47ec31485278112106424d427b8d321a6c31b92bf03b2023c32d8653077e09ec24183e10a4e1664312865b0c9609b434d857d070a0dbc37d8d770dff358c2d28d6c8df730342fd92208a4f030c6c891bf1b5601ac063862722e90f8634c869b0c6e196c3298ee10b32188c370427b877e1a5c0618db71dda3ad479480f904da11dc0788e950a4e09ec6ef8293052a47f476681f707c214da231c6fb002205940c0870708c61bfc758865b0ca61a6434d86330b3218942c68cbf0e3731a41d48d6c8dff196c32986990d361bfa383d2bf03b2023c061865f0ca636dc75a8f3100de01ac8b58d35032e09b41b38e95040e091c39987ab0e361ea40d28525020212f40ab46fb8d3206040b2865b0ca61a6c37d87071d621bfe31985990dfd1c1e37d84630cb6194c34c869b06de18cc2cc86250b1a303237fc6970d2a1ab43708d310bea34aa37dc0c30c961a5c32d86530d321a6c6db826d06de18cc2cc857d0d932fac5f785a317d1149e74a80e3053609ea231ceed1dd21ab47768e9b0d2e196c329858d15e50c4614a8af084f73ad4035917880231a6434e818107be059495f81d9011e030c34b80111b4e3aa476e8f211cda01ac1e080ed04f60c4478f8463009e03cc39384750e61118e76e8e6d01da023c34e869503922a8c54f85fd0dfd0c4679086970df509ee76e8e6d07823c8434c869d07be1a6c34a8ebf071a309461585f70c6e309a008c6990d3a06041ef8165257e076404786970022149c13d831108c6396c73b87070a6e14ec34c80c31b1203cc02786c88e2b15cc6aa470780d6483c04c869501b20a34738829301e24b7a231d2bf07821c1c75a865b0ca61a6434d86371d5a1684231470781da0f040ec808f0d2e1a6438384830e2a013c07987270e6301ac04c869501b20a3414991788e2b076404780ed00d6120c06386f70fbe1df41e080c30d2e1c5429d84bd237a368a38ac09901861a5406c828d0526472a383c3c103b2023c06186970d3236dc02780f30e4e0f8603580990d2a0364963828d052645c2188d2bf03b2023c34e869703920f8406c853b097a0c4472d8e77241e36fc03580e3018e1bdc3ef877d237a39aa188c3c10d2e2a6213dc6990d3a06041ef81650d2e1c1c18883c10e2a3ad491b8eb1121209ea188c6990d2e1a6c73b83111ce51c5634c869d07be1a5c34a83c10e2a325464d85f723aa325a38ac0ed00d64afc0ec808f1e6245ac06386f70fbe1cbc1368247040e3a52383c0c30d2e36dc6c48db307821bee3568c9a8a4f1a6434e83df257e076404780c30d2e366474d8e631a5a3bb4035827b1dd2149c02780f30df61c9a380c06b04911bee0358e6301321a5406c82911dc23b6410280ef2569149e03581d9011e1a5c6e780e1018e1bdc3ef877d07c203648f443e181321a7434d869523560a3213dd2bf03b2023c34b865f0ca61ab469a8c9b06ce062451b81e70a4e031c37d87a680231a6434e818107be059495f81d9011e196c329869b04f618dc8f585a10e020e341f087370dea1fbc38a873900220a042de8e77078218a461347019d9a397c76183c108c7189c65f427b8d2e1a543808b43188d05960c0816505ca196c32986990d361a5431d846282cb060413d8ebf0e0e06cc398838d1d5201ac76e92bf03b2023c78f81650fde1bd478e81a381e211ec0634165811e1c5439c8165052645b40d18dfe8e0f3afc1c68edd0d3a1a641ef8e6d07821c1a393c5370a761b262a6806f0d911c1e34b8c2087671be4063427b830209ec1d987070e621c9c74b470787663a5c1c681811d361a7434b869907be396c1e08c208767))))) (q (q (q (ReplayFast.packedGroup 6 0x15442ba4a37871a07640d4499f8bd21aaa4c9c5630bb5253e1f1840e928b182406d472183d6028490e8720926b0fac20349098e02005420847c5891e1f1247ac2eb226523362ae85da8feb47b420a47f18ac616723f7c5df0bb51fb691f81ea8fcf0c8c1c847df880e17b423742b5819a0ee2159c2b505661aaa3eec4c302951f6e3b0919c8faf00c412143bb87060eea3eac4cd02b51f4e2ed855d0ad6090a3e7c21704851f3603e82790df51f2e91e807c8f9319b433483888f8b0bac30e47bf8b1e1e2c90342bb87c6104215bc2bb0d520ada3ded2470f211eee2f186aa8f6b163c20a47af87fe17b48a4857a8df31bec88a86f88f5b46bc37c47ab877e0ed23d4c74507890fae1f583e90ccd1e9e0ed87608f370d243cbc05d02711e4e36f921d01411e2e8f684108013024c004478780d6461a3c2c06b12891df604992ae8da701b4369477983a2467a3bbc09113251dd61649172889f024c227476d85a6498a240c4812309068e0e881a28ed70744944476983a247723b1c479255901f6033807c80f3019c03c407b80ce01ea123c06b048d09f6048827c834b023c0d241a9811e06a2209c06d082510460368410813f023404f440f80da103a20bc06d082d10560368414834f023c0d3424b80d6092a126c06b0499052e034814a828b01a40a2414980d205220a1c06902851136049844c88a3024c22840a1811a0282052c08d0149114e049845283d319a40f4427b830a09ea387c7e70e1d1cfe3f8873e802f1f7c00b47618fda49e23afc7ed0f911d4e3f687848e8b1ddc3ba47438eee1da239dc7770ebd1ce63bb87448e231ddc38847378f5e1e6a399c7d30f891cc63e987b48d971fd4365472f8fea1efa395c76d0f791ca63b687ac8e4f1db43c947258f561f3a38dc7ab0f751c4e3e687a68e0f1f3439243298fde0ca2363c7ef0d8d1c163f787288c8f1f7432346fd8fb6191a365c7d50c8d0ca63a98328802f1b2c00b46c78d8e005a188c0e700ce0c4237dc06b0f2d1be6083806923751bde04c91448deb02648a342a981320aa22bec66b0af90d2e336834a8baf1a542eb425b80e6096a148c09905210a2604c828885170264145428d81320a32379c09922350a3e04c828e8a331a5c28c45db8d2a176a28dc6970a35147634b851c8a2f1a5c28b415b80e2056a0aec07102b9022603780888173025405c415980e205620abc07102ad15ee335857a8b0719ac2c1457f8cd615fa2c0c66b0b01176634a85d88bbb1a542ee45d58d2a17520d6c0970359029e22480a6828f02640a346ef8cfa455a375c055225d1b86039910c8da3030c6d946c5818636ba34cc0c31b551a4e0618da68b7f030c6d1453581863662293c0c31b21118e0618d888897030c6c143e1818636121d8c0c31b390e3e2f686aa82ab01c40aa431195ee01e20aac18502a90bee2b48036850301c40aa42758eb6093e3e9874284931aec31d420580e2060c0aa41e989f619fc34941b5859203b41e082f68367476439c41af8a7e07fa0c0c5370a72129428e40c78eda1e2a053d1b50021028e3f687128023028c00891e10186029c6d38ef31dba38b4133826d257e01a47548e8d040e091c39987ab0dde031c8c98dd7024f0234071829b008a027a063c0110146029c0618da704ce3aa41368e8d040e3bcc95f91e11c5a01a4123872b0fda1d1c32f865306ce3b740d081270d3a1a641ef8e6d01da0f045ce82f704ee0a4c6b48ebe814f478434e865f0ca61a6c063826704da0d9c0d99193161a0b040da8d69014e370c34b8ae0814f06bc0c080931d3637cc6e78e831d72012414c8207048e1ccc3d586ef014d06ce8f08181034206cc17d8e9f1cca3b4474381d101da459410382c7012606840938101021a37dc02481e9230e092422581b083d3163c77841b38d321a741ef91e10cbe194c1b38d348363005c3688732818f030c6ce8d9903620b2406341b181262c340da919323c2030c6cc8d83248235ec6bf82c900d2077402181b1013e1bac3f786f50e6e36aa0d8c0c305260a5c6b48d94818f47840618d99244e360c6c481dd0782495c6bf810302c2030c8f08d8300d2024c34b81e90e461c943ef87cd0e0a1be40a280c7097a11d4240853b1b65068e08181610285028e13180110146464c0d941478d2a2332051c0c3028e004413780a2830301a40358e18814706840938097018636446d38d8900d60b4c04981d3030236dc24185bd1b2a35a45888c6b052636346bd80e1008a028a0c0c09300d6030c34a82df1b5609d423b80c70dee1f7c3978181049e081410582911b290606061858f1b45004606180110302099c6c241818022030c0c0801104ce06c41c681a300222c7c12f80c31b321a7434b869b1b1a0ae4188427b80e60d5c0aa41b180222c7c06182671b29068e13180108303099c6ce4165a3420a02008c6990d3606040088e471c9a391495f809302ca068c727847701e206c472a86370c4e395471f806b0186361432d865304da38f42cc82070b1a35b48c383b118d106c672286971c9e03c423b8e3f00d6391c95f848f0a6e14ec29f84bd1ca2392c1f2842325d2103c17292ef041639020d1c1650022393404981811ca649c472387cb1c7e01ac95f8e450186361472780f103461bcc3f6878d0df6391c3e58e4500d6394c0d186f30fda1d1c07883bf0c52) (ReplayFast.packedGroup 6 0x22148ac8846a0873d7c0b08f4aa05f009400c8347027107fe0658203073607fa80ad015216e162c85f50158b1e1634883500f878640263a287fe910f0e844434ffd8b1e3d227f8c75706713cc60b3816d20213ca67908406906f20dc4024f25904e206c205881c9e4301cc78fc55b0b393c7616387868da71b4c380441d87c6107420747cb85aa1c02079c4950f961e42027c04f01e6022278cc6110ac6165a78ac2e725d93c3606780cd0c3d144e28991629e130fbc3334639819603241f3805f006d18d631a86a10c713c1e0ee814a9e0b11542984f0389ea151277fc4a50c7e18f428c8517034211241c98e650b813bee0d084490a353be6056846e9def1cbc3aa4ef388921702778ca6b024626ca41bc123106d3bb603881570056036a774c6870ccd1e6635f913e86770fdc19d84bb0c8219142ba8e9706710cee3cc879d0e621cec19d4ee5894a1372770c5c123121aba154c55d119a0aa42ea4edd88ba11c276cc55b0af53b4634384d29d9b17d42aa85c088070e842f880b705790fee1fd8403006d3b2604d80991325249e49387b695e72bcc03e47df81360254017801b0fbe11b2763c0d301a2026c04c86550cfa3ac2761c09b012e146a75fc2cd0ec13af604d80950bc611ba75dc5e70d553ae618c863a9d6b16bc4224eb18bb617742ef861c9d5b17cc3584ea98c0e18ca752c23b0af93a7e3ab82449d3717a49624e978e621d6a74ac237056d3a3604a8097039539ae1cd8095012e39aa743c68309b13a0e069809b012e397c29c851a917b20f41cd8e4f03ee22f273dc31d24d939de14c82951ff939ce3f1875724d939c67f88297213939b6068809b077a0042735c1f7039139963998766995311fc6544e638056057445a8e5f8136025c72dc4a50a39394e33691589ca3025404b81f10391393e04a80970391392638787f89c8f27140a1421b843608743334e458a7e14e271ec591082938ee16981e123e938e633b86b088cb119435542a585b20a9471ac213051138c61eb83cd21a538b61e287738ee21dcc3ab86cf221d014e02980889c531aec710c5e90c6538762d985af19d133862d485ad0b4a33823f9c7f30fc12c362a98574930b19fc4c2416b961a05ac0b1817120f216f4833416b9c3a05ac80485bd2029387681785bd208d38667f2816b1f99384e07a8fe29c1f11e42138c970829382e0eb81070351261627b8984928f01144a34e07807602824cac995013d380e2f6857a9bdb178c2eb4dbd879a0ed26b9c0cd076934c603492f6933f018401b490f84120a6448749858d72453a4bfc6850ccd25a606780cd0c3506ce16282f70366243a13ec2c504120a5413e495b890e162c20849478536027c8ed82f8921b044c0ae42e385c60ed2476c31d0ee5232613b85f72195221e05b81cc90bf129428c413b821a06b209bc13b003a04da424c5f70d610df6424894711922614334869711da0df44ad86aa86fb267c4bf808d01220df44b485ef1b7a217c3e38739053e23244c282f3070a24321bec5f110be34c44cf897f1192261404680910f8e1ce41508ded044624341be8886933f23b434b88c9130a25e633486b7133d23b60478093011a024435483a1073e217c44388ed06460e5c3b3824f0e660a84110822312d235cc2be89790a9e171a154c2e5055137fe2ef86aa92b71ae44ad4dfd8d6e1aaa19dc33b1bef190c2ba4d8d8bce18ea49cd14f0caa15f2493c73b066d2326493897912b6251c464898909c624e24c4c45d184d23264c488c90fc64552493c92712d216bc4bf85e91a5a1f1c39c808d0122256c35d863b05da0c3c6c64927924e1f8c464c7fd119137ce1f98fc89bdf0ea41ca4ded811a02446bd4dbd9312024c04885e70bc236f44bf4de782a2378e34384dc9bbf1af418c86329bb703f46ead1350a89374635d86aa9b331aec2a649279b32374427689269ba3366426f8dcf87fe10fa464c8c911d9371e22e851c9b8707c42a34dbf8eca0c741224dbd92f236de2fb85c49b6702bc2374daf8aba1752464c989011e02441cb8395064623241d4888706d224326d5c45d0a2d369e2b080369b471aa435186309b3b021c2234d99a2aa26221c7c66b071d365635e86aa9b2315842af80369b1b0a7c42f43038606488a6c4cd7f0a95361633a868b1b071e8c1e24d7f83ea036a6bdc2f3053d35ce2ae857c9ad30c8c1cb4d318bc617b44bc89691a5b024c0488d258aa6171a67dc06b0f0247c48c691f5001a1c0265fd22b25c932de65f81d7196d32fe65f904903be41f265fc1dd03b207848254cb783b607648354ca987ca10b464dc411192f3b1c03e4c9580d2130c240913d029531de2b185d498d73b1c03d4c6982260812298c53118c7129428b4c5b822606b2626c5f108e131162b1861a9883188c8e44c398a06151a615c11903590c461e081d30621309e252852b0a2d23362f088cc881306b4204811b0a2d309605b81c8984300fc03e4b438c3a1fc430d42fb8ad60bea316c62d063d2c36586816302e241d2586d00f02d6410a158c2b116192c46354846e961b17a418f4b078f06103a581c43900f92bde04882cf1815059604882cf071a0592579c2790e010f7608186fb222a050a1eac3dd07aa1aaa578c279048d1fd63fa824a87a30f443554ae98e4e126a317c5e90c5e1aaa551c5e30bb52a7e2ae857a94bf)) (q (ReplayFast.packedGroup 6 0x18b487e42b181aa032c158462d8196066c86981fd0a8617360e186aa87a7106482383d2893307fc24c8439212513a621c9070893312640ff80c300e241c40e880e7007a1fb224cc43903fd0f4e2198f0083ff01bc0388f5b01860f4c0ff8f7103a2040c0b0814523ae1c8c7de849381de07aa21ac0e1014107fe03784351f7e01c47ad810309d23ef4869806f00e23d6c1e68fa703ba01cc7c283d71f3e0b1c24c80f103fe48d43b6808d1ed206dc79d41ff833607fc0378da10b7e124c4af85e91b2914262f4857c89d301bc21a8fbf033601c47ad853f1f82077c2844499833601cc0378f8500e23d6c0658025035e07f47e083d7079a3e7c7d38fbd01e211ec3b6906c886b01bc21a8fbc87a701bc7de83d3086a3efa1e9c06f1f7a13a406180711eb636842df849902be05840a08f710a8614fc7e0847b07a61aac2f8847b00e601bc7c280d501961ba42e682c705a60b547cf8e310c5a3f0a2e6c5cd00e601bc7c280d500ca009c8fa92470df60a247c945cd81aa01bc013809101263e4c7dd85cd05151ba606a80cb00de03c47cf85e907ae0c7a1e9c07300de3e1406a80cb00ca009c1e981fd03860e8479d8289011a03949258f928a1301bc7de853f1f8211ec2a180731f0a36842df841901aa032c032802707b2424435583d303fa070c1d08f3b0512023402180e501423e4c75f86e8893301bc7de84e9097a01cc7c280711eb6106406a80cb00ca00a400c80270a12200465d85430a7e3f040ef847b0df21a3c1ec8f47080e0f4c79081fd104e070c1d085ab1e760a240728f93059a126237cc07300de3e140388f5b1b4216fc06a80cb004e20c484b86ab07a607f41d081b905123da437c8f92a12f16d42f4882a9e8f01bc6d085bf0832143435c909707b11426061806f0336142265dc0c300de14267de8f7101de01c47ad81d1197601bc0388f5b00ca068a274c4e9070e01bc2848fbf097a4432284c4e720ea258a274c419097a01bc27485091f7d15fe8b3857e87b301bc1ec857f8afe3eca1ecc06f22cd030e8b583d900de030c7d9806f0aff10bc7de40c387b245ac03780c3083e3d1a061d17107b241bc061851f0832009400c819502720d242c783810a1a44a42bf914522f301cc8bac6830b39459e21291669263147c038806f0cba194c34b844b09ba130c498517380de009400c866d1afa065409c5171a2d60f64039806f1f0a107c7c1516b886645aa3f6c1670fda01e26cacdd11b2945ae21683d9225710e487a46d58bce3b621ecd06f0186147c20c8029004a00641ec9091032a101c09c83490daa15f283bc25309751b560ca865b225241dc348850c87b31b54895842d22d50f461ec83d0a2d701bc7a546d5884a44aa24cc6d5093144ae037912b22d545660dc81fca283081c123512b80de16fc83780c30a3e10640148025003242440ca840720ee04e434883490a1a15f4894c0710cc2195426e479d8f3a1cec19e510f8cea1a2a87cc1df0e1134c607482c70ec234c436e800300f143de06b80d500524b9c8cc8010a0df41bc854c42d21f941e62f8831e818741e421680c2a147082c3c35097a1221aaa061c0c321fa41e284ac2cd240d423e0ee8708a0f3030c837c06f085141b60d68f688a6b17ac35543b5876a3e9a053c06f014e14d2823c029003219ac20340c38186411c83c906f20d941de8489140814f035c037802925ce029c349506f883201bc212841f1f6e1a647e590910a7a06548a0506d8186411c83c841900de00a400c85bf1f7a3f040ca853d085e43dc7d940c3a08e41e40618421086201c4012801921fe41c40ca853f0272424c1a480e702ce074488790a6818741e40ca9079208e425429f853d211e41dc07380c3083201c40128019205e04e433683490d564244837842720da425c851506f81ce01c483790a5212f07448875091805200642f68406a11f030c20c8029003244a48478427212142560618419005200648549095084e425c87c9129832a43de8948406a12f150c84b50958052006487b9095080e06542a191298bda4502854d07700e2009400c80e7085a41cc0ca81d102720d24854910f8fda477a83bc0c3083201c401480250032057c8878407027204d433585ed22b2150c29e909702ce41cc2139076a12f425c2139094a21f01c4887842721ee41b429f912aa21f43e4837853f02ce4242823d04720ea258c20c910f0a0d411e0378429085a411a887c5ad2251411e83a896320f21064276910f20ea258c82385ad12b143f621c90fca0f341e4037916b9e9210e48205079885a41e2894c5b312b244a44a9420f841e0834365507980de41e47a55145a28a260a8b3c41f1f6d451e2ad857ca28b16b42d98966a287198432a84d8a283009400c81391ca604d2881c2d30e11411e06b91030a721a0c82350fd887643f2899c5ad104d365686981ff1b29167e3ab833c8b37167c32a859aa1a7032c869512fa0ea141a895c167211d44a63418f20a23b19c4357511b88ba175288ac5f1016e11ca887c1950a1d443620c8506a1a7066c10150bfa566113284ec3a922bd41f61f2844ca0f301bc2128f48a0eb0ddc45c4c9b802a001464d506b80e201bc2128f5aa0cf01bc2128f70a097179c2bd5049a4020be2823c0d700e214e4823853689d3208449984e9124131162ce8c450b3d411e25284d8908f) (q (ReplayFast.packedGroup 6 0x41be2f3906ea39717ec8c391891c7147262f391929d731af475c51c78b82462488e51c38c6a166c1328444a3370bb48cd51c18246167a716c1e31c5946fe26f8444a37b19243268596a3772d4c8a8433b89de0cea8dac71b0f0146b6134863aa3570c6c31d4da78b0615f42028da69d2f3a5c19e4b5396a618ea657ccaf0c7513fe27f867f229d46a62ad91a38d0a45ea8d0c1231359467e3d98757067a0cdc25c8df6a33b1a2c3f187b30eae2c3425c833ca337078c1e44529863614a28ccc50122ad465e2f986369e130bb431a43ed87da3c228c9c6b70c6146462718cfca31f088c19e51878aaa17ec2e05185891a036a8bfc3130c7545ee12b859ca2e30c3c31d516b8d06165a8b3c43f00aa11128a8c48d0c3d1ea63d487fea28b010c4905133848a2e9a766c3991d99167e2cf868aa25f16bc2d98b60a25716bc2d88cf0a21b010c49549058086241287ec03100660a4406c92e4a1f300cc0108138a1ef00c48b150d98cd21ae435550d3894e00da867cb1b0d1542a635d8544a14f0c3c1605097823e06840e543ef87de4b92847c68309a541e68a887e6a0df0fbc1f3857aa0db0874109857ca0d712a401b50678cc219542695047a2a61ac276cc3ff1db1400e246861a9f97156c7e2c67d0b2d3f0618e833c99d317dc2fd8ce89f7f17dc2fd8b8a8b3f167c3f14f978952199a7afc4a902a6378a7a3c8ed07913cfe0788bec9bfb19a46fe4f298d76152a792c6490d5535a66b4915124d91fce3f9868a9e430ea462f4ecd86160b02394c72919dd39de28085449ce3100423947fb8e661fec358423f880a08fc2c04e5587fe1102726c5f91c7126c609189b09c970ea49174875808621d2720c2370b0538fe11b857c9c7b021c0cf4e3b84320b841484e1d861a0b02707c8610d6133863998ecc992b0b9430d40f381d603ca57bc1d915ed05960ec8164988339dc7384b1f80d638ea498c0eb1c1d1dde0ef8c948eeb121c62044c98cea1322154c6a905511b462438e3c8d27169470e45278bd218ea240c2cf0eed113e0768774889711fc22743e180da12021edc54307b5068e03481a2814f023c0498e4d1c9602447208b1f1c7e4a7472a865b0ca63382014c0270d2a0354148802522ca4704038806f08960f8408385bf00521a5c06b92e50d2611fc05380730a4e0b1c49886d10a7612f40eb80112332489c91a4daf8bc236ba379c2e10de53afe13786349c6316443694d95811e02446b44ceb891e0b9406d4ce18b2216841be4cbb84460a8214fc29f0bd2224c2f8885705e621cc1c288990bda16bc440488d9a5a223214fc08d012232ec44985eb0bbe179c42b888d110234b43e38739053d32ee04980910bc6223465d8db7113d32ee3e38739011a024414f85f110ad326e00e8033080d3166331859c92bf15742f0857c908f03a4369480782da00f418846d399361b4a400c5af0b523162264c4e3093e13223f6c67b0cea19e46b7454781fa151a3e5c5b10b5616d46ab476d8e5233b42fa8cf28e5317e42fb8ce68e4728842d48a1a885342a421446f98b4616c42d78cea8def338c6708cdc8a27046c28946ed840e18b616982468c2f159c01b461584321bda29ac48b0a2a14da231c11324a10f762f1856908b617521ecc3a10d7614d2158c61501b2185a0ffc05b017105162c887ca808701c4021806f056241ac7af404383fe10b402140c38c9e192426e404387b20f7420c804320de07fc06181450c5a058c23146db8a324b92231c463208e01bc0148019080e424437686db0ab63c848bc868f0a191bb6348850f0a863dca231c06f21ee118a36dc07300de1b6c2c78f888db7048c423462da0de18b43478419008607fc0148019080e3c8479284f7104118b602184190052006441884070c5a3c84899462d808620c420c906f0a1a1a0c899414581860584021906f03fe106401480191042051434784f71e523c920a2c0c302c2010c20c81d120de040c0ff8029003220c4203850d097a051438587290db618b424285248db719bc3398f21104d18b6021906f0186058441884df03fe01cc34587e1222620d435785f30b36162c41344358db61aba1eec42503fd0f6e1ed90d2808707fc061906f056218b402184250336057c03784350832066c0af810300e601bc7e28f891ee63cfc23f83e503a21be47d183dd028a1c2c3c1858f082d0f7603786ed097a130c7e5912f033601bc7b981d100e63e24823815f01aa009c29e90910d560abc14483dd1f2d1be60e8806f1f8a11fc04980731f12057c081806501da0b1c8e74043a0de18b4158819b02be030c03784670df2010c21ac4351ee5010e0618043056241bc0cd815f01ca419c0e887208df30ac40ff806f084a3cfa376c0d524aa0042316c2b107b112be25786668933195c3328366886b010c08181d1086a1bb48eb8142856310b40ffc2b121fa07fa158c0c303fe0ac424c44e9840e0b1c91486ed248e091a158c2b100e613a40b1862d079a434c29f8439216a436487f82c701d243e2316c4e900e610e485a90d921ce0b1c074908e89d301c427443d385e60f22158c62d07a60ac2316c3d70c591ba6219912a8c5b035406585e920f10ac687e82b107ae01bc2df80d5019601c4013819b21a607f42a186ab07420a24134843920e2429c80190cf02c60a6440342b187ae01bc2df82b107a6) (ReplayFast.packedGroup 6 0x4d2c2f391d507fa00dc09492d5095a06ac939851ca5ab179c2be92d50a0e330c1ba822104da10a45eb8c2d985a347296ad34b0bce47541fe857d1d724d3c1ba92d5006d4d468fd90cea5ab0884134826d08de18d42f992d5029e12a409481b70336047432c84d8a5ab053c09481c7033e068426f8bf32612326496a8c57245e2dea9a7c083269b09a4837534b8bce101490f40838bce15742bd857d25fe119c22b934901060dd499f40838136036c964831b01054d26183860b0c693ae62f38eb8a68f119c99c818f085149462148089009e49429a2c16d02c23d5a3d4c3a90f514c269848bb6a54b19c495253438b2a199a9a0c3a913b914c629880daa67f010c4564b59a2aa1f8c5178b590eae48c2041c08301fd4cf69078bfc8ac31584118857ca677181c3078290a67307340e4810d0f2d4af602f8138a47f1a1c91f47ed8fda4af299bcf0d0c6d4c9e1cf81cd039204ac99350478752411c936533584ee37ba14ec27705394cce295885ea663147c3594ef79dee170a997c4f90a561522996c6070bad4cae14a87e6a65317cc28f86b49f2f1a0c7cb5327812e00da992c55d0bce181c2eb90f78de6166a860c12d00c542661d48c569ff343dc1444c41988243047fc829b2131404e04d9012a6471a8c319506fa0de47349724ed18d2e3b42990c3a915b14c7e1d483929da34bd47684b49873e04ac0d581ca95af2d245c78b9515ae155413b85c6a57f195c2ce4ee983564afa768c4a51dd1379e6f38ed0a63b0b6416f85d6a6370b6414452e184ee0e423d4c7a925c14c66030857aa4af044c140481b9e9a206a82acb6b238228ba80ec1c924ae0732809c3e7006d30be2768c2e9eeb0bac1de4f4d9ec240747a6816720253d867ba8f6102da41527bac16102c63dd2981d30315a94b9e97380108eb31d6419b52a58fda4a9298bc2eb0c3d4c5626f84db19854c4e1d483c4a5ff15742f38daf0bb6084c97f445988b211aa987c277258d30b68aa8b591ce630b2986d2d517854c2e1d48b9ea61319c434587e122264baa983cc79075230b2982c1170ccd4c0e5a3827717254c063438f96a5ff176c3058288a5fb15f4331855f0ac20d2c97dc12b006d4bc6978848f035614da97cc32b065a00da97ac32f25e94bde1a78666a5674acc90a52f5866200da88bc671222d4bc62478180a5df1abc35a867718ce0ea465944358ce210d2698c06b1a614bb60d5851ca5770ea4359886107294ad695d92b4a5d74b8c35852e9a2c6072a96dd2db1aa54b8e1d48ba4a5c338e469452df816e11ba6f3c50f1bce141a707c3a91c1e0e5296ecca309da31e296dc4ed19b54b6696a86b0a5af0ea41c852d587522eba969c3a90722218435a52d1821e044433352cda5960722941c67125054b2e0678202a59307bc06d52c7a4da0ea483c52c38406071271fc55d0bca38fa0b2c20b02c94b061d48e4ca57f12b428c52bd8ce6344a95dc4e309e2281295cc1f11871138627084ef09ca332295bca5509ca345295acc8b09ca283a65fccbf08dd4ace27684f113814ac627684f1143928b6015928a9387138c27889c289c328842708a2ca55f2c0427289caa55b0a0426c4d178ce219d468b52a98ce2306a953c5a50b5e2e2a952c6771a214a8e58c822317194a7e23481caa53b2e5c2d88b62a537154c2e052978b4e35aa8b4c1e322d112d633a84b4a52b1a142cc528f8a063662946c4f50a994a2e00d81391d194a265908223172d0a8639f82a0a50f14046cc51998d024662942c0870a06111a941c67917c532fe2458cbea503047c25d527da0121ac293dc67d24f31ae4280914ea4ef1ae4280854ca4eb033c29d527388ce072a938c6830cce185e2b28616a457159c915526f89c6341213fc27f098d1fce33887f2a4d717a475c4927924e2c32934c22d047200da933c68504ae49962b2859ca4c717a4239519d84720d2a25ad19d096a12dc8e95261863618d292fc4f109c6289292ec26d06951c4e1d987130a490cee091833aa4b702cc0e647d78342071a02ec05d0fad462692a91890d69455e110834a89f719fc27d9156965719e459547fb8ff649562a985c2a3c7088c8f182a0a4a303e40e6524d91da0ce20c2c17f030a071a1f6c48d07da4b92925c63b249309ac2205245838e0724921c057027149060678538a22f445c3454159822e056291fc4a70ccd09060988241069548ee02d81caa46f0fec2bd52338cae1472918c1230679479e28f91e6a45709442ce52298d0a1672913c5e7228d488e2f38582a4430154138497f8cd6156c4bf521f847a160a90ad215147d486e27684f1142d48661ff857aa42f15542fd85c2a42b13bc66c521196f613b45ac520f89da2f2a905ccd91aa635346818d47081617ec882520788aa11aa902c48b0a7147f6021881a998747f427184ed198547f666c84e11a0547ee3388673182147de2aa85f50b85393e5c885b516bd13ce06482031c9d139e27384eb09e6330a273ca1709ce28928f7c675176947ae0e381cb01ea080a8f4c67122b5479e2fb911ca3cb179c6fe500fa01e1ac276cc5ed1db1478e7e08740a3c317dc2e0863d0d610f1e0f183c69ab749642204cdf9ab616bc2da8cde9ab7356c2d98ceea3bb0a0426e51db84ca166a8ecc5f30b36099431a51d58ac208bc2be51d39d2e2c328e8c2510ace087a8e6c48d0c69)))) (q (q (ReplayFast.packedGroup 6 0x86c14442f7a4020bda959c58f0da54ac61f2847f0821402e01d807a9e87402c9a28f428367082414a81b2a55f00d4019833307d54a461d085e521b149ce0898156a4a3014409c524d81f2080a90cccfb0822484600780150f0d482e2f38ddea0eb178483a52078d5218ea7f8c1231fe14126074904900f9473e0308242945f021c5174e499c921aca4e3c4f1138d270e4e192aea35b095c342918b8ac616628a9c0612025211e1638846a2a303c4967514580ce4a42898c0f105f2125c3938750883b11e4260841ca14f11fc1f2840ea13304140e781a4843b0a34144821d0ba91f760ef87dc992b174c64a500b82da059c80550758aba175a4b1c9630ee141be1218270a0ab03a403e4f618cea45727a3c3a51ba9334e2f98cd29dbb454c1224ed18752228275cc68907113a961d287f292c71ff44acc3230725172e06b80d50b961862262c49f098924863fe839090ff41d44b1887f124225624b2c39f069524ce037844490ff21fc499907512c601c48bc91292286147c26f89649c4b15742f0921892a70c8c365487fa0ea21fc25e8e250a152486021892100de169472a895291d300fc079487f9c4a21fc1b588b890ff01c4037907512c620842758ea51ec219d443f915b064623a2752c0cb04060dbc45c4e2586ea22e26eac07300e21a14914866306cd334e039859a92cb01cc2cd85f3086a2592665c2e50ddb086c14841b1840e06c43764caf8bbe4cb2120c39f0481324e35f918a847f17c411f4c798bc63b722b0c5ef0ac113a606f84e8985f01a48e7478b8b221e2c0a24b599e8e0912517c4fd0889285e2bd91d507f525061ce86aa91c70b7c988481ba49a4c4a29accaf0c6106162ad8ea481071bcc2d040538cd6179c029839f047615f41bd837f0cb6198c6e8824109e6451497e40538bce014c1d080b7046e429a029c5e700a61aec75c863b0c620bb42f98185010624148868043125e238c33883078752403a0c2c5e70d762d4c31886d50af611ac2ae91508107179c0298e9b0d7618ec18d808316a63ae49a591d507fa00dc0c2850d01b614bc7af8388830b179c35d863b063607c489a8f2881071aec6ea405381063ae49a5850f00a600940378071019604e4101910d0086486c40d405381063ae49a585e723aa014c2bd86610abe061418383ef006e3ba4903853887df025c04d851c860f143c72f9143185e00da0c2c5e700a611ac2f3857b0aba2502029c0830a1e3ae49a585e723aa0ff40c280530cc215742bb8389060e3ba40d5851d08aa14e41f6c15322850c1e1c486550cc2061428783ed19860c1c1f7850f08de013c2148cca87df119c1f792d525990c1e32a86630226043429a8a1706ce0ad41dc8089060e09c250bc26708de10a40db8f4d142d14d623383ef25aa4b2c0e643ed8712054c26c40538106014c2f391d526963ae41fe8185095a06ac28e84551dd200ac33583891da214e2029c5e70afa08840418eb9145e2d642f391d507da4d2c75c808307fa06143358053022e042c08a838923d61a741ad866680a70ff429a85e723aa28bc1f6857d26963ae4041818500560e2497a80530cae44c41aa826907720bac99191ea86ab097c1b340538bce15f4287866b18f20ad402986c506a931e62f3857d0cd609a483780110cce19bc11090551a3914d62f391d526963ae404183fd030a143c29a8c2f82a60e2229ac4a90a6928be1f685e70afa47549a58eb901060ff40c2802b0cd61a5497f8457269228bc661933d185b4bd49804a2f8bce47549a58eb907fa06143358a2f022e0454333835b071128be2f391d51d72143c1fe934b030a28bc233857d00560e2497a8c2d226246b40e54c2d80560474110850f01b60c6c31d86a3268e30b468f4a2f805612a429a810b23d6036c35191aa87db179c2be822101063ae41f68a2f16b3484496e92db242a4acc958930f185d28be2f391d507da4d2c75c808307fa061408681130a1e28bc8d18388945f179c2be8a2f16b10d561aa866696b309a431a4a2f9e1a014c10187a99e9a28ba29ac4d90d0e0e221f6c5e723aa4d2c75c808307fa061408681130afa0884015850f264a4bfc23384570a6a4d2498a828901b6175c18d85f30c761a8c92881cd03c6334c5ac8c990f5230da0c2c037257a025c04a80c92585020e8a2934b0bce47540c2857b0cc2196c331855f01060fb401b9139012e026c0c08ec28107061404185e708d6179c4a0d34d0b0506169a585e723aa0ff493986610cc606141f69013006e025c28e43ed82523ba40d5811d0a3a053c22a8538830b2504939857707fa179c6d381850caa198426f8cc3029e13620c2c5e724e615dc1fe8da70252156c33186611d720fb408e814d030a368c2f98d1f1a3a47ec8aa91170fc24c1c2d6911325d6324a1f6c5e724e615dc1fe8da70ab61954331865b0cc2020c75c81a102260fb423781b706ea04a463c8507033e3afc2f98d1f2612347263ccc7905da18d497884dc98f331e468f8ca3161e42649a783c298f347ec34587eb0e8a2fcc5db8e2507850fb6089812907fa020c75c866b08ce41bc89b92d507da0bb426e81cd0a0e078c1ba8c7926a2482a63cc50718f209bc21452738bce4b149395353860e183c31a534f8ee21ff46258def04ee3532939c5e70afa49cc8d6c6a3235906f60de846ea5ab4b942468da2a4e7) (ReplayFast.packedGroup 6 0x207c06880d30c3e026c04c816b119d1a3606482030a021f7a29bc42d0dd111361bb883c86e717b49624181889a0ddc0c08373034e14dc9ba80d301a226444c388670d1a240413b861f1202246c0688099134e0ee42fd83a921951a361b7844c86e714dc226818126ea034c06880990d1a0dcc18c830b1322261c4808619133a219c13b85f51f364344132858f21551a3642e8181089a0ddc29b8789061e219c4c393751322026412e826b0d1a22ae13b890090bb060422683770a6e1e242f3857d07df19841f7478986ee261c06880c9063e26742f782370b56160c1ff892c8a6f11348d48180889b060429b844d117a156c98a80d101920c7c13492268d1b3e4c2c78f7e889b060429b826f26ea034c068861f0f1211347dd45378a6e1a32240c48110ba3cd414a8f3890bb0a5c14c8f788d1b236c0c0868d10ba232c3c4c0d103024dd4069861f005a096c3c48fc290bb4dd406980d11f96186c2f38858889b06049ba844d12f61e262c7878890b3156c33e859d04be451a3bdc5ed228d1a3646d88ab114a1dec2f6868c8ef74dd406980d1012a026435086a30d721adc15e861b1f96237c1d4877b11f221723bdc09910b226043bd898a91f30ea404c88c912b922ae45e88aa918b099c2ce468d8192006c1c3826d011224e421e8582834f025404c8e948303069c462818111b514de06883bc89b7196462c4181870e0e040c0802b04de0e1441e9251012a025c0e2924d04921aa474644af9fa615cc7ee43e18136025c91941818136025c0c0865707c2147429b43e18302032400d868d070e22f41c080891cee19f4015924d24a2232c46a8095012e07142d1884483030604064801b033a022421e809b012a11b20c0c0d10cd239b4069809b005e00ac04c802d012e453c1c082671cc61a8435c83e1168606042ec851b09b60ccc2b684ae918b0ddc4ba8e9b133a168c4c3868504ae0f823bdc5fb21950ed61b7891a834f1dec0d383b506ee261a1dac77b034e0ed42c588c50b460ddc4ce926b134e240406980d1012e0ee448d83a91f62187c2de86611b8e2532462c37712e91dee0d383b50ef61e26068802d04b6026404b8f7f1ece0ef47c0838d114916f606980d101360264758444d81a200b412d80d3013216ec30f844d0b7a1dee2c788ca8b7b3dfc2de8f8c889b0344016825b013642cc46543e181a6034462241a787c2069c06883bd06ee25321f0c1a701a2026c04b851d0cae19842ce82570779069e1da809b0132025c46283771cc63cdc47c8cb707c23d3c7aa8f631eba12141f2844d071a1e2438c81a68a6f034c29b89850a750f861bb8e631e6e161404c809707c23db47cc838d121e1dec8d88e0a921f026c7e383e508fe00bc00d84110832107c2038fb887c307742c2809b005e006c04c8097090a130c1f08f6b1f2a0e34167890f082e10541f18419080e3ed2487c09b01323e5404a8f3d090a01b4045877b23e248248fa890f01c63df41348fa087c316141f04f378b0a026c7d488f91eb20f847d748f981360254017801b11f249ec203846c91f3026c069802f25ce025c0c043e187ca11fc85f83e0918b16141da80d301a2032404d8099134e236c342890104ae218c1ba92291236198c1d483671f523e447c08eed08fe0f9484a84bd23d9218e1b788bc90b3218c4c5827711f1120679b8f7705363e3a1dac8c5076a12041f7c3ef1299120606886570cc216748b780971ed202647c98fa7071a24021dac38507020ddc42c8585012e3da404c8f9301a2006c0168f8504164254396920909023dec12182930769120604c8f930416025c7b480951e76034414c83b589020ed242cc37701323e4c04a826304be3e7c15b8f7b052a2162462d37d26fe3a6c9c0837711894e062d1837711a94dfe4ba85a31d3626727e1cfc30b1a3e129bec98706ee232a7ddd37501323e4c04d8fbb1f8616f44c88fcb12f5369e2f68da6a2e31a8c3549170a6f700d401983329bfb17ac6fe5379835a14729bbc4550a5a145a9bac099013623329b9c39d04660ae293ec3a924fa4c4a992c6690cda4c945cb53718d3e1a9431d536f8b4a292a5bfd2a716fe16a45c1536d8cda203409188688a671454299536b81d603a476f424b840e092a9b4c30f0a4d4d869b081f50a5d4d9e8cb86ae8a5f1a7c29780daa3db47b420b5365840e4d8e1638700824f049c6ec534d88f603ca996c69f0d4a4d34324864f26593c0e34f86a5226914be2978f02a6c31a7c2a64ddb89be19ac278935d1bb64d44520935f8b52290a9aec4f126b2169451c535b93b6088c522535989e228ea9abc12314e54d462d785a526a14d562788a3ca6a313c4525534f850200c412d534d8c92193c03884d89bb71a7c3528ddaa68f238c3184ddb8492376c6cc534589e2289a996d13509a54c960918a54872f0c8c13b8396a64704ec28e5315846e17bc2be4c2d985a00da471c48f11c54c262f38630a60f123c2458c76a5ff1aa40e442f785ee477a560c5af15814bc634b86aa84ff19e413f86b2a5d74b9c1f38010995f158c65752dd8bda160a96dc60718ed344635381c6949b34442728a4ca5ab0b1c2c79218a59b1a0c9159265006d38c62438e30a1f7037c03e50b985ca0a42859d0fb2166162c85c50fb8b1e163487d478b8416121c3c5474d8e0e1d32083c10703494b0e1cd81c8a403)) (q (ReplayFast.packedGroup 6 0x3f7a42ec6890a1d09ae7f1826b1fbd1de6172809901f201bc7f1887701b51d461c681a88b2b189c79f42d19f9a0d7c7ed401381223f7c03680dd019e033406480131e6603e407d8fe31fa23f6423c8629058a0a548bb82f903aa1d447f387271cda21747f240139fbe037401f842d00fa1b7437280130e9e3f64162829505f218a47f140139fc63ac407e8fd11fc603748d791a5007e16140488dbb1b723f7c4988763097a004c3bc80c1059e0b447ed8fe90b2616544868fcd02ce050a486c35f02ba0454982477980ce1de43b08fcd039e074c7e78fdb06be243213cc27900f91eae0af816705023f3217bc2c5052a1eac17b418783be076c0ea8fcd1f9e3f4463481871e6504661738dbb1b7200c408c8f3b0cce4c04341825a9e7700c4173859306a2096a79cd1a506a21b847ef8585085a105279bc47b17d93cd60b9807e9e43097c7e94f1d8b760a4207dc06f01f53bb60e982c90ec13b1e13c824c9d6b3f8c758c4791fbd267e1ab8fd487d70fac4cf4e9586ae3f323dfc06f01f21bac7ee8fdf1fc60f8c23c841b003609ac24780db05860b941748fd70f7e3f52736c1d1039e3f347e7818b1cc713349394877840e0b1c23c80f1091e12347f38fe1012621dc7e881d50b1e3c7272fc18b1fc921de23c89c710ee1e048c6824690ef0f942c78410830f271c7ec80f1007e01f436e91b9030e3f5425fc2c72281061e4e38fd901e200fc03e86e70e4e1b748d284751cbe16144bd8fe9091e12347f38fe10126429c25e84c3097e3f347f28187269e49cc1af8fcf1fb6076443b4e5f88ea03c49558fe1091a4b3c7f44e0b81f2384c79989c7196f00fc4c54c6b807e32a24c5c0eb00f912be4c5841084d7060c7f286eb1fba0f8c7f4875f0c463f6413584ae8307006c07c806f196e003c00a83e51fc2382c635848d0306163c7ea82e901b5060e07c89c700de11e420a84bd098212fc7e68fe7030649cc77688e311ea3f3c1748fd91fb607647ea80f11e3932de65b8e0b9fd21d7c62c4cb781f2271c23c8c6b0822103c2c784bd098212fc7ea8fcd1fce0ba40c1848f1dd931ae8f88791138e11e45888c5984de3f62588c0f10e052bce2c78700938f109c211841b1e663f943758fdc92b70a5417c44af8b163f74257841f12b6262e8da85b6930f02448514981802a05123c5c0f105aa109c718477580020034579475f8b16109423c875f082247c43ba475f884a11e43af87758f2245423afc015000e189c16580f10f160be4149858b084a11e491e924700fa1c047998fd504c23f4c14a8fd70c2a16ec3ba875f0f1a45423c5c42508f21e2c3a8497b9fb20b2c07884271c623f5412f8fd9084e11e40788fd3007e01f4373878b8e4e4542368c189031a3ccc2158fe4877711e47f1415587763f440aa81131f9e07648c08fda8777073c0e98fcf1fb6495c3688fd505ce0eea368c90d23e63f5c7ef925703123ccc0c68fe5085612f40af86d11eea3fa2368c78b0da2001c6354961828a3f7a4aecdbf12b1255e1d086f481570e8405581cc929b486c90a4949817211ca4a1c5eb061e4dca48dcf211955243e4878c091822169460e490fa61a23e63c485a511ab2eec467c3a9174d1e263c48bbc91972b6c9908aee907b20f44f948bda61a3072459c0e7247122ae4558299052a3fba455cfeb052e416a44acd970782366a444c9c7161d220e2528daa90ef0b248a2414982ce0522431c3e312b5217623c842309352136426858d0b1e3c5a426ceb30b163a8a378c6f1092d212e21284391b412116303918a908326d40918a6c907b4d044ef481f965e2b8c1118bf490370ea4547480f8bbe4c7430586328f130ea45d440fb81f6036a2eec01b0bbe1adc31d816b063644d21b9c01f006a101a0b5c043012b0ddc456402383e24a3a00dce9b02d6006c96286a90bda008c7288eb51099008e0b589610b5e255a00dc0231d36006c2ee402380461e241b9816b1d36203c2d48095030b17b40c24095812a025c0e2884a80470dcc01147899d360dcc0b58095012e008c0e28eb5012a025c0118788901f025404b878887c308ec913401b9d360cd41b9816b101e16d42d4881b103e0254015801b012e0f8240fc8411db2212a40dc16b101e16bc19a8373012a00ac00d809702720714422480f86e60cd404a802b0036025c09c8789838a21322eec16b112a16bc2da85a9110621dc76c888886e73a6c2ee816b06e6250c2d789488bbb03242ee886303f9177604d809500561774588928a8bbb05ac761809701361474330851f1cbe0dac74d88df013602643c485f30bba233c2fb88d48d9f1b3c8884789a23a1fe4367880f222222ca011c023012a00bc015801b005a04d499381388d1b17a431844f38d4613ca226c299052e40821f7c30f0c650ed62f28ec8834f17c4891416b82d60e040b5836b11b5060632c86630b2d05ae226818102d60ed474d83bf089a06040b5807501a603440648099133a069c433831f05e60fbc4c385a312ea4dd44c886190bea22ac86243ef803600b434282571e3e41ba0d3c18102d626741df844d034e25d42d1898704ae0fbc91441a78bde08dc0d391470f1111360c088db02d70e1c04a802b0036025c226816b07c304e40e2416b90c603240158203130a1ae40ab83770d1a453c33e8ec707c205aa374c323103505ae00d802b0272) (q (ReplayFast.packedGroup 6 0x130c009826305d63f6420780e9001e48d2175c267085a3cca112c87704490986018809101263ac47eb422581763f340ef8fdf0986004c105c58f03b733ec908841681f73f7c1dd808f03b63f5405d8fcd03ae03ec7ec80e904161614009878481f708947f480bb1f9a075c0478fdf00260404012802b05be21dc13080db01f603f47998fd11fc6059c23c8c2e84c308947f480bb1f9a075c0478fdf00d2004c23a848d091e4a4c7f08fe71fc61e0c1f284c3084a103a105cfdf07763f641058fdb01d208947f480bb1f9a075c0478fdf00260404012802b246a12f426184c11fce3f9424788f50f8a3c342ef85390a7a18ea105c26101d208947f480bb1f9a075c0478fdf00d2004c0188eb5182e082c9508fd7052216ec2e98fe107ca114a130c0e9044a3fa47ef82eb05ca3f6c7eb83bb041508967ef848703b63f542c880bb1f9a075c047801310ee1e120edc8770342076c11280bb1f9a075c0478fdf002609847f482671e66162c93f4261811e02ec7e681d7002601a40d081db044a0ecc89d8fdf02021f747f3848f029508967ef80bb004a00ac0188475090e12147f48fe705d2096c06d8331023a12b42549274841702ec7e6808f03ae040400980691815076e7ef83bb10ee161405d8fcd03ae023c7ef801304ce49fc79941b384ce3f520d4d05502ab001412341458eea1e12060c2631fa902ee7ef80c1028a3fa41748fd505ca3f5c105801315e603040a28fe902263f3c1758fdb05ca3f5c1c680bb02020554396414583521cb406081451fb20b6c7ea82d91fae082c4b041a982263f3c06081451fb20b747ed82d91fae0e3405d810102ab46c40d441459fbe05147ea81551e66019c0898fcf01820b9c7ed82e11fae03a4080848715ed05560898fcf018205147ea82e71fb60b847eb838d1fb6060c7e883c101d206cc1308fd2828b1b3407480bb02263f3c04780131fbe16443c240bb818203340898fcf0026009401580bb03b6073c0ec8fe71fa23f6c47a818305ce3fa47998fd51fbe10b471840c19fbe05547f4802b004a051406d80dd01823f540898fcf011e004c2c88487044a3f440e78784844b03740c18e1302cb271c7188f3282ab05947ed80c11faa045c08a8dbb1b7208941b18fe102aa3ad433385d11fae1bec39692a118d505560b281551fb50d8e2e781550ccd08960158025028a036c06e81651fb603047ea8013262e186c2c286211fbe3f8c23c8425092e1ef4126415586c60ef20a2cfdf1fc603047ea887702aa3f5c23a806b02263f3c0478013028a3fa4247848d1fce3f840ed8224828b082c23a81131f9e004c00e81450b221cd44c3878303b610447f383e509163f820aac1651fb60d941a9815486cb11d40608fd500d6044c7e7808f002600741d391f5252646348f880c706ca3fa47ef8fe30b222604208c475019e10443b1841908463ccc72f808886cb11d4018848d1fbe3f841f2836482cb31a438c890d10ee044c7e781d901823f5408080311d6a332c7f081650ea1332e7ef887702263f3c047801303b203047ea806b1d6a4a4c0638c690e32040401883e519961d4614887511fad332e2dd845298d716ec22983e51fbd059603585bb0ba605947eb4c6990ee044c7e781d901823f54035808f00263ad41d9490d90ee3fa43668fdf01823f542c881131f9e023c00981d90f091b362438fde81830d5c06042c3890e099479984270b161b32060cfdf1b7236ec08b81150062096c2c98fe902263f3c00980c104ce3ccc43b82c303b63f9c2458fe11fc61ddc4bd48779cda3f8a1b2cf1d08a50b0e6dc8dbb0b26099c7998fe9090e1614047927e818336e46dd8117022a00c412d85931fd2030479982651fc50306015802501b603746dc8dbb022e0454018825b0b263fa4243858502263f3c047801324fe00ac01280db039e3f44709931112f5004e0188dbb1b720b0c7b683651fd231a412d80131f9a045408b859280270b0c00983651fd200c47b68c6904b618447ef80c1020224340a5c7dd0286052c7f384bd098214e47f2853f10ee3f42486c2c300260d947f480311eda31a412d86110b0a3f7c062870b0f063f8c2128411121a10541f28fe7097a3f8429d85110a2a371a634cf6d04c63f641648c688eef3f7c12d825d0b0a476c7e98c6b1e650d961b28f6c8c33178c63b40139eda004c7f4836585961de2167c3650295004e0808013091e12347f18fdf1fce3f8421282cf1f9a130c3ee8365a27a429a167c0311eda0b0c167825b1b7636e408b836506be3f6c6658f62859f004c2c2848d1fc2123c7f38fdf1eda0b0c080803105223f5c1678fdb1e2a1ddc7e640139eda0b0c012802b0062036c1488fd7058a3f6430c80131e41186618d86188b27164c9a14f6d9faa3dae1638fd905a63f6c16191b29ed30b0c8ca4f6786a63f6a79bc1d51e6d3d8e1678fd69ebb16143b18fde9e9f11f416b91f49e7b024414a91769cdb03ac0778e6c854b0a947eb4f3b8ac6174c2cc4eb19fc2174c14840e981da03a4736cfd103063cca634c3511fb524c621c80eb08f64512486c4c3082921de0b387bf84ce3cca3bcc2631fb109ae0af84c102863f940e8819b1fa10996132875f1fb1060e1338fdf1faa163c0c18fe50dd63f7420f83e30f7e3f9c24284110f02463484a8fd704d609b41378fd30ef23f620c1cfe30306) (ReplayFast.packedGroup 6 0x3f7408d86dd2372091c12f8fd4823703a406e81b31e66004c0c180791c26092a007c2ed0366088413880e91fb601ec08d8fd11c2606cc79980911fae003c00080dd0dc210e403e86dd234a3d7208dc1b31e66000400a8fcd02ce0c4203dc0151f9a3f6c0ee80e901ba032c0d98f330026046c7ea81550122024c0058fd71fc2086403d8fdd22a63f4c1128e131fa2059c0c34225802602447eb821901263f8407480cb22a63f4c0478fcf0016000400a8fcd03ba03740d98f3304c603fc0c38e19042e1b748d78f07097a3f7c3ee8fe70a7e0d8a10bc1b31e66082e07480dd1605061e0a189c523bd01ee0aa800b000200547e681dd01d203740d98f33030e3f6407e8fe31fa210c40b38e4700f5061e0aa800b002a3f3407481b31e66061c7098fd107821f920c3c0e901ba06cc7998431030e1b9c3938702830f06cc0c18f3282ab00547e681dd01d203740d98f3300ce1d8436e8fe302aa060c7ee4155802a3f340ee81b31e6603a406e80cb0192004c6dd8db9069a0d640a58fd3007e10e48a2414b84220faa08dc0151f9a3f6c0ee80e901ba06cc7999103002a3f347ed81dd01d203740d98f3302ce3f4470980fd1fb23f7c2138155000200345789054802b00540608fdf023646947f18225097a06cc799842708f21ed208dc01501821b74074801501fa3f447f18225097a03740d98f3302363f942668fdf1fce11e40ea820b05a63da47ed411b886e3cd200acfdf1fb209ac7ea82c7044a12f408d86dd234a46e40a5858f0e020054209414b82361b747ec826b1faa0b1c11284bd03663ccc2158fe50b1e13340c38fe6823706cc79980e901ba004c08d828102be1b4403f411b83663ccc7ec826b1faa089425e80e901ba032c06480131b7636e434382611fce13442668fe50856052c03e807f1fa6010408d821707d63f72130c2c703663ccc0748485041607547e88e13138e09840d48007160e1cd2105c0e901ba082a135c0e90366004c13d80fe830f12148d280e901ba06cc7998067082a105c213800f1c26061c3b04225802605744cf8fdf0b1e08947ec82c703663ccc7ef801302ae3ad407480dd0da21b4a112c01302ba3d9c7ef8eb5044a3f542c780e901ba06cc79982d301fa3f440e98fe3084e0512112c01306ae0572074c0e91fbd060e0208431131505960e88fd08237004c0af834f050103a67f1822502363f5416381b31e6603a421384792565055603391f5228a491c0aa411b844a0bb40d98f3302363f8c039822503663ccc00d843901b609ac7ef875f1fd2060c247848d04b63f9c7f081651d2a130c16790a700061e0c373826084d73f7c2c2847503663ccc21c82250ebe3fa42468fe1255647c43c88b1084cb0b144ad4225844a3f62130c4271315092e3d58fd0844b0304112858f1fbd08960d98f33044a3f7c21680731faa21dc1348fd30496093601f8278844b03041128fe903663ccc16a88771fbe121c21686d2844b006c0d98f3305be3f8c06d8e6d091a3f7c7f092ab0f024634654803f1fa609747ea9095054906ce62c8fe303663f7c0fdc2c708f210942c78b110f2247c4923890883b711e420d82ba830f07547e8418385da3fa42478fe700da39b423a821104323f4c7eb82c5030618a479e418381b2061c0b2c1df03c20b420a5c03f01ba01f20a0c013097a13047e6835f02b904662ae8580820306340ab82810996133c97b40fb8bca0b0205dd1031fa9004e7ef83bb1fc621dc07d81191faa3f7c05d8fcd002604047e881d1041504067ef81191faa271c015802502023fa41128fe711c63f640c18f330b1e211a080cfe31fbe04647ea859110ee03ec05d8fcd0026076c0e88fd10306059207dc8771fbe02ec7e684c11fca12f408c8fd5044a3f9c07d8fcf02020094015814103a207747e88fdb030614fc1b28f3306c63fa47f0859107ca052c7f1878b0ec63f643bf9311079e44ec13592ca8297036472241419fbe12f408c8fd50282052c7f482610b1e004c08c87851fa9052e0a081191faa3f7c00985910f0a08947f380fb1f9e009401580931fc2122c28a927501b505061128fe701f63f3c06c814101263f8428a853a828304647ea80bb1f9a01a400991f5248e05047f482e50df63f5a0a0cfdf002616441264119844a3f9c08c82e11fae0ba47f4809100260b6c7ec80e901763f3403482e71fb6077494980c7029647d48eb80d9020205047e88c490ed61efa0a5c0fb1f9e3f7c28a844b1fc105060c18f3302320b6c08dc2e91fd23f7c4bd8fe2823308947f380fb1f9e046c05d8fcd00260404012802b10ee05040a58fe904c2123c06d923503a207747e88fdb023214e40fd83b882973f8c1328f331fbe098c4bd41419fc608947f3887701f63f3c7ef80bb1f9a004c25e84c11fca0bac0a0814b1fd2099479981671fa214fc1b18fe101260b0a0a5c0bb1f9a0bac0a082251fce21dc7ef806900260404130848f076644ec0a542eb9fc621dc05d8fcd002604041758f3303063f440e882651fd20984617426584ca3f7a175cfdf01763f342608fe5097a3f8c1128fe710ee03ec7e7801302020bac61781d103ba3f447ed853f06c63f841b28fe91fbe3f8c43b803106a21d7c3bb8fd886cb123c7224363891614ca175cfdf084e000403d86e70e4e1252112cfdf020202ec7e687dd0e161e0c1128fd503be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251a270c69d2039134633887ec86c30d8427040a9815239c2267c2c715e5121e28a913688bf17b4229c3ff08d5112e3358eba886f084c85c442ba28e097c78f4411874237f2074cb7701d210421f7c679075223bc80486b282bb055c1bc815c81d30fbc0748b908847123c30d441d823e1f5a20bc3ff1c81105633e914e8827140c2a240e99c9e03a42d78ed917010fbe1f7841197260ddc59a43ef87de2d7c3448a6f00a616cc5c043ef8bd20fbc35d888b111e1044124863116a6140c5b686970a9603f406d848d0a36145c32783d522b21aaa208c3ef215110263d1931287df1aec2f4863108122e4c28f85f307de137c21a8b94881326145b385e9172a19e435d863b05da18c42f9851f0d5e2db453787ff0d2e43641cd874511e50fbe2f486bb1116223c1af854c87d7101c02d846e87cb0f946b585fb1ae10f962fb85f91acd0f766b78d770bea35d21e7c4090a350f36298845f01b50eee2b185670521045608a833287731574029838d87fe412a1b2c45d264612b409a805f00ae31e21b1c5db0baa0b9430e436189da13c42718a1286bf4d1c31d435d80be101a166c2cd11563fb21acc37506d604da1a7c0fd04050d3626c810b25590c4656f837716010bde2a7863d1d5a175a175c0790cc2371a173ce7322a9092e73d87c280db01b412542e386121af400642e185f61fba16dc4f114310aae2d885af19f104660e881ea80ef1adc1f740598aba01e42f6811918f2084c02c82ab00ed0b461ff92dc859f017c87c8406859b027445590590536418a161c01f006204d201ac031006a369c20342bb826204ac30b42b580be24d2087d27b0cfa19a4027818f00a2099c1c0813724a21674087810d0cb6156c49a92ff08e50a9602d8934851b17dc92a42818392015c0e3427d992e429a13dc27723ed044608890d284f3170c7328390842f1aec10b42758cda4be4973866684d713f426c42618bb6119c15f400b80161f2c13085b30b5a3552130c7cb04c23582132c5e3223509862b787cb252d096e01a8289051e0b941ee424b90c6121c8e2422589fa367210cc5e91ba1085e34a8dfe8423285c8ea8d9107f6487a105c6bd0bd645fa0d9c60b128906c61d081c6830f095c2cd41838aca165a0b2c5f1017905560918a708297048c533411b89e2046a0a0c09b00e60ba48c2411b89ca340a081d25f147d03a65c485a9172103761668986819306841c6851d0892472a060c275066d02f63368940817717bc2c040ab8252221a03dc6850d062f6405584e301762fd42d785b317f617a49a980bd00f62f9a05ed26b0bd245543f187b317f202f41d080b7222a0c3c16083f304422c3205ecbf9177245543f587450fc61ff445b88bb15c62e9497183b7051a4cd4989827711de445c86381cf05de17f42ca40bb8d0a19f476c8bcb00a616d45fd407b8d06195c03d8daa81571a145ff407ba60e14e203cc45d154501de05c80cd1f920a2a01cc5f125bd00562f78237228d004e23d81e10ec1003e08181b0801b0e6c1ef400b8dee1a4c37c8cf4800b0ac430e848d0bb5000e22b8618800300147ea80151f9a06cc79980031fa2059c00080e901ba004c0068fd9058a0b247eb8fdb1fbe0864216807f00161b743d68fce801b0014060400b835a02ac37a40059ed60002001c00101d203f47ec82c91fb60b147eb82cb1fd20b1c7ea80c5002a3f340d98f331fbe000c36e8f39097a05042618fe506ca3f9a001c0e901fa3f647ef8001058e3f547058f2080033ad40028fd5001a00547e680e9019a06cc799800102ce3f441a88dbc800300547e6800302ca000c01c86e50e9e1b748d28e7f002a3f340ef8fe703ae3f3c00680051faa00040078fd901d2004c709800b06ba0d847ef80771fa601e47eb8219035a1bd471d895701f501e607480dd04fa09942dd86210c4e25a47f4407781d2384c00a8fcd019603240d98f33002636ec6dc814b1fba10c41f1841d081e3f9425e897b06ca3fa2005c0e9000600547e681d71f9e00340028fd50002003c7ec80dd019a06cc799801300163f5c17b8f20801706b40f982e28007000400a8fcd01d203740d98f3300ce45f40018c2e800300547e680e901ba06cc79980bd0002002c7238078800b00340d98f33002a3f3400281671fa20f3403b4005801a00547e681b31e6601ec1df80050dc60f343838fd103a222ca002c0e901ba06cc799807900720004002407b801a01de15a80e8807303a400a8fcd03a23f4470980dd03663ccc03f89c71fbd001601c8fd9002a3f3407480dd03663ccc033876123ea45f469886dd248e001403f870108163f7a01cc0151f9a03a406e81b31e6603f47e881d10e11003e00a8fcd01d203f47e881d11fc603740d98f3300ce1d8436e807f084e3f7a006c0151f9a03a406e81b31e663f6c0ee800d1fb203f47e8816701761de4006c0e901ba06cc7998067002a3f347ed81dd001a47d492387610dba003c7ea910303523f8c03b820a801f01ec00a8fcd1fb607740d98f3300ce03a406e800d0ec21b740078fdd023600e401f8fd3042203a406680cb03663ccc009825b0b0a404c7f0877d1fbd046e03d80151f9a3f6c0ee81b31e66019c07480dd001a1d8436e801322fa1eac7e882171c25003e0d98f330082046a006c07b01d2032c0098091012600040068fd71fc2003c7e9821322a6) (ReplayFast.packedGroup 6 0x4bc0218933221a47f449284f1122f01cc2cd85f30086445c7a388ac9227010c3778933124921d643a89130d6e453c3408043126622b2489c8751226245c1bb88c0922f21d41bb85a311a121d643a8043126624aa489c06f123a21d404ac043012a443243ac5a510ea16a44944875926619cc43a87e30d1604bc27891fc90eb169409780430eae244c48b91fd1246179c2c19125044248c443a4913825e244c49991fc922719cc3c5804309e21a2c43f86bb12664244854854d0a3e078c489892e9253010c037892912d624761ff8442922f01bc221412f86ea04ba489c7e10fd6444c3a283c905da4d9a097c12f267d242e35d8d8c920f16bc2d189829173198432b80730b3922861768869874202dc2f882c0825f20e445c850300e207c494788d1025e22c48a1838711ae45e42d488c6825f241c45c850300de01c40f8819f025e21a408f867509c645744504907870e235a482c4e31b09229e153831e90e3140443f483f81ae0354039867d188902f62f580bc8f171e2c48e481784ca19846d5478b90fe205c3c5883f122e19c434587e1222616a4485887119a61ac2438c3a51baa229a41fc621120a035c06a807324f61404485861d0bf244142c790bc902f137c4ad478b922620fc43f8961122e19c43c5890710e2137c2758d9903e2205a438c78b120e258448b868b0fc6094c4ad890500de140c40b849f12c621c40918981888225ee1f984ba92c700a4336839f04311e2e482806f09ea1e2a4b0c90500de14043c5495b80de1e2a4a3c4eb22a9251602f923a928317542ed82e5240124361ff8e029213088416848f389c62bfa46ac6a50d3e18c2459c6230c524372455ce3b0571223e63885b1186d222e66f8d5d225635c232ec69f0a89046e34384d922861974332811a8df319d437c48778bd6092208dd23f1859040e08d810290c71a842a648618d2e199c255c4ad095509ae13584a720d512ae255803690bf17c4239449383a2124a42ac6b90a56151240dc55d0f5b1eb41b147ef8c4618947d147ed8bca15ac14285d68fcb1b842eb47dd88d207323ebc4ad02391f2e04c8cea8f4f023c3d347bf840e2bca0aac155136d1ef63de89f109c6278a3dec4e509e22f8a226c44d00011eae884862521b51bf66b78d770b46359222ccb191642168c589441387f211621eec3e507b90ace35d863b08de03dc05d41f98cb2198c2cc40bb88de07fc2354059a2e20e845678059155202ec2d88ac481770e84567805915522b3c2d587aa80b30e840a58aad093e0e745398a9306462af455882b303f22b141ff8ed90176117c02c8acb0dfa11246708acc83f31a8c1cc839d0742052c5568a930566127c539832310a2215455087bd075e104c0fc851f0a5a036c56883a91c92153c2a98acd050601e23dec49f14e60c8c3bf89b909ca09143aa875d0d961cdc2a984bb1be62b32159c67915a102ee1ff86a70d3a1a8c354854f01760acc23947ab802a2b2a3d1c285043d1d8622e86188dd306840d645498c0e1a320d6c9630789052e0a581ad07422aba0b7c30f1b19052e3d5839d02de0e840d6814b130a2e8c5f985490a3e2cb425b8761150d152635184df0a92078c25b86e916591356351920682df0dd40a583a106ee05bc4dd84f115a105be1ce83a1035a052c3d587a306ee1ef43bf84d50a3e0ea48af87ff0e8a4c4c0b789ae89ab052c26f84d48f7b1e8c3d5839d074206b40a5837709be1a8c3de851f0a891ef63de8b7109e226a23dec76115611ed674f87708f5b184c63b47ab873206b41d08a988f171114482414b8f160dd40a547a3835a0e84546478b829606b41d08399130a1a8c27c85450a3e2e8c53b8bf30ea22a1a0f4c1e914e91e161158235006d07a60f48a768f03106403e414b835a0e841ce814b14cd137656285b1159d052e0d683a1073a2acc4d7814b130a2ac20a5ca8d0ce21a2c3f187570296091226ac6a30a8906b61d081ad09ba135427c839d2666316c2958399094a378c1c4477fa6ae26e226ac4dd074213523bec3a91649137626e8687074229fa26ec3a1157e1df41cc83a115360e841ce8a69094a137428c851f0efe427419187510fee1d5c25b83388eff0e8454744dd8342137428f877d0f021dfa3c1cc550b5231423c0c39907420e745348a8f1536427443087028eff0e8455f44dd894a0e8462d84dc8efb06b41d08abc89ff44bc94e41e987522a220d6c4a507420e741cc86a30d5207a427f8985035a2a3c5348a9b157e2ae44d8877d048a1d6c3aa87570e66444c91687710e0623bc0d082ed1cb61464224851f23c21ad48cb8aba8efb206c54d41ad8cfe12941d086a70d3a371c61581ad0cce00742ae89351f9107a635181e88ef3198c1989236881310248aa477783c61ba226ac52b09a91dd62f982ed0c651dae133836689ab129442f8c5b09a91d8676e909c8ebf0884725475187521fca39ac1ad26651c2e2668c5b10bd1c2646a8c088e070ea44ac47018cb2194432f86650dd91bee23e80f28df319c45f2426b8d0609aa0a4c1d102911bde23f907c8deb10e465b44178be2105a0c1c68303051b4e2f4846a8da31a5494846cd81be402a349c03b21f5182e34192648bfb123464a45cb8bd2172a268c68909a117d62f491928b9f1ae473b45958bc22a7a2c8c5df25b516061cf92fc8a674474977453181c6)) (q (ReplayFast.packedGroup 6 0xca6316872d06521624906449b812a035c41f887f09ea1e2c26f870d1b0603ca242c5572419103e3c58043107e137c38680dd012a035c43f84f501e61f843f182530fd21b643f5874505aa05e4091870d107e137c3c5886d081222720bcc67502f205ea16ac83f09be025438680d710fe13d407987e30eae08a443c8123048f091447241db907e035c43f84f5025e009400c813904521c3404a80d7107e21fc27a8019025e009409c81450ce6047c26f878b01e61fa436c817b0fd61d143f182530fc203740218179920a127c169820f0976091c1e4804102eb46e436e905481e71a2c8878673126d037643f883f0196035c27a870d012a01cc03780f303c6059c7c280dd0a3e130c79489370b5224ea06ec06f00e6032c0798167025e20fc0b08f41205e3e248b9878b03ce03740ba807300de0254014883f1f1614f43558f870b963e347c28043092a1e448f8817903b611947c1417980e601bc2c58f8482eb01cc0378f85008612543c792a10ded03ce41f80cb01ba05ac097804300e600940ba817905aa058c0799083202e1e6c474907e81e701cc29f90bb205206fc0798ff685ab01cc0378f6f0a7e3e2a0bcc83f0196037406b84f50e1a025426f804303be130c49b86730d161f8c1298179024621e4114c36b116105e629287a523e2253c20784a1097505d6039806f216a3e148408163204a06fc7fa80f3807603ca06ec07300de037423c847b1f0a42dc0b3853f21010376039806f1f1242d40b38485210614fc85d40cb80e601c406e905f019611e483040cb80e601c403780dd1ea6010c3c5817503ce04bc012816d200e1e6c82b803f00fa1b9c393870d019641842d4849a82eb1c3441f84df019619cc34587e90db201cc038806f01ba3d4c82f804302e9032e039807100de03747a9905f107e137c021817901961fa436c8175a0c205d423c803d01e505e604a807300e201bc06e8f53025e009400c816d200e04e40a2c36b118d037638680d7012a20fc26f822901ba21fc27a8937221e19d424f87e10f3e132424284c68197025438680d7107e137c09780cb00e2009400c910f126e231c27a836b040604e444281232009037606e82290e1a20fc26f812f0086032c038814502f2080c8288847209e09a4826820705aa443c3fa42d596361e2a0bcc22901ba051404a878b0e1a035c41f84df008613d449b910f0cea1f843cf84c9108e433a0a2c78b0e1a035c04a883f09be010c0f381e510fe051427a82d3058e24dc36b910e81bb08a438680d7012a20fc26f807100de3d6c0bc887f09ea24dc8878675093e1fac3f087110f3e05dc263811f090a03720bcc70d01ae025441f84df025e032c038806f02f23d4438882030fd613d4887893681bb01c40378d811eb608a40b580430f1600a406a80cb004e078c0f381e52432037416982c705aa3d547ac8f571eca255c31788a7039908a6038806f0452163c7ad42298f161e540f3812f00e200940b68229007e163c806879b20b908a6021807d0dbe1c14386812f00e2009400c85a50b1e403409c83350f36417410382288f2b1c3441f84df0ce61a2c3f486d9025e010c065807102ea05e401e858f20a2080c29f88368e1b04bc41f809501ae1e5440288310e1a048c4898896906f41c49a69072900b035c438883e8f2b21c44c1470d81ae20fc438870d025e01cc0378025003220c43ca816711ae0dac09c8ffd1e811e5606b883f0f161c3443f84f5127a127c33d81e309be20143ca91130f3e131c28f8f291332268c96088fc900b035c41f84f5127a127c41b470d81ae20fc43f850111ae20fc43f88050a7e04bc06b84f50a0224f441884df00e6009400c836b0272225c421870d02ea214481284c3205121461b58897093e19ec26f806f08820fcc2c484bb0f2a1b2c19188fc90871d5c12288fc900b035c41f887f0a0204bc03980250032235c1b58139202e163c80c416b81ae20fc48380d7107e05ac438885082d704bc0b58843025e201488887e304a620fc24f80d7106f137c41ac06f130105ae41b836b1071035e02180d706d622b206bc043107e05ac097838900e2143c2868687123e14ac7724095906a02540398835107e035c438898d0ac648a446b40d7907e21c441a88dd0b7601cc2cd84db025e00a406b80d512e222e44bf838907c2186a46ec87f11ba20d441f850110a21dc42b78913025e1e2c039806f004a00640138389027237541d283c50786078c176888720dd244e1b588d691bb2374039883509b620fc26f812f00de1ecc129887f0a0220c449e849f08820fcc58684bb0442047c091889712ca214246ec907107d20d641a883f09be010c039859b0be623748bc91290a3e10d4497890789ea21fa46ec0730b3617cc49f9117074a375445848758a3e10d241ac83f09be010c41a8917125d20d63c58835074a375476888dc906b01cc2cd85f3107e137c88787e304a6445c46e812f106a137c037836b113a048c220849f12f520fe489887500e6166c06b80d5168620fc34288d7025e20fc06a80730b36035c5a1868507121a0c30d8923134220ac49d84eb120d248e341812f1246138c278881c9247241c2d78977123b08ec4af490780de111448b4875922621d4483887506ee231a483c06f00862494221897d07fe241c4b3491390ea010c0378913123a1114497491d90ea) (q (ReplayFast.packedGroup 6 0xaac50f86710d1213c4275836b09fd131e02685af0b66335c09e836b009a16bc26384df16f20dd402685af100219c46a848018b5e13ac51e472586d64a9a302c49f09c6443c2b887e2827b0dbc02685af027a0dd451584f10b5e28ac1b58b691a2e13ae091868b074f167c8ad87e30ae6191483b413d809a16bc1ba813d074e0dac53843a78b5e26dc2758822827b04f402685af06d620045aa8b45009a0dac2d78b990b5e276488887e30fd61d143f091130ffa13ac44988910cea16942048751075223bc0f181e703ca147c29086b105962dbc2a58ee922ee0e9c35192450e4a068499a86049003013427188008ae31d5c191926d0ae24832411c49f024619d488787e304a6208a400d10f0fc6094c3ab87e10cea16bc24f88011046048c4ff4823904e167a400d26d0ae2254a09ec04d0b4a16bc09e8d44896b0b7c06d413d86de20041ba836b04ae01342d78b79009a16bc650804d0b5e12d48aa87e304a61a1441185f30b32158c6808a3d093e048c09e88278ae612ea411c4b5222e0ea462a480186ea01342d7836b1a2e2e6452b809518e512d668084eb147904f668084b51a950136026836b17060dd45218d630ce204f2026c36f009a16a41ba8a41194e16a46ac880109e220aa026c6890b6a0dd402682ab143219c41b58b5b012a30c2026c04d10461e7e27a84c78d0e006c12b92672346061c915856307da419c01b842301020b7c221806104e10eb604a8a908643198491442f58d46152a0bbd26d11da23ba026c04d09a205dc1ba8a43027a0dac5c141778b52341c6ac836f0b52329c1ba8a4109d620ac400404d809a34241ba8a4306d62e0c33a813d812a3172026c82706de13c41b5804d169e32140918f61184501361b582570d0a20a4278882b22aa1fac3a287e90db21f843cf87e304a619c42da88eb167e30f40918ff1093e203417a859f09760c841d283ab075a01341b3813d098e05dc290914490570ea4406482989e22e1c68681231ec23182413c36f104e0dd4503482786ea291c51384e3101a0ea44fe482386d62dcc6a0867106ea208651c8095189d096612c92288faf06ac3eb47738ee60f0a40ecc23169e025450348118752445a406d1550fd61d1488b880b8c4a0f0a402c5f3222d129e25085568937129c24d480385da0e9400647cb844222822ffcbd501af29e406b8b9f17ae0e0c33887cb06f62ca20eac1d5091217fc0f387128feb078c3fa47a58742309204ac4f10129035e06b8bd7173e19c45d98bcb0f4a2ca43e581f10ce21f2c35d8bc910064cbc5e3480389c61d443fac51f1e511f2e3c2809513c11e961cf866d17921a5c10c479584ee1fea3c7c2770519003635f81f700191e2e2b180788f0b13c44f047799e5e071a06bc0d717990aae67282ab19ed1c46308861301b50a3e1478bb28e1b18a4877428fa6162f5a10dc21b051d1b5e13b8d248d8f0c0418680da8d87033c0fe46318a5e037230bc887233621a206ec3a101b9172e161834a87b70c5c1ed45898bd21606854835f0a99006600c87ca8237006408d455780322182255c019095509ae00c826a8a5f00643c2452980321de21e6c01907990d7e00c835e8a4b006429442e180320b8201ac0190069044600c8110899300646c444a18032185a24dc01924e10aee00c82ba84eb006413a42e380320b8a0d9c0190365121600c915288ff0064297440f80323642206c01926c10fee00c8f0287b7006436143d180324b321e7c0191bb50f2e00c88e284230064108438b80324b22194c0190b010c2600c90128607006497c42fb80324bd216ac01924d1091e00c8da6845300641fd420f80323c420edc019060505e600c8d7e82d7006447a414580320c2206dc01901b500de00c8036827f0d4c0ad412f878609cc176840282430ddc5cf40f3861621a206ec5f1016e0afa06bcbd30b5e2f5206ac0b7039501de2f5807681974c7407b831e80e711741e7407180320bea037c5e50d5501960df81368053006409892fa804f1aec318402584b24a5200cc027070a0064013812f004a00a41bd8138805301bc0328071004e03541cd80cb0052073423483d080df009c1eb80ca80cb032c01383d70196009c1e580cb004e01c406a839b039a119c3358319025e01bc1b7806500e6010c41880d7105501ce9b68de480e3009c065836f04d24b7406e406580e601c403780651c5638446f08e271b02388c049847f01ce00f40b681d322fa0b4c70b40dd8196009c18c88d7118216bc46840d78b5e208a06ac02706de20e2065c02706de009c06a887f10721afc0fb83bd00190256091915c8087059c0b08d7c804f04bc0138811025e009c065880b0086207424f870d107e137c04a88270ce61a2c3f1875724da0c8c110920d0aaa1544414895f1045032e013812f06d62032021c12f004e035c41f84f51041009e06b883f10fe13d404a804309be1c3407987e30eae009c06581610452091c43c40438e1a127c41f84df012a035c43f84f501e61f8c12980cb004e058441a402781960b5409f870d0cea076c41f84df012a1e2c06b887f09ea03cc3f587450fd21b643f182530fc205ac06e8043005201bc032849f02f2058c0918121081e19b41cf81450936083c316872d06521284363840d1ee20f6c355848501aa01bc013832107160d2c7c982910bca38d2250c36b1005) (ReplayFast.packedGroup 6 0xdb468b80950f05180e09e836d0c06045c339837514ad19ce08b804d0ce616b439184e302a6331a391c673009a054c389c5ad022e33bc08b8ce9009a19ac2f68ccf154e1a5c3078c7f222e0ea461a4673822e292c68784e3009a17b408b866b1a4e2b2434b81f10c1e32c43398237110e04a41594673962e03fc632460f8d7e447a301c11706ea28f22c3c4ab0a2d0db6344804d06da0dd42c386030e2616d433984f10c1e0da62da85a919da2d741b48c7d105630ca389c04d022e161c301836d0c8a16b4307868786d62d82322c36b1715180e34384f10d0e180c2da85a90b0e01341b686450c1e33b2322c1230ce245548f4859f0fc61914362c22104a61b12343c04d06da180c2da858706ea1a24339c7230c1f13d46e746038b0e01341ba811706da006c30785ad0c0613c450f8a33136e17b42958ee90421180e08b804d06da0dd430786730d0e08dc11091c114ae180c4e480ff13fd1a1e0268375022e0db430785ad0d0e13c4339868b0fc6094c091915b0c8a1b1625d83f325b91a1e1688a1e8c1f35b452581230ce213c48ae8c648c070dbc5064587809a045c1b685870476180c5bc85a916e9180e026858704420dd41b686030b524d646a48671238228ea301c117009a0dd49aa858704420db46a28673238228f22c3c58705a201322c3c117009a0db42c385a90b6a33522c3cd450b5a335a1b6c68706d9160e11e822f006d085e8a391d5047a00da08bc04d0bce045c10b824907fe15de924922289d70e7c6e844e787aa152a10bc04d022e1aec0b7804d022e1a2402991a90d7619ac29381e50632257c10b823b07450db62ad917a822f045c0a9804c86b72cf41d48b4c8453006c114840f0af50cc62718c3b16ca4c3c67f41e789c6320a0a9c2d104da395208bc13d0d12013402985e70cd60dd40f3815309ce47549a5836f04020db4198836b06b213ac2c186c51e9a045c1ab835b0cce15742c38271046e15dc31a8f0d1291161e187842915562a545328a5d01fe2a2a2c1c26d011209bc4af8f0d0c6913ae4d685ad13690db600d84ea82a7079c02685e7003647549a5836d02a613ae01b840f07fa412a1b6d34b0bce4754335801b02350ace00d858307fa091a0f3c37510b904f68d4804c81ff45543f587450fc61ff41d482e7265623ba026c0ff009a04f40f382b30b0e1344011836d06de0dac40e84eb104d0ace1b6804d027a20041b780ff0c060aca2a2c4e326890ace26886bb041a061c29385e903ca0acc2f984df05da11746488713158d0f2e1e5854486db013407f813d03ce0db42c380230c1e0dac0c384df09a216943928d13149e208c5c747258d76149c176820d0be61c4e86787f50869183e026813d030e137c07f81e706da161c01185a506de2824643882306d62d421b6c04d027a200407f860f06d91a3627884e31451183e2d2820d030e17a40f282b30be6137c22e8d2b222e0ea454646058a061f62301c04d027a079c2c3c4f5030d0db62d2836f01fe2a720f3c1e70b0e16b4672813d01fe0dbc1b6804d09d713ac300c4df030d161e07f836f03ce0db409e804d1ab2337427684eba2aa1f8488986710d76083429385f305da1abc8b490ce86db329c2d68c7a83cf013409e80ff0d1216942d98ced0ce2079c66284eb16ba0db4286818689d716cc2d286051865079e2d980ff0b4a33b433881e706d62d720f3c0ff027a01340c385b30b4a137c27c84eb1435079635d820d0bd246ec159413d8d1a183c09e867310420dac5b9413d8c1e04f467e849f232235041b78c9d0d1a19cc62783a906da2dcc8878323222e1f842c386ca827b183c0f284f10279079625e868d0c1e0dbc6278d4112a2255464e83a906ea28e42048751222e07940f386030c021c4a346c60f01fe34e2307c3750b4a0dbc07f804d18a2327c6a493590ce20ea488b868b0be61fac3a28f0911dd16262d68d58843b08742ec44a1a2ce12822b8c5e905650aae05680da854b11ac152846e81ff0dbc07f418780361aec2c440ff84ae166c02682ab030e03fc1ba921a841b1aec3464187830e0134155820c899b1aec29342ab8c1a1c92106c2570b36083407f82570d1217cc15584350642147c6f342ab81fe0aaa263c061244103fe026820d0d0a095c00d81870ae248ac26d85f30c1e0dac414851f01b6021422284df09ea10d4263801b01b6021422284f509be3294026801b01b61494042844504e211042668221239e0d9c05783a51c5a03fa414c2570ae2006c7af83d10a4a020413880610881209e4148a4690030c3c43b479f82f236623c3c08501b5083602682570ae20834392c6bb0036149429345718c1a166a263c36b16f90aae6a085b319b508361b7820d05560dac5a642ab841a0aac1ba925f098e19c48aa87e30ae2307c04a8a048ae3127c411857113e9131e5088823191908361558375009a1a1412b884506d6131c074820d074a497c5be91170be613fe4888634841b095c2c285530d12142c92f8b7d0ce245543f187eb0f821d1469689d316ca2cf424f83a90ea21024477920d2162445c244852303ce0b1c1068786898f497c2638a251a0a19c427544c78cea208c30289fa85570dac09e8b730246464467e8f61189d04f61ba8a38809b013409e85af0b4a0dd45258d6d09e219c42758724827b1a2409e804d0b66131c1ba85af0f3e)))) (q (q (ReplayFast.packedGroup 6 0xda60f381e506d10ef60268c090b4a3042198cbf70b4a2fd2155cd5b08e5079e06b8ed90d0e035c00d82ab09be1dcc155868701ae1a240f3837f0e45079e06b82ab009a1a2493581e70f0a49ba0f3c6890f0a079c19888f286b7088c9634331903e0cc2155c2ab0d76006c10685cb0a4d0aae34380d70d120aac1ad8d1f0bd20dfc9a983bd0a161c943448786877b006c3418f052456036c8b080ad01520fe45a4803686b70aac34380d70d120dfc1ad91170be60ef43c3c50b23850d6e06b868705560dfc026926b0d121c241ad850b23861c96306935300361e1c222435ba2aa1f8c3e087b301ae0dfc0268683077a17cc21a851f0e4a1e0c68d42ab809a2ffc02680d70d0e49ac3cf86f90d161f8c3e0875726a617a400d835b0be6183488b88cb0e121f5c2a985c108920aac23747d781d2088c9368baa86b7013406b868724d61e7c37c868b0fd61d1431a82ed06b61fcc1e1851f176e006c774859b23b6094422083f9080200da1adc04d01ae1a1c935879f0df21a2c3f1875711961c243eb835b044649b462147d78c6a006c2cd91db04a211041fc8401006e12ac29281ab08aa14723cfc04d0d121e1651783888f07129477491dc8ee74d4c3cf860d23850d361cf837f0ea20d2c098811106991d46332832d25590ef6341922b0b36097c1cf801b03060604014834a83e7033406781f3077a0b8a392c39f00361a0c915872507e60fe42008b0d060600a48ab47258bd211ac220844923b24a6a391c39f0036137c081843f088a1a0c02a83f924560c0c014925c8d0f006c2f48369041a09242e5c60d0a4915fe19585ca8af30e742f5894304660c3c37082c104e20dfc02745378cea2f720a5c23710d1035e29b80d7029615fa06bc5790a6e035a2bfc04d179e16a45e945798d0e14de29b85ad0b6a16cc0a5804d0d1230040298c0c81af0134344805301ad14de0a585ad009a2a0a204c5370afd097649087f68297052c00a825d029608ec204425d84ba138c3928687009a483c26f878517922f1c2958dc284bb1c940268b29029615e4392825d009a2b745d982f30bda451c110828f0ee5097612e85790e451c962bc8725009a09742da8b368e4b13b42da825d0e47013460d8aeb17821b5607f8bac8c8b04dc00045798812052c2ad86450d0e19ac0268e030af22f2434b860f17951a1e0268a788c8b09742da804d029619143358bef0d2e2fec2f6860e8c8b09742da844b809a2a12204c77b029509760a5801502960f840a5825d0d761a240298369809a29fa12ec6890296014c1b483a3009a0edc91386d50bce0974306840884bb18cc12e859a88134bac225436982961af4905860d06d1052e026868902960b6e2ff81d58b661fd20a5c14b0d12075426f8187198507560ea8725009a0c3c2668bf483ab1c940a581d50d121434026818717e907561bf872503aa01343228c0883ab1c941c187230d0d052e02686890bfe1c942da814b009a30120a5c2db081207540a585eb04660c3c4a182c1009e38ec13845c58d7618ca204c5c508111a1e0268c088b8b0b6c392804d0ce22cc44f48095812a2e9a204c04d0f050b6e392804d179a16d4602804d0b89075602687830fae0b6c3eb8687097a1c941bd804d0e122eec4f488c3117e300c5d387510812075488b47f58b6a30123ebc37f0d0d17162e28bf48d0f01343438783981201342d98bd685b71c9427682da8e4b0134389c6890b6617fa343c04d0d1217fc343804d0b6613b43894723809a1c4e598804d22aa1f8c3ab89e9024644ca343c04d0d121a1c27685fe8d9f1a2406b4687809a1a242ff85b3009a0e0c322cba717762cc407f8ae48b8b13e40c343518abe0d421fec0cf063d0da600d85251b190d461fe8e0285f74b4409a42e786a209c2159c5ed056504f65a28b9910222d5208bc449230d013602681170b2a171417384f105f604f41ff8368822f0dac17381170b5204f45c785c509e219145a8882b1681191608b85a905ce04f42e284f116ea0134536836906db1afc3d7411786d6013408b836d05ce17148d48b8b16d216b45b083ff17322e2c07485fb0e461b3c3e145c5827a0b9c17d85a906ea0dac4eb42fb85ce045c09e804d0c8a16b40a9868685cf0bec17385b50b520db4026813d0e250e5e13b83971df61712391ce0308be153c779471382be1a342688123012a167c11082d118650bee17382fb027a01342ca855d262a0ffc4af855d0b6a16a4666807904ca0b9471a42fb85ce16d42d4804d027a0bec5278ced1a92180e1ff928485f70b9c09e804d05f6180c1ff85a9009a006c9428a490bee28c44da85ed08be380c10884490a9e3ba428f91c68c070b9c09e82fb009a1c4c1ff86028e2716a451d460385ce04f417d8405810e110217dc5a90b6a013400d8a1b199a2a942f6860323aa10141fe814d85f6053401b4603809a006c96e8e03047a198c2078ccd154a05360a681290fad0b9e1b68117009a345c301895f04420b9c362c1230ce713c42cf42e786da045c17384e306ea28aa173c603009a165408b86730b5a0b9c1ff8cf685cf01342ca83ff009a257c110811705ce30d2339c13d022e0dd45254603827a180c1b681171a2e013409184f10ce61b1438989090b3d1c4e2d681170e2633da362c4f10246345c6b68d0f128e127c2cf86c50fc519ce3018117027a) (ReplayFast.packedGroup 6 0x22231cc055235602222e4c63908dd15ae2b585c890e3002460e431fa63a0c7a436c30908dd060e00480d101a6060a433c361106121865668a931542298499a8ad08bb3317c13b8b128b9301c42e480990bb12176042871088b70fe42f1845b08d51e565288a01148a29643ca89ca90ab166c4b4884690a310142d785448307186c428402f805e060a428c099076e26444338901134e267445e88c8869b08cc1a6481d9a9e16c469f48118b1a162c856461da1d2109487745698ad2096e12d88108ba30334067861c8b930ac403885d10b92034440e436d8aca0db2423c2df063d210e6768cf90b4a3392013c607004d20fe0048c0e8f0b178c55187850ba91bfe5688acf2506212456646fd8dfe1bf241cc5e308e5124622b8490906f168c52a48358f7600223b6c8350ed91eee34a87ba906b16d42d98a42906343bc7d6842721d1053e4a6814f1a9d0ff606c83fc90430c0c12d8820905332bc30390f68843438c7d6842121d1209e842908d0c4e4222411d0850c524222410c66310220c0a37fc6ff0b5216bc6ac481f8e22166a230c46126f120762b485d922721872408c45b1545060e08883d10d061f8406bc0d7030520168fd868a8feb2c4c2d88b208fe3223c62f479f8d364bac23944318fe21e7c210843121cd1fc68708fa5084e437a3f0c6950ac6126a3ebc6830fe1126e7cb849b006d1eae295854a8f3f3e9c20d8faa8edb29542d88a448e531db439447898a1a10a23c3c0050bad1e1617282888bb3175c2ec809b00e10bee02f82fa8f070024566476d8eda33a467b477380be0d7401981348e531ca467946ed90d2037416c86ec8ea321a420191150072084c2428ee921f91c965728c0901fe2e9a391c3f310bd1a3627c81f11b311a1e29286368c2f1aec0b7460d8a2a3b52302d115061200e22bcc4170af1180632c87508aff468453244eb8cda13aa29bc6970f7500d627b8854805b00b401a424786a2091a012c56700490fc606783f0828f1a7434d82c1028e0afa007c06b001d13a601d84e8806b007c01a41a9858e06a2225c0ed1dd9103627a840c87f71a3452643cf80360f3a1f8c0d307f50e9e2f880af1c390db695f83f085230b0414882be869b0374434829186020a42193d0b90b350bc62f48e9b0b01018e059806285df19b415a919d126909d61fc840104e9089626f854d0205084617988ee84172314220414f91661eaa06bc25508464772004c0d7029e002430182ee8013035c00485a9029e013400d82ef05e208941058b3313d6048c2788beb05a217b411082110b3e1c8c29b42f181ae19cc0a742ef801216a40268bf704171a1c0a7c0090b5216bc06b804d1806300417782f10a0618140a78bdb0416443c3f091131812479c6e142ef801201342d789e905de2cc460480958ce20252177c04d001216bc177837b17763024467880c85e3013400485af17e90bbe27889e883cf13d42bf400983ce01345fd860103ce1c94225836d03ce013400482f10c1a1a0c1778a3285e30bc40f3804d25520db42788b37180a306c09183a722a90bc60f3801b01ae112c00484f506da01341928683088a48ac136834c85df14ac3c1400983ce01344f7800903ce0db4202804d166e30144118be08013079c02689ef03ce112c1b68405009a4aa46098c0517c2154c24f837b178244443f187e10fd61ff412987c1241a444c3a28c1b001208cc88a861707e64a02004c04d03ce304c2a98aeb175a0ea484e88ef266a0c9c13b91170912148c17782f10012171a1b6c36d03ce1c960268bfa8e4706ac999436d8e460134344838908960db406b472381ae19ce11d82d08c1b4dbc5214225844a19cc30685a914d919ce06b8ed9044a18342d78a6a8c1b08940f38a7084d709ac2d48ac0844b013430682250b522a0a112c1e7009a089495480d704d60ffc16892850442055433989b68c1b1834343ced901ad1836026844b0b5e2a02302c2250c03181406b444b83ce112a2bfc4a50a56423a202c4e309e228aa135cac90b4a2b0a112c1e701ae09ac55d8ed904490c960268c050b4a3032135cabb0b522ada0a7c683029d08962d78ab4829f006c112922b07f2100401b814f04d5082e2718bda83cf079c105840500720c3c2018635239a0c92202c20b03ce02dc1d0830f080a18d2229c5a506d10c569368ba68417079c2f5820b062a135431a80af058210dc15e420b88a6079c06b830f1002105c31a860d0416137c3ec935c8417035c0f3830f0c6a18342f984171002082c300445383ce035c20b81e7061e114c31a93690d461a1c4a182330afe42e2343d26b08a6013475c445383ce035c043926b10020c3c31a85f308a6111426f8601957e15de343911688a7006c9a980da887f22ac1384405861e17ac16082bd04564cea1b4c78918210cc60a78e3c8653006c19441e781ae0cc41b485e703ce013416883ff08a608842248405047615dc26f843e8aef47ec34587e30f822b5c2cf812313e50da619885e703ce035c1b486bb004e14d4246845e865308ec194455f89e2279a1b4c33106d2035c02683ff080a10fc1c6855f0caa179c22983ff0d12137c2858577239a18d497285f310ea1e0a198c1e7077a0cc4300836906621c8c0f38687100a0832391c6bb1926453418c851f09be3a94006433183ce01341984687809a23e22e5c4f1148d)) (q (ReplayFast.packedGroup 6 0xa4110822d047209b412f8341030621c4031826906920dfc00488bd01ae0edc01690d521de18a4567402d93864ad401682f301f640c2031c37b00120e0445e83b7076219b41e8849b0b3612a42a785f30152016e84784430a3e0fcc35a92130ae900a61bd8381005600840c1808300c60944133825500520e7c1a5832d0cca060422089690282108c28b92e900b64a64181402983064a64014406386f60e04015887100c6020c1cf8009117a060c017802109b60d2c42a813102560aec13883d1087a4a0c2cd85f3017e1ac410f8135005211241b641358fee1f0494d8c1480c70084143806281f705c47ce406386f60dfc1c08083073e00ac00488bd03060edc26d834b026204ac1e888550f7a018a06bc14f0f2a4a0c52c40a989ea2af2041c381005600245434063a1aa1c3460c402f8012301a015c02106f600ac017839f1d1a018c119834b076e199432c8f190466158c43480dd016e09d41318f3b1899020641180810151018e017838106fe19b4031822d068200ac1cf8e8d04721f84041850b09be09a413682210ac61a54010841906f6096c3c287bb05aa11742a1853d039a071c88c809d015a119c0d086670e2219bc6f6827301ae232c45e868b05421f8a06bc3b701ae04ec07d81351a6503ee34587e30ffa0e544fc84b90f3d020e031826d088a0082040c8230c523d0a031c021005e00ac2b1839f06960cb4195825b1d1a0b6c01b808100c500be0178021046600ac1ce834b0cb23c64332837b076e0ed42b1808304ce09d422040a99e623eaa041c02f046600ac1ce80fa80bf158c0418dec805f00bc26f81f90c2617cc1bd83810ac6017c71a81e900f22ac488b8ab280bf008401785e307020dfc015805f0a160754764856303f21844309837b015209c4379807914f9075692c843d08e502a62f18847225a032c054846f104211741a5853b05e9017e2b1868324561674133805f0802110202fc5e31d9219b441087e0805f07e4309837b076e00ac2b18585004210641bf8381057e0a1c017826d04d238d40f4807900be42c481d90d51f5a432401e8175212900be010802b03f2184c2b1825b0bc63b2415f837b07020dfc8b3830306961a8c0ea8085005d07562f18271225a032c112846f08ba075215fc6830b3a0a1e133844483f3158c87b8dec83ab178c138931d225a056c2a687a8826b04d451a413ba1ca3ec487990f100964d3209ac82702da1fba06bcf45207240f481a80410df500ae015834706860d242b1802107020dec33685e30f763b24360845b0052094410f8287059a00bc067c5e3015a452c237845d1ff100be00d881e80570dfc010802f010204d40158267010a207a02fc851156100be1a383490ac61a54010838106fe19b4017805f05f604d434185e30056033c1d382610506111428581650a7a036c3888490819f0dfc1b285e30cda1a542b182fb0d0619bc32b82c307020d1c1a1834906f61e1409d845704e21eec176931b063e1b0429d85d70a8e17cc26f81e915621a2c3f58745222e0f0c5e2402f88820082016c405256d00861c0800b019e0dfc1c0802104da099c017839f005a035c07dc4db069500b61cf804f005a07341a58e8d03ea1c440fc402d809e01440c7812b011220742a686a122c200b42e4402f86f60e041bf802104de09b4133802f001213745ea40d780a202244b4859a805f013c017839d01f500be02787d70bfe0edc40e81e906c2435480090a103aa0a6c3fa40218cda00841cf80d7046600bc1a586650cbe196437680d7046600841cf802f069619647468f190d8e21a206bc2bf00420e7c1bf838106f6102400488bd076e17fc1d880d7067e0bba06bc66d019e00841cf82bf005e10241bd8381001222f41db83b10bfe3a341bf86650cb20cb4210850d08620c0c06b860a8863016c92d92e90a86119461344218c02219a204c2bf005e00841cf856304b60b6c8ce8406867f1a0c3c4402f86fe0e04010866d026204ac1a18349057e00b41ae802f0a1a10a42ff42db865a0cac331839f1d1a1e1422e8878859b158c12887a2857f0e0420485fe84370b340b184808277158c34a86f30b26175a010c0210276086c119839d0be20d2c21f826309b5086e010813b06f60edc1c0837f05b62aa40f483b10cda0cfc28686831356222c3f887f504ee2ac4252870b057e086c816433f86f60e041bf8aa903d20edc41884ef0ed90afe1d8821b0fea09dc44240218ac60dec1c082db155207a41db87350cca1964195832d067e0d043b983b508620084181846108422b12010c5e50042016c1f582bf0582098c79d47738f0a117455847358cda0e041bf837b05b62aa406784290e6a1432210c5b11a6504ee1c082db06f60dfc0678aa9076e07a43b9842102764ccc55842db87020b6a210c50d06c2108240ec7d70a191e7e81a8fa502da421a39ac3b70bfe07a41d88683086224d400e87351561053e5288a550bee2962067c37f07020dec40e826f10ee013c067839f249a0732067c3b7009e014404480cf0f3e143c3608e530bc600244b4814e90ef0e042ff8ab510fe21da442d06502c63e4243fc5b50b6634f243cc39f1042016c97448778b62353a40ec38106f61b041bf866d0bfe21dc1cf87bb0012207243bc94d0a1e17fc3b683b7040207a42108fad21161dcc0b6903a8d0f06cc343487580aa) (q (ReplayFast.packedGroup 6 0x15bc07086bb1d36061c10693490a92137c2f986090992147c21a83bc830307d40c040e1864e1a24010838901c21a2499e8087237e0382096c7570ffa0b0a070c0710012178c013812d03de006c9a480e08303178c35181c308de026c22b868681c30e2c22b80e0825b15bc38987d9064e1a2403880090ade13f437c868b0fd61d1409686a31b4613542a485f305da1694487857707860aea096c07100124d240138087032a0734056801b0bc6110423380e183660872038c02700e20c9400480e11d7a008488a803908ae0d04094c0b70742221c18481c881c30c940048ebd004e01c41d081f1025a221c094818080e30cbc0048ebd00e20ca426f856f10a24d442b1916b10ba1112065c0e10e4101c62b78713004e0024192832909be07c42a686a31ca2370c096832d0042178c2b78087033e01c419f928508ce0942038c32909be0c941938009004e07c42a686a3025a116c7288dc3065a021c0cf803700e24a140658251a2c60722065c5e30196119c138825100f5067e0948779033d0ca6010832700121a2475e8389004e0ca405b83a1064a00240f8812d110e0724086818180e20e842f19115030218121a0c1790d8e0a0c2014329864e1a24010832907110cfe12182130fa50cc62f1846f0baa2a8c0568018865f15bc38943298ade1c4c192802703e2008400483af25721a8c75e812d065a16bc954868b0fc61d5c5848b6f04460ca2196c5e308ba14b423780ad01b61eb433080710356371a195c129066101ee03d85d486530a8419b4165816e1afc0b281f709c10c9e0138327059a0c9c01385b30ade1b3c649851f07060e6c00485e30d7e07dc94688510b5e0bd48a4826118361fcc21a83a50be600341318598864f49ac192c5af17f50c7e2f1845708d50c2608692bc8607400c01c42fb8bd21af48a442f58ca63c92096c12d24b50bbe085924485b707dc05b92c30be2145423742d5816e17c40fb839b07064ce476642cd8bd20c646ef925300190b0e122841d12b106061158180857f0bb426642bb8a9232d2157c0af0575009e2d285af00122a14541802714fd02be74d86bb0bc6117415f846f015e0abc0d98636857f17c422e85370c9a09946d981b2857711742b842a186462eb2143c56323450a1613992d684eb177c75442618b5e0c92031c04d00c5096e34488430b661622116c5e10459090635f84e684771a544a0423980421f3a036c41f00d9003e024800e846703bc79b422d81b2206a10fc32f0a51080e27a8e8683cb0c242c341d5816243020c2c48d02f1060e35d92f0804f177c0134181850a09820a7c40f0aad05065f1867b181d04ee2ca8008826b189414e41318c7209c2095c91b1ac904462ec8d5c81f73cc482140d7806e044408584d6817f257c00440bd889a407a05dc68504ae2112054c7111bd901ee247836280c730142d48c00805f09cc175402186d6018c017802107c215e2031c021005e08ec4af85090cc6179c1f0807b03ca018a03dc2410651018e1bd8381005e08ec4af8009117a0edc1bf8673129a3364287861c805f0dec0318021005e0e0445e80090bbe1a5427581e880c700bc1bd83b70042018c2f486bb09d60ec4137863a80c70e045438021005e1aec0048695017a008401780091052177c34a84eb15021694541402f870200bc0048bfc805f0dec031838117fa2ffc1bd837f004200bc4a1827317720a4c310855f0fe6445c8aa84890fc61fac3fe8745078a0f0c07682cb05f21d1c5d28395116e1e9a031cbff25c62ee2017c02f0042177c34a838106f60dfc72984f300c601ec08193490106347203dc37b07020dfc0318021076e00bc45e85df0d2a394c279807b1a3a4d2420c85bb0c42117405490ef21da11dc22887530f1a125c07580f11f5a09bc86a40a98bbe1174237850b015a0f32041c45d1df20f3203dc0210702018c41485ff180e169c607406386f6018c384802f08a6008465785910de601ec79d406380420dfc414935d17ea00841bd882923f61a2c3f587450b4a2ef41e182ed0c6a17cc88b8d4880b709cc0d082ea805f0e0455e837b005e0dfc01081e90bbe2abc22e80bb24c217cc9ae9117077900be4148021870200bc0048c19004208ec1688381005e002402d883f0b562f5202dc185004100be48e80218702016c0048c190042016c1c0802f0b4620fa02dc0210702018c02d8083015234cc0408ace8153168c6034083959634a4040c45d0071018e1c0802106f6016c37e88bd181e306472687ff0e8a168c62f8b13042232aa02dc38100420dec1bf86fd00b6018c2d285a91809018e19285af1482329c278880c80b7114c384402b819a174410e4021805600840418233069a037401c82510bfa166a016ce3b064d00a605b83f910bd00861bd802b001200841c0802f005222f4438802d070209b494182210012016c2f986b10fee1ecc22083f3161a305202dc25f0b3500b6016837b070200ac00488bd005209b41db83b110e2060c1a0834504be08e41168349044200bc010837f0cda0f4424d859b0952153c2f9896900b613d4360820308821f74729402d86f60e040158871030600a41a0825f04d209b411c822d06920884017802106fe018c0168009117a035c1db81830a161bfc56787f70ffa2ac425580810a32068443040818a7e1f54040402d86f60e04010802b005e) (ReplayFast.packedGroup 6 0x53c159804d056d0c260108b2e8567083c02c80b10526053c004845d01aa08b415942fb84ee09e215bc14f064e2fd2041c5e90d7a4484041800884f317dc1c882790e8618f43ff884881070bec35e880f01060c220a7c385029d0a0614e8e7b0e81053e058805905260dbc0a742358b760022107c20f070a3472107c04d17cd052e0268d1c8163052c1b780b0829708d402c814b01020a020a5c0b100b208d40a5820f1a3a0c9c68c4281841e02c4140832717f90a060588059046a052c10780091a7d08d6571820f009a2c3a107c385016302c410782351946008402c83a116f6315c2108d52806f12ac9768036846b013402c841d00e22fd2115ced900a5083e05881d5961e013457140c986460ea433b85fb0aaa38e413c87f70ffa4834381849d019105be33c8671160102c61bb80b115c503560d584ad1b8d02c61b4816f1d0602c4208805907421a5c334841d0be202dc06a8413007211543638869045614bc3a8856d035614e40e5867f25a1035602c8e83083a0e8488a803919360f9c22a852f01ba21a41d3820e816319f420880b11c7616742b3802c81633a0c2088377004201640588ee901aa4dec31840d580b20ddc20880b11dd23a0c33e866903aa035411a84a681ab037402c40b181aa02c40eac22b23a102c6741867d0cd207542b28281035600dc29780b1056e0c04211841784c6166a140c6610a3a10c420141d587421a5c33385570a2602c411a894523f20a0415b81d5069d035633e802107421a5c3348663082e0ccc0d592d101a9105e33e922a8823020402c4369960a347c6478c430752105c09780588607154c3fd863f04f1091e12382df0605091e4348437080505be33480590d6e05bc12384110d2e310c02c84110d2e0da420bc02116d50da602c84110d2e347c64782b1875204ba123cb050bd24bc20b7c05907420ddc571405980b229fa0aac3510b06091a02cc04d06ee2af200ac43f083a17bc3358021002a05bc11b841712be44fc221844d026e01641bb82b1076e0da41e3815503d240dc212903886d30edc010813708a2114c1b485ab051d114e81e90370c4a1ca4216903104de3d12228c8410b5615fa226c443070e08dc02cc95f00120162221c66b0bde1aac21fc65b262910c622a86c6883b38fc05b83a10bde08dc2b08290881f103c633412f883a047c12287550eae48b43b8812f0fcd107605b83a1110e072c0f186e8881f35bc207841d196610c4176843f258e09cc6a38acb08062c6417984cd1ad510fe21882ed066a10746598d47159610fc58c92a305e6355c4858d6a887f1f2c218c41d19660ea41e181770ee21ff43f38959034209cc1108acb01ba2c6413b8d6705d634a2210c3a9016e10843b887570ffa091484b895888434c4c47781e305da309443481a10ebd10761b78c0e86cb19ac1b2440f80422e32204cef100e21dfa202cec90e21100615882e90dc21e1a1a2c02101d10476330866302390cbe280844484370cbc5c240bd84360d1405e43f98d120134193838887db00241ee43e198320c9c60243c7878e33d40268bd287a309dc1e6d07904890f1e1bb8bd2866309dc77b824485c72f1c026837719910b562b18fc4855f2ca41118adc848733e464083a9186d08565498aad15a20fbc5504115842a04520e6c1cd039204349284213809a01c20f9c2130042090a0b2c16505a9053e60e88db029e30642f486bd22422fc45fe937703ee3ca40a282e303e605ac31b414f829e08c60a08bf0829f08c4576414197fa11740a78c190b22303c2f1869513121aec05786d3055e2f8c0a08e5315da0fcc59c8baf093e0ee460383970aa2254c3d8414f950e2ff422e85e30d2a053c5e1860f1926193419843bd8c860a1417b43b587fe014a0a7c3bf117a30745d7802116720ed428f814f17f90ed61da802116720c8c96986b504e61fdc3ff87fd0e8a1c0c0d082eb04622bb405b80590806072417683c6846330545fe85f705262a1c5f88021167208c40a7c14f19262f0a116c8cd045a38d21cac223072900461db8010872f088c52f423195da307411887f70d2e2ebc3e087fd064609dc96b92551786301c1cd823f8d7e0e3a118c51f0a564a0c357414f975e0ed41df814f0fee0ef496c8c1513124a0a0a7c3231dd2236c3fe87c10e064b5c0d082730a32146c175864f0cae19843328449182a4a6c1cb8c0715da08fc06e8231029d0ef65e18baf261a4b6435a92830a3e3bfa1dac5f30bee17e460a8761181d0e761118323124d0e560108b388717272c13b8a008703406c7b9816320a50d2e2f0834a82970c2c0a5437fa6b6272a1bdc48f0b410db6018801d048502ae0f880aa86d704a488a425d84ba1ac2155c5ed07fe0aaa1b2c6950bc2183a1a6c5e723aa4d2c1a88036869715743c3414d8bce47549a5835102990d1e14c90c284cb157413240838bc6020a1a2c001089a0a6c815421d8ac60872059c401016631e21a0c4f523460fb4250432f972e168c5c6432d8f42147c26243298e6e12ea192c5d1108d09462b18250861336ac132807924820062161c5f30a650aee2f18dab08ba01ea128c68504ae0876388859883df3efc074419f8cbe19440d3406f8d2a01ba05ac0b50802217a0c3c5f104561214979852e81c307c41d7407181c201c40138009061e100c01c85d30c6903860388009004e))))) (q (q (q (ReplayFast.packedGroup 6 0x23404884310246101c473885b11c2108c48180b911ee35ec39e872f029e36dc4784431811a024440c8809102636543b3824f197635ec41280b91059108e04680910246478c20388ea883743f48b24413870a0dbc46c44119b2a0fa2203cdbf1b290fa6010889887cf38046f886271c110f561218b62870303ec1c043bd98de0b021dac0b7026d0e9e05d83cd06a90e561228ad8871b26ac0918a6287130b1c298426180420b82031c26100c50da60a580210246085a0a5c14b149629041b0c5af081d0d7e572832715d901be1d0806e86b70924280826f08890d561a6837713b90d460108388869b280402689dc861316c407f41c190020ddc4de40ff81fe0f1c0e0818101c50706109834d144103fe0e08351144203fc2d780e281ff0c2450e85e10cd60d445108695005e28544d68989083a183c51189f706c2270407f8a0286a30e14501835113820bcc01080bb13ee288c4e08a0302ee088c121435186a20e844d64351861228742f2869521b200ba184c309069b0ddc4f04309846a2882181ce97072d037e01d80de84b30fa420341d78ace0962083c1d7020d0b8609e8b968007184400141e59d86079216fc4f11a7d05f6023817c85af0ea41de424381aa090c0714175807e05d425f428599020bcc57e424386ee00bc026818115520f1c61b832319f219ac2f6841d15fa334434b860f1902090c17982fb11de33c43b8855d00f21ff414240d581c603540c083c681ab038c45782d714f2055420e80d515ba2f5c5e88b9f06460bec1c2828e85af29e45ea8009115e055406ac0d51791038e5e680e306ee2f32071c04d19c5012e1118553064609dc9368d69124e1d6c3aa804b049e1ccc9168cbb053a170c2e387e701c60b5c24181d924050b560d0895c857735dc1d48cbc854f013410b82a7081d0ace4e5812315a90a9e091814a84831e7425d422d8442088c1688d22843f0a9c57641c1804202ea0a2c985005d02ee05d89d9045a05144ed40bb838202ec11689da842b181c16a41c193aa060605c802e817700242d785a513b202ec4eb41458b6a16a42d789d113ae3b644ea411d9ee205847ad40d380422d8a068d3190af902e60688f290302179c35d80b923922d4c24788590c3d02e635d80b900a60ed410f82d08173034c91381810bce1aec08e82b30c2e4d2c05c411d81a6034435d8f290302179c913846f091614d2069c0d11e52147c74d81810bce1aec069846f197e122c3d584cd05da0514004821481a7179c35d82ad0c75034635d85e70c7609a40c085e70cd61aec91380d312721424282853f0cb618ec12080d10d8614d2068c0d30a12196c35d85e7127247944c282bb0a0a056c8e49227030207040dc811d01a20d3215dc37701a503f633b900e81a703f4069819b215103f691381810bce1aec07e80d106bd03f635d930881a7242c91180d301fa0ed40fe40d38632242a068c0d101a6187a0c0c6bb1b1a0c3c15d85e70d2a19ac1ea86bb0f7600840c083a2857715741c6866b0d761eec794890b00420c3c18c85dd07720e8a15bcaf516460ea457c42b381ee4cda153c395180d0a2635d802e84f3008459b42658efe191210ec2df0c5e087430d41cd809e073209ecb6f005e0024153845d051209e413285f302790a9e13c85ed0d2e19ac3078a70851309e4276845f078d09e61098b828267015c08681bb026508b61bb89ce845709dc18140bb8176273a10fc5e72495086e4c4802e842f2dfc10d420f8cf2403a0dec44f08961d1a0bec479083602820a6c5250999037e36680df0f25020e085805102fa020a0a5c14b26be29120a5c5a5106d03969aa8d4e8143039437880a081670b64058c2a70511020e010813880b323348368784805f00bc18480b1010600bc02c8bfb05e60a4c5f38ba517fe0ea40bb820f0446053c5fa4059816600bc0108b2f17fe020c0588ba500b24c3c5fc40b3805e0084597814b016602c41108223244e2fd20a5c14b010700bc0418bb8829700bc0108b2f17ce2ffc5d280c900b22fe2059c02f17ed01660178021165e2f9c7418bff00b202c45d280d5069a2fd4038822317fa4b1c139814c805f020c0588293005e00840a58e83037a328462a8d5116f2085c6a280c90166352a10bc02116f202c462a80831942085c6a5930f0442088c3bd8d3c842f00845bc805901620a4c62a80831942178c2b480d50ac6085c03c8d3d04e60d6a0dec14b00b2087c2f1845d037a3be43b085e3080906f60a5821f01620a4c059c14f06ee016406a85e301061b040de856b0166002a0dec45d0bc60aec03d864f0a3606f43dd421f843e0ddc0268d52843f020c10f8377009a328a10fc14b041e0ea4004837718ad083e05882f300420f0c3b8876f0f82444c726821f041e03a413b88490c7e09e210fcc530bee478442486b5089219e428f8c631875083e1e187710ffa02c40bb87e70442088c13b8d3b0ef6350a0a7c14f12bd00be0a58377005d053606a845d00f20b8433080b30bba36aa017c0b1010601346a98c571946083c010814d16f634fc111922f261e00ba0a6ce830bd2020c02c805306a247549a5814d077208ac1a682d1071a087c01b81ab0caa115429a86a323d6042c1aa931709fd00be96381a1005e3532107c08318ae0ea4651414b86ee052a0a7c45d0459020e02c820f0566053c74180828567) (ReplayFast.packedGroup 6 0x246a06ac69f225a1532057c01b00121934352931d006e19ac334800b005e1034135403784de098c33480af0036103c06a80371b1e00fc25e8ea3109a10b475580eb04fa3a9c2468524806f0c6401b82630cd202bc00d840f01aa1f242c780e306a614941f88da1007e3bbc78982d303c20a7478540e38cd202bc207858d0b1e098c01b83190636006c3e486490ca20d9c78b816b0185035613480d39cf2163c74540af8cd200dc18c805b809a0d4201bc3750636006c3348037081e016c03b84fd265901de2d3803280b719ac3348c06806f235432680090b7a06ca019c021006e034c03b80330cfa07dc01786b903b60ea44c2914f05c6141407f837701aa038c05783c703ee19e4142832300b6048c24f8ff1048a0f343fb875504e6212436582f717a102be017803303ee26141718679050a1ae402d80af04460d341878adc80ef07dc03b8c7d02420ea4619412180ee31f41428033179e0de407f8123154a30cc4ae83cd034209cc03b8c33199a04bc1758afb04ee339a06ac0330cfa016c21540af82ee1dd48234077815e2f5c15780330242035412183c7033e00cc33b8377070a01dc5d9828f0be649f471c81e30fee29e41d0812c81ab0abc06a83c70487168c12142db85e60c1a157c021050b02bc59440d5806600841bb8b2901aa0c8c5cf40d580660ddc01082930302038c1578b290aa219dc19b875b0eaa1b2c39884b1072d016e01080af1652016c06a81f7815e2f5a06ac03701aa076e0578bb281ab1a6c01986a901aa25e41e340d58be203540cfc0af15b9035611182f302ee034e5cf80af86ee00ca02dc5ed01c500de1c28033806e038c019805b00e100de01b805b809a00ca01bc56f00420352019c0d3186e33e45548335006600dc64083c7075204bc57e828502ee088c1ea403786de2f52019ccd101a600bc0198afd0302038c1118c370bfe33e4554803719024c3c9638e4b00b633c201bc1f71b323ca429583710a1900ce0ed80af19f206042ff8033155200845b18c370bd60e8405b842119021af41898371234e067c17a840302ae38ec1b3403380422d8c61b81db155200cc00e803119f224b41d084211dd200dc64082db2409076e4968f0503b60d36266802e815f02bc66c40998132026c5514231846230521a4cc5f04462d1a0e9c5c101d1035606a8b28837b06f41bb8bdc837b103c0268bdc81970f241e182a303a6032a01ac03503790ca601a8f3e85bf00d43ed406d806a01b2007c035001d004e01a8012853f00d47a74233806a08ca14ec03512610a6601a8b1e847f00d45f6418d806a0eca00bc035002d056601a9176829f127c19440c18182442a09dc3ff027504d671f80088227044c69b804d17e5044e1bb8bf282030404244847b2201040687f847d220d03ce265815881cb0a5c14d909a81b7036c14c829b1d6d036e73e82971d01029e34f86a707be1f2202ec79b06920172049c1131dae0402048c18d24ad023e0a580e526ba0b7c2d1840e811b1dfc0268408810300bc01a8081011a283c0498a51004202ec41789b901e6272c0538a450122023a053c08d141e26e41cd86bf0cd617b49788a34811f008405d808d141e024c04089b901e6272c528837f067a0d541c5875b0eaa0c8c127922d053a200c1c84081811a283c047802113720e640fb8080811f0234507808f24d62952047c0210176272c047809314a229142a98221014e0cf43ad824f069a033e09a8330814f008404789cb148a024c52880bb105e029a025c0350095029e01a809180960d52047c221019e02443ad8755049e48b41a68021011e008405d8323012629440468a0f014e272a048c2210042024405d40cf8442008405d8fc1011a283c0678399087e08fa067c34d004202ec4e587650e82024c5288221011a283c19180a7853a4b8417683a5001a26e2049c9b9011a283c1cd85e3012620cc01786bf146a44848a4845d1b564ddc03c87ad05b6033c06d4093811a49ac5074091a4da0d52047c41d0efd023651a8a59069a008405d808d1396023c52a818106fe392c963930f034209cc1758a50811f272c1d4802101760c8c17d82f314a205dc110895f06fd02361d48021017604bc4dc408b826e020605b9338806b00d402680811206023401a808f012200844358d69044201c44af88c28103228c0478091010200d43388e0f0be6022c3b8808d11de0bb431288d31176177c2e2408b806a01343fe88a31b2a022a046c0090069022e010886a81030234010886b0126023401a8081064e00d40478091014e0df400485a912da23dc045895e814f230c04780910ef608846b488a2812749ac040408d809a00d2040c035009a22a201ac03510760ddc040408b844235a2040c853006b020439e922d082600d448c808f012226946f788fe810300d40408865005e104c48c808d012235ec4cd80b912e632ec1f44081806a23fc20887670e66252c20e89731a5a02044c74035805e19a435c80350da2069c049808d01221a5c05380b71b96106c6eb40358826008435c8437006a21cc14f885710de022c21188928117022c2c04035870e10c40918407029e00d447344378a0a13dc0a7c08f0122053c439887b10ae21bc21188930172220443e889f0cf237bc95d8e0f0ece147c2f98733102e2232211c08f011a02446bd873d245a37bc44f414f8126)) (q (ReplayFast.packedGroup 6 0x4c92046c0af03da36a202bc0050219002e01b8edf1b2e10e401b8edf1b2e4dac00586e30e0e001474c8057011a047c06282710cd2020433680bb0cd61934110814b07f201348ba86f90a8a167a062c03702fe064470f84931cc1027e33681370d3e06540c880938a9a00ba046c0371dbe365c0028e9926d6015c046803701be3732046c0371be23b7c6cb80051d324dac0468033006e00bc25b85031dc5023601b8df100ae19ac334866d011a00dc00586e30e0e1b74051923d00ce024c70f8037023239840db81071c85024e01b8df1013e024c25b8ee2813f00dc6f880a31c86344408280f523063b3c16981d9002628dc14f8ee71d6e0064775405780161b7c90e923d0dba019c01b86a702be015c6f8817102da058c7718e611c3e024c04f80f523063b3c16980131dce1f540d7853f06de47aa04fc0371be219ac35386690cda072c0464093806e193432584630126398c767847905323b9a02bc03700ae381c6e6405782be19b409b8037248606fc0858e6102ce387a005c0370cd619b40058c210d2601f403f8e811b9a00f40af8df1076a0172005c037084e3b5a003c005006e36a47558edf1d1e4dac1269364800b001c01b866b0cd219b40028edf042e071c0fb800b04460a546b08ec105e61b841b78caa801700dc04f936b000e19ac3348005001610640fb8c210dca1d3c12f8edf0d4e1a94336812105820ae437082e706ea0a9c77a8e01036a04dc0df8e6e800b027c003825f018a0a4c379829301b6071c002805706ea03aa02bc66b0cd219b40a583691bd245b402b81391cae042c0b38e14800b071c336866b0cd2085c01b864d0d4a088c6b086290c46001477540c584be00dc00386a70d4a03141b786e1024d031612f8037013e001c33586a70cd21a94336812d0dc20b9c1ba8357038e0484153814b0582056431480c5197a37a474283c106b206fc72b4159806e37c470f8359037e059c73040c58dea1b9c393803f087218a482480c5162104b612f8037000e1a9c3528127857204863358669038e1162002c2e9000903ae37080370c9a19a435284010bae0482070d0490163031424b409f84be001c0e386690cd600dc6cb8da90c5235844cb866d042e03c435386a51b1604b4944822305820ae423386e11b4a0b9c1ab84771b36360416481dd02b1001e12f809f006e001c6cb8edf087200cc2c28e810dea1b9412b871b01c1027e01b80071b2e3b7c21c803301d6161435386a50c463bac76b844104be3a0437a803f0dbe32a490e8edb08ce373416080b101b6027a058c5d30c29001e2c281db000e18a4785842d0066110401b936b03ee00fc6108ca90dbe3c6c90e8467024d001e0ed858504ae02c420c825f01c200dc9b585850f721cac8d286e700fa308400381f70ec63a2a070c5b90b6e009e34f866d004e00bc07083f883ef097c74741db9b52076c01981ed884a36820edc2571b5218a42c2866b237e36b40ed8c05064e00bc28187c883b710646d48629006e19ac35386690d4a19b42dc8d610f72469412f8d8b025a4a241608da108ce4ac46d241c78c9a1a94026800908021f920ddc5a306c1067e3358669237a002a0b4c5731cad04b66c585731b3d036e01b80db1b9a370414a8dc882430f747758e93052a3b2a032c19100c9043601b827081ef163c20740d59bf6163c6f540d38cda19ac334821706d247ec2cf408b81160172059c2c71d8e4152058c033015f10e4058403784de02bc01b80331b5202c62168f0a815f00dc019826f1095016e2128032808710bc01940378036106401b866b0cd219b406a805b04c609a413780d3008604dc0468de91bd637946be803f01ce059c03e80af0dba04fc8dc8df505a61efc6fd404381aa016c13780d3006e1a9433680b11b0e02cc9398d81021a010a059c26f04c602c46c7805b1b0e035406980370c9a1924353869f0cd234440e4812101ee36040b48dad0a16152c059859906f612d2059c66b0cd219b46d0858f081e01341fc8c008163035402d80d304d2098c20c80370d4e19b40588e571cb204b40cf9245039200c405980eb1cdd02ce01f87cd016639720cfc66d0d4a0432096c6a71bca071c0b192731c2102c606a805b01a600dc353816702da02c40e392731bc102c606a805b01a6059c073826904c6106401b86a50cda048470a803f18421b8c38380b1021b04340dd92bd08e502c670b80e70c92194435386690cda49140e48e0d0062073c0f683bf06a20d9c3e682dd0162386a090c6a70cda49cc17740d38cd20204131866b0c9a1924352804d00121f2418c8317029610142cc405b84c61934324859d0cd2016c207826304de09a420c812d01a604846c7858f1b41048607586f50dba1b9c8dc8727024104b6755858f1e15048624a8475018a11f4292912722823aca02dc0d50cd20f5c02d40e398ea31c42fb8c6c81ab021c0178503088900de01b864d0c92098c2ce40af8cd619a4336808d1bc100de01b82ed0cd619a4352866d015e103c06a800b042e28bc185836908b2038c19e875b0e62093c151809d02420e5c1f98472824319ac33480af01aa03fe1b78c0681c719ac33480af01aa0c2c1b7821e81ab00bc0578037003619ac334800b0dfa13d4071832501a9038e186830108fd0356336866b0cd2085c32686a508b2035416e931d07ca09a47498efd0446) (q (ReplayFast.packedGroup 6 0x137c00e8005006e1a9c33486a50016007c1608027010a00f408189c301b6006432e403d803a0014353866d010a099c928810b006204dc51690f900a21a9401b82c109be1924328866901ae05ac00c836701b61f240068888804f1a9401b86a7003e0b04005800f000a19ac3268669004e22244e18267049245d422c401f8016001413384df001e00dc335864d0c921a7c33486a50cda18ec2ce808f081e153403280d48017002c00ec005003a067400f869f0125009e01b8de91be20a6c000401d803e00cc0078005006e19ac353869f0cd21a94336826d009e0734160877f013e09946f48df10536099c00e81310fe9007e0078005006e1a9c33486a50cda03e40cb826d031e0224027801f00aa0b0400e82b301b60b9414585d308e1007635280370d4e0b0433586691bd237c46fc80010ae60a6c589400f800a009c0cb800f0cd619b402683f91811003e007803d22aa1fa436c8005004e09b40cb80f90cd619a4352866d0036002402687c9003a010402380651c0a06cc2028368808f00dc35386a50582011a020c0050dd60102023c0370cd619a47718ddd05360d7a020c005032e078c03a80370cd61934324869f0cd21a9431d820b06d205ec0a5401d800a065c026826d006e1934324869f0d4a3a44375863b0416034a007c5f3007a445c002802704da065c07c8033031e0224027801d00aa099c02682050b6a16b40078e89085e3a3a007c03700823b4c70f8df11d320fd40074041859201042988dc48083081c9b192470e9647fc6e984b9000100f601e8005004e065c26f866b0c9219b432783f909a6151201ec005004e065c07c85f30d4a147c01e8435001210141e7403d800a009c0cb866b0cda00f41fc85ca807b00dc35386a5000a009c13680f900320ae40cb866b0cda00f47718e911d8a0a541fc8b14807b009c29f802e804f00f40138005006e006c026808502d6021c053403d807a009c28f85f30cd600cc25b84350b6a00242d9825b0c0e358a01ec005007a00cc020819d032613b470240418066001401b86a70cda013c13681cd013e37c40008de904ce37ac2da8388807b00f400280410312064c71e4041a4a600dc02680a6807b009c28f85f3000a19b426f819d086a00f4928810b007500f601b869f0d4a18ec335866d1be23804314810c8077001401b86490ca2494c3b580a6806b064c7024027805e1a7c2a5400b810e0016002803726e1001e3218ff0800b002c01d8005000e06440cd86291c0212dc7914007811a00cc002802f0d3e0eba002c03b006a0234019800b000a001c01e86290cd6193434f86691cde05b43128369010245d40268027044a201c88b8a46807b001c01d800b0cd619b402b86291c0204dc1b5805c800f00d4046800b000a19b40208eab000e380409b8047037e3a3c2748dd8800f001c335866906d1001e00280411d5600d4046800b0b0a001c023803d1c01011e01b936b0cd619b409b805d037e0a4c0508dd8808300ec314800a807b00f4059403b8cd219ac052800b000a023401a806b007619a402087c902ea011c03e8067009a32f203ec66b0d4e19b472b804d264a022c6f24067858e019c01982330ed20f0402686690d3e02040b98d4f0a9a13d468a849f04fe35da023c6691cde1da47178353009a3bd41e08cbc8083023401983750cd219ac0238c18807700dc9b58eab1cb202c403e8041007602bc7508dc502be119c03f8ea70dce11dc574407d80fa1b7437291af0e9e113c74e92250cd219b417087c906a6385c0e8816703460524040814309c619d4084915a81630efc1c180af00fa1b94373874f0e4e02c417e40af8cd619b401e803b007e37ac6e28e79026e04cc3d2805c80d719ac334806b014b0dbc1f0406b806e001413880050cd601ac0528293015e1f2402e804d264a37aa057c0050322066c6f584b71d5d0296002806b1d5600dc01a936b011a002c052815f032201fc6f586e7007a1c9c07040a58cda1f2402693251bd604dc0df8dc5014300ec4ca869280d700dc01a936b011a002c163806b05f21d2c91e9247035101ae00586690cda0234019866b05260db40358c1906ea1e6c9928e0103f637ea035c66b009a011e0138c04806b037c6be80350322031401acda9006a36d423e80a0806b02346d480051b1e01ac00582c7014a367c05780df1afa19b409b80471b6200cc32686491b42082c23c817d0f8a35e46cd81bf006a361a050c0df1afa02bc00580051b1e0b1c6d480f1011a19ac898849705261e4402e9247097e362a023c47b0466361c0df8d79008e028206fc6690cda02bc170800b000a363c163806b1b5203c404680df09be03ac9928121023211ec096911703c208fa096c0eb000a19ac32686490cd217cc093c59906d1046633480eb0cd604641b441218246295a08cc0af01d64c9406f84df000a19ac32686490cda16642f98435021b0fe46b140eb81be066c06240df814a02342238032818b02bc6c3803706ea0e0c1db8895178102be00586291b5102966d4800b0c5202bc6d4800b01e2015c6bc8061018a00146c782c705f21d2490e80a4818b19ac149829703e6364a057c0af1b52119c6d28477001600146c782c7011a18a489840af88ce015c030866b0d4a19b4149833f06da02bc6d4800b0cd218a40048375183102be6d4800b0cda1e5c6be86290012) (ReplayFast.packedGroup 6 0x1d5c3fe8339066e4b5c1c98105009208240d081a50a32146c38b849d002e48342ac845d1ab9030e291852101fe32ac1d4867900422e144b787710fee0f141e186b101da0b2c16f818d02be1c64061812312b9030e0f1851f1dd2148c0108b85064603fc65583a90cf206840d2909909460f3419c924504e61d5435483a10d960bdc088406b8bd21af4035407980f2007a051cc5f0eae091405181231489028e62f8757048a426408f81a10362028c38f81c5013a073c0af80c31ac200bc9998d6503d6342c0768f290a3e0fba061cb130e7e35ec13982eb022101b62f8806c80eb0d7495e855d00e9023e263827104b2023a059c3a1267101860308c9b0be221b2058cee903c901c6111830280a7014c1bb8bb480df007c34b807e80a72a5c0378033191601c464280530b6a3222038cc8b00de16cc019406f991601bc1098c8480df322c0378a050c0600ba037c04d00e232140108b4b23de00244af82210d890016002806e815f001410e40a7800a060a052c0050549028600292f0813f00143dd4095800a1f82049c0050c1d023e0028238811b00141ec408b800a08ea044c0050235021e0028218810b001415a4083800a4aba03fc005034d01f600285cc80eb0014968406d800a1e62035c0050d5501a6002866680cf35dc63a8b9b1aca2c8c6ba80658aa609143ad824f0446033a031c04b066100ee05f803580e200ec01980211502002401a8cad09da1c243f991170a3e17cc40b801e806b2cc401a84ed0e4900d600485e507421c2427680350fc61fac3ab87fd0e8a0c541e1822105da0ae413987e7174d0156604809513d100ee002832715020e6c01d802e806b4554604401f80aa007c5db83850069007e010801f00aa2cb202ec5f701d1007e00f83870069009e2d58032803f00d4017806300aa007c93d803300ba0194013401f80c6015400f8113004e2fac33b85f905b62e8a031c035005e01a4031837700cd018e01a801f0446018c93d806a80d300d400f822300c601a4280806b867600ca034c063003e088c01a86b9067600cc8cc9287116a08341e5852680cf15bc364405d80aa2fa200fc02f003e0154570401f80aa001401a86b9003e01bc1d08113066a0efc2f881a708420bd432d8d3500220edc02e84490762472c13382fe80cb00d42f688590b562faa031c9e500ab0ddc01ac055006a007c031800900ca0ee45f44065806a01c4031c04d0069017600f83a1188e10840744057846a03a202ac035001200d4026805700aa3484038803480af00d402a804d0b5e2fa202ac03500aa01345f74055806a01462da80419c4a00ca01dc6bf106900d601d8d33006a0604691403597e20dbc625803b1a66044c64c83a9005e1aec01a8b0b00422dc419182230eb205dc936930f03c60bb43aa8d2f1e52388413a91130a3e0b0a01acc4b02260ea400f812f006900ee01d8d2300820ffc019800b23522fc2020c005008234bc00f803b1a46107458585ed00a2196c2ad8473081e0274625827b04ee1f1c39c802f1af6183c64c40518076380c69140418076348c4af80050076348c2f68695003e044c20e8b0b189600bc3078221004201445b8403d8b6200ca01dc113037616c4010803316e200ec585822d1896010401e8d2e80a33264023c2f302ed0106125878e807b158c8d18bf0807700845b88113003e0e8405b85f100760af406e82ed0616088464c8177189500ee0dd8621003e00ec1238e3b0b3500ee3108003050600ec5f8868504ae2d0a01dd1ad17e100d60108b70803f00d400f403787ee00ca01ac04d14f9009e5f4818117dd007e558837714f9003e33883a90646003c19c801d8eaa1d5c889877110161ac2007c4b71055002e2d585b5081d001632786690c920014005800f09be007404391bd003e0074002800b237a021c007866907f6099c426401f89b212dc0418e091bf60f3c01d400f801600dc34f86a50c66003c00580050cd619343248669003e009c04380831c0a099c0934027800a09b40058005237a10f40c580370cd619a41b48267010621341f38de90e2a37e200fc00b033d003e00580370d3e1a94319800f00163cb433586691e1e46f401e400f801e002c00280370d3e1a9431991bd003a106421e802f0a7e00d40208625003e009c7334041806e19ac3348ed7007b018c01dc58b081d007e01a8005003e389c717826703f6385a00fc6690cd6018c00f840f0b163c0201ac00b000a00dc7758f271c6e39d478b80f108f2074413392d51d65009e0028e6f1cd211e41f1858b04da05a4257401f80d2189416580ed03a201b4785847d0651007600580370d4a1a7c319819e801f007400f80270186003a013c00b006e106476b8f171c4e3c4c78581010c4a0b2c03481df0651007e787801d8016030c8de801d1e5a38cc79584c30b1606f200ec0c3000a19a400e819d0a150076061800f0d3e152c00591bd018600143348267109a103c268868b0fd21b64020400f800a1a7c334850d0a0e06642a5400b800a09b4005801d000a00dc335864d0c921a7c33486a50c76003c2ce808706d1003e13380048017003c002800b04ce007c757864d0c9219a4787859d01ed007e005801f000a007421e86a5004e19b40418137007606fc2394027800a099c00e800f0c9a19243348e05087a082c06a840e803f00140ce80348017)))) (q (q (ReplayFast.packedGroup 6 0x1c67a580e5208901ae7a58141208100662ae81a1016a2a8c6d782730be600642028e0f01a64a92033c2e1012a019c08f82f301aa0ea402b817d023203f4143816280cf025402b85e302fe002c049802e8073451c0b1401b824601c200bc01b03e21e9495c80170c1a00e2020c48b00f500ee0798034801b045c649836f0a3e02740108385027a1afc08b839b02ca030c006804d074a46dc035838f0012019c0ac804100760f440714159809a462435a81590fee1d5c088833882e700dc004409d870a062404e838502e60f6c247841682e739ac0054117870a002a04ec385013a05cc0b186bf022e009c16883ff08e61ebc15641738bda027208bc3190616042c01082e102c60c1409e91d501c24c6c1a5804d07da1554198409d870a0c2c18c82ed004200240b1813d02e6085c37e8223231e01c43ad83f3049e1ccc151809d107211b408b804c8313324c005413d804206241c28383027906261c286bf07060204010816502da0b34061812300ad061e0c3909302823dca0c3c05b00663dc208ec03300b604720c1c5bf00b61a620bfc0950d2a015e01d805682fb035417085f3007617e40b180b50c3105ae05a801e8293106424a4033887200ca0a0c42d006504a620f8032824310cc019410589de00ca072c43b006503262058032803f146c00f40c58a3a007a05fc455003d02d622e801e8163144400f40ab8a5a007a053c52b003d0286256801e80db129400f404987420122014c02905c201b4039c697003d01b6062800a805300bc2f88028804b00940dd4029801601b401983a1003e04d405080b7016a217c01c8029025211542a086c7077a02c2036c06d0b620022036c41d0015015e08d804d01aa0464170805506de047a02ac2db075218fc17d4051820a01447fd82951ffd014607283468017029c090800b001206ec0a48055009a02a402b802f01561a5c03680bf00a20c8c3b0878b0be609cc969851f00e5015600580ab005e052434b805700da02fc02880a90192058c1d480090aa60c8c05381210b6200cc0f38055093e19e4099c70f0ff22122053c02f1002015e010802f0292015c09085e9014e49ac1d1405780a2002c004816b044602a40a48057009a02ac0a0836f008e02fa02bc0a90bee002c004855302d601440998063015501460108056801700bc05c81210016156c8d180508017002c16882370555002e0058032822b10a4019411383020022088c32301bd041684d8ff3052e427a078c22323a6463c1f980898eb6498c127809d057e0a8a02ec1ab003d01363c181110112041400f804d022a017401780f107521a5c026811500ba05f408980b9010e00241cf80e9044605dc17684d482fb0174026811505e60f0c3b791131c9a058c01080e902ee088c0a8d1a9001102261a2805d009a045415880f0802f13f40a8916703ae0222004c009002d019e004806681c70024071417b801208c20bac009069105ce004845881030024040417180120aea0b6c009056505ae0048a6082d3002415b41638012103a0a0c00902810566004930282970024944414980122ac20a1c009111d04f6004877e827700241884139801222f209ac009113504ce004884e8263002448a412d801230fa095c0091851049e0048cbc82430024567411f80122d5a08dc009168d04660048b38822b002465c4113801235c2088c009182904360048bc282170024590410980122be2082c0091639040e0048b228203002466040ff801235da07cc00918e903de0048c1c81e3002463640eb80122bd2070c00918e1037e0048bae81b7002448040d7801223ea06ac009173503460048aec819b002460c40bf80122a82055c009152502a60048ad081470024580409580122b5202ec0091ae9015e0048a7280ab0024556405180122a1a026c00906de3052020c00916422c742fb8b22807700245cd805d05c100d628c801e801f3ba400f4009801204d40074029815600a2004c02f001e002401a836f06ca02e401d80330b6a2a1201ac00f001200d405c8057009a01045758051178201545f084e30da9015605f82210ce21b1402680b913de07c42f0855d01a213e402a803309da1b5202ad1d5065608a2028c041001e013405c8a84808301440074035809a2ec402a800f009a00d411e822f0442015c010926d0e761fac004937500821a2c05186f9012a16d43328115040600ca020c00f001213b40204055801e013405c8c1a80a30144004403b8276003a01ac2d10075003e02680570426015406a804d019a00d401780a900ae084c0118ba7180a003c5dd40d5809a084c60440cd815200bc35f80c3001102a6054821306ea2a02054c05704262b1c4d986710759015e01080570042033409e80510151033601780b901530084109804d166102662b18099019a0a0c05440d39106007a014c02901a6061c88a40d383e2037405b83a1039217c461c802908de181424385d30fd9033e043802e818b023401740c38736027a051c04d1009012634d86950522357c0e440179a462b140108b8501fe32ac6b28c5f025604bc58980ff1956005c7828021170a25d41d483230092357417d8d610a4a0d32024c21b002f35946858c5f0cf203fc6558021170a0ea419180170d661fdc3ff87fd0e8a0e4c1e281e30145005e0108b85064603fc65583a90cf225bc28f85230186) (ReplayFast.packedGroup 6 0xb1c1c3804f000201142679040808b011414d872d248e1c143a58227007a47fa02bc00300ae000c1978070807f09bc01f844500e100fe001803f04de015e280806a807f000c0048263204e09a48118207007e1b748dc862d20720ddc1db403f807e0024001826f1e960e1c073834f203500fe134902304de3d2c01f878100d5015600483fc80930e1c0014035804200d4017403b801200ea01ac00900060ddc01a803b8efa2c9a01cc985000500d6001898500060e1c05d83770072041402a8049006200ec834803500ba013429f908902ce05847d592512071013600186b9009900d6001838706ee02ec01c8105009200c401d90690d7241ec083871d018e00d402b804d809a152a02bc0b121d61bdc873403580060e1c1bb8055017600e40828049006200ec83480730d1e2cac01a80c50a3e14fc22486b32112439c3fb816702c204a412987c11f5640e487084bb04de073408790f900ea190426a81ef03a500ee0018377070e02443ea803a80ab000c0048387026e00e405d837700aa04fc6b981fd070221d41c6903f0252410202ac003070e04dc1bb838d207101368738129028243843758faa8093000c1bb803121dd00e6001838701760ddc35c8501082a1114133803121de42bc27281bd0b1e439a018c009076d00ae2f180d2805311a403e402586ee000a011c6770cf206f200cc3231761005e52385a314ad004e09081291f790036019804300b63eca005c9bd044627a2004c00d005d000e017800d0016008c0018021002e019c01280090aba005c2f180b500b1002600480290446000c19180190376005c017816902060094001801302de021a014c0170012000c01285e3003200ac93685a30eaa058c91686850ac6095c05a8aa30f0a022c139803100da1f9c1d2849906ea055a00bc025016e005a012c0210006008c00c802b009a00e401483a10be2107405b83230012091c0248221004a0a42024c723124d00e6026802100060064011803904ee015c191804900aa040404e80c080ab00ac02a855302a101560158003003217dc02a813100c60542024c04d02c609ec2d187c300120c74936822105a2009a01cc04d0042000c00c810302120254191803902c6155433b92c10fee1d5c90684b3048900e600c80030206008404a832302d200ac01c8013005d00e68d480a30012127c33c85530265004e0b48021012a000c015837500da029c0b682d50069000e01080f901ae036c0958023003200ac08d800301d60bcc01c80e3009246a40048175233e1dc43e887f7028600bc1e983c30c560eac0778013068204b2009c6790d5e1484009878d029101260b185a30012058c0a98026807300e40b185a30012157448680268073005c05680db04a1005e2f180488007006420e80090376107400480b70236036c011802b00d200e40178003009a050c00b885f01020fcc09191d2800702dc04c800302f20dd405940398056046c20e800900d2467c3b880db007204aa034c41d001202dc2f880f901b604ac00c802b0442037413980390ee21f04146804d009302d4237403990d20c0406e83bb05da02dc1e481e3009200e438080030d8d00e612b8685064201a200cc02301fe008c1308023024e03840b880e10072013419185e300324b5c98f8273034202d44c9807a803303840978039009a178c19183350eca0c74936822102960064049800880730c8c19a812f02164c3c97082770442052c3b380090e6617b490b80388057008c04480cc803303fc19a80870bc602d4015807b03420064917814b001101ee05a85e302d60314330807a8113022408880df0272023407b80d105f605ea046c10d0272037c097808980420462043c5e3016a158c30c85db0be609cc12e407984e6158c03c4023805e030c010802301aa04d401480950236002c043808901560532044c5e90172002479481e3038606e4989846f02d61dc4224804d0f821b5a011c0b900121aec061802301521d6c3aa87570e62444c3b8808d001602240758223072e2c34065408d801601cc04680ed07524c4c47781e305da3ca49948e2881db02e400486bb02060e741cb80cb809a15240b140a98172002406580ed24da02a41118089020503b606180cb00160ea405c800906461884122926d0246088c04080ed00e602343ff81f101e618f49988f2881db0c8c3a28743262623bc38192d701da073c16282f90e9a07aa079c4b30d1a05bc32340cb818602e4004802300160224075822301960cdc3db8df681971ce43a280b90012088c8c78123024a0afc06540c38042047c0958323004600bc05c86bb0012002c039808d0212088c93689270eb601343988549072e058a011c00b0046030c07281088187008c010811f07e604ac079875b0e6600bc2f486d30172030c22480090dae0132079c0f324d9008e1f9802302260084014809501aa046c1d485e9005e030c106804d0be608aa011c00b00460396017808980e60232011c02301fa0604004802f07e6039404081230112463a07ec10303aa03ac35d817705da149a011c02100160fcc11092dd001200dc111810303aa05a4266820d00460bb42f9820f014503ce110822325ba0022072c3f301724a140b94087805e01cc0434023820603ac01184f51b3205b43bb40d3816a0d8a061c0b508d5027611082230ef60022049c6770071)) (q (ReplayFast.packedGroup 6 0xfac0c2800a802b00bc008c0050512003e05582f0801700e40068183193602140ab802c800f0604002c049000a001c01289f2800f003c0058005004202ec0088025000e08844de82f302ee0d52003c021004a0014003800f002202ec4af835501aa0c8c4de82fb13d90046003802f013a0052005c005004a01aa003c02f001e001c0028021017600640058a4700220d544e6832305e6005c1118281149e030403c8a528033021c2d1807b019600f2008c09d074217c418482f501a1002e0038021000a02ec00582b106a9002e00280210176003c1aa80250016011c4de400f800a00944f74007800a00944d540058042001c0918005004a00ea002c02f000e00e4007802515a62cdc59d806916560bcc80785f3000a17dc07781f901d1003e003815f013a01bc012838c800f001c0078025004200bc04e806f14c5003e003800f004200640088007003a00bc0688095166100762d1802f01a2032c04a8b32803300440108025000e00f459840118042054c01280071676001c0088025003200bc01c815f004e007434a859512be09b408a801f013243e403a4027800e00d200ec0e90bee2cac56982db164900660038011004e03d403e4011800e003e0108025166d001e0128019000e00bc031803900a619e4272849f001e01cc00886a9007e09143aa875d12a61cdc2a784bb07e615ec03385a3006e032c038401180da027404f838f011a019c032803e801f01340484007805e013c0228019000e009452d804314e9001e0128019008a007402180111742139400c8011008a007404e8ba1093e001c5d5809f005602d40198ba7044600dc12040078cf222942fb8041174e0554050800f00ba031428f84490d5e3b8400387f68083168c01e80cb175100760278045002200640128adf0cf22b641d4801c8057178c06880cb01661954020802a809f02740378011009e009453d404f808a0064012867914ea037c00ec01d048901160088019004a2f840228a85009b027403740458cf2127c5758bad05420ea41228ff1079a1d543fb8277245a254c60985e305ad010e3da8210803300440228043005e02740128019151201cc03f8aef05e62d645d84019805e013427280251512078c46f80cd007a30242f6815501d600646088ff1001e19ec064832c809b00945f24045804a306a021c02500ad00ce154895e805b00b400f8380805b061c08e80fa803702ac75f8444800b17cc061802d004a17ec2fc8c13000a38946024005804a17e42fd8c13000a00942fc827915d617ec609804913de00b42c2801b005e0fcc0688655063e00aa016c0250bf200b40198077180900ce01980250bf200b413c85fb182617cc83a895f04e608849638bac800b0014017402d830200942fd802d00ee300a016c0250be60a242ef802c806717e42f980250186018a016c0db0c66098c80a86ad00622042008c039005d0036220800c8013028c0cd809300420094004808901a204dc00886eb00530e34000c001003f016c0198f488023024c051819b001202240688025001a493c06f801e8013002488a8010803f007c021812921cd007e870805b21bd004e009804302423eaa009d0e100663e92008c02f004a00c40098009014614fc04980d101ea066c06b800d005a013c137826d003e0044021804c803f00c400f805b009a433485290d7052a034a00fc03100a2034c86f4013814600bc29f801f03ea004a00fc0970136007a009c56301261c442cb4009805e07d4051809301a203d402287df00260024388805e80270dcc03f80b700c2051a004c025014601140148009002500a6049802f01ea0344051819b00420b3c29f8025005203dc05281cb08de036412a869d0106167433086da8053024c01780d101ea326c1b980a30dd64594014861505160b6404740298372024c01780f501a2326c8b280cf01461f7c37581f503360094053815b03c600a41318055015e166a014c02106e6473c16781a1004a008401480bd01a601b41e287710eae03cc56940a5812600bc07a80d106e6009405187df02f2008464d819b059e0ccc07b80b90d3a02fc05240f78d524a7a05cc0b903960026233800881eb17b407540f382460e52014c031017603541aa8c41035a0162009c0f5005207fa002c09d000a2a12006c00d002503be0918b32807700ec59d40a38126028c076c09d005d035e049922a8027004c7db814121e9021616783430109004601b80d680070854001400980120042075c8590005039e1ad800281c7070400140e1a332000a06fc00903d103760ae800281b7177400140d780121c2206ac0091079034e00488ca81a349e400140cda4ee000a065d27b0005031e27d8002818717d400140b9a1b2000a059c5cf000502c63778002815b00241d140ab8a02000a054c5050005029e27b80028147453c001409d8d72000a04cc68f000502563408002812719f40014091801229da046c009177d022e004881480a70024029408980120802043c009140d02060048a0a80fb00245a8407b80122822038c009177901b60048ada80d700244ef406980122c9a033c0091775018e0048bc080b300244df405780122f12022c691000500fe0048b9c8003000c0a2802f00060ddc1c3805704ce409c000850124f64114820858f037a13040ad90108003000c133902704da408c103803f2066) (q (ReplayFast.packedGroup 4 0x2ac00280c701c2008c073801b10c617cc0f1927d1751002e00080111a910026065802e8007008400740018042001c0178001001a00140588009012600540548039099a3ca4176826f0a3e002c5238a2707de0d52000c0050002039400680050162137c0018013005e009402480370072005c111801902460d541ce89ec803309048e9849f17bd005e0128049006e038c09180170eba053c09d400d804a003c600801500320004009800f005e01cc0068ae71752088c0bb82ed099a001200cc00f18210036076807e80030014017800d01da003c17884cd015209bc42081370001003600480b1005e00e426680a904de04dc00681831936033c06e802d01c60a4c0564015802a00940484015803200240028003000a00540098049004a007400f812300da0234078802e803f004c02c808106aa022c06a827700960e9a00ec04906d50066007802500e1005e8c78394802b0094033400f802a005c0028025000e0a240078bf4802f004c0128007002a01244f4812300ce00146048289005e00e40398bdb05e213340648099006209bc467800d21ce021400f4015800a01dc2f480e7005d004e0178049002604dc0128005002a133413780288027012405d8025000a060414480151d3617a410682f1099a2d4c04c826f007600c41d880130106) (ReplayFast.packedGroup 0 0x108001000e0052000c0010012000c000800b005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35454 : (runProg 6 (evenMask 217) (s35454,get4 s35454 0) p35454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h42 h46 h52 h64 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s35454 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3895,Z7005,(R u1 Z4 1)⟩,⟨(R Z807 u79 79),(R Z4824 u93 93),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u102 Z1751 102),(R Z5494 u27 27),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2842,(R Z6150 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u84 Z183 84),Z4291,(R Z7416 u99 99),(R u84 Z183 84)⟩,⟨Z1049,(R (R Z4960 u14 14) u27 27),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5596,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6358,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4416 u93 93),(R (R Z7826 u99 99) u104 104),Z387⟩,⟨(R u84 Z1209 84),Z5283,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2285,(R Z5799 u48 48),Z2285,Z2285⟩,⟨Z3413,(R Z6602 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z576,Z4700,Z576,Z576⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5404,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2611,Z5962,Z2611,Z2611⟩,⟨Z3649,Z6809,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4022 u48 48),Z7084,(R u65 Z23 65)⟩,⟨Z864,Z4847,Z864,Z864⟩,⟨Z1822,(R (R Z5513 u45 45) u93 93),Z1822,Z1822⟩,⟨Z2878,Z6192,Z2878,Z2878⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4314 u27 27) u93 93),Z7535,(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4989 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5635 u48 48),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u126 Z3201 126),Z6418,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u42 Z455 42),(R Z4486 u48 48),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z1235,Z5310,Z1235,Z1235⟩,⟨Z2418,(R Z5825 u45 45),Z2418,Z2418⟩,⟨Z3470,Z6672,Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z4726 u127 127),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R Z5422 u27 27) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2665 u99 99),(R Z6002 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3718,Z6833,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4076 u14 14),(R (R Z7153 u99 99) u104 104),(R u1 Z39 1)⟩,⟨Z910,Z4889,Z910,Z910⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z5558 u93 93) u127 127),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z6248,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4346 u27 27),Z7634,(R u7 Z314 7)⟩,⟨Z1128,(R Z5042 u14 14),Z1128,Z1128⟩,⟨Z2198,(R Z5652 u127 127),Z2198,Z2198⟩,⟨(R Z3315 u127 127),(R Z6474 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z500,(R (R Z4624 u45 45) u48 48),Z500,Z500⟩,⟨(R u92 Z1316 92),(R Z5335 u93 93),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2490,(R (R Z5842 u48 48) u127 127),Z2490,Z2490⟩,⟨Z3530,Z6735,Z3530,Z3530⟩⟩,⟨⟨Z690,Z4772,Z690,Z690⟩,⟨Z1614,(R Z5440 u27 27),Z1614,Z1614⟩,⟨(R (R Z2740 u54 54) u61 61),Z6046,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3803,(R Z6866 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R Z7222 u104 104),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z4935 u14 14),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1914,(R (R Z5576 u93 93) u127 127),Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z6306,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4371 u93 93),(R Z7771 u104 104),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z5214 u27 27) u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u42 Z2244 42),Z5695,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3353,(R Z6516 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z547,(R Z4664 u48 48),Z547,Z547⟩,⟨Z1385,Z5360,Z1385,Z1385⟩,⟨(R u121 Z2542 121),Z5860,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z6760,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R Z4801 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5478 u27 27),Z1659,Z1659⟩,⟨(R u126 Z2803 126),Z6102,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3858,Z6895,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3983,Z7041,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z4833,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R (R Z5498 u27 27) u127 127),Z1771,Z1771⟩,⟨Z2854,Z6166,Z2854,Z2854⟩⟩,⟨⟨Z189,Z4296,(R Z7456 u104 104),Z189⟩,⟨(R Z1070 u93 93),(R (R (R Z4965 u14 14) u27 27) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),Z5622,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6370,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z401 1),(R Z4437 u45 45),(R Z7845 u104 104),(R u1 Z401 1)⟩,⟨Z1217,(R Z5289 u45 45),Z1217,Z1217⟩,⟨(R Z2290 u106 106),Z5804,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3428,(R Z6632 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u92 Z580 92),(R Z4707 u127 127),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1443 92),Z5408,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u52 Z2617 52),Z5972,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3666,(R Z6813 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4034,Z7104,(R u65 Z27 65)⟩,⟨(R Z888 u20 20),Z4871,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u52 Z1826 52),(R Z5519 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2897 52),(R Z6208 u99 99),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4319 u27 27),(R Z7549 u99 99),(R u102 Z286 102)⟩,⟨Z1107,(R Z5000 u14 14),Z1107,Z1107⟩,⟨(R u121 Z2125 121),Z5639,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3208 126),Z6428,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z467,Z4502,Z467,Z467⟩,⟨(R Z1256 u27 27),(R Z5315 u27 27),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2427 u45 45),(R Z5830 u45 45),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3489,(R Z6688 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z625 u45 45),(R Z4735 u14 14),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1557,(R (R Z5426 u27 27) u93 93),Z1557,Z1557⟩,⟨(R u52 Z2671 52),(R Z6010 u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3755,Z6850,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4103 u14 14),Z7179,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4894,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R (R Z5563 u45 45) u93 93),Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6264,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4351 u27 27),Z7656,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5048 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z5678,Z2213,Z2213⟩,⟨Z3320,Z6484,Z3320,Z3320⟩⟩,⟨⟨(R Z518 u27 27),(R Z4640 u45 45),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u92 Z1328 92),(R (R Z5339 u93 93) u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2503 u110 110),(R (R Z5846 u48 48) u127 127),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3546,(R Z6741 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R Z702 u110 110),Z4781,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5446 u27 27) u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2746,Z6054,Z2746,Z2746⟩,⟨Z3818,(R Z6874 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4254 u27 27),(R Z7260 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4945 u14 14) u48 48),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u102 Z1969 102),(R (R Z5580 u93 93) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6322 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4394 u48 48) u93 93),(R Z7778 u99 99),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5218 u27 27),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2251,Z5699,Z2251,Z2251⟩,⟨Z3372,Z6524,Z3372,Z3372⟩⟩,⟨⟨Z553,Z4675,Z553,Z553⟩,⟨(R u92 Z1421 92),Z5387,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u121 Z2550 121),(R Z5865 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,(R Z6772 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R Z779 u14 14),(R Z4807 u27 27),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z5482 u27 27) u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6114,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3863,Z6900,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3994 u93 93),(R Z7048 u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4837 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5502 u27 27) u127 127),Z1788,Z1788⟩,⟨Z2863,Z6174,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4301,(R Z7463 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u93 93),(R (R Z4973 u14 14) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5626 u45 45),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u92 Z3116 92),Z6386,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z422 65),Z4456,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z5299,Z1222,Z1222⟩,⟨Z2332,Z5809,Z2332,Z2332⟩,⟨Z3439,(R Z6640 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R u92 Z584 92),Z4716,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5412,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2632,Z5980,Z2632,Z2632⟩,⟨Z3691,Z6820,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,Z7119,(R u65 Z31 65)⟩,⟨Z897,(R Z4878 u45 45),Z897,Z897⟩,⟨Z1831,(R Z5526 u93 93),Z1831,Z1831⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6216 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z290,(R Z4334 u27 27),Z7601,Z290⟩,⟨Z1118,(R (R Z5034 u14 14) u45 45),Z1118,Z1118⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5644,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6440,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z483,(R Z4590 u45 45),Z483,Z483⟩,⟨(R u121 Z1277 121),(R Z5321 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2438,(R (R Z5834 u45 45) u127 127),Z2438,Z2438⟩,⟨Z3503,Z6708,Z3503,Z3503⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4744 u14 14) u48 48),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1569,(R (R (R Z5430 u27 27) u93 93) u127 127),Z1569,Z1569⟩,⟨(R u52 Z2678 52),Z6018,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3775,Z6855,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u14 14),(R Z7195 u99 99),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),Z4899,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5567 u48 48) u93 93),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2953 121),Z6280,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4358 u27 27),(R Z7672 u99 99),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5056 u14 14) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2228,(R Z5685 u45 45),Z2228,Z2228⟩,⟨Z3325,Z6500,Z3325,Z3325⟩⟩,⟨⟨Z529,(R Z4649 u48 48),Z529,Z529⟩,⟨(R u92 Z1372 92),Z5347,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u57 Z2509 57),(R (R Z5851 u48 48) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,Z6749,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z710 7),Z4787,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1643 92),(R Z5450 u27 27),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2758,Z6068,Z2758,Z2758⟩,⟨Z3827,Z6886,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4262,(R (R Z7273 u99 99) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4949 u14 14),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5584 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3019 57),(R Z6332 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4407 u93 93),(R Z7790 u104 104),(R u7 Z344 7)⟩,⟨Z1196,(R (R Z5227 u45 45) u93 93),Z1196,Z1196⟩,⟨(R u42 Z2258 42),Z5703,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3380,(R Z6576 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z561,Z4686,Z561,Z561⟩,⟨(R u92 Z1426 92),(R Z5395 u45 45),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u52 Z2564 52),Z5869,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3615,(R Z6786 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z797,(R Z4811 u27 27),Z797,Z797⟩,⟨(R Z1706 u99 99),(R (R Z5486 u27 27) u45 45),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6126,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3875,Z6950,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R Z7075 u99 99),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4843,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5506 u27 27),Z1818,Z1818⟩,⟨Z2874,Z6184,Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4307,Z7503,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z4983 u14 14) u45 45),Z1082,Z1082⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5630 u45 45),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u126 Z3195 126),Z6406,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4463,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z5305,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2344 u110 110),(R (R Z5817 u45 45) u48 48),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3446,(R Z6652 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z590,Z4722,Z590,Z590⟩,⟨(R u126 Z1541 126),(R Z5416 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2661 u116 116),Z5988,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,Z6826,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4062 u14 14) u27 27),(R Z7140 u104 104),Z35⟩,⟨(R u84 Z904 84),(R Z4883 u48 48),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1837 52),(R (R Z5551 u45 45) u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6232,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z294,(R (R Z4342 u27 27) u48 48),Z7622,Z294⟩,⟨Z1124,(R (R Z5038 u14 14) u48 48),Z1124,Z1124⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5648,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3302 126),Z6452,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4603,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5325 u27 27),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5838 u48 48),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3519,Z6720,Z3519,Z3519⟩⟩,⟨⟨Z681,(R Z4749 u14 14),Z681,Z681⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5436 u27 27) u48 48),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6030,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3793,Z6860,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4196 u27 27),Z7203,(R u65 Z67 65)⟩,⟨Z958,(R Z4903 u127 127),Z958,Z958⟩,⟨(R u102 Z1902 102),(R Z5572 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2957 121),Z6298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4363 u27 27),(R (R Z7713 u99 99) u104 104),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5208 u27 27) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2239 u99 99),(R Z5691 u48 48),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3337,(R Z6508 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z543,(R Z4654 u48 48),Z543,Z543⟩,⟨(R u92 Z1376 92),(R Z5356 u48 48),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u57 Z2524 57),(R Z5856 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,Z6755,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),Z4796,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1650 92),(R (R Z5474 u27 27) u48 48),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2769,(R Z6082 u104 104),Z2769,Z2769⟩,⟨Z3837,Z6890,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4278,Z7289,(R Z162 u20 20)⟩,⟨Z1038,(R (R Z4954 u14 14) u27 27),Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z5591 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),Z6350,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4412 u93 93),(R Z7809 u104 104),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),Z5245,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2275,(R Z5707 u127 127),Z2275,Z2275⟩,⟨Z3386,Z6588,Z3386,Z3386⟩⟩,⟨⟨(R Z571 u28 28),Z4695,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u92 Z1430 92),(R Z5400 u48 48),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2605,Z5954,Z2605,Z2605⟩,⟨Z3642,Z6795,Z3642,Z3642⟩⟩,⟨⟨Z802,(R (R Z4818 u45 45) u93 93),Z802,Z802⟩,⟨(R u102 Z1739 102),(R (R Z5490 u27 27) u48 48),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2830,Z6138,Z2830,Z2830⟩,⟨Z3883,Z6973,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3915 u27 27),(R (R Z7017 u99 99) u104 104),(R u1 Z5 1)⟩,⟨(R Z809 u79 79),Z4826,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1754,(R Z5495 u27 27),Z1754,Z1754⟩,⟨Z2843,(R Z6152 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u84 Z184 84),Z4292,(R Z7418 u104 104),(R u84 Z184 84)⟩,⟨Z1053,(R (R Z4961 u14 14) u27 27),Z1053,Z1053⟩,⟨(R u7 Z1993 7),(R Z5618 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z6360,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4419 u93 93) u127 127),(R Z7827 u99 99),(R u1 Z389 1)⟩,⟨Z1212,(R Z5284 u127 127),Z1212,Z1212⟩,⟨Z2286,(R Z5800 u48 48),Z2286,Z2286⟩,⟨Z3422,(R Z6612 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z577,Z4702,Z577,Z577⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5405,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2612 u116 116),Z5964,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3651,Z6810,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4026,(R Z7090 u104 104),(R u65 Z24 65)⟩,⟨Z882,(R Z4848 u127 127),Z882,Z882⟩,⟨Z1823,(R Z5515 u93 93),Z1823,Z1823⟩,⟨(R u52 Z2884 52),Z6198,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4315 u27 27) u93 93),(R Z7539 u99 99),(R Z270 u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4990 u14 14) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z5636 u48 48),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),(R Z6422 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u42 Z456 42),Z4490,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1242 57),(R Z5312 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2420,(R Z5826 u45 45),Z2420,Z2420⟩,⟨Z3471,(R Z6674 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z620 u14 14),(R Z4730 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1547 u93 93),(R (R (R Z5423 u27 27) u45 45) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u52 Z2667 52),(R Z6004 u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3722,(R Z6834 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u14 14),Z7159,(R u1 Z40 1)⟩,⟨Z915,Z4891,Z915,Z915⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R (R Z5559 u45 45) u48 48) u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u57 Z2946 57),Z6250,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4347 u27 27),(R Z7636 u99 99),(R u7 Z315 7)⟩,⟨Z1129,(R Z5044 u14 14),Z1129,Z1129⟩,⟨Z2207,(R Z5673 u48 48),Z2207,Z2207⟩,⟨Z3317,(R Z6476 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z514 u27 27),(R Z4628 u45 45),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u92 Z1317 92),(R Z5336 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2499,(R Z5843 u48 48),Z2499,Z2499⟩,⟨Z3531,Z6737,Z3531,Z3531⟩⟩,⟨⟨Z692,Z4775,Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5441 u27 27),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6048,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3805,(R Z6868 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z87,Z4244,Z7227,Z87⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4937 u14 14) u27 27),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1923,(R Z5577 u93 93),Z1923,Z1923⟩,⟨(R u121 Z2962 121),Z6308,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4374 u93 93),Z7772,(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5215 u27 27) u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u42 Z2245 42),Z5696,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3355,Z6518,Z3355,Z3355⟩⟩,⟨⟨Z548,(R Z4666 u48 48),Z548,Z548⟩,⟨Z1386,Z5361,Z1386,Z1386⟩,⟨(R u121 Z2544 121),(R Z5861 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z6761,Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4804 u27 27),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5479 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6104,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3859,(R Z6896 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3986,Z7042,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4834,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z5499 u27 27),Z1773,Z1773⟩,⟨Z2855,Z6168,Z2855,Z2855⟩⟩,⟨⟨Z194,Z4298,Z7457,Z194⟩,⟨Z1072,(R (R Z4967 u14 14) u93 93),Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z5623,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6374 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R Z5290 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2291 u106 106),Z5805,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3430,(R (R Z6634 u99 99) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z581,Z4712,Z581,Z581⟩,⟨Z1458,Z5409,Z1458,Z1458⟩,⟨(R u52 Z2619 52),Z5974,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3670,Z6815,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4038,Z7107,(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4873,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,(R (R Z5520 u93 93) u127 127),Z1827,Z1827⟩,⟨(R (R Z2902 u54 54) u64 64),Z6210,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z287,(R Z4320 u27 27),Z7577,Z287⟩,⟨Z1108,(R (R Z5001 u14 14) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z5641,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6430 u104 104),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z472,Z4506,Z472,Z472⟩,⟨(R u121 Z1270 121),(R Z5318 u27 27),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2428,(R (R Z5831 u45 45) u127 127),Z2428,Z2428⟩,⟨Z3498,Z6690,Z3498,Z3498⟩⟩,⟨⟨Z632,(R (R Z4736 u14 14) u27 27),Z632,Z632⟩,⟨Z1562,(R (R Z5427 u27 27) u93 93),Z1562,Z1562⟩,⟨(R u52 Z2672 52),(R Z6012 u104 104),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3756,(R Z6851 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4104 u14 14),Z7185,(R u1 Z44 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z4895,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1883,(R (R Z5564 u45 45) u93 93),Z1883,Z1883⟩,⟨(R u121 Z2950 121),(R Z6268 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4352 u27 27),Z7659,(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5049 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,(R (R Z5680 u45 45) u48 48),Z2219,Z2219⟩,⟨Z3321,Z6490,Z3321,Z3321⟩⟩,⟨⟨(R Z519 u27 27),(R Z4643 u45 45),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1339,Z5343,Z1339,Z1339⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5847 u48 48),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3547,(R Z6743 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z703 u110 110),Z4782,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 Z1637 92),(R (R Z5447 u27 27) u48 48),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2748,Z6056,Z2748,Z2748⟩,⟨Z3821,(R Z6875 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4255 u27 27),Z7262,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4946 u14 14),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5581 u93 93),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6324 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4399 u93 93),(R Z7782 u104 104),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5219 u27 27),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,Z5700,Z2252,Z2252⟩,⟨Z3373,Z6530,Z3373,Z3373⟩⟩,⟨⟨Z555,Z4682,Z555,Z555⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5390 u45 45) u48 48),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2551 121),Z5866,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,Z6773,Z3610,Z3610⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4808 u27 27),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1695 65),(R (R Z5483 u27 27) u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),Z6118,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3864,Z6903,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u93 93),Z7049,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4840,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z5503 u27 27),Z1789,Z1789⟩,⟨Z2864,Z6176,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4303,(R (R Z7469 u99 99) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z4977 u14 14) u93 93),Z1076,Z1076⟩,⟨Z2036,(R Z5627 u45 45),Z2036,Z2036⟩,⟨(R Z3118 u116 116),Z6398,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4458,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨Z2334,(R Z5810 u127 127),Z2334,Z2334⟩,⟨Z3441,(R Z6642 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u92 Z586 92),(R Z4719 u127 127),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5413,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2652,Z5982,Z2652,Z2652⟩,⟨Z3696,(R Z6822 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R Z7123 u104 104),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z4880 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1834 52),(R Z5527 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2926 u116 116),Z6218,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4336 u27 27),(R Z7612 u99 99),(R u102 Z291 102)⟩,⟨Z1119,(R (R (R Z5035 u14 14) u45 45) u127 127),Z1119,Z1119⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5645,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6446,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z487,(R Z4594 u48 48),Z487,Z487⟩,⟨(R Z1282 u93 93),(R Z5322 u27 27),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2449 u79 79),(R Z5835 u45 45),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3505,Z6713,Z3505,Z3505⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4745 u14 14),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1574 u27 27),(R Z5431 u27 27),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u52 Z2680 52),Z6020,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3776,(R Z6856 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4115 u14 14),(R Z7197 u104 104),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),(R Z4900 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1897 u45 45),(R (R Z5568 u48 48) u93 93),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2954 121),Z6284,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4359 u27 27),(R Z7698 u99 99),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5193 u27 27),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2236 u99 99),(R (R Z5686 u45 45) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3326,Z6502,Z3326,Z3326⟩⟩,⟨⟨Z535,(R Z4650 u48 48),Z535,Z535⟩,⟨(R u92 Z1373 92),Z5348,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2512 57),(R (R Z5852 u48 48) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3555,Z6751,Z3555,Z3555⟩⟩,⟨⟨(R u7 Z713 7),(R Z4792 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 Z1644 92),(R Z5451 u27 27),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2761,Z6070,Z2761,Z2761⟩,⟨Z3830,Z6887,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4263,(R Z7275 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4950 u14 14),Z1023,Z1023⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z5585 u93 93) u127 127),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z3020 57),Z6340,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4408 u93 93),Z7795,(R u71 Z361 71)⟩,⟨Z1197,(R Z5231 u93 93),Z1197,Z1197⟩,⟨Z2262,(R Z5704 u127 127),Z2262,Z2262⟩,⟨Z3382,Z6580,Z3382,Z3382⟩⟩,⟨⟨Z564,Z4687,Z564,Z564⟩,⟨(R u92 Z1427 92),(R Z5397 u48 48),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u52 Z2576 52),(R Z5870 u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3616,(R Z6788 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z798,(R (R Z4812 u27 27) u127 127),Z798,Z798⟩,⟨Z1712,(R (R (R Z5487 u27 27) u45 45) u127 127),Z1712,Z1712⟩,⟨Z2825,Z6128,Z2825,Z2825⟩,⟨Z3880,(R Z6952 u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4002,(R Z7077 u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4844,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5507 u27 27) u127 127),Z1819,Z1819⟩,⟨(R Z2875 u127 127),Z6186,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4308,(R Z7505 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4984 u14 14) u48 48),Z1088,Z1088⟩,⟨(R Z2055 u48 48),(R (R Z5631 u45 45) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3197 126),Z6408,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z5307,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2345 u110 110),(R (R Z5819 u45 45) u48 48),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3447,(R Z6654 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u92 Z591 92),Z4723,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u126 Z1542 126),(R Z5417 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5994,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3713,Z6828,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4063 u14 14) u27 27),Z7141,(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R Z4884 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 Z1838 52),(R (R Z5552 u48 48) u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6236,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4343 u27 27) u48 48),(R Z7624 u104 104),(R u7 Z304 7)⟩,⟨Z1125,(R (R Z5039 u14 14) u48 48),Z1125,Z1125⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5649 u127 127),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3304 126),Z6460,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z492 u106 106),Z4610,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5326 u27 27) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5839 u48 48),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3521,(R Z6724 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R Z4750 u14 14) u127 127),Z683,Z683⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5437 u27 27),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2719,Z6032,Z2719,Z2719⟩,⟨Z3799,(R Z6863 u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4199 u93 93),Z7204,(R u65 Z68 65)⟩,⟨Z969,(R (R Z4922 u14 14) u27 27),Z969,Z969⟩,⟨(R u102 Z1903 102),(R Z5573 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2958 121),Z6300,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4364 u27 27),(R Z7723 u104 104),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),(R Z5209 u27 27),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2240 u99 99),(R (R Z5692 u48 48) u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3341,Z6510,Z3341,Z3341⟩⟩,⟨⟨(R Z544 u79 79),(R Z4655 u48 48),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u92 Z1377 92),Z5357,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u121 Z2535 121),Z5857,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z6757 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),Z4797,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1651 92),(R Z5475 u27 27),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2770,(R Z6084 u104 104),Z2770,Z2770⟩,⟨Z3839,Z6892,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z163,Z4279,(R Z7365 u104 104),Z163⟩,⟨Z1044,(R (R Z4957 u14 14) u27 27),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5592,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z6352,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4413 u93 93),(R Z7822 u99 99),(R u71 Z366 71)⟩,⟨Z1206,Z5253,Z1206,Z1206⟩,⟨Z2276,(R (R Z5795 u45 45) u127 127),Z2276,Z2276⟩,⟨Z3388,Z6592,Z3388,Z3388⟩⟩,⟨⟨(R Z572 u28 28),Z4696,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5401 u48 48),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2607 u116 116),Z5956,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3644,(R Z6799 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z804,(R (R Z4819 u48 48) u93 93),Z804,Z804⟩,⟨Z1741,(R (R Z5491 u27 27) u48 48),Z1741,Z1741⟩,⟨Z2836,(R Z6142 u99 99),Z2836,Z2836⟩,⟨Z3884,(R Z6975 u99 99),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u14 14),Z7038,(R u1 Z6 1)⟩,⟨Z811,Z4829,Z811,Z811⟩,⟨(R u102 Z1757 102),(R Z5496 u27 27),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2848,Z6154,Z2848,Z2848⟩⟩,⟨⟨(R u84 Z186 84),Z4294,Z7435,(R u84 Z186 84)⟩,⟨Z1056,(R (R Z4963 u14 14) u27 27),Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z5619,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6366,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4422,(R Z7829 u99 99),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R (R Z5285 u45 45) u48 48),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2287,(R (R Z5801 u48 48) u127 127),Z2287,Z2287⟩,⟨Z3425,Z6616,Z3425,Z3425⟩⟩,⟨⟨(R u92 Z578 92),Z4703,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5406,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2613,Z5968,Z2613,Z2613⟩,⟨Z3661,(R Z6811 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4027,(R Z7100 u99 99),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R Z4869 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u52 Z1824 52),(R Z5517 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2885 52),Z6200,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4316 u27 27) u93 93),(R Z7541 u104 104),(R (R Z271 u14 14) u38 38)⟩,⟨Z1103,(R Z4997 u14 14),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R (R Z5637 u48 48) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),(R Z6424 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u42 Z460 42),Z4494,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u57 Z1253 57),(R (R Z5313 u27 27) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5828 u45 45),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3472,(R Z6680 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4731 u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1553,(R (R (R Z5424 u27 27) u48 48) u93 93),Z1553,Z1553⟩,⟨(R u52 Z2668 52),Z6006,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3753,Z6848,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4100 u14 14),(R Z7163 u104 104),(R u1 Z41 1)⟩,⟨Z917,Z4892,Z917,Z917⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R Z5561 u45 45) u93 93),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2947 57),Z6252,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4348 u27 27),Z7642,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5045 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z5675,Z2210,Z2210⟩,⟨Z3318,Z6478,Z3318,Z3318⟩⟩,⟨⟨Z515,(R Z4630 u45 45),Z515,Z515⟩,⟨(R u92 Z1325 92),(R Z5337 u93 93),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5844 u48 48),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3534,Z6739,Z3534,Z3534⟩⟩,⟨⟨(R Z700 u110 110),(R Z4776 u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5442 u27 27) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6050,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3806,(R Z6869 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,Z4247,Z7229,Z88⟩,⟨(R u84 Z1002 84),(R Z4940 u14 14),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1956 102),(R Z5578 u93 93),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2963 121),Z6316,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4386 u93 93),Z7775,(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5216 u27 27),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u42 Z2246 42),(R Z5697 u127 127),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3357,Z6520,Z3357,Z3357⟩⟩,⟨⟨Z550,(R (R Z4670 u48 48) u127 127),Z550,Z550⟩,⟨Z1387,(R Z5383 u48 48),Z1387,Z1387⟩,⟨(R u121 Z2547 121),(R Z5862 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z6763,Z3593,Z3593⟩⟩,⟨⟨Z764,(R (R Z4805 u27 27) u45 45),Z764,Z764⟩,⟨(R u1 Z1672 1),(R (R Z5480 u27 27) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2807 126),Z6110,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3860,Z6897,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3990 u27 27),(R Z7046 u99 99),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z4835,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,(R Z5500 u27 27),Z1779,Z1779⟩,⟨Z2857,Z6170,Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4299,Z7460,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u93 93),(R (R (R Z4971 u14 14) u45 45) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2019 71),(R Z5624 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u92 Z3104 92),Z6380,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u65 Z418 65),Z4451,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R (R Z5291 u45 45) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2292 u106 106),(R Z5806 u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3433,(R (R Z6636 u99 99) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u92 Z582 92),Z4714,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1461,Z5410,Z1461,Z1461⟩,⟨(R u52 Z2620 52),Z5976,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3689,Z6817,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4039,Z7109,(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z4874,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1828 52),(R (R Z5524 u45 45) u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2908,Z6212,Z2908,Z2908⟩⟩,⟨⟨(R u102 Z288 102),(R Z4322 u27 27),(R Z7598 u99 99),(R u102 Z288 102)⟩,⟨Z1114,(R Z5027 u14 14),Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z5642 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z6432 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z477,Z4508,Z477,Z477⟩,⟨(R u121 Z1271 121),(R (R Z5319 u27 27) u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2429,(R Z5832 u45 45),Z2429,Z2429⟩,⟨Z3500,Z6698,Z3500,Z3500⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4739 u14 14),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1563,(R (R Z5428 u27 27) u93 93),Z1563,Z1563⟩,⟨(R u52 Z2674 52),Z6014,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3757,Z6852,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4112 u14 14),Z7188,(R u1 Z45 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z4896,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5565 u45 45) u93 93) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2951 121),Z6272,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4355 u27 27),(R Z7662 u104 104),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5052 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R Z5682 u45 45),Z2222,Z2222⟩,⟨Z3322,Z6492,Z3322,Z3322⟩⟩,⟨⟨Z522,(R Z4644 u45 45),Z522,Z522⟩,⟨(R u92 Z1369 92),(R Z5345 u48 48),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z5848 u48 48),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3548,Z6744,Z3548,Z3548⟩⟩,⟨⟨(R Z704 u110 110),(R Z4783 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 Z1638 92),(R Z5448 u27 27),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2755,Z6058,Z2755,Z2755⟩,⟨Z3823,Z6884,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4258 u93 93),(R Z7265 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4947 u14 14),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5582 u93 93),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6328,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4403 u93 93),Z7783,(R u7 Z342 7)⟩,⟨Z1182,(R Z5220 u27 27),Z1182,Z1182⟩,⟨(R u42 Z2256 42),(R Z5701 u127 127),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3375,Z6532,Z3375,Z3375⟩⟩,⟨⟨Z557,Z4683,Z557,Z557⟩,⟨(R u92 Z1423 92),(R Z5393 u45 45),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2556,(R Z5867 u127 127),Z2556,Z2556⟩,⟨Z3613,Z6776,Z3613,Z3613⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4809 u27 27),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u65 Z1703 65),(R (R Z5484 u27 27) u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6120,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3866,Z6905,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3997,Z7052,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4841 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5504 u27 27),Z1790,Z1790⟩,⟨(R Z2872 u127 127),Z6178,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4304,(R Z7471 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z4979 u14 14),Z1077,Z1077⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5628 u45 45),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6400,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4461,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,(R Z5302 u127 127),Z1224,Z1224⟩,⟨Z2336,Z5814,Z2336,Z2336⟩,⟨Z3443,(R Z6644 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u92 Z588 92),(R Z4720 u127 127),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5414 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2657,Z5984,Z2657,Z2657⟩,⟨Z3707,Z6823,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u127 127),Z7137,(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R Z4881 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1835 52),(R Z5529 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6224,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4340 u27 27) u45 45),(R (R Z7613 u99 99) u104 104),(R u102 Z292 102)⟩,⟨Z1121,(R (R Z5036 u14 14) u48 48),Z1121,Z1121⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5646 u127 127),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6448,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4595 u48 48),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1288,(R Z5323 u27 27),Z1288,Z1288⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5836 u45 45) u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3506,Z6717,Z3506,Z3506⟩⟩,⟨⟨Z679,(R Z4746 u14 14),Z679,Z679⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5434 u27 27),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u52 Z2683 52),Z6026,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3780,Z6857,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4116 u14 14),Z7198,(R u65 Z65 65)⟩,⟨(R u84 Z950 84),Z4901,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1899 102),(R (R Z5569 u48 48) u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2955 121),Z6292,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4360 u27 27),Z7701,(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u99 99),(R Z5688 u48 48),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3328,Z6504,Z3328,Z3328⟩⟩,⟨⟨(R Z540 u79 79),(R Z4651 u48 48),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u92 Z1374 92),Z5349,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u57 Z2518 57),Z5854,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6752,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),Z4793,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5452 u27 27),Z1646,Z1646⟩,⟨Z2766,(R Z6076 u99 99),Z2766,Z2766⟩,⟨Z3833,Z6888,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,Z4266,Z7279,Z141⟩,⟨Z1025,(R (R (R Z4952 u14 14) u27 27) u93 93),Z1025,Z1025⟩,⟨Z1977,(R (R Z5586 u93 93) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6346,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4409 u93 93),(R (R Z7798 u99 99) u104 104),(R u71 Z362 71)⟩,⟨Z1202,(R Z5233 u93 93),Z1202,Z1202⟩,⟨Z2273,Z5705,Z2273,Z2273⟩,⟨Z3384,(R Z6582 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z569 u28 28),Z4688,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5398 u48 48),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5871 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3619,Z6789,Z3619,Z3619⟩⟩,⟨⟨Z799,(R Z4813 u93 93),Z799,Z799⟩,⟨(R u42 Z1714 42),(R (R Z5488 u27 27) u48 48),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2826,Z6134,Z2826,Z2826⟩,⟨Z3881,(R Z6964 u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,Z7078,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4845,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5508 u27 27) u127 127),Z1820,Z1820⟩,⟨(R Z2876 u127 127),Z6188,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z247,(R Z4310 u127 127),Z7513,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4986 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R Z5632 u48 48),Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z6414,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R Z4466 u127 127),Z436,Z436⟩,⟨Z1228,Z5308,Z1228,Z1228⟩,⟨(R Z2346 u110 110),(R (R Z5821 u45 45) u48 48),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3449,(R Z6656 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u92 Z592 92),Z4724,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u126 Z1544 126),(R (R Z5418 u27 27) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5996,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3715,Z6830,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4064 u14 14) u27 27),Z7144,(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R Z4886 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,(R Z5553 u93 93),Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z6240,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4344 u27 27) u48 48),Z7629,(R u7 Z308 7)⟩,⟨Z1126,(R (R Z5040 u14 14) u48 48),Z1126,Z1126⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨(R u126 Z3305 126),(R Z6468 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z493,Z4614,Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5333 u48 48) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2486,(R Z5840 u48 48),Z2486,Z2486⟩,⟨Z3527,Z6725,Z3527,Z3527⟩⟩,⟨⟨Z686,(R Z4769 u27 27),Z686,Z686⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5438 u27 27),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2735,Z6040,Z2735,Z2735⟩,⟨Z3800,(R (R Z6864 u99 99) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4228 u48 48),(R Z7208 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R Z4925 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1905 102),(R Z5574 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2959 121),Z6302,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R (R Z4366 u27 27) u127 127),Z7729,Z334⟩,⟨(R u71 Z1163 71),(R Z5210 u27 27),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2241 u99 99),Z5693,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3351,Z6512,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u79 79),(R Z4660 u48 48),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1378,Z5358,Z1378,Z1378⟩,⟨(R u121 Z2538 121),Z5858,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,Z6758,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4799 u27 27) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R Z5476 u27 27),Z1652,Z1652⟩,⟨Z2771,Z6086,Z2771,Z2771⟩,⟨Z3841,Z6893,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4283 u45 45),Z7367,(R Z164 u20 20)⟩,⟨Z1046,(R (R (R Z4958 u14 14) u27 27) u45 45),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z5593,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z6354,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4414 u93 93),(R (R Z7823 u99 99) u104 104),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z5256,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2277,(R Z5796 u48 48),Z2277,Z2277⟩,⟨Z3390,Z6598,Z3390,Z3390⟩⟩,⟨⟨Z574,Z4698,Z574,Z574⟩,⟨(R u92 Z1433 92),(R (R Z5402 u48 48) u127 127),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R Z2608 u116 116),Z5958,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3645,Z6800,Z3645,Z3645⟩⟩,⟨⟨(R Z805 u79 79),(R Z4820 u93 93),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u102 Z1744 102),(R (R Z5492 u27 27) u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2839,(R Z6144 u99 99),Z2839,Z2839⟩,⟨Z3885,Z6983,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3982,Z7040,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4832,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5497 u27 27),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2852,Z6160,Z2852,Z2852⟩⟩,⟨⟨(R u84 Z187 84),Z4295,Z7453,(R u84 Z187 84)⟩,⟨Z1062,(R (R Z4964 u14 14) u27 27),Z1062,Z1062⟩,⟨(R u7 Z1996 7),Z5620,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z6368,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4434,(R Z7831 u99 99),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5288 u45 45),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2289 u106 106),Z5802,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3427,Z6628,Z3427,Z3427⟩⟩,⟨⟨Z579,Z4704,Z579,Z579⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5407 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u52 Z2614 52),Z5970,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3663,Z6812,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4030,(R Z7102 u104 104),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4870,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R Z5518 u93 93),Z1825,Z1825⟩,⟨Z2888,(R Z6206 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4318 u27 27),(R (R Z7547 u99 99) u104 104),(R (R Z272 u14 14) u38 38)⟩,⟨Z1105,(R Z4999 u14 14),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z5638,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3206 126),Z6426,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4495,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5314 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z5829 u45 45),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3488,(R Z6686 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4732 u127 127),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1556,(R (R Z5425 u27 27) u93 93),Z1556,Z1556⟩,⟨(R u52 Z2669 52),Z6008,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3754,(R Z6849 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4102 u14 14),Z7169,(R u1 Z42 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4893 u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5562 u45 45) u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6260,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4350 u27 27),(R Z7655 u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5046 u14 14) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,Z5677,Z2212,Z2212⟩,⟨Z3319,Z6480,Z3319,Z3319⟩⟩,⟨⟨(R Z517 u27 27),(R Z4631 u45 45),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u92 Z1326 92),(R Z5338 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z5845 u48 48),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3545,Z6740,Z3545,Z3545⟩⟩,⟨⟨(R Z701 u110 110),(R Z4777 u48 48),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5445 u27 27),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6052,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3809,Z6871,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,Z7234,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4944 u14 14) u45 45),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u102 Z1957 102),(R Z5579 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2964 121),Z6318,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4391 u45 45) u93 93),(R (R Z7777 u99 99) u104 104),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5217 u27 27),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,Z5698,Z2250,Z2250⟩,⟨Z3359,Z6522,Z3359,Z3359⟩⟩,⟨⟨Z551,Z4674,Z551,Z551⟩,⟨Z1393,Z5386,Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z5864,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z6766,Z3594,Z3594⟩⟩,⟨⟨Z775,(R (R Z4806 u27 27) u48 48),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R (R Z5481 u27 27) u45 45) u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),Z6112,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3861,Z6898,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3992 u27 27),Z7047,(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z4836,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,(R Z5501 u27 27),Z1787,Z1787⟩,⟨Z2858,Z6172,Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4300,(R Z7461 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u93 93),(R (R (R Z4972 u14 14) u48 48) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2023 71),(R (R Z5625 u45 45) u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u92 Z3107 92),(R Z6382 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z421 65),Z4455,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z5296 u48 48),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2294 u106 106),Z5808,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3437,(R Z6638 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z583,Z4715,Z583,Z583⟩,⟨Z1464,(R Z5411 u127 127),Z1464,Z1464⟩,⟨(R u52 Z2623 52),Z5978,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3690,Z6818,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4041,Z7114,(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R (R Z4876 u45 45) u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1830 52),(R (R Z5525 u48 48) u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2913,(R Z6214 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u102 Z289 102),(R Z4324 u27 27),(R Z7600 u104 104),(R u102 Z289 102)⟩,⟨Z1116,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1116,Z1116⟩,⟨(R Z2131 u106 106),Z5643,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6434,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z478,(R Z4510 u127 127),Z478,Z478⟩,⟨(R u121 Z1276 121),(R (R Z5320 u27 27) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2432,(R Z5833 u45 45),Z2432,Z2432⟩,⟨Z3501,Z6700,Z3501,Z3501⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4743 u14 14) u45 45),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1568,(R (R Z5429 u27 27) u93 93),Z1568,Z1568⟩,⟨(R u52 Z2677 52),Z6016,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3763,Z6853,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4113 u14 14),Z7191,(R u65 Z62 65)⟩,⟨(R Z943 u27 27),(R Z4897 u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1894 u38 38),(R (R Z5566 u48 48) u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2952 121),(R Z6276 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4356 u27 27),(R (R Z7668 u99 99) u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5054 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2225,(R Z5684 u45 45),Z2225,Z2225⟩,⟨Z3324,Z6498,Z3324,Z3324⟩⟩,⟨⟨Z523,(R (R Z4646 u45 45) u127 127),Z523,Z523⟩,⟨(R u92 Z1370 92),Z5346,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2507,(R Z5850 u48 48),Z2507,Z2507⟩,⟨Z3550,Z6748,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R Z4784 u27 27),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5449 u27 27),Z1640,Z1640⟩,⟨Z2757,Z6060,Z2757,Z2757⟩,⟨Z3824,Z6885,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4259 u93 93),(R Z7267 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4948 u14 14),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5583 u93 93) u127 127),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z3018,(R Z6330 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R Z4405 u93 93),(R Z7787 u104 104),(R u7 Z343 7)⟩,⟨Z1184,(R (R Z5221 u27 27) u127 127),Z1184,Z1184⟩,⟨(R u42 Z2257 42),Z5702,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3378,(R Z6574 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z559,Z4685,Z559,Z559⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5394 u45 45),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2560,(R Z5868 u127 127),Z2560,Z2560⟩,⟨Z3614,Z6780,Z3614,Z3614⟩⟩,⟨⟨Z795,(R Z4810 u27 27),Z795,Z795⟩,⟨(R u65 Z1704 65),(R (R Z5485 u27 27) u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z6124,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,Z6906,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,Z7069,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4842 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R (R Z5505 u27 27) u127 127),Z1791,Z1791⟩,⟨(R Z2873 u127 127),Z6182,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4306,(R Z7480 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z4982 u14 14),Z1079,Z1079⟩,⟨(R Z2053 u38 38),(R Z5629 u45 45),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6404,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4462,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z5304,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2342 u110 110),(R Z5815 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3445,(R Z6650 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u92 Z589 92),Z4721,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5415,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2660 u99 99) u116 116),Z5986,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3708,(R Z6824 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u14 14),(R Z7138 u99 99),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R (R Z4882 u45 45) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,(R Z5530 u93 93),Z1836,Z1836⟩,⟨(R Z2928 u104 104),Z6230,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4341 u27 27) u48 48),(R Z7615 u99 99),(R u102 Z293 102)⟩,⟨Z1123,(R (R Z5037 u14 14) u48 48),Z1123,Z1123⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5647,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3301 126),Z6450,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4602,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5324 u27 27),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5837 u45 45) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3517,Z6719,Z3517,Z3517⟩⟩,⟨⟨Z680,(R Z4748 u14 14),Z680,Z680⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5435 u27 27) u45 45),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6028,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3783,(R Z6858 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4191,Z7202,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z4902 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1900 102),(R (R Z5570 u48 48) u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2956 121),Z6294,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4362 u27 27),(R Z7707 u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5207 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,(R Z5690 u48 48),Z2238,Z2238⟩,⟨Z3333,(R Z6506 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z541 u79 79),(R Z4652 u48 48),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u92 Z1375 92),Z5350,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u57 Z2521 57),Z5855,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z6753,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),Z4794,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1649 92),(R (R Z5453 u27 27) u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2767,Z6080,Z2767,Z2767⟩,⟨Z3835,Z6889,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z156,Z4268,(R Z7284 u104 104),Z156⟩,⟨Z1032,(R (R Z4953 u14 14) u27 27),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5590 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z6348,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4411 u93 93),(R Z7800 u99 99),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5243,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2274,(R Z5706 u127 127),Z2274,Z2274⟩,⟨Z3385,(R Z6584 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z570 u28 28),(R Z4690 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5399 u48 48),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2596,(R Z5872 u127 127),Z2596,Z2596⟩,⟨Z3620,Z6794,Z3620,Z3620⟩⟩,⟨⟨Z800,(R Z4814 u93 93),Z800,Z800⟩,⟨(R u42 Z1726 42),(R (R Z5489 u27 27) u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2827,Z6136,Z2827,Z2827⟩,⟨Z3882,Z6968,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u45 45),Z7083,(R u65 Z22 65)⟩,⟨Z859,Z4846,Z859,Z859⟩,⟨(R u52 Z1821 52),(R Z5512 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2877 u127 127),Z6190,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4311 u127 127),(R Z7515 u99 99),(R Z268 u14 14)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4987 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5633 u48 48),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3200 126),Z6416,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z4482 u45 45),Z440,Z440⟩,⟨Z1232,(R Z5309 u127 127),Z1232,Z1232⟩,⟨Z2401,(R (R (R Z5822 u45 45) u48 48) u127 127),Z2401,Z2401⟩,⟨Z3469,Z6664,Z3469,Z3469⟩⟩,⟨⟨Z594,(R Z4725 u127 127),Z594,Z594⟩,⟨(R u126 Z1545 126),(R (R Z5419 u27 27) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2664 u99 99) u116 116),Z5998,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3716,(R Z6832 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4070 u14 14),(R Z7147 u104 104),(R u1 Z38 1)⟩,⟨Z909,(R Z4887 u48 48),Z909,Z909⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5557 u93 93),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2941 57),Z6244,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4345 u27 27),Z7631,(R u7 Z311 7)⟩,⟨Z1127,(R (R (R Z5041 u14 14) u48 48) u127 127),Z1127,Z1127⟩,⟨Z2194,(R Z5651 u127 127),Z2194,Z2194⟩,⟨(R u126 Z3306 126),Z6472,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z497,(R Z4618 u127 127),Z497,Z497⟩,⟨(R u92 Z1315 92),(R Z5334 u93 93),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2487,(R Z5841 u48 48),Z2487,Z2487⟩,⟨Z3528,(R Z6726 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z689,Z4771,Z689,Z689⟩,⟨Z1606,(R Z5439 u27 27),Z1606,Z1606⟩,⟨Z2738,Z6044,Z2738,Z2738⟩,⟨Z3801,(R Z6865 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4235,(R Z7220 u99 99),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4929 u14 14) u45 45),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1911,(R Z5575 u93 93),Z1911,Z1911⟩,⟨(R u121 Z2960 121),Z6304,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4368 u27 27) u127 127),(R Z7769 u99 99),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5213 u27 27),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z5694,Z2242,Z2242⟩,⟨Z3352,(R Z6514 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z546,(R Z4662 u48 48),Z546,Z546⟩,⟨Z1384,Z5359,Z1384,Z1384⟩,⟨(R u121 Z2541 121),(R Z5859 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z6759 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R Z4800 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,(R Z5477 u27 27),Z1656,Z1656⟩,⟨(R u126 Z2800 126),Z6100,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3854,(R Z6894 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4286 u48 48),Z7398,(R Z166 u20 20)⟩,⟨Z1047,(R (R (R Z4959 u14 14) u27 27) u48 48),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5595,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),Z6356,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4415 u93 93),(R (R Z7824 u99 99) u104 104),(R Z386 u104 104)⟩,⟨(R Z1208 u20 20),(R Z5278 u48 48),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2278,(R Z5798 u48 48),Z2278,Z2278⟩,⟨Z3412,Z6600,Z3412,Z3412⟩⟩,⟨⟨(R u92 Z575 92),Z4699,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5403,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2610 u116 116),Z5960,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3647,Z6806,Z3647,Z3647⟩⟩,⟨⟨(R Z806 u79 79),(R Z4823 u93 93),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u102 Z1750 102),(R (R (R Z5493 u27 27) u48 48) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2840,Z6148,Z2840,Z2840⟩,⟨Z3886,(R Z6985 u99 99),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35454 ok35454)
