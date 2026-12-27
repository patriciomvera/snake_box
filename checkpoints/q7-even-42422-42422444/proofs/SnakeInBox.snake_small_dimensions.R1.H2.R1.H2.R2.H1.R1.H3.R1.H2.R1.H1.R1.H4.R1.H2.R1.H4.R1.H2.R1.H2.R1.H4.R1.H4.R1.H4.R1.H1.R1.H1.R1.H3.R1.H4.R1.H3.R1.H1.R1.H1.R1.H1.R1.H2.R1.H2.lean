import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27309 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026920779659116598) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 7896017206044386557996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466157489704943750) (lf 126458870415456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056439) (lf 15570567200) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 14630838362) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 8412580087702768582708) (lf 26941055131661) (lf 26941055131661)) (node (lf 1974417) (lf 1130511268944838682) (lf 1974417) (lf 1974417)) (node (lf 3178761) (lf 15972810840) (lf 3178761) (lf 3178761))) (node (node (lf 1482899) (lf 8486367048604578218008) (lf 1482899) (lf 1482899)) (node (lf 3959857203) (lf 8265123229802647207990) (lf 3959857203) (lf 3959857203)) (node (lf 745501) (lf 1130525565012131902) (lf 745501) (lf 745501)) (lf 3408193)) (node (node (lf 10805813389) (lf 7896026204447548293148) (lf 10805813389) (lf 10805813389)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 91268860657676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 702645113813434392))) (node (node (node (lf 1335431) (lf 123154631229498) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 963864884029112364) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 136355548954736) (lf 15638012041) (lf 15638012041)) (node (lf 7986798647) (lf 11006574628) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1130534359092019232) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 1071965570348023878) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 8855401009271242670104) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 126456051843126) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610177982670) (lf 16846225496) (lf 122610177982670) (lf 122610177982670)) (lf 3260747)) (node (node (lf 18144022470681) (lf 1080949679992553500) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027620096835744) (lf 8265105225299742343240) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16712016073) (lf 84672461881366) (lf 16712016073) (lf 16712016073)) (lf 10201686040))) (node (node (node (lf 9463472261) (lf 1116998269764829248) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 8855419034664868462636) (lf 11879637157) (lf 11879637157)) (node (lf 1941701) (lf 1130534357481406472) (lf 1941701) (lf 1941701)) (node (lf 16712122600) (lf 104465013653546) (lf 16712122600) (lf 16712122600))) (node (node (lf 1187857) (lf 6641602569237720039448) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 963870381587251254) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 138004279902246) (lf 122609976631447) (lf 122609976631447)) (lf 3309861)) (node (node (lf 10330573015638421454856) (lf 1035911484293300248) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 855784546461073558) (lf 981902372551442490) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15369789603) (lf 6125057697579801018376) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 123705863938201) (lf 109961632350236) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530236715075) (lf 981902373625217110) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129856897071) (lf 15570485270) (lf 62129856897071) (lf 62129856897071)) (lf 1116978478555529244))) (node (node (node (lf 1368199) (lf 1008923973335646294) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1130494776001740822) (lf 13893198023) (lf 13893198023)) (node (lf 1157561459784024256) (lf 108864402407486) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1450129) (lf 8486313005409049673752) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681342992) (lf 8855301946572114755638) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 1130514568956166192) (lf 66526963769417) (lf 66526963769417)) (lf 3375413)) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864795044384964764) (lf 131948912394298) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 61029808136231) (lf 7231979435594699227144) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 11208532131) (lf 8855446047466539712540) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 8412724223781565628506) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723713584) (lf 111061009776666) (lf 202317723713584) (lf 202317723713584)) (lf 981883684142137396)))) (node (node (node (node (lf 548871) (lf 100064887128118) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 819749694074175532) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 131956428636256) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056419) (lf 882793493800976416) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 15033524320) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 7896107282434980642868) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069697294480) (lf 1130525562596212762) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3293449) (lf 7305793463174249873470) (lf 3293449) (lf 3293449))) (node (node (lf 1253509) (lf 105563317338136) (lf 1253509) (lf 1253509)) (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 138001863344196) (lf 53332690034775) (lf 53332690034775)) (lf 3195205)) (node (node (lf 846764701413228684) (lf 819740901202378780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421873) (lf 8855446067257749012544) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803303) (lf 96766418878476) (lf 136905372803303) (lf 136905372803303)) (lf 900803497418096664))) (node (node (node (lf 1597579) (lf 136348770959418) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 11543199788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 1130491476527284232) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130743) (lf 104464745218086) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 6715317487938654404632) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 119858847760436) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 819738705199775878) (lf 8412697165899917639704) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058213) (lf 900825483422728250) (lf 12685058213) (lf 12685058213)) (node (lf 17248821471) (lf 6051162634893771505672) (lf 17248821471) (lf 17248821471)) (lf 3178841)) (node (node (lf 18143888220177) (lf 7896071240443822080028) (lf 18143888220177) (lf 18143888220177)) (node (lf 5033746499) (lf 9150566955237920948296) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 6493992586751244533782) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85771235573788))) (node (node (node (lf 1155205) (lf 963880280748900424) (lf 1155205) (lf 1155205)) (node (lf 15637815463) (lf 9150593961442522431532) (lf 15637815463) (lf 15637815463)) (node (lf 129755929673868) (lf 1130494775330652172) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056429) (lf 15570649130) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 7895981166252251250712) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1035927976698921014) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 1130507971483648042) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260711)) (node (node (lf 88520954929289) (lf 136349643374616) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220062870) (lf 1008926169741606970) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 7453223270889304653832) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 123708011454617) (lf 963856089278496796) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 8855446079352376918102) (lf 1614019) (lf 1614019)) (node (lf 13503521126143398363182) (lf 1044939577221431318) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 819749699509993516))) (node (node (node (lf 79791760533807327459983364) (lf 1117010364661170262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8855256909476329340980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 1130511268676403222) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 130854635290686) (lf 3227907) (lf 3227907))) (node (node (lf 1237139) (lf 8412535036313332006936) (lf 1237139) (lf 1237139)) (node (lf 12953460911) (lf 8412616117599299239990) (lf 12953460911) (lf 12953460911)) (node (lf 12691792317210438467608) (lf 1130534360165761072) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3506485)) (node (node (lf 119857237680266) (lf 7379508363183486566428) (lf 119857237680266) (lf 119857237680266)) (node (lf 35738356211759) (lf 7896107289032050409536) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108608643271) (lf 1044939576281907208) (lf 128108608643271) (lf 128108608643271)) (lf 3408249)) (node (node (lf 11476983971) (lf 1026906484061798428) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 123159932829786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194289) (lf 130852219371546) (lf 16175194289) (lf 16175194289)) (lf 12080021511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 8264961094718503436332) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 15301689444) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859763) (lf 93469494558756) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 15301927012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8855337974269622157364) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 1130496975696117792) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 8191246185913173721150) (lf 3244301) (lf 3244301))) (node (node (lf 1482885) (lf 8412616101106624823320) (lf 1482885) (lf 1482885)) (node (lf 12148170915) (lf 9150593966940080570422) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195735) (lf 138001997561926) (lf 123710025195735) (lf 123710025195735)) (lf 3211591)) (node (node (lf 6375612447) (lf 864776894657544220) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744801) (lf 8855464081656258527296) (lf 141300197744801) (lf 141300197744801)) (node (lf 16712016103) (lf 9395961868) (lf 16712016103) (lf 16712016103)) (lf 981868290710913048))) (node (node (node (lf 7158066364012550996100) (lf 900825487650652224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 7896107278036934131756) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 1130500272620437512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 11140792358) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 7895909108658213191704) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8486529193584326639668) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1130500274633703462) (lf 52232775720983) (lf 52232775720983)) (lf 3195163)) (node (node (lf 963870385950048390) (lf 1008889886529028120) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503578662) (lf 105560230330426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 5682272789415183171592) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 35736342700049) (lf 8486367050803601473564) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 9150593976835685220424) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 8191120063133374562326) (lf 16175177901) (lf 16175177901)) (lf 1008892087766876188))) (node (node (node (lf 13221798021) (lf 1026930675263766600) (lf 13221798021) (lf 13221798021)) (node (lf 15637717129) (lf 1035922479409578028) (lf 15637717129) (lf 15637717129)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 104465416306736) (lf 1941693) (lf 1941693))) (node (node (lf 10805715085) (lf 6715425574329711493144) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 12214288438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568553853078) (lf 138000118513706) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244331)) (node (node (lf 50029859676187) (lf 7379472334386467536924) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814629402) (lf 1080987063388209210) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474179749) (lf 96766150443016) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 1008911880453062808) (lf 8486484144393913319452) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15369576645) (lf 8855464093750886432854) (lf 15369576645) (lf 15369576645)) (node (lf 131957436235982) (lf 8781541974282720559126) (lf 131957436235982) (lf 131957436235982)) (lf 1008900883859898412))) (node (node (node (lf 10268778629) (lf 1026940571136852058) (lf 10268778629) (lf 10268778629)) (node (lf 96218878664867) (lf 1026919677798334516) (lf 96218878664867) (lf 96218878664867)) (node (lf 1974479) (lf 1130525562327777302) (lf 1974479) (lf 1974479)) (node (lf 3293443) (lf 111063962566726) (lf 3293443) (lf 3293443))) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 109963377180726) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107521051) (lf 2056280) (lf 6107521051) (lf 6107521051)) (lf 3359035)) (node (node (lf 18143888236557) (lf 8412526031313100505116) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 8412679173491640680512) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608413863) (lf 127552476348424) (lf 128108608413863) (lf 128108608413863)) (lf 3506553)) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 126458467762266) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175145137) (lf 1071984264998666266) (lf 16175145137) (lf 16175145137)) (lf 100059450884103)))) (node (node (node (node (lf 1335429) (lf 117656804573242) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 8855256905078282829868) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147913) (lf 131956831289446) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121147495) (lf 792723700276658212) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537279629) (lf 131948912394247) (lf 10537279629) (lf 10537279629)) (node (lf 103915460010125) (lf 8265105214304626065460) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 1130512368859136032) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 127556100227134) (lf 3244303) (lf 3244303))) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (node (lf 819754100241744018) (lf 8855464076158700388406) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1008928926708973774) (lf 138002265997386) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342663)) (node (node (lf 4228112407) (lf 1008892084880883740) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231151792) (lf 12885770304) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16712016101) (lf 8191210129628363997196) (lf 16712016101) (lf 16712016101)) (lf 1080947482781679640))) (node (node (node (lf 4630585349) (lf 105562176831552) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 8486466138791496826924) (lf 15503646887) (lf 15503646887)) (node (lf 1663173) (lf 1130514566271811592) (lf 1663173) (lf 1663173)) (node (lf 25233924184) (lf 882796792335859750) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433735) (lf 8486204919017992585240) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 12080463924) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1130512369261789222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211553)) (node (node (lf 48929945346057) (lf 8486529178191163850776) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 981894675969933370) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 6272586614173472079880) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 87046200935750735069642768) (lf 105563585773596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 13422641224) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 108861718052886) (lf 1957999) (lf 1957999)) (lf 85769020735495))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (node (lf 1044931881714614408) (lf 136350985551916) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1695947) (lf 138004279689228) (lf 1695947) (lf 1695947)) (node (lf 17249018049) (lf 15570698288) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 7896017195049270280216) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 8265006136212335362102) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348761) (lf 16845766704) (lf 53332287348761) (lf 53332287348761)) (lf 3178801)) (node (node (lf 50031738707987) (lf 8412490002516081475612) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559197) (lf 1080989262411497530) (lf 12953559197) (lf 12953559197)) (node (lf 1044961022799544484) (lf 111059801817096) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3441009)) (node (node (lf 2617548835) (lf 119857237147676) (lf 2617548835) (lf 2617548835)) (node (lf 1613957) (lf 126458199326806) (lf 1613957) (lf 1613957)) (node (lf 1080995317645164718) (lf 93468823470106) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 819754091852234759))) (node (node (node (lf 13490135177) (lf 1080983766665396314) (lf 13490135177) (lf 13490135177)) (node (lf 94569476931722) (lf 7379562419573154644020) (lf 94569476931722) (lf 94569476931722)) (node (lf 1974473) (lf 1130494776270176282) (lf 1974473) (lf 1974473)) (node (lf 3449251) (lf 13556711498) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 10201022488) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 8486466144289054965814) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331868826) (lf 1130511271360757822) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277119)) (node (node (lf 10805813403) (lf 98966515908636) (lf 10805813403) (lf 10805813403)) (node (lf 12886466734) (lf 8265123235300205346880) (lf 12886466734) (lf 12886466734)) (node (lf 9076870068535266394278) (lf 82472767504396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3416479)) (node (node (lf 55528894275619) (lf 136349911810076) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 136354072559706) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 974899) (lf 107762877497376) (lf 974899) (lf 974899)) (lf 963870384875814966))))) (node (node (node (node (node (lf 286725) (lf 1026920777309929483) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 8486313016404165951532) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 1117015860944126048) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 130852622024736) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 14630871130) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 8486367063997741006900) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079625) (lf 1130512368456482842) (lf 16175079625) (lf 16175079625)) (node (lf 3211529) (lf 15571075166) (lf 3211529) (lf 3211529))) (node (node (lf 12147990681) (lf 864774698452910104) (lf 12147990681) (lf 12147990681)) (node (lf 3557187619) (lf 8412697182392592056374) (lf 3557187619) (lf 3557187619)) (node (lf 794653) (lf 138004280098878) (lf 794653) (lf 794653)) (lf 3440961)) (node (node (lf 12684894365) (lf 8264961085922410414108) (lf 12684894365) (lf 12684894365)) (node (lf 175926223028272) (lf 119859653066816) (lf 175926223028272) (lf 175926223028272)) (node (lf 132506789404901) (lf 93467883945996) (lf 132506789404901) (lf 132506789404901)) (lf 702645114081869848))) (node (node (node (lf 1597575) (lf 9060565050) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 981879282807029804) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044945627757707400) (lf 1130480481410842632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986667575) (lf 15570599972) (lf 7986667575) (lf 7986667575))) (node (node (lf 139271) (lf 16644137080) (lf 139271) (lf 139271)) (node (lf 8707709974640019669132) (lf 8265123228703135580212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 1130494776941264932) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 1071984267951456326) (lf 3211543) (lf 3211543))) (node (node (lf 100615582834835) (lf 9150548914451132366872) (lf 100615582834835) (lf 100615582834835)) (node (lf 20669964324) (lf 12214681654) (lf 20669964324) (lf 20669964324)) (node (lf 1843297) (lf 138004682096728) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 35736342749213) (lf 1116978477548388380) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 963880278534307912) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063176) (lf 693636811892932630) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 774704907143184412))) (node (node (node (lf 1122437) (lf 12885426183) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 119858310889516) (lf 11208532105) (lf 11208532105)) (node (lf 1613965) (lf 1130488178260787212) (lf 1613965) (lf 1613965)) (node (lf 17181909224) (lf 108863060230186) (lf 17181909224) (lf 17181909224))) (node (node (lf 1140957193) (lf 6715389545532692463640) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 981884780365168694) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068487) (lf 1130534359494672422) (lf 135804653068487) (lf 135804653068487)) (lf 3162407)) (node (node (lf 1261056276323049480) (lf 126454038577176) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1107989974220161190) (lf 1008923970718318650) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007363) (lf 6272631650169745866760) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 106113677893777) (lf 8043744272225569259548) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530236715013) (lf 119861129461846) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076833871) (lf 7305766419586253045782) (lf 61030076833871) (lf 61030076833871)) (lf 1116978478823964700))) (node (node (node (lf 1630343) (lf 1035945571099918422) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 8264961099116549947444) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1130496975025029142) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 12751405118) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 8855247886883911794712) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 105565330604086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287234073) (lf 138000521166896) (lf 53332287234073) (lf 53332287234073)) (lf 3391797)) (node (node (lf 120407060603027) (lf 6715425576528734748700) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 868410) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 7305766411889671651336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391859)) (node (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1008926170412744794) (lf 56630687899719) (lf 56630687899719)) (node (lf 24696987696) (lf 10335485978) (lf 24696987696) (lf 24696987696)) (lf 1008905281906409524)))) (node (node (node (node (lf 286739) (lf 1080963973643681803) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 7084369473998944649260) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 136354475212896) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 891800693055733792) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 1035953267681312868) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 8043681235024925491252) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 138004279803930) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 882809986475393086) (lf 3326217) (lf 3326217))) (node (node (lf 1482905) (lf 7896107267041817853976) (lf 1482905) (lf 1482905)) (node (lf 3691405331) (lf 8412724203990356328502) (lf 3691405331) (lf 3691405331)) (node (lf 105784551419033653416149022) (lf 1130525565414785092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227973)) (node (node (lf 2214846491) (lf 8855256896282189807644) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 9150593972437638709312) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404873) (lf 792710506137124876) (lf 132506789404873) (lf 132506789404873)) (lf 900803497686532120))) (node (node (node (lf 1335443) (lf 1105978) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 7379562415175108132908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175256455500754599946) (lf 1130493675550572552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781975) (lf 107763280150566) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590002182) (lf 702645108646051864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8412724202890844700724) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721043) (lf 1130514568150859812) (lf 52232775721043) (lf 52232775721043)) (lf 3408153)) (node (node (lf 963853893275631750) (lf 119856968712216) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103366241173668) (lf 963875879145439290) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101321377) (lf 6272523563778688778248) (lf 15101321377) (lf 15101321377)) (lf 3227993)) (node (node (lf 35736342732825) (lf 8043645193033766928412) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 119860189937736) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 738672808166719510) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963856091224653852))) (node (node (node (lf 11074117765) (lf 981894678989979720) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 123156845821996) (lf 15637733513) (lf 15637733513)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 130853293113386) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 8412490000317058220056) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 100062672142390) (lf 12819226791) (lf 12819226791)) (node (lf 999917328870719638) (lf 1130511270018580522) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309863)) (node (node (lf 10805780617) (lf 6641602571436743295004) (lf 10805780617) (lf 10805780617)) (node (lf 9076653868811560468630) (lf 119853881704506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848542276) (lf 8781388844198808289288) (lf 195719848542276) (lf 195719848542276)) (lf 3441003)) (node (node (lf 123708011454609) (lf 9150548916650155622428) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543875) (lf 9150593984532266614870) (lf 15369543875) (lf 15369543875)) (node (lf 13503516619794991923246) (lf 882787996242837526) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567328596012))) (node (node (node (lf 9740205138888510980100) (lf 14362402902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 100067638165556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1130512368188047382) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619))) (node (node (lf 1269907) (lf 8486322012608304431128) (lf 1269907) (lf 1269907)) (node (lf 16174686383) (lf 8486403093894271664182) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 16845881406) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 981870491076804746) (lf 7896017197248293535772) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356211743) (lf 109964048269376) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407277777095) (lf 1044942874816839688) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 12013854883) (lf 8855464061865049227292) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 9150612001129799385178) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177961) (lf 855768597501820954) (lf 16175177961) (lf 16175177961)) (lf 12080701492)))) (node (node (node (node (lf 1106053) (lf 12214951990) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 8412535047308448284716) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 131956697071716) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 765702102512386084) (lf 1728691) (lf 1728691))) (node (node (lf 9887580933094851559428) (lf 126450951569415) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 9150485879449511854132) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761491) (lf 1130500274231050272) (lf 1761491) (lf 1761491)) (node (lf 3260685) (lf 1044943977952362558) (lf 3260685) (lf 3260685))) (node (node (lf 810733705035399300) (lf 8486403077401597247512) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12148170899) (lf 123157516910646) (lf 12148170899) (lf 12148170899)) (node (lf 123710025195727) (lf 1130525565549002822) (lf 123710025195727) (lf 123710025195727)) (lf 3227975)) (node (node (lf 2080595991) (lf 900805692213379100) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 125357211287616) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257865) (lf 122055186694156) (lf 15638257865) (lf 15638257865)) (lf 981868290979348504))) (node (node (node (lf 1089541) (lf 963875882433953856) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 8043681230626878980140) (lf 15503515811) (lf 15503515811)) (node (lf 14698537163) (lf 16845438984) (lf 14698537163) (lf 14698537163)) (node (lf 206716307161176) (lf 122056931524646) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695889) (lf 8043483061248158040088) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 16845684774) (lf 48934106488855) (lf 48934106488855)) (lf 3244315)) (node (node (lf 1253401) (lf 8855446045267516456984) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 1080969471201902650) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 82472499068936) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 53328528744465) (lf 864776897476165660) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 123158724870216) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 96767089967126) (lf 1941733) (lf 1941733)) (lf 1026906483658555403))) (node (node (node (lf 1105927) (lf 1035937874518523976) (lf 1105927) (lf 1105927)) (node (lf 15637815433) (lf 126455380754476) (lf 15637815433) (lf 15637815433)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (node (lf 140754267504828) (lf 107763951239216) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 11879456909) (lf 810731499703140376) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1130525563669954602) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260715)) (node (node (lf 50029725442067) (lf 7895981168451274506268) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 15033172026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307497435301) (lf 104462731952136) (lf 130307497435301) (lf 130307497435301)) (lf 3309935)) (node (node (lf 1008911880453062800) (lf 981870487788011548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369576645) (lf 125358687682646) (lf 15369576645) (lf 15369576645)) (node (lf 131957436235950) (lf 999881586957287446) (lf 131957436235950) (lf 131957436235950)) (lf 94567328989228))) (node (node (node (lf 13490004101) (lf 1035947770391609434) (lf 13490004101) (lf 13490004101)) (node (lf 783720904639398026) (lf 1035926877187293236) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174932169) (lf 1130534358420930582) (lf 16174932169) (lf 16174932169)) (node (lf 3318163) (lf 13288276038) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 981868287690752024) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8043744286519220420662) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 16846143582) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 2214830107) (lf 8486313007608072929308) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372719) (lf 963875880487796800) (lf 106115691372719) (lf 106115691372719)) (node (lf 127008828350631) (lf 6051207673089068548108) (lf 127008828350631) (lf 127008828350631)) (lf 3539321)) (node (node (lf 8338730055520019054755) (lf 1080949679992946716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 1080983764853407834) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248952497) (lf 91270202834976) (lf 17248952497) (lf 17248952497)) (lf 100064886734902)))) (node (node (node (node (lf 1597573) (lf 117657073008698) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 136354877866086) (lf 15638012101) (lf 15638012101)) (node (lf 8121147479) (lf 1044931881579446308) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 1106026) (lf 10537246853) (lf 10537246853)) (node (lf 6936768500368374268044) (lf 8412679166894570913844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698602707) (lf 1130514567882424352) (lf 14698602707) (lf 14698602707)) (node (lf 3260687) (lf 1071984267414585406) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 8043744270026546003992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 125356540198966) (lf 1482805) (lf 1482805)) (node (lf 123160269373654) (lf 1130525565817438282) (lf 123160269373654) (lf 123160269373654)) (lf 3457353)) (node (node (lf 6375596055) (lf 1026906483658801180) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231151776) (lf 131954281152576) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638241481) (lf 1044939576550342668) (lf 15638241481) (lf 15638241481)) (lf 1116976279532273688))) (node (node (node (lf 2483134469) (lf 1080969471201902599) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 117659287601196) (lf 127005875298467) (lf 127005875298467)) (node (lf 1941707) (lf 137997836812296) (lf 1941707) (lf 1941707)) (node (lf 140754200477928) (lf 96768432144426) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1695879) (lf 702645111867277336) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 1130514568285077542) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244321)) (node (node (lf 48930482233353) (lf 1026904285038542872) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322663) (lf 1008916274136809530) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181459523) (lf 84671522357256) (lf 7181459523) (lf 7181459523)) (lf 3424613)) (node (node (lf 87046201075363972919787536) (lf 8043681221830785957916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 131954818023496) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 111060741341206) (lf 62129856929895) (lf 62129856929895)) (lf 85769020735499))) (node (node (node (lf 581639) (lf 13422911560) (lf 581639) (lf 581639)) (node (lf 127554490237064) (lf 819754092120686644) (lf 127554490237064) (lf 127554490237064)) (node (lf 1695943) (lf 1130534357749841932) (lf 1695943) (lf 1695943)) (node (lf 17248952545) (lf 130853695766576) (lf 17248952545) (lf 17248952545))) (node (node (lf 1187977) (lf 8043591147639215128600) (lf 1187977) (lf 1187977)) (node (lf 62126769446957) (lf 8412580088802280210486) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 1130507971886301232) (lf 66526426882121) (lf 66526426882121)) (lf 3211569)) (node (node (lf 85231410240267290920763402) (lf 774704904928591900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 15301640250) (lf 12685058221) (lf 12685058221)) (node (lf 1062975421309026468) (lf 9127526408) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457393)) (node (node (lf 2885984291) (lf 8412724189696705167388) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 14362165334) (lf 15369543813) (lf 15369543813)) (node (lf 131407076245678) (lf 1044931880908357658) (lf 131407076245678) (lf 131407076245678)) (lf 819754091852234763))) (node (node (node (lf 7379382255801213173892) (lf 1117012563415990362) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95668988559498) (lf 7896071253637961613364) (lf 95668988559498) (lf 95668988559498)) (node (lf 1646737) (lf 1130496975293464602) (lf 1646737) (lf 1646737)) (node (lf 3482023) (lf 15570911306) (lf 3482023) (lf 3482023))) (node (node (lf 1253523) (lf 8043645190834743672856) (lf 1253523) (lf 1253523)) (node (lf 8855301943827497320592) (lf 963870382929657910) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126021967331803290) (lf 1130512370872401982) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309887)) (node (node (lf 88521223397517) (lf 819740897981153308) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935550638) (lf 8412697187890150195264) (lf 105565935550638) (lf 105565935550638)) (node (lf 8781695141208057757862) (lf 90169349013516) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707)) (node (node (lf 55528894341157) (lf 6715425585324827770924) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 8486529217773582450784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 108862389141536) (lf 811059) (lf 811059)) (lf 963870381587218443))))) (node (node (node (node (node (lf 548869) (lf 1035927978913873974) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 8855247897879028072492) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 15033253984) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 8191210140623480274976) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 1117015862219309152) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 8855301945472603127860) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174882961) (lf 1130514567479771162) (lf 16174882961) (lf 16174882961)) (node (lf 3227913) (lf 130856782774366) (lf 3227913) (lf 3227913))) (node (node (lf 1286297) (lf 8855301930079440338968) (lf 1286297) (lf 1286297)) (node (lf 3557187603) (lf 8486484158687564480566) (lf 3557187603) (lf 3557187603)) (node (lf 191321466421276) (lf 1130534361105285182) (lf 191321466421276) (lf 191321466421276)) (lf 3522881)) (node (node (lf 103914654638221) (lf 8412535038512355262492) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 8412724209487914467392) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608659657) (lf 765688908372852748) (lf 128108608659657) (lf 128108608659657)) (lf 774702708119928856))) (node (node (node (lf 1204363) (lf 9329000506) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 94565114003500) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1130485978969063432) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 93469628776486) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 6346382606463792283672) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 8412697181293080428596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728709) (lf 1130496975964553252) (lf 1728709) (lf 1728709)) (lf 3227927)) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058227) (lf 131953610063926) (lf 12685058227) (lf 12685058227)) (node (lf 53332690018337) (lf 1130534363252768862) (lf 53332690018337) (lf 53332690018337)) (lf 3342667)) (node (node (lf 35736342749209) (lf 10469457948) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 9150548940839411433544) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 87970996813846) (lf 61030076604459) (lf 61030076604459)) (lf 819740903148535836))) (node (node (node (lf 11074084997) (lf 12886040640) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 8486511174787770613804) (lf 15637733541) (lf 15637733541)) (node (lf 1941645) (lf 1130491476795719692) (lf 1941645) (lf 1941645)) (node (lf 2056411) (lf 111062083518506) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 7084324427007554584600) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1008906378532044854) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 1130500274902138922) (lf 122609976533143) (lf 122609976533143)) (lf 3211559)) (node (node (lf 10805780631) (lf 10201415704) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974220161174) (lf 1026938369496236090) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 123705863938193) (lf 8412679153700431380508) (lf 123705863938193) (lf 123705863938193)) (node (lf 1459205866317692932) (lf 8412724221582542372950) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076833839) (lf 855766398478565398) (lf 61030076833839) (lf 61030076833839)) (lf 10470121500))) (node (node (node (lf 1122313) (lf 1080981567373705302) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 8412535051706494795828) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 16845553686) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 122058542137406) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 98966247473176) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 7896107283534492270646) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769369) (lf 1130525564072607792) (lf 66526963769369) (lf 66526963769369)) (lf 3424565)) (node (node (lf 85772310036618) (lf 810733698726395932) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356244535) (lf 16107044922) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219110) (lf 855758701897170952) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619)) (node (node (lf 12013838499) (lf 123155772080156) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 8855446081551400173658) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194345) (lf 122056126218266) (lf 16175194345) (lf 16175194345)) (lf 1026919680147488820)))) (node (node (node (node (lf 548883) (lf 1080963975456096310) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 7379517379178834346028) (lf 12148121765) (lf 12148121765)) (node (lf 1477220814650114056) (lf 126459138850916) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056371) (lf 127554086961184) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 125353386131556) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 8412616116499787612212) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 1130534358689366042) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 8191237178713918963774) (lf 3178765) (lf 3178765))) (node (node (lf 1286277) (lf 8043681219631762702360) (lf 1286277) (lf 1286277)) (node (lf 3959840787) (lf 8486511180285328752694) (lf 3959840787) (lf 3959840787)) (node (lf 12913153249393756454942) (lf 1130534361507938372) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293509)) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 123158187999296) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175145191) (lf 1044931879968833548) (lf 16175145191) (lf 16175145191)) (lf 963853892201398296))) (node (node (node (lf 1597587) (lf 475147) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8855301941074556616748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 1130494775062216712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781943) (lf 108862791794726) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 7084252369413516525592) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8855446060660679245876) (lf 4228259887) (lf 4228259887)) (node (lf 48934106587159) (lf 1130534359360454692) (lf 48934106587159) (lf 48934106587159)) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 8412724187497681911832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 981890277923356730) (lf 1499191) (lf 1499191)) (node (lf 17248821409) (lf 6493884492663606050824) (lf 17248821409) (lf 17248821409)) (lf 3178845)) (node (node (lf 53328528777241) (lf 8265006121918684200988) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 8412724213885960978504) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 91269531746326) (lf 16175177957) (lf 16175177957)) (lf 981870489734168604))) (node (node (node (lf 1351813) (lf 981894679258415176) (lf 1351813) (lf 1351813)) (node (lf 11879620745) (lf 8855464070661142249516) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 1130500272888872972) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 882798991359115306) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 774702705905336344) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1080963973643714614) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1130512369530224682) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162411)) (node (node (lf 87971199107208) (lf 6715389547731715719196) (lf 87971199107208) (lf 87971199107208)) (node (lf 34638576050203) (lf 1080983764853276730) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848542244) (lf 91268592222216) (lf 195719848542244) (lf 195719848542244)) (lf 3457387)) (node (node (lf 864779649611399312) (lf 117658213859356) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15369543875) (lf 123159664394326) (lf 15369543875) (lf 15369543875)) (node (lf 132507192058063) (lf 891795195497594902) (lf 132507192058063) (lf 132507192058063)) (lf 900814492534374444))) (node (node (node (lf 9740205143287027277830) (lf 14362435670) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 963869282075623476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695945) (lf 1130514567211335702) (lf 1695945) (lf 1695945)) (node (lf 3260675) (lf 13154058308) (lf 3260675) (lf 3260675))) (node (node (lf 1466515) (lf 819738702179123224) (lf 1466515) (lf 1466515)) (node (lf 12953460909) (lf 900819988146356278) (lf 12953460909) (lf 12953460909)) (node (lf 6376087627) (lf 16845946950) (lf 6376087627) (lf 6376087627)) (lf 3359031)) (node (node (lf 119857170497674) (lf 8043591149838238384156) (lf 119857170497674) (lf 119857170497674)) (node (lf 34638576148511) (lf 8043744292016778559552) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407277777063) (lf 1044943974328483848) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 125358956118106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177905) (lf 8191210137324945391642) (lf 16175177905) (lf 16175177905)) (lf 12080021515)))) (node (node (node (node (lf 1138821) (lf 105562444922938) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 8486322023603420708908) (lf 15369412773) (lf 15369412773)) (node (lf 15638012103) (lf 136354743648356) (lf 15638012103) (lf 15638012103)) (node (lf 1126035161941164210) (lf 1044928583044513828) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9887652990688889487364) (lf 15436144742) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 109963242962996) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 16845635616) (lf 1794259) (lf 1794259)) (node (lf 3162383) (lf 1044946176975650878) (lf 3162383) (lf 3162383))) (node (node (lf 47830433718291) (lf 8855337958876459368472) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 123710025162959) (lf 138004280164422) (lf 123710025162959) (lf 123710025162959)) (lf 3260743)) (node (node (lf 4228112411) (lf 963856087936090140) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 1035933474525855808) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175145189) (lf 15570403340) (lf 16175145189) (lf 16175145189)) (lf 1008889888743620632))) (node (node (node (lf 872488965) (lf 1026926277217255488) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 109962706092076) (lf 12282355879) (lf 12282355879)) (node (lf 14698504387) (lf 1130507969201946632) (lf 14698504387) (lf 14698504387)) (node (lf 25233924214) (lf 15570616358) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 8264843990133075312664) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8855473082258443518004) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 18143619768329) (lf 9150593950447406153752) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 12885426234) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181475939) (lf 1044917586049024008) (lf 7181475939) (lf 7181475939)) (lf 3342687)) (node (node (lf 53330676293657) (lf 8855301932278463594524) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 125357748158536) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 104463671476246) (lf 15906676909) (lf 15906676909)) (lf 1026906486276390940))) (node (node (node (lf 73735) (lf 1117002667811340360) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 11543593004) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 17249018097) (lf 108863462883376) (lf 17249018097) (lf 17249018097))) (node (node (lf 1187981) (lf 7084360455804573614104) (lf 1187981) (lf 1187981)) (node (lf 62125695688749) (lf 7896071254737473241142) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348809) (lf 138004279935018) (lf 53332287348809) (lf 53332287348809)) (lf 3391789)) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 1035953265466703930) (lf 12953559221) (lf 12953559221)) (node (lf 1062977070778040516) (lf 107761266884616) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375473)) (node (node (lf 1008911880453030032) (lf 8855419025868775440412) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495621) (lf 1035945569153761366) (lf 13490495621) (lf 13490495621)) (node (lf 1080995317645164718) (lf 127553415872534) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116987274916986924))) (node (node (node (lf 10268844169) (lf 119853881704455) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 1080962874132086836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16175079631) (lf 1130491477735243802) (lf 16175079631) (lf 16175079631)) (node (lf 3326211) (lf 122059079008326) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 1026904284635545624) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 8265105215404137693238) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 2056424) (lf 122610245001371) (lf 122610245001371)) (lf 3440955)) (node (node (lf 1946378253) (lf 8855247889082935050268) (lf 1946378253) (lf 1946378253)) (node (lf 105565935550638) (lf 8855401031261475225664) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407143297191) (lf 6272568601973985820684) (lf 131407143297191) (lf 131407143297191)) (lf 3187075)) (node (node (lf 1351717) (lf 10469851164) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 14630600794) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445818464107210014896) (lf 1044931881311010848) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 864791193073483830)))) (node (node (node (node (lf 1138823) (lf 119855827861562) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 864785690750566444) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 16107044970) (lf 13490495625) (lf 13490495625)) (node (lf 8121147447) (lf 104464611000356) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 1138794) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 8486466143189543338036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 137999447425056) (lf 14430134467) (lf 14430134467)) (node (lf 3293455) (lf 909834882774548548) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 8265105198911463276568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 1035927976967716918) (lf 169328347856932) (lf 169328347856932)) (node (lf 123160269373646) (lf 138004280197194) (lf 123160269373646) (lf 123160269373646)) (lf 3195211)) (node (node (lf 6375858207) (lf 1035913683047759900) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595480224) (lf 136352327729216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712081641) (lf 882782498684698636) (lf 16712081641) (lf 16712081641)) (lf 1116976279800709144))) (node (node (node (lf 4630618117) (lf 1080969472745799744) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8265123224305089069100) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663117) (lf 1130525561388253192) (lf 1663117) (lf 1663117)) (node (lf 140754200477928) (lf 792726998811541546) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1695919) (lf 8855139800492854706200) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 137999850078246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277089)) (node (node (lf 1261056276323049494) (lf 8855464059666025971736) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 135802505322647) (lf 1080973869248479290) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 693629115311538184) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 87046201075363972785569808) (lf 8265042150715703230492) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8338874188302428700867) (lf 136352864600136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929871) (lf 10067050518) (lf 62129856929871) (lf 62129856929871)) (lf 85771235967004))) (node (node (node (lf 1122439) (lf 981902375571374166) (lf 1122439) (lf 1122439)) (node (lf 127555161342088) (lf 7084369478396991160372) (lf 127555161342088) (lf 127555161342088)) (node (lf 1827023) (lf 1130488178931875862) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 882802289893998640) (lf 17248952513) (lf 17248952513))) (node (node (lf 11879587985) (lf 8264952076524132401176) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 8486367065097252634678) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106505241) (lf 1130511270421233712) (lf 48934106505241) (lf 48934106505241)) (lf 3244337)) (node (node (lf 85232590831888008332066826) (lf 8855211860285916020764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 126450951569466) (lf 12685058205) (lf 12685058205)) (node (lf 1062977070777794724) (lf 122054918258696) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3482023)) (node (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 131955757547606) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 104463939911706) (lf 1974385) (lf 1974385)) (lf 900818890580885556))) (node (node (node (lf 106507) (lf 1117012563684425818) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8043645206227906461748) (lf 1417261) (lf 1417261)) (node (lf 1974497) (lf 16845586458) (lf 1974497) (lf 1974497)) (node (lf 3514795) (lf 14898937944) (lf 3514795) (lf 3514795))) (node (node (lf 12147990675) (lf 8265006119719660945432) (lf 12147990675) (lf 12147990675)) (node (lf 1466419) (lf 8855401025763917086774) (lf 1466419) (lf 1466419)) (node (lf 1126020317460381850) (lf 1130514569895690302) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3350935)) (node (node (lf 10537361549) (lf 7084369465202851627036) (lf 10537361549) (lf 10537361549)) (node (lf 12819284142) (lf 981890278997311552) (lf 12819284142) (lf 12819284142)) (node (lf 9076843046387410583718) (lf 738667310608580620) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 83571943604235)) (node (node (lf 55528357404677) (lf 810742494819418156) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486466154191170060422) (lf 9150612004428334268512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 679987) (lf 10738139168) (lf 679987) (lf 679987)) (lf 981884783653765174))))) (node (node (node (node (node (lf 286727) (lf 100064618692662) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 98967589650476) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 9150666047623862812768) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 1044939577892519968) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 15033491552) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 105565196386356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16175079569) (lf 137999044771866) (lf 16175079569) (lf 16175079569)) (node (lf 3260681) (lf 15973810286) (lf 3260681) (lf 3260681))) (node (node (lf 12147957893) (lf 9150449835259330035736) (lf 12147957893) (lf 12147957893)) (node (lf 3959873587) (lf 8855419040162426601526) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1130512371275055172) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 12684861581) (lf 8486322014807327686684) (lf 12684861581) (lf 12684861581)) (node (lf 175926222913568) (lf 1008911876761583680) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638257893) (lf 1044928581433901068) (lf 15638257893) (lf 15638257893)) (lf 83572212318232))) (node (node (node (lf 1335435) (lf 131950724382778) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1080958476085575724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130775) (lf 96768163708966) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 6641530511643681980440) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 9150566944242804670516) (lf 1433647) (lf 1433647)) (node (lf 1720516) (lf 16845668388) (lf 1720516) (lf 1720516)) (lf 3277079)) (node (node (lf 118209782145171) (lf 8265123213309972791320) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170917) (lf 136351656640566) (lf 12148170917) (lf 12148170917)) (node (lf 6510288929) (lf 138004683096174) (lf 6510288929) (lf 6510288929)) (lf 3359063)) (node (node (lf 53328528793625) (lf 7379562406379015110684) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 117661166649416) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 6272631657866327261206) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819740903416971292))) (node (node (node (lf 13221568645) (lf 963880280480464968) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1008900881645305900) (lf 11879637129) (lf 11879637129)) (node (lf 15906414733) (lf 1130493675819008012) (lf 15906414733) (lf 15906414733)) (node (lf 2105595) (lf 11409227818) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 7379472332187444281368) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 1026920777309962294) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 16845717546) (lf 135804653068439) (lf 135804653068439)) (lf 3227943)) (node (node (lf 10268893321) (lf 131951596797976) (lf 10268893321) (lf 10268893321)) (node (lf 1107986125593821334) (lf 14362001466) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1035953273856082082) (lf 7305649318299359805448) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 123708011454621) (lf 8486466129995403804700) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495683) (lf 1008923971389489238) (lf 13490495683) (lf 13490495683)) (node (lf 110620845065368920025317422) (lf 8191210135125922136086) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 819749693805658119))) (node (node (node (lf 9739988966106397196292) (lf 1117010364392734806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831861283) (lf 8486322028001467220020) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 1130507970141470742) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 15570812990) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 8264961083723387158552) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 8265042165009354391606) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 138004279984176) (lf 66526426767385) (lf 66526426767385)) (lf 3473717)) (node (node (lf 981870491076804746) (lf 7084360458003596869660) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244527) (lf 16643981370) (lf 35738356244527) (lf 35738356244527)) (node (lf 13208400238163494748198) (lf 8191210127429340741640) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375481)) (node (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 9150593986731289870426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192074417) (lf 15570518042) (lf 132507192074417) (lf 132507192074417)) (lf 1035926879402246196)))) (node (node (node (node (lf 548899) (lf 1116992772206690358) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 7896026213243641315372) (lf 11611185285) (lf 11611185285)) (node (lf 13490512069) (lf 1080989262411546724) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 91270471270436) (lf 1859795) (lf 1859795))) (node (node (lf 24740152582149) (lf 1080989263955099748) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292621) (lf 8486403092794760036404) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 1130494776672829472) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 891817185730150462) (lf 3195149) (lf 3195149))) (node (node (lf 1482909) (lf 8265042148516679974936) (lf 1482909) (lf 1482909)) (node (lf 12282405043) (lf 8855446061760190873654) (lf 12282405043) (lf 12282405043)) (node (lf 12913148743045081579550) (lf 1130514570432561222) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162439)) (node (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744817) (lf 1026926275271098432) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915977) (lf 108861046964236) (lf 136904835915977) (lf 136904835915977)) (lf 963853892469833752))) (node (node (node (lf 1597603) (lf 1138746) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 105564659515436) (lf 11745419427) (lf 11745419427)) (node (lf 12175328519692063694858) (lf 1130496974085505032) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16577650871) (lf 111061815083046) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187975) (lf 7379400274593406222360) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1130496976098770982) (lf 52232775721031) (lf 52232775721031)) (lf 3162395)) (node (node (lf 963870386017198214) (lf 8486511163792654336024) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638307581975) (lf 1026926274868150330) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668512) (lf 76974940848136) (lf 140752589668512) (lf 140752589668512)) (lf 3211615)) (node (node (lf 53330676293661) (lf 8412580074508629049372) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1008916274808094792) (lf 14161584323) (lf 14161584323)) (node (lf 1974509) (lf 6494019608349008805910) (lf 1974509) (lf 1974509)) (lf 981870490002604060))) (node (node (node (lf 1613957) (lf 1008916277022687304) (lf 1613957) (lf 1613957)) (node (lf 15637815461) (lf 125355869110316) (lf 15637815461) (lf 15637815461)) (node (lf 6375989323) (lf 16845471756) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 1071984266072408106) (lf 2105533) (lf 2105533))) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1116992771199549494) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 1130514568553513002) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195179)) (node (node (lf 1269787) (lf 774704901707366428) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 14630469690) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 195719848296484) (lf 6494019600652427411464) (lf 195719848296484) (lf 195719848296484)) (lf 3244399)) (node (node (lf 1008894837687255184) (lf 8412697168098940895260) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1646789) (lf 8486529212276024311894) (lf 1646789) (lf 1646789)) (node (lf 132507192058031) (lf 1044943975268007958) (lf 132507192058031) (lf 132507192058031)) (lf 981879286095626284))) (node (node (node (lf 9731907717) (lf 1008926172627337306) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 981883680853540916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843407) (lf 137998776336406) (lf 1843407) (lf 1843407)) (node (lf 3285391) (lf 15570862148) (lf 3285391) (lf 3285391))) (node (node (lf 1728659) (lf 8855256894083166552088) (lf 1728659) (lf 1728659)) (node (lf 16174686381) (lf 8855337975369133785142) (lf 16174686381) (lf 16174686381)) (node (lf 6376087579) (lf 16845979722) (lf 6376087579) (lf 6376087579)) (lf 3522871)) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 8265105220901695832128) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805324288199) (lf 999873890375893000) (lf 135805324288199) (lf 135805324288199)) (lf 3473785)) (node (node (lf 12013887651) (lf 1035913683316555804) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 1035947768177016922) (lf 118210990497987) (lf 118210990497987)) (node (lf 17248952553) (lf 999883785980543002) (lf 17248952553) (lf 17248952553)) (lf 12080734260)))) (node (node (node (node (lf 1204357) (lf 117653516009479) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 819749697295401004) (lf 15369281669) (lf 15369281669)) (node (lf 13490512009) (lf 15435907174) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 96768029491236) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 15436177510) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 8043744285419708792884) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 1130507970812559392) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 999903577189843006) (lf 3211535) (lf 3211535))) (node (node (lf 47830836387863) (lf 9150485864056349065240) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 1026920777712959542) (lf 12282388627) (lf 12282388627)) (node (lf 122610245099727) (lf 1130534361642156102) (lf 122610245099727) (lf 122610245099727)) (lf 3293511)) (node (node (lf 6375596059) (lf 981870486714007580) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305052832) (lf 126456722931776) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136904835899593) (lf 130851279847436) (lf 136904835899593) (lf 136904835899593)) (lf 1080947482513244184))) (node (node (node (lf 2483101701) (lf 1035933476472012864) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 8412679162496524402732) (lf 15503581351) (lf 15503581351)) (node (lf 981897982089117834) (lf 1130512367248523272) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307161176) (lf 130853024677926) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 8412417942723020161048) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178785)) (node (node (lf 48930482233367) (lf 123155503644696) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 963880277192015930) (lf 105015642841239) (lf 105015642841239)) (node (lf 6778806339) (lf 6051225685288554807304) (lf 6778806339) (lf 6778806339)) (lf 3375461)) (node (node (lf 87045020344130017658339344) (lf 9150449837458353291292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 126457259802696) (lf 15235342531) (lf 15235342531)) (node (lf 1941677) (lf 107762206408726) (lf 1941677) (lf 1941677)) (lf 1035913685531148316))) (node (node (node (lf 188423) (lf 1117002668079775816) (lf 188423) (lf 188423)) (node (lf 127555161342116) (lf 131952938975276) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449862223) (lf 1130525561656688652) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 11811881008) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805715081) (lf 7379508360984463310872) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 8043645207327418089526) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769431) (lf 1130534359763107882) (lf 66526963769431) (lf 66526963769431)) (lf 3440941)) (node (node (lf 50031738740763) (lf 8264916049926136627228) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 125351439925306) (lf 12953559213) (lf 12953559213)) (node (lf 1062977070778040484) (lf 108860778528776) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408241)) (node (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 1876165) (lf 8855473100950141190230) (lf 1876165) (lf 1876165)) (node (lf 131957436039342) (lf 91269800181786) (lf 131957436039342) (lf 131957436039342)) (lf 11543863340))) (node (node (node (lf 13490069641) (lf 119856096428122) (lf 13490069641) (lf 13490069641)) (node (lf 95669055742090) (lf 12080070708) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843401) (lf 1130493676758532122) (lf 1843401) (lf 1843401)) (node (lf 3350935) (lf 15570878534) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 1035911484024504344) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 8412679167994082541622) (lf 16174817457) (lf 16174817457)) (node (lf 1126021967331868874) (lf 16846274670) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162431)) (node (node (lf 2214830093) (lf 9150395794262824747036) (lf 2214830093) (lf 2214830093)) (node (lf 12886466742) (lf 117660629778496) (lf 12886466742) (lf 12886466742)) (node (lf 135805189808295) (lf 6493929530858903093260) (lf 135805189808295) (lf 135805189808295)) (lf 3219847)) (node (node (lf 55528357404707) (lf 131951865233436) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023109831) (lf 131956025983066) (lf 127008023109831) (lf 127008023109831)) (node (lf 974947) (lf 104464342564896) (lf 974947) (lf 974947)) (lf 900819990092513334)))) (node (node (node (node (lf 1204359) (lf 119856096297018) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 900814488306401324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 16643981418) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798679) (lf 108862657576996) (lf 7986798679) (lf 7986798679))) (node (node (lf 11611119757) (lf 16107233392) (lf 11611119757) (lf 11611119757)) (node (lf 8707655931444491223180) (lf 8855401024664405458996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 1130525562998865952) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 999906875724726340) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279848181766) (lf 8412679151501408124952) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 20669964338) (lf 8855473083357955145782) (lf 20669964338) (lf 20669964338)) (node (lf 123160269340878) (lf 1130534361910591562) (lf 123160269340878) (lf 123160269340878)) (lf 3244363)) (node (node (lf 1318945) (lf 85769020981276) (lf 1318945) (lf 1318945)) (node (lf 1153027620231053472) (lf 8043744296414825070664) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16175145161) (lf 999876089399148556) (lf 16175145161) (lf 16175145161)) (lf 10201653272))) (node (node (node (lf 4630814725) (lf 1080969473014235200) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 981879283881033772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 138004279656456) (lf 13624713357) (lf 13624713357)) (node (lf 17181909238) (lf 1044931881982099498) (lf 17181909238) (lf 17181909238))) (node (node (lf 927837190414745734) (lf 85772107743256) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879702695) (lf 864791188308705334) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 1130525563401519142) (lf 122609976631495) (lf 122609976631495)) (lf 3195173)) (node (node (lf 1261056275853262856) (lf 125354526933016) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135801968320663) (lf 13422362682) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789635) (lf 87970057289736) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 106113677893785) (lf 9150485866255372320796) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 62129856897103) (lf 122055857782806) (lf 62129856897103) (lf 62129856897103)) (lf 1080949681804935196))) (node (node (node (lf 1237127) (lf 981902375839809622) (lf 1237127) (lf 1237127)) (node (lf 127555161325704) (lf 7896026217641687826484) (lf 127555161325704) (lf 127555161325704)) (node (lf 1958095) (lf 1130491477466808342) (lf 1958095) (lf 1958095)) (node (lf 17248821441) (lf 107764890763326) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319057) (lf 8412526029114077249560) (lf 1319057) (lf 1319057)) (node (lf 62126769446929) (lf 864791191127326774) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882073) (lf 1130512369932877872) (lf 66526426882073) (lf 66526426882073)) (lf 3309873)) (node (node (lf 85232590957989897477251082) (lf 9150359765465805717532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12684992669) (lf 15435874362) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 15570370568) (lf 1892455) (lf 1892455)) (lf 3539313)) (node (node (lf 3422871587) (lf 1008892085552283676) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 24696987758) (lf 108861986488346) (lf 24696987758) (lf 24696987758)) (lf 963869285364187188))) (node (node (node (lf 221195) (lf 14630469639) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 8265006135112823734324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843345) (lf 1130507970409906202) (lf 1843345) (lf 1843345)) (node (lf 3547567) (lf 1900632) (lf 3547567) (lf 3547567))) (node (node (lf 1286291) (lf 8412580072309605793816) (lf 1286291) (lf 1286291)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 794715) (lf 138001460691006) (lf 794715) (lf 794715)) (lf 3375425)) (node (node (lf 12684861595) (lf 7379517370382741323804) (lf 12684861595) (lf 12684861595)) (node (lf 1581121) (lf 8855419045659984740416) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1044925282898968588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 117656804573195)) (node (node (lf 55528894275589) (lf 7379508371979579588652) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466157489772093574) (lf 125359358771296) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1666396739890462770) (lf 122056528871456) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008906381418037302))))))
set_option maxRecDepth 524288 in
private def p27309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1c6258edd1f9b10246684fcb8d2a1dd43464fc79f923e3c1488c2f199a3f1c203844319950a4604482c704ee0a443904fc98146036c34f4fbb810a0104050469f80be010c0a3807a81473e3c7dc8cf719b20abc201869f0e423dac0518c4b195e333406384551dba3eec6174edd806a3e7403582290d02003c331870f07d1028e34f872108063e3c30086090b0233dc66c82af01463eec76e8fb58502294a76ecfb91892314c6118fb708aa3e72051c645019a032c0638c4518463b24051469f88063e3c30086090b023d9466c8cf71f760a447cc8fc7087a0abc32287190d3e03340658c29184e30e476e85a517dd1c6622884551a1d1a7e7dc86450d3e32e46418d0f1f6e16943638b5d17de19ac0ab8fc28d3f1a7c7db86cb1f3a19cc61c87171f691a7e3228c79197616941d48b5d17de0fa40ab8719015619dc34f4f9d8d861b2c33186730d021c5c7ce4fc79f1e0a447dc8cf719b20abc6578ccd185e1154065843d199e0ea41f4870f0e2e198c33986810d9601ac00182289f8b1b1c0cb866b1f871a640554291810a0b1c13b829104a93e767ce806a9f831d943894fbf852209da7dec41f094d3eee305841d094d3ee602c805b1971029611481d704f5028e67980a3055e02946598fb783ba08a2052c0a501461b2c339871719da100c1f483eb074a12bc20e8d089f6b0ea41f44fb38816338a7d8c64b0c8e1834300834707420dda7d6c6451f593ebe0e3851c9f5b13142904fa98c8a114422a8f9f99c23c2c66f4f65810e3d927c7c2cb1f1e0de41be83390c8e192c1d086451d923e7c0bc8f7c9f1f33dc7d48f8f0e423dac16580611f5a0de41be833919b2313c1bf8281000e112c3eb80df017d3eb6165864b0c8e3d3a003c0810502031c0034fab9e16344a7d4cf8f0e423dac6634fa780ce000408d4fa581220b847d1c68f0eee1b6a7d0c08b08b202fa7cdc7650d493e5e3528f918eca1a627c7c2cb1f223e5c0428f8f00c233dc325864706f20df405f837f07420ce47c28f5904fa3e6a36fc6730dbd3e6e3228f9b1d923e7e7cf8c89033631727cfc193032e31c27cdcf9b19b13e7600283e89f373e6422580070196090c1228c3e800f0abc32282e11ec61b64003805700b6198c6318c6b0d9a3c2c13585a518d93e6603f808118f50f2e1e585549f2f0b2c0428f8f0c961924323829d06f23e441d08f59810a06047ac4f958e3a10b27c9c7750d413d7e03380ab1ebe1a027c8c64b0c8e03447a74f8f83d209ea7c6c4c902553e2e155805901563d8c34c837f0cd60ddc363832d044d3e260c9811a9f0f0b2c1a34f8582f63df27c1c7770d611c86325864905420a9404482c703c609ea35ac7750e1d19be3bb86968013057435886b50cce19bc34b8721015600242154f8185820e341bc4f7f8d6e06e27a8c64b0c8e3d427bec64502d3021c0b44f5b9eb605c40428c5a9ea71834300805f00c20d1c7a94f7b81d204a27bcc6a70ea21b227bbc11b00ce3dd635087750d013dce3bd87609ed702247b54f71887a316a774c08b1dd13dbe33986ca8e931de43a44f6d8d9602ac339869c9ecb19147b24f6b858e09da7b4c0871ec93d9e0ee82269ecb03c40b64f6385c202ac7b0c6d91ebf1dd434a4f5d849e0e827adc16f02e2316c7acc04901413d5e3228453089e3d5668b8f0b1a3d3d4e05c837c8eb702c41be467b8cf61d6a7a8c0b101b23d3e1d083789e9b0f5c2aa4f4b8c163d261e984a69e8f19147a2c08702d93d0e16783789e831924323837305ee17d4377c45f0bb519fe33f86ee9e3b3c743784f3f83d607b430a458f8b1e18ea79ec125068d3c5e78b86f09e770c0479cc6371e6f0c7c79ac7690dc71de43714f33892a3cba33cc76b0cf21c0c1c14f318c3e0f8c25b4f1f9e3e0de2797c3cf094d3cb631486ac9e571954794c59d0c793c9e2d086409e4b3bb40184f23836a0e12790c38506661bfe37f86ed8ef61bb278fc0bd0a3d3c763bd86e09e370bfc18f4f1982320cca356c6590c7d19f633e86ac9e2f1dec3b347278ef61c9a78acf130c291b963b686e49e2700ac01685468973188c26c8119097109ce16382729e230b7c0d883869e1f0b1413a4f0d8cae18ea785c08b08c20ecc21b4f0986aa0caa783c1451e0b03a40894f038cae190a780c6c30eea1b6277fc0b30a391bde3ba86f69dfb0d5c3294efb8166073a77cc06307f618ac1fc4ef780ba035c0a5807a8e2b1c5477ac7510d4d3bce03184611de30fec2b7c5690ade1852777c0b7017600c2776c1e503ce1852265c62b0996018c23083fa9dd7018c23083f89dd3118c21b4ee788d602fa772c6030c1e1332771c45d0a313b8632c86429dbf18943204edd89d63b247674edb815e074a76cc52b1daf11742444ed58726037417d44d189a218142654ed38a5a194a768c5290ca53b3e61c84f318793b3626684cb0c563b2e22d8063081e0eac1fd4ec98a563b1e22e851c9d8b017406d841d00f5087622d841707f1082e10e820b00613b0e30e84e50c6d3b061af86529d7f0d643294ebd859209da75dc6350a9a3ae63b487398ef21ce275bc5b70ca53ad6309860504720d1a759c61b09be18da758c60502cf195c31f40f981f2059a757c61d0c6d3ab624b849900613aae16d85e29d530c1c1b2834e9d4f07a4162823e9d4b3a9457284e115e93a9626b84db15cd) (ReplayFast.packedGroup 6 0xc7a7c6c37f16c62c8c1b28b989f1715e42be84690bad3e1679a831c9ee70c0418e4f5999fa11446824f5180563d1a7a7cc8718f93d0616782c1000d3cde0688f589def0b3c22f85e50bad3b3e06b8f5099e33b3c61348938c8a3b220a4c2d3000e0b3c1be8cf105a6001c1678f530c9618343008647068e0de41d08ef708d2176c2b5825d04ae035c0a4804511253bde22f8edd8c12180468ac5db0bae16342be4d1388be02fa685c2a9055632ba678c2d3000e0b3c7a1837d0472174c2f28f408cc7114c22786629917033c7dd4c8781d63d1a623c2d3000d2f065e08c5d0316317a366c6cd188e312a642c645199e3c2c6664c698d16313e01a80928e2f1d9436346cd850a0a04652468f8d761a163b286848ce7191422884550cc732ec7858cb88147015c0558f970241001e7c78cf719b2028c3478673197619147858cb908aa31843068601068e3ec41bb826b06fe02f416386cd195e001c3314673814633dc66c82af1f1e1914306860100b20d1c1bb826b016a02f41638c851e1610dc01683a3075a3d1c6278c6b18d2318c22a85611f6e1b2c339871707d210146374c4f8c8a3c2c1bf8cc719da31f422a8193000e10f46274c858d1e33ba378c77b0de1320e2b08d14990304e468c4c798812346263ac07d050a0252345c6451e161a2a632cf350c692f060c6819318e91a3e0518c651f1e028c7d8826b017a1804306834706ee2f040c9819b0c8a31f43478cf297833e3c0518fb104d60b1c300860d068e0ddc1bf8cf708a23364322860b198e16940038c4f1f0a31f47648cf309e633c426684b11781311e13f8c4698ef010c77b46cd8c8a064c0cd8c79197e1a3e7d78f7c8cef0c04148cf370c6909ae3068601068e0df2051cf8f19ee028c135829119da1584659441999761584687426b84d61062335cfa30129199e3bb868e8cc710f462444199f1e32ca135ccf71f1e3d9405184190cee19ac7cc864504d63c2c677426b99ee15840ee805919b20abc6878c77190209ac36686cf0cc6199c36c86c51ece0cb41bb837f05c2031c3454c8199ee158466c86450b8610f43908c53148628a406381571f1531de67b856119b20a04345c43d18a519de3228c79190a15847858c82883319ac7b28f990146157c66c8f8f19ee11442d28d0b18f201642b08c8b1906106413f8c7704a2309c065805f082a116c76583fb19020e8c01c8c87085a102c392806b0cee1a2a20ccf650ac2320c64581dd00b20abc13586cd0d9e198c33386d90d8a3d9c196837706fe0b840658a550832309a685ccf70cd61694278864517e931ee2ff8f730e6d2df61df84a68cd73d947cc80a319ee33641578f8f0c8a32bc63d80590ac233347858d1d16fa333c6698451032e13cc05586950d2e1a6433186670cd61b6438e86c71a16089c196837706fe0b942dd8bf49a1719142b08ccd1e16333c2288874947f03542e5c04b0141028e7b28cf719b20abc7c7864501463c2c68e85cb052232bc6698c7b199e115c68e8cd309e6065c0418059147e02ac5bec0c1019630bc20b869e947f020c02c86970d32199c335871d0d8e08a443ac00f08550a4604482c704ee09ec148820304ae106620c872100be192c32486470082033c128807b053a05241638f4e8b97028c68e8f6519ee33641578f8f0b962df42d28a3f18f221d465f4a3f810201640ee8fb704d61b143bb86ce90eb33dc7c78cd90146172c5be85a508a2098404082af0c96192432286090c02065c279887517de28fc2bc829d04a2342c05586990cd632cc3638fb69a17032c6194b7d810234743228f0b1eca017c6428cbb1a36065c0ee84571f16030406680cb018e326c61c8c5502920104449c41700f5172e0408d1d0c8a3c2c7b282af04fa09fc14088930bba0b6c16e85cb190a32ec68d819700b23edc22b8f6c91333e4436345cb8c8a11442d288990b96016476e88748b9711442d288990c96191c3228fc5010a172c33586c71f6e31e46518cc101aa116c279804b082a12245be80a10e9f071c1d045cb8e9e172a44cc08118ae32fc02c8fb708861b146858667074e3e52449cd1d1eca0abc68984510b4a171c3a7866b0d8e224c65f80591f6d224e32486470c8a22642fa858d11263e345f748998c8a22645f98f8d9f6e3b762798c789a270a0413e80810c8a3c2c1578c55197601647db86c70cd61a646894d1d88ce3eb2689c6451e163d9464282af01aa116c7d68d1b08ae065c05580cd1eb2326a051cf8f0c1218042c08edd01462d7c1318c1698873b241d040a381463b740408f8f1f723d9467b8cd9055e310c63c81dd1f6e1b1433386cf04d6169421e8c849887192c3248edd04c2310c14e80a301023e3c7dc86010c12160467b8cd9055e10f438c8d13197607747db86c50cce1b3c13486451a3a2fc412881571872032c7c54d138c8a16942788bee98873e3c30086090b02294a051cedd1f1e3ee430086090b023d9467b8cd9055e1c840518d131f6a02046248c43188a3edc066818b1ed9344e22a8fb518a5028e0518cd919ee19147c68fc708ae11547648d129f1b017c322860b0c02030406580c718463b240a4807b002e3e327e3c7211dba3e3c30086090b02336467b8fb91eca0abc3228ec91f6a3f160408c491886315c7e28fb69dbb3e3c7dc8cf719b20abc7e48291195e333461784550196)) (q (ReplayFast.packedGroup 6 0x13bc32280a5195a334422a871908a2406c0318d1d01120b1480f8ec90ce60cbc64d8fdd19c20af482e4cd1995a0aec0ca84ef00fe015432280ab0d321d9438986a51ffe3ee46679055199a34742338c630a420394254811d0272334282acfb9075211747e6c0550c8a14842548fcd07cd412e7dc824919a93ffe65682bb00fe065402a80ab0d321d9435284ef0c8a3ffc8258c6109e2343c68e846720aa31b2630c0550c8a32e468e846718c2148407284a9023a04e465e506181121a643b286c70d2a1dd436c86810576015466f905f04fa09e401581d703c6089c654832d065e3f7c63581330251417e15d864505c20e047648c98a097022415d807f032a015405586990eca1b1c38986950eea1a041ef905f19761064114822b03ae003c001832d065e09ec1f6806718da02e4254904aa0bf01fc02a80ab0d321d9438986450752417c83180bd0a4212a483083e6a0c7022434a87750d02015413d81e3194600dc0359061881232f282fc3a90112015405586990eca1c4c322856107da12a429080bd04f6075c7b6505d88ce416e07080be9fff0aec03f819500aa02ac34c87650e2619146678caf1ffe333468e846720aa318a7ffc0550c8a0ea42b083ed095211742904cad89de02941b186450c1a180466b8d1f01120b146618cad0e32109c68e834b18e63b247c680e5065e328456581551ffd32b666b8089058a330c1b18ff1032a01fc02a864501561a5434c87750eca1a043898cad1a2e34742338c7320ab1484072832f0952028a656c3a9195a3efe2048d22995b022402a864507ce01ac2548035006e148462d8cad017a3efa7ecc6990eca1b1c34a87750d02335c04482c519860d8c7f880551fb20af40ec8fdf04f6089c099802100560cb4197812918e5029623580a51f720b347edc5db0ada3352052c46b032a413c7ed80a520aa347482b8caf19a2318c09c9059865e1aa282ad051205e3332828c3df089a41427edc2ad056e32c2052d04f08d6065403f805501561a643b287130d8e415482c8ccd014a0b247ed50598c8a11ac29084a9032a01fc68e9057195e41346315057859240d2052c0551972333404482c901494156322846b0a4212a402a905307520fb41f3855f0812176c1648cd0a0a70f7c828d02f199d413e2358fa385863e8a826c0e5065e028a277c4ef19e5412e099812ea09315845ae4fc7857a3f1a81fc2811fc940ee045864508b2038481d8436a01b015468b900d1a193f9601a80949957015404482c504f632ec010802f03ae078c15c8cab015600dc34a8f6d0eea157c7f2841888cb022c2328645086e008c81f85d6a08f0b947808f66a08b032c0618c4ca07b191481e504388be175c2f490352086411405f806100c63b72822cce10c9619248225035811209ec0109034a08b021462a82a105021f2a821cce1199e0d8c32586470c92037c06a8c9b073a315415090418502287281fc08b206d40d63258649011209dc13d80bf03c640d281ec08b086e120481dc023017d40e622f86090c020b3c77b837d0bb60ce42be5037890202fa81ac0d5054940ce04482c904f600bc3228465086d40c62af8f6ca05f117c304860101120b141648d14a05b175c7ea85e919bd40ae1a68b4ea053349425a8c72a04f12d45e1502599321c640b8868aa0473ee46634f5b9e1633f4217c5a5085d34166508d051eb60d3413e8161001609a2810cc7109e631b280fcc7308a231b280ed01d05660ad467d8fd51a0940767dc8cc9199a3f547d3501b990a114466b50179f4e405a7aac6451ea9406664284f319a5405e66482b51a09405605586950eea1a04035501380aa04d408e5011849233d2218c5a50861403e32284f313b13e9e1598fa6a01b00e4203806aa01705c44c9500985660d34006800f02c210a41375007869a2cd2802c50102b5400e7858d1aa00313c45a54fff826a06da7fec1351f5d1c6638c8d17089a347a7fdc695015528761c0834d14393fe67eb82ad19913d860558f6105c93fde322844f08a633f47facf0b19f53fce17782769fe33fc415c82bb19693fc666182b71a093eae7d58d1a9fdf0e045c14fe58d023f927f6c3ff091217c42bc4feb8ac23eda7b6cf6d04513f46322845108aa3f427f4c5a519913f9e2dc80069fcb0fec201806a8ec71de43b185fe9fa719147e98365169d3f8e3228b829fbf01547ef4fe18d0a1b727efc03700cd3f7609a80c905561aa27edc55f0bb53f6666b828b19593d7e02a8f5e9faf0acc1548cda9fab15d42ed46638c8a198a7d3c2bb19ad3dde2d28cc68d53015435487330d96089c00580031eed1aa602a86890d523e9a7abc4571ead226644c822a9fa719145844fd199363c2c64c46f98ea21be27e7c2c106f919be00880ab0cde1992646cfcf19190a2e0f1828a9f9f0d3466b470b8eca1c2a7e5c1e305413f2615e8cae9f8f021414782769f8b3f2c0554fbb9efa2f027dcc08905893ed67d6838685170224145827898df32746374f8b8c1218047c54fb18d0a1a427d7c0e502351bce16083788b97020413442958ef21bca0dbc055019206340db811b1f361aea069c08501a60a542e54fad8ed61c0a162c1e9058a09ea338c7330ce1327664e8c5f0276309264ec139026e30a2637cc6f193a04d461d4fa38bd2175a3b5c76d0ed53e5634e80aa8e433e043904f918602) (ReplayFast.packedGroup 6 0x310e67b82cf06f219143258647188509be27781531ffe1914290851d1f46054429184a900fe019465a8cfb19b633fc5e08f0b1a3a415c7648d0b193a062c67e8c671992313c21380e503ba404c35086a70eea1d4435b86d3037205541374c97a03a313a63ccff1189f054427786451ffe1484254815300fe015467d8d1d18ce33fc072819302721a2e0558f970239054627786451ffe1484254815300fe01540a8868b189e33dc7c7845519b633fc5e082af0812062c09d80ab0d2a1a643ba87650d021c4c034800507cd313e1ef864509de14840a986010c160b342ed856d099e40e4681468b82a23ffc0a984ef00fe01546278cf708aa32b434587130eca1a64055818b000e2f063228bc0989f0f7c7ff81531a2a313c2268c97081231e467f82cf207a175a64bcfff07be054468a8c4f089a13bc322851d02a6053c32586491a320b3c1648cdb19fa332421e8ec918a20a840c48c9708ee05c414089509a330f7c76e4d158c1218041538d14989f0f7c7ff81530c121804627840919fe0b3c68a4c4f87be13bc3228fff0a4212a403f8055189e02ac34a86990eea1d9434087131f4e0f9a627c15309de19140c58edd059e2f067648c9682a340440a84b3d829e062c5e08c97129f0ce41be470f9f72191429086010c1633241be8339099d05461ef8fff02a613bc03f805504da33dc22a8d19195a1c4c3b286990156062c0a888931936325c160903a82a30f7c7ff826d19ee115403f8d1900aa13bc65687130eca1a64055815102ae062c38787750d1a109459e8c4f129d32b622a83df0c8a14842548055195a0e8c1d48f71083231e41f54f718c8a10de04584369a330a9c15a82b91fe232bc04480e11a133d4c05f4cad88aa191429084a900aa0f9c1f684090ac232f2647c5a516c51a2e15782b91961054e27786450c1a18041b181530182032406580c31662253c1a68c81010a342422e8cb70d163b2464d8c99191e018c68e8cad0696317c6508d0f865e16945654d0989de054c06480c3190202140658b31129e0d340608fff196e10f459e4cb780c20afc05f4c818c8a3b246224b3d87be1914304860104da16047648c9b1942323c2d29048966319147648c92929f19147648c911f8e3112335ccd71f8e316a136c6090c0232da0a9c64b0c8a19243358261069a09b478581531662253c6348cdf0d16023414082a11451253e045864509de118c21b8f0b004609840a7864b0c922cf46568cdf0d1602341408ec9054232640c48171129d2cf63228f0b029e192c345808d1d9240940c489a49663054c277826d0cd60d3422a8b31143e0b342324a1f811619142318437075a008c28e834d04c20d8c32586470c9232b421e8ec908fa11dc150839d1902208c59e8a1f05b62ca2640c64b029e062466e8c4d1926101c8054b31811619142778463086e0eb428e814f0c96343421e8f71080e3b2423b8ca10312402a0a9c64509de09b423185210952022c21b83ad07463c2c33582b3032a01fc02a80ab0d2a1a643ba87650d1a1c4c3528b311a0e00e40a98c6118d2337c3458281012931a615f903a82a709b4045864509de118c21b83ad1e160e8c29084a90cd60acc03f819500aa02ac34a87750d321d943898b311a0e00e434b87770cca1a340ee801102a631a2598c05507ce208e20484071a1109b6335834d032a13bc03f80550c8a320422585210a3a12a4291806d04da343c0318d1d18da34640728139023a1a8435287750eca1adc359815b10463b2464d81bb02e20e0462a8ce1010a0afc82e4825859a3f52411cc6d0566416465d426d89de19ac640806d0c8a112c28e8523069a0acc0ca807f00ca11442138823104a2cc47c6871920aa347435086a71d9211f423f87750ea232846378b61017e1adc36982bf037609b416d8ce89f1b0b348024b31904a208c22583630c1a18045988cad0e3241346618d1d065e0d2c5654b3186c6192c322860d0c02191c82f8d1d06963e345988ec90739417e1b1864b0c8a191c66f8ec919320e74821c3811661401623e85d6995b182430082c30bae176c82e8cac80db1914225851d0a460d340ca805507be113438c8c791d92410c64d8d19058604ec670838100da1a3c0dd4c818cd60acc0ca84ef00fe015432280ab0d321d94352900509e2343c68e846718da148407284a91902047282ac645203614842548055209a039408e81391a4540c602a9030a09b345c68e8c72a067065403f904ca037119c2358d16a00b19ac159807f032a015405586990eca1c4c34b8777069a13bc32284f11ffe14842548c7907ce1ac403f800d20093ffe22e84ee9f9b01547d3c00500d532de16185d70bb632b62f3857c8cd70654277807f0c8a32b4212808b1e16118c21b802f075a32dc668903304f609e415e827d1f4e3d5466f8d0700721a2c335905e9f4f191478584551a1a3dc480680391f620252668c08b0c8a118c21b83ad0a3a10941b1814f0c96191c6428ccb08aa101c66b843d08ca3b2423b8c4b03120b0c648839d02e233141c089a6996f191423185210952022c21b83ad0746008c0178f0b06c6015466882c5206609ec7f882bd01561a5434c87750eca1a04389900d196e418465c4cb780aa0f9c1f684070ac232da668c64508c6022c21b83a3084a01546428fcd0e261d9434c80ab054e11947d34cad832a))) (q (q (ReplayFast.packedGroup 6 0x142154b3d8ac61d8c3a1487787be180430485810c8a32c46278ce88e1f01fc02a80ab0d321d9436386970eee1ac434a87750db21a040a88caf199232f4035855f0002000c2e88161044e17741b282e487d719145fb41b782a219141f58061057e06dc2258c9c836f0fac15f81b7032a2cf47c0889310e506de1f582bf1f7201841698151029e192c322870f1a0a3e041bc837d06fe0cb419c8c99205a33dc0db80e1207602fc0428877031216943d78c9b02e231520dbcc9118c6038409a80e5017e06dc04281711895326603f8055195232ac15a80ab0d321d94352845b1931341638783eb057e3ee4030815119da191464ec0e1193933b6654867308b633ea655c45f08b6345a654c45b19991c3e1f582bf02a201fc32283df19520d8c1be832d067234147d18cf719da03946558cf30a421c3c25482b50145341665483eb057e0df419c815108be33dc6768cab08ba33ca655c3df0c02182c28384d3195533b665483eb057e0df419c8fb902a201fc02a8c6320760ad463680ab192a3e5c34b4cab8c8a409a654c3eb057e3ee40a8807f00aa32ac7d18ca899570fac15f8fb902a201fc02a845f1953405c05586970eee1c746548cc919ee40ec64a8cfc995301fc02a80ab02a2191481586970eee1c741f582bf1f72054403f903b1672333a598c0ab16621a5a64ec883017d32666358ffd193132561d4843098f319145a74c5399f63d6c67b4b39875210aa439c195032e340238cc1510ce7191481543eb8c1a18041f582c106fa0d1c3398c53058233dc7ab845120761c6468e8d1a8ce70fac1608f5302a21914339887301c240ec7d180bf197633dc04488770b4a32ba439c3eb02a219cc7d18cf705823d4c322887319da3c2c0708cef017e02247bb887690e719cc1f582c11ea6054432286090c020f7c1368cf70b021584439905a8ce70fac7c08b3908ba19ca59ccb3908b633b262fcf8119292ce622f8cf719660fac160837d065a01fc02a82b90ac2226644c80aa8ce7065c0c58c9e885f0ac47b343eb82a219141f5842f08963e8c7ac8b391fe910be1f5815100fe0154322842f1a022f0422e818b1f4614847f88b39095202ac67d86991a3a1d9463386a51a1510be1f580e102a201fc02a8645032e19cc7d18ff119ee02ac34b87770e3a2ce467d80631e1633f462f80bf057a10ba62fc64501123fa443b4b3999ee31a465a467387d632d40a886450c12180422d845f18f233ea1f5c1510c8a1834300819507d6112c62f851d209e148c59c8c8d1e1634741a5901f1fa63274339832f16113276032864520aa348c76486a1193a32843ba8d18991b1914225851d02a2053c3258719087a10e476484770312341c8128d11081626ea59cc645089614740a8814f07be115438c903b087211dc15e8823191a2ce262fc44b0c8a314c7ab8d2508aa114480182f298a7112c7d143eb832a01fc02a8cab08ba413c7f880ab0d321d9438986a507d632b46308cab08ba065403f805502a2413c7f880ab0d321d9438986a507d632b434a87750d6e1a04322851d0a46148425480650c1a18048198ec918a634741a58c5f18de3f4c0dd4c539932344409d81b91fbe05bc0b88ca901a6314a1f5c6450a4212a402a90551f7e0faa655c1510c8a3f3465580e1169e220444180bf069a3f22655c19500fe01547e68fa31fe202ac34d87510e621a5c3bb871d0d2a1dd434081510c8a34141ef8fa72056191478583df00c6065403f8f8d1dba321415e8caa9f1b334c0708f8c9dbb018c0ca8fa302a21824300850f0a1a12a429180e11dba100c7f64edd82a201fc76e4fd582e2403a7d3c19500fe015405586970eee1c7436786b102a23f647d38f549a0b3fc40a886450c1218042c082f3189e1a5c3bb86cf0d6206540a8807f1fb203841a681dd02be09a4682827d02ea3cdc62d4fcd88be3fc47e6845b192d3f360ca807f00aa02ac34d87510e620544304860107be16047e6826f997e09bc2874fcd82a21914627819500fe015405586970eee1c7436786b102a23f6422c8cef1f4f40242154c698c8a182430083df18d11c463888f978eee1c727c6c089057a02fa76ecfcd085533fe06e80be85e7191430486011a2e16045f88b4f17ea22042dd834d17ee333415e82f2997b015405586950eea1a0403580031ed90bce044827705e602fa65bc0dd039d10be2178cc8992f02f405b81510c8a18243008d170b022d3c5fa8bf1069a16ec6668ff317ed32066578fc718910fae1ef83e707d60e8c1d48f710832347a63cccf718d31604627c56117e12cc63bb871d085513be6288fc7199109be2578cbc82a706540a8807f001a0ea40b0834d20a50546277815302a2030406480cb01862f045988c810582021422e8d0882a313bc325864704de31a40a882cb06f2224c1d0415198d209bc7dc81511ffe054c3228cfb19b63c2c4128ff91eb2313a634c26f09de3ffc0a780650c960afc4498c6906fa0ce40708c6f029a32dc0428787031205543c14c6985a63ffc0a8826f057e40b463481531eb2325a137c26f18f233fc7f34d198d6e06ea685c0e5202533fe63c81510c8a13bc7ff8521029e192c306860111260b04070837d1ea60d1c05f84c5024a021464c8d1118a6062409d81710f0531e613785b902a2054c3228cfb18f23c2c7ac426f89de3ffc67b8fa304de) (ReplayFast.packedGroup 6 0xace00286450c1218046168c35187231041a685a5169633c468e8581209230da0afc15f05660ac465a415f82be3322232cc3504a6340a179cf8b0ba509b6235826c858b0d1c7e7426f98e6169463141b799ae1584657416d865e2c82002c0051e9d057e15b8cae82a7021c075816c82a31ad434040a988be3e8a005c199033a31c47b28c88800b0014060800b015241140428007059e117c68440a9801600140648c5e8017002c67540a5996a33dc32286090c02160467d856117dd01b63af87070e0a0e1a005c1510ce6054400280cb001619140369045198a0214162887719be02947658cdd19ce10547d98baa814b191400280cb00da002c0a89045010a3314162887719be18243008579082a2eac2218ce308163372036c005018613bc825800501863204005866b02a20304322860d0c0201b463482f300c6220c05f82e906860582036c15100161914304860108b616046278c968017001406581510c96191c22f8fa319b609bc22f8fa3000a032c0058cdb069a054432280c1208a021440e80bf059a057a002c1b700da001c0368005089606dc2dc82cf06f20df42ed85d706fe0cb42ee80a508ca08e40548c4302a6075c3318cbe83af0154823415399c2113c67240a5859e16e40a98465199e113c6218cd280db054432280a5205601b2053c381165901b6002806d1eae19147ac8cf71a023c2c22a8c8c80db0294002844b00da018441282cd08ca029c67d844d19f9029e22585d702a219141a6881f206d01b60528005014e02a4225805500ca1914036850f1fee32d46808cfb0a422f0476484c50952319c63780e520261a8435387750ea21a0436480671f6e00e42af81d68a1f05440db84318c96191c0af826f873205820afc60d0c020d0a036c15f014a00142258151029e192c322844d08a601b46808cfd0a3a2f04764843d087211dc0c48c51104605c44dd406d800a114c22681b702a20d341378a1f00d909be130864b0c8a192468d843d0542315c1408a2282bf001422581b702be0b348168465089a33820afc1b719b6029400281510c96191430686010c8e057c66f8c55089e33947648d1d073a0d2c0b0cfd31fc5057e00281b7089a114c6708a1f19c9029600281b702a2192c3228647014a3d5c0af8cf708aa11440b08ec9191a0e747e88f0b19fa0e047f141618c8a3eaa0afcfa919d1029600281b702a633240af8c85084a113c0528cd282bf114c8288cd119a5054e22590568017415c6624005836e00140038005059e0df422f85db0472001416781b7193a002c154815308be175c2ee837906fe16e403f8055188632fc0cb8f6082a7327400582a9000a0b3c1be832d06f20dfc02a8f670d861dd436c82e50bba117c2eb400b800a06dc22f8ef719523352002cc9d036e054403f80550c8a057c0028fb91ff202ac34b87770e3a002c0a981610ce6314a0b0c1530016057c03f8055193a06dc0028fb91ff202ac34b87770e3a1a543ba868d02a2058467b8c9519fa10f481f8c5082c31c640a9d0230009002e0af807f00aa32740db80051f723fe405586970eee1b3c35882cd02a6002c22f85db0ada340a005c2cd00c2054403f8645069a207c0b0800b04d20a0422f85db017e15b406a8c5882a70b347dc845f1fb500160af815100fe015432281531fe202ac34b86990eee1d9438e86c704de001438c8cfb196a33dc7858cfd1f6e10c42af83a703af3b2c67c400584de057c03f805502a63fc405586970eee1c740a88645000a33ec65a8f0b19fa075c7658cf9074e10aa0ebc0ab0d2e1ddc38e855f10ea3db2002c26f02be01fc02a81531fe202ac34e87330ea61a6c3a887310d321d9435281b702a2191c3248005198632e46578c6100c6116c65f90350a1e143405884a90a463262002c26f02be01fc02a81531fe202ac64e81510e1e075c2af80050d2a1dd436c86450c1a18045fa85bb05ca0d0c7e9400580fe015405586950eea1a047aa8d17000a3b2c0358d0d0816348a387c26f02a632740db81510c96191432382d1199a33b40318883017e037c1ce8fef1921075e04480ab0d2a1dd436c88991eda0cb40eb8fd304f209f4170426f82be01fc02a81531fe202ac34c87650d8e09bc387834d196a3fac67b470f82a231e2137c15102a6057c03f80551fe202ac34d87510e621a643b287130e1e330c6578a3f195a09ba51fc0bd20c51c3e0a9815f1fe2180430483df0b0205443228c4f02a20f7c03f805501561a5c3bb871d0d2a1dd4340900d08722ce468f415382be06dc03f845f02a63f5c38c8cb503ba40c42e885e51a05054e22f81b702a6415c664415382be054c22f8c9d036e0ab482b8c85195e1c3c2f28cd48e1f01fc02a80ab0d2e1ddc38e845f02a2174443a903082bf06540c58bc110e5054e0a981b71fae32740a8807f00aa191405586970eee1ac4367870f196a0d3440f816102be002c0b7826904fa0a0413f8c49147e328a387c6990eca1b1c34a87750db2117c02a8f671f6e0cb42af85d10bba17941728fd31a05054e1ef8c9d02a201fc02a845f205e3454664819501561c3c34b84070eee332c358871d0872054c215905299530b1c81a4c9d836e336264ccc990bba17d42e484150abe0ffa64cc64517ea116c304860117ee12242dd84150af22fc262ac6451f3d001603f805501561a5c3bb871d02a2)) (q (ReplayFast.packedGroup 6 0x10b6041842c87cf016c1f343ed80b60fb2116c059045908ae02c822a823b015c08e411f80ae047a08dc057023510ae041842a812701f404946eb8eda1cea36ac7790da919a63b286688da71d9439546cf8eea3fea366c7070e091b2e38386ea8d8f1d743a646c38eba1d12360c75d0e351afe3ae873c8bff1dec2ff46bd8ef61d1a359c77b0e811ac637e87348d5f1ccc3a946a78e661b02352c7510e611a863a886bc8ccb1ddc332469f8eee1c2233ac7770d7d17fe3b085fe8a0b1cb428240118cea0042334c669002119963328010885f0164217469d81ca015c7c4469b8c4e18fa34cc0891e1d09ce0448272843b018c10e469781be3b6211fc061047d09ee044827a84eb022413a4277811209da13cc08904f113e632284f889f7191427d44fd8c8a13f227bc64509ed0fee03183fa8253017c094412f80be04ba098c05f026101ee02e807a81430214050412d80be04b2095c05f025503e604380f882cb021c0b2416b810e05aa1fec06307f90ffe03183fe87f3018c1fc40a5884a029234ac3b31dd519ce0308ea68ce3001461e466d800a30ea335c0051871198e0028c368bcf0014618456d800a30ba287c005185511960028c24886300146134429859e344a20cc13b0371100602f81451ef50fae32f8efc87bf0d6c2db829c873f195c1cec6270c750e5e1ab839885e7197c1ab8eb6858b065402c832f1f5d0afe2958ee28567018c200426d8a3a147c24d84fc84531ccc37d416d873e193c1cb40a58016183430080a51eca0b12052c00b1f9e002c1608379014a0bb47b540a5811e002c7c0864b02da06240528f4f0c8a2fd45b1815513e905b606c800b0c0218341a38f530582021405f846d0d3d029600586010c1a0d1c7a98f810582192c3048189014a3474136858119ee3d3c2d28caf1922312c66681710ac21edc0af40a5814a3d3a054c6fd0e490296005808f058218041bc86450c12029417b825305e615e467b816d07d5029627980a9014905863ba86ae824301f4063828500760242053c0110ce21b2a052c16119a5023e0028c328017321c63e8ceb011e002c7dc864b0c920294053812104860a746778893069a191466c8cf309e6288c13f8ca68243023c0058fb90c8a3b2411440a7a046002a052d0110015023e67586470c96023c1ce800b1f7202946708c9b199e0e0480340a58016023c323864b073a029405381210c160acc22184a685670d347dc8243191e192c32482a119d232843668a1c82433ee41258cd4814f002c04786470c960e7405282cd0566117c2eb80a708f2036c32286010c161a7c23e8428814f0b3422f80db0c8e192c1ce8fb900c2029c04280be814b3ee40028c31014a0484166846b0bae179461f408f8016001420c800b000a0f7c047800b048e0afa214c4cf0a350afe7dc80050c8a310461785a5069a4002047c00b057e023c23585d70bce091c213c005187d023e0058005011e10661238c34811f002c002808f07bf091c61c408f8016091c04742b388d22092137c0891d79002e0058c7c84d3011c762400b99d6002c6774229800a30bc6788672836f0a140638f6282db16ec5f841618b4a3492005c00b09e210c20abc059045104860028c41185e30a42d2834d208502ae34d80aa814f192c32482a10312029c1a6812102ae13cc64f904118ad055e3228b2d14460e041408c44824319146498c4d19ca05c42798996814f19146628c4b1922334c0b8838109e626aa052c0050c8a30bc6188c2919e20d34053408f800a192c6788c3d185219cc6178fc703123f54611400b98fa0014232800b01120af413d8021011e038422d80be811f002c04482bd04f600840af860d0c0202941a580a90c1216040478cbb18da347c20c816c811f002c04482bd04f6008413b80a902ae180412980a50c1a0d2c0b0808f0241058630086090b023304305860109a619142788b0515e6320c8148d1682af057c0ab40a58016022415e827b004202940afc0e102b7117405f40a58016022415e80a504f5055e30086090b0200143228c2d188230dc6788c4e82430bb40b040a58056008430686010c160d0c264813080673f1404a400b8c121804019800b1e9e06540c9887319fa32d46648cf718ce34742d2858119f602942b0815716b9002e0ad8c7f0332002c0908c5c82b706540c9887318ce048668e826c80673e6400282b301523d3c0db856d08ca1834300834b069a00cc65d8c6d065e2b42019c34d07be1834300834b02be191428780d9006613c45a5826f0b4a0cbc661408f89e640841978cbe80670d3432287f10fe62b0c565842709e609bc2d2842901ca330c692901b03ba1484254903302421a9c35287510eca19b436986b3002209a40ad8033011e09f40b780a118b515b600284650c0202a43048581036e3d3c30682b306960d342b68cbb18da347c20c832f159115b60db80a91e9e183430082b306960d34287856d0c0218242c08cb3065e31ac639826f209115b656585a504a6349a287c005185a30946878c40836f02a47a7860d0c020acc1a5815f000a19146178cc9199e32bc631805901ca0cbc0db83df0a1e119c29084a902421a9c3a886c9049a32940ec82268a1f191480c8b08836f19143048601199a16040db84f116090ace1598f4e89df0ba405f42b38152331c159825319de340c1a68c8f19ed) (ReplayFast.packedGroup 6 0x10ac1e2870b0e3d1abe23483fa8b8f0b2c4a7442d885a171c357872286e3067415d837099b3015c0cd8f9499af127466ac3bb0c29334e07680190622044a668c145025508b6158822c8a2f10cc28b4ccf87ba01342ad4cc5984a18e265ac17f186d32a61af81530311329e3b487390a953246249862f0c29310629a854a913b18bc266432186421afc2a685f70bf63e1431a43218dce1dbc19085f90c69222624a852b0e8e13e243ec62f09911d661af85b7013e0a82375c6eb0eb121b6312885f8cb218f2426c5350a9a2086620873e9013202433b481f810a02242da821905452026042808905da1f5e106829a8cef19dc4048821197a1ea428087d6901313fc3ebc825103d1e867248d950502396233bc6770fae32f43e287a102aa2024131889c901302240438dd88f43209444146778cee1e84442882509fe21f23fec2851b051e863d086ad0c4e21b23d0c7a10a0e1ff43d1c08b010e13ea3d0c8090f460d642548659195602dc05a837d0a3e0e6c0df8089010e3794732834d0f4204646d84809895202dc04388250a321ff465a8de48ffb220c28488888f93179424447bd8b4218f23d1ccc50f4632f43d3815510121f223d1c8250ff919de3d18ca90cee1ef43d388250ffa0554404c089010e376413188088f7b32fc3d18ca90cee187441287bd109a1404437865f0ca60d5441287e10116021422483bf07ae3244438484d8f4632a433b87bd0a0232a4412886f199e07243c9882519a2329c27384df109a1d7442f4cd1816a0df2667c6510c9a02d41be839a8f7b20943d7808b0112021c3de82631bb213c47224c9183f63242661c1c9074119de65e87ff0c3a32f408786770fc532a604280870a06330c6678ca90a0620946684ccf904a333c668c4ff0f5d333e412810f09fe1e4c3f08ccd1d851f3e10a85568f4720943e7850109fe1e8c65e87d0999b1da4665c6e31f21332635f86e6998f0d5c042808905e2211265ec359010a021c65e4cc58ffe330e41284ff0ff9172622885c90d5e3e52372c6e51ee5330629a854c997f02d4045837d001532f60e381889977188c78c48258116021c4124cb982aa3772658c35b196132d63e28155110521162d882a09027204c1b2884499630834151467f8c3a0ccc31b867f0ee532ae0128131195e220c65585010f8932be0458087195b126c27e4c6d806a31b40344cab804a04140944ca986b206fc0c44ca78112021c6f18e47069a398a652c61d060e0d947904ca3810a021c0c44c5b86ae316a650c3d30fe1327e280881e993b189c3564c9b824a124c25384cd099e119c3bc4c998c8e07c60f781f10c291de61d5877887db11441d4856107d9325e072868a992b37ec72a8e6105820e341ba4c93808a01ea648c54f191f3ae431a43b7893a130c1db86149903017c640474b8e9616a2646c67b0edd32266128eae990b14cc29c8b169907124c26740a981520042640c06309a131fe1d584a698fb1a4c0494c799f620242639c089058e02fa638c6650d0531be380838498db1a0c33386fa8d17015c3454c6b80a200c2634c5430c5a1852633c46707fd31362308c4c98c718a431f4c618dca1c0a62fc7610741312e0e48c4a98bb14cc2a64c5b85da0e8262cc20d0655315e32c865298ab126c27c4c538c1e1552628c495094d313e32a875e989b0ecc1fd4c4b8a5e0e843b0839a9893129c302863e988b18142534c438caa194a620c6cb063930fe3178344987b197417b85f48cb7196c3294c3b86aa194a61cc3d70ab530de07581648deb1bd43728f90986b18bc09283449867071c1cd4c318c5e04942664c2f8cba0bdc1d04c2d858e0de2615c65d0ca5309e613831e9853150429f8030984f17e431b4c259f5a0e120e2c1c5017d308e1eb84a697df0c041a94bc183c609d2041c08301022c123a5c76b0e952ce61768398960b14d42d54ad1858e0df251fc08308a21b3a3b2c0df0ec90fa61f4815100d5288e06f815a943f101c2048e5c8a2f145c24d84f6943b03c40b249bb8b6e112244cc0b30162175a07bc0f702c9224e7708f0303a521de24d851109ed1d1e075817902c913161d584c50e8d21d604f818890e713ac2904825892a13f2411c5470c2920761db83b50c290b1619782c51ef2089a1c9c3950726194a3f9c45b07f51fc624984a68f6f180c31e477b861e0caa3bcc41107f51dde0b880928be7017c05f45ed8be617b4329477581861db601a80668ecb14ac0e947618582057a3afc5af0ca51d762498f2e8ea703a409847518126199c35c474d859e3b9a347c68f03711d1e23383f88e8b116c1fc45ef863a1b8c38083828bd717bc2f586528e8313f4290473d81620de239dc6cf1efd1cd6776821e8e6711a41d583fa8e6317fc370429f81d204a214dc29f0ca20a6a14cc0ef1e5d061602580d105320614050472d8d0a019a1d7c3b1075e185234ec0671eea1a72395c3310dda1b82392c6550c851c761558713818e00ec14287128e371a0c33380928e3304ac1a4c62f06850d061a086070691002604180088e2701f47d241b780fa06da019c07d00651c3e02c8f6c8e13018c77841d78556075a383c05b1f39132e26584cc8e0b0ecc77946fd831a3f7237dc07d1fc901ae02a806a80cf0154033406980aa01a2113c059044d025603e809482bb01fc0ae43e980b60fa2048c07d0121)))) (q (q (q (ReplayFast.packedGroup 6 0x96263ac61d14d51066064841883af032c0eb4c47807631d2444c2c119fd1bee32e8d0c84d7030c37d40238172017c0118645017610dc030826b0015207e1ad881e90c7195c34d404b8096087a430c58d0b3e0fea001c5610005217603f808117dd20ce2d08ee09033181431d47c98c2215f2383c5e3191a18e2116c613068d000e001870683bb077411645a59cf63a1c2d28e488f57187c30d8c1a8f2318bc31683fc8eff2edc2dd8bb880cf00d4033477d83b20adc113472d892a13e238fc615075e1abe2a280308d530eac3a2456b8ad61aba34ec0db084201ea34cc1e90d31019e0618c7900cd174e0f0823e8ba3174405e85d28d1f011c20f807a8d1718642998ca70c6919c66c186348cd7158438f45d5817602e42d785d48a5313d40b5443b833612d408e442d8a021e42162c2db070d068e0d182e0851b0634064828c85271cb435d428d826a1a3c03341858ede18e2029c2631d5100ce309860709a50016019842d0a0e320420180bb015e018c02f8d1f000a12243e48053081236e4258829280a7141c640806300c2017c7398dbd1c623a0425a85610b1a218a002c03300c6347c002828d085a141c640806100be017402982c51ce636f47188e5708a6101c21d819b096a0aac0658e6d0c9e1dfc29786cf04aa1a342a881851bba364413e86fa858b018c2168507190202e4030805f00ba102472a8db91c5a032c0cd813909620aac35490590f1a0cb4730814d03920dd2019c28d085a141c640806300c2017c02e808f1aa2355c6a68d331ab6114c25784050556066c6af8d5508820a4c23e8865088634bc33880af003e004c2968ed3030600cc0e68c3b022500ce3bf80530266072441982db05be00cc000868a852f311c2f34293880602ec057848910c217742708d0b10cd0a3621685290c9e194433582d30a0e100c05d80b9015e018c030805f0efa347c2f884890a5e067c0c183931daa07341468293052e04cc3a387ab1b7238b470f8e431b1e377c01b81d90562030c34e82c5065a32523d5c06100be114c2048dbd1c6236447238de3033612d403e80c3192d1df632785071902100c05d80af00c6017c02e8d571a6612d46af85f1091214bc0c187ab11121d1c40c885d02aa34ea294c66b085a141c6408403017602bc031805f00ba14a46ab8d331ab610142f68d55091211047698671829a19c469f45298cd6141c6408403017602bc031805f00ba347c2f88489087639cc6dc840b096204e4735878d08823b4c0a6443b8a0e320402f805d080e10246de8e6d096a1104769814d0efa1e3204acfb1012910b62168ced19c610ec20384090a52001405c80af00c6017c02e801f002639b422086531a32347c0a685f11c120bec1ac83550225382600f801306b60d7c089443b99da338c2048407087639b250fc1dd0e1d10ee2168ced19c610ec6768ce30812395c2168ced19c6102450f8d198a5639f250fcced19c63464221827d143d34666768ce30812346450f83d71bba36441428e209bbb004c0108329043d372e0fd83231b3b33242a74a1f88123644065840900be00d404a86910d0a1df4033443b8a52102420380050172018402f80530042194c2208e9f1b9638e450f852b0876032c1558e091d3a06342db8445089a09d46ce8ddd1c99338e2168ce30a56017c02e814d19be1e7a64dc62f1935377601a8ddc9cbb00d434e452980c6397420485291cf939762948e7499db10b472e805f00ba14ac0a68ced0f3d19d633a86da9ad735ac6b64d19815e004c68c4d6b880a35aa753c61d18ca3c6a64bc2b1192d39961418d4e9cbb01746ae4e458882194a6eec281006519ae05d806100ba008c7b880a5814a19aa216c42d110d37663b486e31e3536c63198d838bfe1d9a338c13709661e32216c52319ee19c402e842d1ab5349e3078603099d19c627084e30f36041428187c08b9318ac67d457f8dc60c8a2bdc57f0c0615ea216c5c9080602ec05c80af00c601840108d1f0ce238c4739840709121f2473685dd1d0210e422a82b90ac239e41d4842d0b4a348e13d8e468ce3018c33880bb0812102c73a8e6b08721d1c1364d1f9cfe102473b45c980be1724271877d9b7a04d46fe45c9880633dc05d80af00c6018402f805d00a605343cd877d09c239cc6de8e311bfa101c0c68489019239b473f85dd0bca10e47408e79057215842e44d1b9cde101c73b4d19830e028268bc4f702d512de2fe85f9096d345665386389a230ea4215436786ce0d3a338c0bb00ba191428e86709a1f14cc2a543e9999a18e2007c1fb0a9d000e007800307d134361ab82f10741342e2ce88649a1318a442f4d078c5233722f7c2ff0bdd34163138cfa9a0333242a548219042317267ecfe105c533c605d806300be147c678851c99f7018c02f8c8299f3018c02e85a1079e108a67bc05d19ee357467b805f00c6134473e8e751b7e102425988470b423a0a67bc0bb00c6017c28f851d0c4e33c624d84ce99db33b402f805d19df356c09b8d3299db017469f4ce9826a37fa673c1d506b2073a672c0bb015e16bc2444ce380c639d2670c6e3063d337e031805f00ba36e46ab81351bf53376030805f061e0d1a66dc53d0af91f2605d80af0f911c1e3838156832b064c0ca8f208dff1bfc1c2494f874a10141f3472383b21c7e15c815680830104067807a8e17) (ReplayFast.packedGroup 6 0x197c6254d8f9b1e3e4282dc04300f531661ad8c58a0b30f8c739505786b6194a689c0df1a253ebe1af8eb6984b309431a47cf8a7a1f3a38ece571c42364438e8e309eb33ebc2d685951eb20f5c1e580ff20aa3a7c0185055810a022c2245053810e022c27e50519a3635c2827c127209b133c81884cca0970be412b50499cfa12d47394ddda04637723d1c087011609b43d1412382460d1a81dc1251862184c61f4f818c5a08e47c043cb8a7e0f2a7d7c5ad07ba3eba427c84f09c213943c5484f8f2a139c427484989be139c424502f868e0d1411a8378a00318b42be4fb5820a3e6271ec5410412155a390c721001538ee8178b9c893b12741de4e118c5e3ed23d5c7ab200103f61ae818901fa384262ac30f18d10a1e13182868bcf144462a41498292179a70cc3e317bd384604380308ffb38ec3fe8e109c27391c72b82811b21362e045903a9b0b193c2fa4d7d9afa38f46c582831c3135f66be827f050a36126becd7d0502384a823c45d0a3d41161b28a6a9ffb0af413b4fa59ffa3e92821cc870ca50d3e131834ea08338846c882851cad078e0f18278a07f0534092837ca07b03c40944c87990e062281dc3ad006140e617882a4a06f3dc4005503582560d1a678ccf11901118e23184fca0670b3c2ed503188ce0fea812d02514b140be5b38365164d1c6638c83408dfb36f46ad8e571c621bf46fe502d8c5a408c30a502b86ca2d8a5d0c3ab0625242e4858ba0a0530d1c07ac0f50c29409e72b8e2104fe391a812cc1f04c62d9a6eec62f1bb90c4e18883130061408e18a9022a00b018405c9004a0470c5c01850218c5e127c18b8614a03f03fc018501d824a0d0280dcd5b00ce364280cce631cae0e046fe501786ca23e2809c92b201f1424492500d81da03bc30a500b81660752804c3170685401e18082ff1589401602f83790681400e04b8188a00318645ec4fff8c26129a7fec62b0af136766ce831c9ff704a42674ff98c3a2c927fbc0050f993fd67008e590702399a2d5c2610b553fce32b8c628b5710942d54ff183ea09527f7c231068d3fb61d583fc8b4f14d42d34feb84ba324c12b4fe9823236f27f3cfd506553f961df868a9a3f16ec68f43b78c2a133c1db85690fe5163e31286570b1d3f8e05985209fc311fc23780be9fbf24b426f8bc49fbb135c272891e9fb718ac30a86af8a861aba334c5450cd13f6655180309f0b0efc7c24fd789be24da0c2c1850a993c7632e8f1c9fab081410980309fa718b411c854307e215f27e8c62f1e793ae624e8c68830b1afc0c24db18c3a36c2352c6331d7233022c4c6250b12217a055c0ab0d4a142a7dfc1fb1f7d3f361df87f09f93184c7974fc78792129a7e2c5350b513c8e17f8e9d83f62132036c06d0bc531867918c61063d1aae37186aa8d6311b474e40118d6200427dfc2ff10413ede07a812c9f6b127430a44b9891a142425c475585b61782368c6b30ea919a6119857c8b97076c33486d10b95108e12184229f6716b42ae4faf8b2a085c2ae474b8e9618d27d6cf0b09913eae2008ecc88c7118c28f4fa9815a02dc2444fa7800a1e227d2c3f90af53e8e2a082070ab53e7e29c85bb0b513e7630e861b14bd314e253864d18a52a667ce88dd09be2a627cec4e509ae2362485c4e509ae13844854f99815a07546514ba19f32137c2738ba09f33243c26d891c9d8b3b142244f95857a09d27c6c61b0c3a2bd27c5c62d047214f42c385789f1317f418f4efd8c5a3bf27c2c48b094d3e062be857908d20fe27bfc2430af53dee2498c2290db16444364edf8b223b7a7bcc00f0dd63aaa7bbc68b14a117be16d81fb0bdd3b2676483229eeb07ec1904be3809202824e9cbe30a06274a5f1cbe30a02277a50bcf1b142d3db678d8b169747135c2708ba297fb0bac12a4beb8a0630125f3c50312f12a8e31685450c29275e5f584ff17f925be4b78be70a02278a4b7c4ff0a06275a4b6c96d12de1404551496d89fe140c4b64f67961613fc5814f65935613fc4d64f639d5a129a7b0c4db17893d6e75c86329eb3150410385568b0716b429e85830aa93d5e31586149eab18b438f46798cf218d2647cc8f1881274e27f89d29b630bfc6d84f5384c22c1279ac3e309b618dc3b786c30ac53ca631087309d7714cc30c8eba9e430bfc31085fe9e3b0bdc1cc4cc999920c8a78cc62d068d3c3e32a86291e513bf611c83429def186431a4ef383f6335617f831c87730ee466a4ef18c0a13e2775c2d305390eee1dd8546886f10e422c84a7092e125421b491189b62442773c0b3086d3b767c8831f05fe2b1a76cc1af035624b276ac62b0b0134361ab8d0c959718e43b486e31f220c7c17f8aca9d933cd431c4ec588b210da653cca7135d2eb67628bad09ce24b2762c4e109ca2442761c1af11753af61ab8c568e8f1d1c2974bc789c2136c5e34c8986ca322274fc00510b121560028854906300144184e9d88f602fa73dc6570ca5393624e80309c873ed431b4e3981be0622338c5390c3219c2398c2ff0e623c6a70fc0f102d5382606f84889bbb127c30a4d8f98c20e1a6c1c75302992fbe5f78d2f9e3a3dca68fc3e30ac5346630d8aa09a1b0bb41524d0b8b0e155a67fc6cb063d0f6e6ec8eae84370f6c10d855a99db00143ee4ce384221572653c1ad11fd325e2c9857a992b16542ae4c798826)) (q (ReplayFast.packedGroup 6 0x40340184d418ed2418c3b34d3d868e40a4648812a9a73125469bcc3709f934d62c3853d19df16cc7a64557842216d42ab4cd381ae073a33acddd0061076e06582a903b600dc13f82e10cea0802646c6510311312e249862f024a133a3b6c6450ca51d0681b83ad00151c7e2498c308d73013c253446b88d600ea2fec6c50cce311a2aec5b30ab912fe31586690e5e00c2001c455000510c6061806a87db0b2413d43b788b60ffa0dec23904ad056e2fe84ba82a7037c297411f991a178a01dc2cf0bad0006062811f00760004071ccef027604d46de40018882067c062811f02ee00ec1bf8523037a1aec7cd86b90cce038c0a9815b00010a4e01581128003197c1df83d7012600041498c3b029a22ac45388b706023672149c66d1f76119433184b30239024601a809082a7067c32f808d06b2110482140e381c603140bb837f0a4606f401a829281c7067c0bb80c50076047c0718cbd029a1e0a071c65f033e14bc1f686a90a2212a41d5845d1df20dfc2918177018a06f435c86670d763e6c01d84a5023e054c21880e301da0edc0c6811c876f11941db8d348863067c04690910d520eac22e8ef900c6013c0628031097e063421844bf8756018c02780311d96117477c84650e3e053466944318952047400080e5012210c425f8eed1a720a0c69b46d381ca04721f6c37f0a4605dc06281bd0d761a1401d811f0806106c207908b0a460dfc0de86bb0da6100c69a8d71211e35b2139d00d02250296072815c8077067c0bb80c5023e0dfc2918f69037a1aec35c8fc10d0a199c21c80e900be129401d887720a613f43a0812a8077197c29780e9009e00ec1cd835906aa044c0b6805f08ba14840928cab05d2057a01dc65f014a14bc074906d00be1174252804f21260d641aa83570712044c69e82731bc240fc1b982cf05961d4c62584a900623bb43b6803b07da352201dc03b0242399404843ed9a82352c1f68d46a07f197c297805f08ba02fc81f8fe29bc302b433b81251bc1424e32f8e44814b192c21c800b0b8e02941d04f698cbe067c29780e9026604ac288808f01d2013c046819f1ed242440898441187542461ac818882d713ac0b5507985020aa41704da38aa241e2139c1f104e534f619e84c71b0534c66988d3d026a368a0ddc293037510c67be8430a11f12cc274508d881e1aa26f0c3731bc217ca845c03500d134c609d81371a610d4618383509bd328147c88a269bc302dc41285209b77014401883cd20f1368619c816c823f036c08f4c4b805e00b418c83ae823f0174134811f010e1d066258359186d047e1348133023e051c2218d7904d204cc1bf85230e82062c0dd86b90cce3e0c21c8147023e05c4049800102ba13c46dd4a3f85520b923a0c269028e04cc08f8da082b700ec049411f8cbe067c134818d0a5e0dfc29181bb0d761adc7cd815b023e12a42528105186e117421c874082b7197c13484a5020a14bc22e805d065a422c1d0816d06ae19dc61b815b0e9a0a9c21c805709fa1484254811d01ca378451f8de8a1170cb422e805d05da0ba433b80bea11338b41978e60a10f18a4793428f93ba22e40da89b081a7034c14781f2a10b03c40954f0580863c12841c46107660aca840d081171a24240d689b8a10342044f281ab126d42060da81af117d41c62d690709a1714f4685507f8082095283ec125029933f60658cfd00d541ee0df8359185d41e6028821e8f6f189c320463d842a18f419586510c9e1edc2ab463d8c0e184431e864d0aad41de2bd841704b91cbe2a183f50af9142e285815d1f061cba375c5df0dd6152a83ac5991dc141ce1aa877aa0e3197417b85950be9418610a877a872f0bdc32e83969f5b167477046c78a6a1afc36390610a993ba67748fac9447158473b44c39446116c26444bf898612fc0f8501580aa40522b8c5710ef1253e229894e82b7036c02e815aa0df11341d483e6a0db103c26244198a4a064420c439187220e2c3294ff185a63fc276dce31065e398a759c61b1e751ab643587eb110e017c02e8eb309ae1364450879f0d5a041476d814c9d6721ac05d851f20de3aca72ec0c31cb93ace031805f20e1224628188868fd7221c3f588910c4e3acc082879f09b221aa759ceb31db6017c02e801f002605340894891910e1fac45084d720f2221c3f588a109c202ec3158c810a3a31441df889510b20f4c34588908fd71fac83688a0a0df018c02f8e73096a36f2836c00510b2168473f4225844a1592674cdbf19d235723f5c6170c6e1da437190750fd53ace4438eb309fe2202778c005108d3ace778906f0fd641cc435906d0f3e3acc83b8768a0db017c02e801f20da0592778c0bb20de147c77847ad89fe140c3d65079800a211c3028f2ea0ef1b8c83acf91105541ce00288a110662162838ce751b7e12cc73e506fa0de189c3ae8854a0df18ac002906f0eba214a837c605094e1d741df800507ae1a2c428506d837e0532835c65d0ebd41a62f08c8d991a18d2833c6110c060d1a832c3010bfd418e37183011f1217fa638cc7100d50cc61838365066141867e281f504c20a72178c5b10cba0bc42fa4cdd8c5a33723bec1f104f5029e0ec80a70ef9417e04f89baa0bb0d546174fd38b263f4a10dc5b7043530e62d98c38988f031c6234e3d8b6a38f2668c0e919a106560c581949897) (ReplayFast.packedGroup 6 0x1706761890285af0b5c2e085e0a1db0b4c2f150eb8b623b02874c36521c520662d088191e5d439e08c8b7c89a7124c26950e586b20bd40e183a098870d7c62150e3860e32ea870cff30ea5317e32f835918be30ca86fc3c7094d338e29e8c3887a30f442cd8ce29b4f166c6d350dd84720d0270ac3f30c56385286dc6250c7d436608b81150cdd3fa626f8fe89f571c7c72dc4931f56129a6a0c6191a823bda410c1fb1041392e5fc815513f1365e7258d970502396a86bcc1b184216ec60f4d459a8a354a851c45f214535d631584ce9ae70ce414f41298e3204a21f6c3ed0535287632f8c3a811b02346b98d748997125428885e710ee0eb450e84ca9f573eac2974f578a7a3d5a86ac0dd03a9434e26780e91ff51aae08c86aaa1a3332462e50cf8c5243362cc8640a19737cc6d681351a994326165823ea18f0d5419586070c7d43161838762a18719ec3734eeb83f61ce43718eeb0a99050602b8055028136be0c681b89b4f0f442ae4ba180c62e82046c08d1ae6369c1428daea183023414087fca17f20741fc4e6581620732274c4530a4a12bc1f38e6509d142f61b28b6aa15f02b40e950a184623f427cfc2631f3d39360778e4c9fb342841a04c55861e31547ec504b86ae16c43b64f5b986e32b210ccc29043242ba355c13d0d563c6a79ed08103a237f2038c62b04723cf480e81250c26183430884cd099e1cf423383f5017e40b41608071009a095275ac4ff1551336e30082f2992f3d6c2a74c318b5e196a44cc36503563092444c493092e3e02440c04d20e516a60d58cc48ab3156430d86190c3a185c4408be917862c245f888830b5224ac09282391d6a30c42678fd1068214541fa902300e201340a6888904a916a62d48898986b0fcc11c8c96913322645f6861b178617dc7e68d1496fb18e409e867d0ee1226630e8b090c323e2c5f845598ab22fa21a6ce671c920d346f345a98c322fc430e8b090472220c30d8bc31102185c2738bab07e6164c24986b91906049c25f45598c322fc430e8b09047216a455485f70ab22fb444c8613169e2df42a5873f0d963e4244cc8830c3a2c24440861706860b3c7f045598c322fc430e8b090472220c30d8bc31102185c29e858719b61cbc44c9023042e096c02385589133186c5e1861917e20fcc5d5861d16123f4449584e71cfd17361f98cda8b5318645f885a917ee17342e7861d1612220c30d8bc31102185c18782390b1a0d1c39781270be63f5482545a98bba1874584830f110618645f8861b1786220444c8bf5186a16a45d5861b178618645f888830c3a2c24440861707e608e42c983430afa1d3430784c88b5324ac273861917e2187458485b90bee18e43b4876f0e721d2433d85a90bc20b4c201823921763fac521858704fe33045f64c35861e04947e88c350aea1d3426850bb86b608343bd4e15892613226c3c02d0036044a6bfce151b1a35fc13f8d86a17319343288398a16f13fc28089e4a16b3bec28f50b38c0a184c1a24c338cbe0d6461946eb8a661baa50fc2b1143d36a60708ed681c7038c6d450578c8a415a858c5bb0bbd3d067a08378a15f16d42ad50ad8c9a42ae22490a981aa028271fc6110c060d0a685c5b50422342a678c7eb19e1386e1ac8c2a9c2b385471f82831c35385614282811c2915ae1d5856aa14f15cc2bb8614882b10543a250a5819204ec03450a38bd21222850c24702d903d607980f4831f063c15686ce98d70ebc6354a1f8102287a780cf01045515ae208856aa13f041461b42f985f2036c12f509d93da14045f6509b8a0226e2809c5b105de404a5afcb9716be0d94590501796362e4c1b28b5a9e2f28bc50d836514513aa64789017121136a66fe8d3f027236926bbc5330acd35ce6b9828304fe35da6b9cd73050236a261fd023187d31b60618c6c996300341f34b4781b6416a437cb4715fe0d945bb484589263d5a3f1c23904b91f8600a8027043e21c442247cf8b661f3a3d8c5b321351ebe7578f171d5103f604280891961007600e808500520054013882510de1f8407e87af09fe1ec23f0c7e109fe11f43f147b188fa1ec2437c5030a0211f4437509b87ae4152438c015004e426a422c35f10891ed643885010f6921e643c85010f7d426e177821e8f47191405b87a2a133193c7cc4d2d816a34b2422c085011221126a2cdf7026a36d2696c37d1a8534ae31486409a5334ac6a28d2904fe34b26a2c281050635121bac0b50cee0dd23e4c6070f91425e05a8378a12b11e463b4d4f82e206e26a1c085011219dc1ab82ed167219341504b3986ae2ce2695cd2b1a860a146a74829869a20a2621c5b1188533fe6208c8f0e7e17e467f50938c362662848c02d09422d260b284fc93333d6c620499793322d2428189969333140427f89989ecb27642818be896f33d94281850116f126ee79783cf092e3b12289c3c9086a26ea219c4330a2613da836c541041230e2821c3d7207f10dc82f501386b6083414e4fb1860a0c7a135cfb104d53f0606b8c929f77088412a4f69998e19da0efc1d903be0c727a6c61d18ca3352775c5fb0639399635a872882a305448374de1838e14ba63dcc7b0a95309630e8c249bbb0bac11a825c9b3b173c6894d71a02624da6b6c30104c60d4a3a5c5390b761d2a6a5c3651d520e0c1308eea9a9314d46a086349a8f))) (q (q (ReplayFast.packedGroup 6 0x40c438f46758756104c3c8804700ba02b4059902307f60fe41a2823b0ae63b3c33a4ddb9bfe364c0b88de49b1b37d46c681711bb5384630d91008ceb384433a4db39b6612d42588e8e9b673a442598e96894736946da83811b65128625184a10061392e2dd8ef71c7b1dbc33d85de8e9718643a54deb89ce136c4904d4789621b4a001c0c300051c0e38189a49a6314245d34d279a4e3b92688c05d0086351a67dc339219128c62d18e7e8d5728c44638a0d0d5627fa64fce87144638d238ac7150da532560708488987f12a44858bb109b2245a388cd110e2241ba5d2c90b12462e942718bca926312bc2588dc28ab3308c3078c3886970d7c498834b0ab23d6c4b743ed8c9e1944177859507da17d24f2c50115490fb632882110b2a0fb464a48b38926129c6258c9f0e3d15664598c3f060224c44f28503052214042ac49e586960d7c4f2834b12620d7c27f8f6499c301e483e4be193b614045f04c9f875640c263fc493189631fc87d4c2d870e390c38085f919c12a9e0f8829a91670d2c498835f06b625b22b4c4ff11650d2e1a58569187e0d94183886312620d7c1ad8c2d154e0c7c37086f11c960d42616c34b0ad230fc498835f06b630b430e83650c6a1da414a835112f205545544c6f84220bbc7d985f507db38f422183ec985b18746164c3f92620d7c596434b86960d7c4988c3e985b0c1c1484515810a0a6a1a5c64f06961fc47d58c4b07561454616875d07f530b61a58c4b0fe20eac07d862f19f643d424983570c962a8c01880b506f208e480e49df86f240ea3d4c3570de630b21a5c7a9069624c41af835b1eb6277a553caa70a0225da46dc8a70a02236a4efc9df0ef31de44bc49df8a4631bc45fc9df117d31be7c88c6f13f2139c3ae89c098df1b2c3b9850117f2156431a4b81804a044a4c8d0f502251ea6498835f1322327c3d44b2d969e14044d24991932218bc1af835b06ae401487a8d870226408c074902e93230d7c1ad83570c96049431790f50fe233ec88290211922044c63790228ad315a41ab835f1262218c2918b81132214045964b818602426c5c085590521349e8188d268ad30d6c1ab835f12ce24c42b44c6f8756312a2b8c0b5024a43d43f88c4b075615c2630d0b3059608b22b8d0230ae130fe5848c278a02263a03fc07f09e6113c05549b98406083c0184703a20e26e22b8c62f1f0e30fa1a5c34b02660d7c327827d1f561fc461b852b088615c40a38de31bfa36440b8901a8ae330dc6f187f1088636443278fab0a5604cc29184a91b7a1b4c7cd86bb1a9e37f22b4c50114f90d2e1af83570c9e054c2b4893106be0d6c1ab81690ae20d2c38189df8a0224aa381c1ab1706055424984a721ea09a408980e91a610d2e1a58dfc8ae324c42b88568869715a4498864f06ae0d6c1af89df069615c62808b4e869739941bc81690a2a0d2c2808b828697067c87a81131e0e03b41a58deb02aa1c0c34d8bf88697124c25383010a460d942808b090c5e0d2c6418571073a2fe42ac8f3893bf15a4498835b0ef31404554456986be0d6c4bc835f0c9e192c1ab835b134a0c040a985150926129c87a8113063e03a407686cb0ee6277c30a8c830ad20e7431c89f88ad315a43bc49df8c2e189c31b89f882a7054c0e6852e8ed7124c76684a68e070e1438087030dc61dac61349318c9e1d1c1ad835f1eb624c4317910b0c2e277c55790070521277e1ad835f1eb624c430b89df22152f9e8228a7693bf2f9c28189a50eba27042708f3a9263126c88784f91eb60d5c1af835b221624c4840849b1b0e43bc07480ed099e444463789e512f2269445f830109ca318479c8363220e18644ef89f098df444c2818b531f221b8c38083850eba0d8c1b2903113be2c4a498c35706b60d7c7ad910f195a442c4988c6f222326e42818b8c98df0d6c1af911113ca25e44d2898f1f22441c180861d0dc63ce42938c6ea2230d6c88891138a062aba888c50316a62c4c7c883650dc21b8c378870106a205cc1c249318936129c1d6864b0c9e1d74498510f86be30da886c49b0999442e4fc8503181530b6616829aa2130d941a8510786ca263a882c611205d414e07b8f1502c93d6e327869a970f2aac4b881af1501277e32590a7069524c624d893118963d6c5518c4c937b027408949318936414c3a38cf121f517062e08b8713be06ac49848bd926624140d788bc934f22bc4d381b5137932561088c948e8f179c2888746a207181c30686130ef903ce0798130a203187457f50ff8c462c9a87ec61b178543ee07d81090061353e0c58d4e8853037c21442bb833a0aea848c435212141e606390789aef18646bb4d11889a3442851c0e12145378632f8de087a316dc1e8504b8cba412a87cc5230ab1415e2db90568e4b16743924f05828e3c12845c0c3211510c601a84308e5f18ac397494f895e253a3d5c6310f5540e62d89038a1ef05e40b450f589261ae231ec5990c7943ce30086090ba215f423486451e1600ec0055029862e40a2878c61b1e69321e3258c86a0730d5c81c4aa3862a2a8a68bc493020a345a792c04d1e49353e0628d4ea1df044c0278c508da7064c3694091850202421b7c2531cfd0aee15d836e871f0e241c7865285930b245e0422d8c0a08b2863c10d01fe1aba761c659218d224e4498d828b8317040d681b51365) (ReplayFast.packedGroup 6 0xc3a6429980061d820afc00302bd082e001820a817f000c05f4031800600c2116c0031d5906563a48742823f0984169875882070c1c88483650cfe06541c280e502e605740b0850481eb07d468640bb8b6e3af2030cf751465017e2db809f054501762798b9e806728ac46386ab03562542011c0031fcd008661f8ba4803f0a64089401381d204aa002c0f50255000e0818003000a00847614005800a20ac3cf80051056040c02f805d003e004c40280e2800b040c0018659000a1fac31f40058006001401081030cb20d5419586070f7900160018103004600841aa832b19ee141c0198887021e08b40028509108d008e01180030042040c030805d04aa21b4176800519da3fdc428885303f64342011c7eb00061664001885f0205008605d80210006341477840218206000c4198023020600840018659023e30ec770863f0c0a129c2a883bf0c4a185c68381f50b5e175442c82b90e6e1acc44a889f00c6226a15cc5e90a9e0464418888e845b000c67b8507003e0594002872d1095047e20d879e804312a420d8103003e004c3568805004102ee67c800280c714e468f40218206000c32c8f0300260084031824f0b320e841ab821e80c7040c001865906aa3d72001c063000602ec3f8810f08ee1ab205dc3cf00c7040c0018063038e1eda05cce450fe1018e20d879f000a08b4081800310aa0bb401187cd00c60e3c08787dd0b663dd44284063910e2154272805f00c20d043fb806100be1fd2001c41b00c61e04448841b0006018c3c08c810a2210b2057c4411439018e001841b015e017c02e8c8101c614ac0e740038836000c009801f0225000e081822d05ee02ec05c806320e6337412785d91d0e018c081806100be0d041169073049e0e3400980af045a040c17680a108361e7c02e811f000a337c6ca80031abd047e030805f00ba432a001c2b90005018e20d8013020602bc11682ed0142018c02f805d000a047c3cd8867101e215408c8db91a6635e401a84310d061a7c1e78db702ef0e941e2411f8836040c11682f705a61fe40bb85e1023e1e5a2f0c7f9045a040c17b82d309be047c43241778ff2001431b87710cfa05dc3fb87a508ee22420bbc41b0026040c057822d05da02843d687810f1a040c02f8dbd1b2217841c681771bf91eb6116805f00ba038c0818061033e0e3476d813c8f13137c873441b8216106a116c789045a040c3a787e48f1308b400f8013022608b420dc82b0fc908b620d810306aa197c1d0852b1902008c76981c9002602bc116874f014202e401087ad0882314413a878910221f023c4c7891c263fda3d6c477083720dc0818355110e20f420d810f0f5920f60818023017602bc2448ce5185520e62d98a1c906f018402e825c906b07d42c547898f12139c26d878c8f131e2426f88468e9f197c1ac874e8f5b31443d6403380c6017c019422d8206018402e82ed045920c6031805f111622341f185bb1ba120ae081805f00ba07240a64805838e044a400c5bb0ea91f9e26f81ab21cd1f9667886ac8fbf18642dd90688ecb36cc6e345c9877e31422c5c35f013e16dc152422d841a0952081c58b0f3e040c057805f00ba053408281d282073a7c030805f045a040c3b287df1d3e21ac031805f19421fc464185c9077e185c14882ff10021a2c40247df9d3e042c3ef8ca10fe217243f283bf0d161f9a3b2c05d00be05340e080630eca20c441590489063018c02f8db91b7a12bc6df482b80c612cc25887651ce92046280887a8207040c45048078192032c721422d845a3cba2c5c1031142017c02e80e30172018402f8807065a0dec2c587f59db636f22c5c0b9100e0cb41bd805d033e162c03087f50272354c1978d4c900f401440847f5994a20aa3dbc05f00ba053402f805d01c63e9a2f0c5e100c60184844832f096638c22f0c05f0bc236d42598e628207401408145e180c6018402f85e08207040c74f45e99002310440341038b42162c05c80af00c2017c02e837b1e06221c40881030f3e07540da90cb1a8a0cbc6d241038f6e314c057805d0206224a2f0d0891b85162e418858b107a17a441b87f50b42166c42088350a663bdc2f085bb10711786030805d0ed21dbc39c867b0a9a3fc42f04c539e06314a3fac58b107a17a441b80b9015e018402e8d1104ba07d416982fb042220d462e87390eae178a2f4c58b107a02e4057806300c2017c02e85930af61f2468885b904ba0b4c17d820d1a2e21042f48f190fe9345e2c78c538f6e1ab22f4c61d20d1162e4188c53106e162c03080630bd215ea688c06100ba096a629c8310b3e314c0318061193d314e418859f00c217a602e85e904b931366d98dc48387070c80147f98c3618743fc47d3a1ae3a6a3c8c1b11c86032c0a145978b2e0f4c629863a8e67189c86646758b7a177a2bac6051e9115ce80684a51e49011e2b985750826011c1d583fb0166051c03d457388260eac12586750ae615d43398fed20620fec6268733017a08fc0158d1706fa0d342d28b628aef09fc6bd45758ae6104c12380470756092c121805d0aea02dc11990fa8aeb0eac2bb857507f2124c07d87911e7e00c46c58089010a0a6c6bf85a50fa51e467c787408ae7104c1238047075601ec05680b31df20fec2ba85730466344400387408ceb104c023867500f6104c1d582391fda)) (q (ReplayFast.packedGroup 6 0xfd41fb826706ee1d042a280ad1956073403d80e30f0614043c9454597421e02133c35510122e8401140f78216043c100863110aa1a9c2af80f7104a202413340f7840218c442a86a70c56151438786450e1a184418880f7086a227a387d0b71ec91c367848845040a2ca229dc53b13d915162af82670a861914422909107a9099e5bc826707e20b6c38345438a86151444f46a789c2139c49b433189fe140c4e742df8a06256a133c61d0c661dcc36687670dda1dbc33d8769052a265c4e987af19120d9488483310cea020413282670706062c16f870e8af726142808b0282af0c1c862849102ad123e5bc899713a618e43b4876f0ece0a5433d86ed066a3aac1f8c94d0a0628421eac311113d0b3e187862d04720d0c7e98c3500760b3c05b888b06f10f1e5178a29119e43a451d43c585b640ac1c1415b8232056c65d4201821e080408583c50c5a0c3c11c8fd306860d1c445810106e602dc2eb8c3502550f1610088091e5e0ef61aa86130932125c0114201821611dc10042b787aa0f1c2c9831304de151410282330af607ca137c3c7113d08065e2820080ef1abc03b420199e20f3c62883f30c721dc433e87670dda1da43a482950e72164c18d8b7913a6265c15b83351ece33040fa810102220ef43578201062208cc0f9826f172508061168200877b1e9c28187fe840300fc20186af00620e8c1f883bd078a10943868b050d4e098c1338200866b32048848365191205cc4a990e311490ade4e98c411ece123c15b833499e32f141f9890c978b18b4187823906860d1c7a08d3d0a8a2f140958c79804a2ca25e2cc3508d6385203bc23304ae096c0f982bd00ee0bea2bdc26f1ffa31e42bd4baf825e3fa2496cfdd1fbd14ee2818bfe891f2ebc5e24335925a140c45b42b782320adc4ed89af036a04f215bc503170a3b6409e41578dda046465d833503b20adc0ab86c50cca14ec24785fe93432c3c281898a92bb262c4f9895d136a014c4d04ced8626008a622c9710a062aaa42cc35705da21625f2c9e10a022f924dec3cf0b6e3cbc7998497093226f47624ba59b6a04e46a94b938af615e48468c449583105c7bf4a21968a28847798ac094db2ae453d8a6d1402014c52f4af98c322be24b0c9610a02290a2e9cb9316350b3617b825f04ba174c16682cb17490fce31583f319cb124c8694cdf85ee3c741be85cf046e41da473c1ab11cd173631585cc95f3186c30e8af899bb261c637c5031619303e2d88c6e96b308442c54a7587b637a455c8a85190229d2526cc0f163229345ac8c81172128ce020825e89fb124c51940f7892613f407b8b7a9987140c5c24cbd930a140c5854c538886321c6294ca586ee405c7314b93972630445278b5b1903098c3d74c7f86fa31ce05882371fd531ae1e685d4893f127c4974aad8a062ab210ac2150ab1317e24c821698ab0f342534c538cbe3afa250c4a109ed085e10b820700610a661cd82990a5d30fe29f8541113d30ee0718d711b3e35bc6e98e5d1bdd08f631685cf047a15e2432c865138124be317904e851f0a3c0d581af125d0bc61788429072d30ae2a0879e985314fc6934471890211c405f41d38166074a5d8c1ab1c852ebe28189c497530f1c2ea4ba58cba42e42fa4ba397462eba5cfc013068d2dee32284950c29121635c803088e711cc24280be967719446c24b3786960a8a594c543113d2a4e26f84e7166d227e088889e951328ac519c4a707921e7a515c4970f3d26fe2a285430f3d26e623a80be9327139c5d349518a02249a486c90d179a1394492490d89ae3f5a463c503139922867a09036913f0404018489b83960bd40b647618c5a08e409181070ec122564d7850116f5048e18b8122912704342ea488b861e222c448c0e9068d223e8149034911b08c4102825a911710b4839488987e6312a443c22d1f8d21ee22087f090d704bc6de486786aa3c72288c511221921962818bb290bf0d7c43a4855977a0d461a88b3f15e20c1c30e829115290d460878b3f06a22ed44e088550a0614043b48bb317561d2432f849520ae28d45dc8263160a04042128b4886a32bc40878b3f10a60d443b4885486a30a541a889c116d605cc61248598cbe330a3cbc1c7197a1e5c6f048558c6a1874578485390a62b4c42990bd1651214e59f836515e121462998d409097140c487408d811a04e4694484789261e02420c1ab058920f64c98503167520de1318b048ae715cc5d8483181620b3403d8258905702cc0e6481186023a72407ca9311ae137c5444805879200c23fccf891b611fde5d4890d09be2e7a37fc365036a1bfc87147eb83e2017a3f2cf3f04a9017e1af805e8fbb168c3e6c25b04ae1f0606c807a8f7b183c44444ef85ea13ba2b9c503137d000e00185728943000c25047b7800631fa2b8c0030ae11eb60018f248f4b000c4dc479f800643ea3cdc003218d10a600184288f2f000c62f4219800608623c6c0031c991abe00186ae8f03000c7ed4071800601c23b0c00318a91d360018fa08e87000c63546b1800640b2356c003185113be00184ee8d57000c6dd463780063d8a25fc003097d181e0018d9c8bd3000c68944c38006130a2f0c0031b151756001901e8627000c189450780063f82282c003204510c600186b0885b000c7ea441b80063d521c7c00318e5071600181c48573) (ReplayFast.packedGroup 6 0x136c8494219903e0862031c61f00c515b67ba8535141e282430d90628a8b230402988d289371da43a487390a6a123e6208cc1077e106e0fa85368207106c69a849b091e040c1ed8b1b0c721da4371831f0bf63b240fa83e907b61d2439c8c411eea0efc504853780be16ac82f449b81522a1c24d80a91565126e24780a90c721dbc33d8769052a126c536853714d23aac4fd45378c721da43718a750a6e234c64088c08a6f1d9c376876f0cf643a475589fc893718e43b48739091e31041df903f0205123e05483c687830f0429b854a87bf26bc45b81b513b5040e08185931cfd0f160ab850311cd055e4c181b51151040e05486310206055c0e88e7f1bfa16342c388550c721da439c83c5091e0f6c1ef8cbc82af34d423e849b020618c442a80a90c721dcc366815707b60f7c58c8a1311d22b6c420898487bf18e43b986cd0ede19ec3b487490e723dd46608c41010607e450c8a0b118625343e38a0f03fe0f0433a8f110b5206ac1ef45438c721da437185350ff1055e31c87730d9a055c278ca5d14d227ec468884112c5055e31c87730d9a25e454388e502ae06ac1628a06891f18e43b486e3091d126e0548ab9020618e43b486e31a6a123e50b8f751ed9040e68580a90206123a1e2c3c51571123e31c87690e7211ae0e88dfd078e0f141ed83e912f6140c562441b8b1a39fa081cd0b015218e43b487390dc60f1c08183db07d23b744bd8c41077e14046288ac282070f1c2918f9d0c721dcc3668769052a1ce41bb8ca51cc6310438183bf0a0231445378a7d020629821efcc2d16fa0ab486c43d593ca25c21e3cacb15710f165c38c410b9225b21cdcab907b62b7c4768bb113110a2608882ed05110b9e7e3889e84f70a9415182e704f50a2610683df1f720a22167c94513ea2c8c5cc889916c50ade280899e851331641068255008201ec3eb80b1220502a605480fd8b6e03f462c81738222041e3098fc7062502a605485870f9d02a6054858d02e6041c17b905d212a1f8a083c1730152041c187862d04720d0c11c858d06f21bcc2e78ddd18e62b0412b4173821605ca0bac5030e0505ce054817306aa05d2133c26f094d05d678e82f70b1a337c63f417382e611f40544173821e05cc054858d02ea07448408e0c82eb11e4485401d815a075400e4173815216341f9863110aa05cc249862b0636348425386b90202043c86981d1003a15120b9c37707e6124c315884f09ce129c35c8ea90202434c681854482473ff412b40a9821602a4091862d061e08e41a3817301d20c3c3168239068e004c440810f073621e4144417382460c3c316823906860d1c7a081730256223c0158c7882e70b3c0ba412384ce048c40483bd06aa02a47fc82b70c661da414a8101021e27dc2808173078a2c1a0b9c173128d0f16848838387aa008a0b9ca5717ba2d9460e8789060e098c0b9835284cf02a41f982671812140c08789f6856f18c46f584a7056e2152100c4910cdd055e0d5878917b9048e05486310706055c23b88551bd629340878ff90c6a1da414a895d024614041008543183a424435283d503ea3fe431a8769052a2574280820102461d248488c1d113e34e411984251ea607ca0abc38301523fe431a87670dda1da414a810f02ad0e0e0548ff90c6a1da414a83f304ce3024281810f12b908065f98b7f160e2d346408a4082af055c281895c82af24cc5e48b89161e43a45a841238f3220fc3df880d1132209a054c10b0151041e187862d04720d0c1a381070de6051c12a41078c5a08e41878343212e0c3c316823906863d0409181070ec210b435783b51e861602054c0a90402055a144d073040a22043c68881061e18b411c834311161abc1fa887d08d63b520bac30f0c5a08e41a18f410de61cf41bc80e7016a03da0abc30f0c5a08e41a38157002603a40ba828907050e6e3228caf09361e021c1d07303ea2204187862d0472124c08783830cbe1d1c25383bf213a325c87c85010f8a0f24445438389261c3c2538645104a106a144c4e109ce24dc087865f0e8e22fa0bad07303c608e43168bb910b628d459f888b01ee098c39782510ad9055e187862d04720d0c1a38f410de61cf41bc80b501ce004c07bc30f0c5a08e41a381271d7210b2073d05b04a902a608580f70402157c054848e81bb19bc24884ba815318c442a8e110f4e055c40480a916462c6c35281f5021e3c244c783d52122140458440a98cbe0ef41aa86330ece1bb40548b63128a2f6c1838cbb06c630cc1cc839b13ea0ba406e8501017e10cc5fa40a986aa18cc3b7867b0ed21d2414a86d50cea05d44cc86a50a6a0f0c1e081f5021e3c2408882fd06261d8c8488b2d12c207dc0418263160a0d4c278842b01ce21fc05441758cbe2f4c49f8a4f16b6046418382630cfe0d4c1b18c33073227b416981750511055e70886330ee61b342e9815711e2286c57182db07060b1408781ab0e05055e31987730d9a1d9c37687690e920f1c1e289990d4a14d404183c3021e1ebc4848843166a055c5bb47af99020b144d281ab11f11e9e26d84e71249123e10080f71216123c386c35510121a9e1de84a70d7204041e48cec891f384431985d3091e2c8c1e2cb990ee61b343b386ed078a0f1a247c999077e043c628848e81ef042c07b820104cf18ac087849321ea129c08090d30996))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c1ef8cd503ea15944a3411f8332040c00880a7021e2be43198631023e080408c819d2086168a100c53905ae2a7a08fc74b023e1f7a0cec12f1b8106660818af90c6600440878dd9156d055e49c8bcf21d22d52053c0110147040c57c86330ed21b8c087878080672f544a090e916b900460818af90c661dbc36187690dc608a40088033014e055c0518ad314ba282c56e8ad51eea018c1918adb15c207d41eb815b8b2a1572051c03315e2040c008822900662be4319876f0d86029c0ad80a30b2a39fa051c503014623a44618f7511a1028e57c86330ed21dcc36687710cfa1dbc36186e3035616a41c382d3055a06747d88f3906461e440a1813d0bf607d4032819904aa0884100856707c60f843fd80a2840328547ba8b14833b11f4531415b82062be4319876f0d8608a40088033014e1da40ab87730d9a1b8c3b384f1033a14e47c4906515f218cc3b7867b159a3aac504415795f218cc3b8867d0ede1b0c3b486e315722c744768adf15f62bb479c81ab07c60c8c1cd81430bf6159c0fa82d300ca3eea053caf9129a258c4c08987131225fc0ad8f7507c614e44c285670ac616b42ca8a2307960ff2019c01102062be4319876f0d86055c100803307b629e4053850308fa29fa053ca7b1506018c5424033814e040c57c86330022055c100876f0d8600cc0e88e7f1bfa165414781af035624744878063126500ce0818af90c6608a4008815704020da4019847d0ede19ec162891310022452162c7730d9a1da43718f1b03560b14548436982ae08a4008810315f2080423e86330ede1b0c1b483c70a720b5c1efc8e300c623621e3c3db11c10da631987730d9a1dbc36187690dc63c6c0d5836906d60b143c48a9e86d728040318a0486d32ad41628a02866b0f6c543420187b62ae20abc01102ae0f6c4b3415782062be43198229002227d4100876f02ae0cd40e88e7f1bfa16544d383ed078e22f219ac10315f218cc00889f5040214e419a82d712d10cd60818af90c6600444fa8229040214e43b783ed05ae11f44ba42d78ed21b8c3b38f891e4108061ed897282af040c57c86330ece00444fa86ed0f31004610a8010822b30e43d88c3e8023040c00880a7022a31bc2818cbd0a021a2c2e48b00822b0d440e88981130e26144be81570d160f8c3978e0a814f0d4400880a702062be431987670e4e1da4100811519861ce462083bf18a22de208ac9ad022a26bc4d488ad09721a2c2e489aa8403004405381d10452040c57c86330ed21ce410082d707be37f216bcc410a060efc2808c51177e1f9c493420195f227b431987690e7231041df8c510c661d9c3768769052a0cd44cb4115938e279c25b85c90b01029e0e885c11bf90046114810300222c8c23e8af90c661dbc33d86c30c62168c1a8876102b6029c56e90b115c1029e57c86330ede1b0c33d87690e7231041e183c10e92020c66087730d9a14040ce90b115fa23bc58383e30b5212542198d7707fe04bc05381151b9d067650a88eb10822c7a0adc98b1302018c4c340118452040c100847d00210506465805311e900462918af90c661dbc33d86c306a20b5c0a08b970cfe00448588904802314e431987670e4e1bb43b7867b0ed21d2439c8cc11882020c1e083c3216220ec5ba8a2d0a020f8c08c8f3503ee056c25e84bb0b86067428684910021050657c86330ece1bb43b48295066a11ac0a086330ede19ec858894682832be431987690a020d443b986cd0ee219f43b7867b0e921ce40d585a9070e05041b583690b7e304c3b986cd0ede1b0c03182c5146d16fe6608083078242c451382d904fe2c147e28451166111ae57c86330ece1bb43b48295066a1dbc33d88f703561e2451c8eab17ad0b5e16b89b11c9626d216bcaf90c661dbc4f882d707db19ec36185bb00c61d544a942d78c661da414a895c840311f4114810315f218cc3b986cd06a208045cc8945113206ac51282c516c1080631987730d9a1d9c393876f0cf61da439c89b313e622ec3dc87bb13de27244f4895b058a0b5c78885331d760f8c08c90f1078207dc0fe81a5097616fc1004229845216c4177846b07da08442ca8a33054911ae0818af90c661da439c865b08d611f411447998f32150c45b89c5135e43a44cd479992d6259c45390e912c91d1e31987690dc61e0232dc229041a0d6c081901305de19cc2d8907f054912de4ee89c7117212e44e843dd8b620834177835b054a196c1bb843d00150f1e4da81b513c108a61ee87470422040c57c86330ee219f43b387270ede1b0c1e387990f4e14e42b28aef15c229a44c58afd11de202c1f18f350b523cec0d58f39096e170c1b885c5027a1e441148cd88f4f299c79d8ac88f331e641ed8aba8f330844319876f0d8615941ed8ab68acb14e43a585bb0fbe09842b282d30536088483f43dd8e8e0c4e108881f06b608641e683dd06260caa10cc101022208623c0cf1b15711d8658c8b15162e018c57b43df87be3b646538b848e8f040c3188a308e5f0efc36ac3fd076a129a33fcb9100c62dc2337c9e912762e3c44c8b568c3f3ccc4dd44c3817a130a2e9c595181d173629e8c2883870d5c0e145858c3643fa048c0c301210cde2c285cc81e70cdc07945cf80ae4362053c059014d16ae02a8c70898702dc261450b832e142a0c7c2d321810336066818e8b03) (ReplayFast.packedGroup 6 0x1b0c3b486e301ba01ac5328985100623a457b8b15035616a43c881df070e050c191813d055a00dc08b901480d7037405180330022100c0818af90c661dcc36687690e723304620803f077e129c73f8499022626f42cf8043009213c46ad8d911eea201c04a806a81bb028c019801102062be4319876f0cf61da43718767023603742b68e7f14ce27ec2cf880114d1046e57c8a65162a32147c49065158d03760818af9093618ca051c03302062be431987690e722b7c56d8c41077e028c087897d18a2140456b40a394ba3cec55f40338022029c019810f0146046c0818af90c66080406e811f15023acc597411f8a862a1a08dc0a316e62ebc48140a38066040c57c86330ed20a54051811b023e043c1b485390ed20a5416b8baf0a89047e029810f07bd014e51b80531689046e051811b006600440818af9021e0f3c08f86330ed21d2439c81990a720b5c19a88df155606d43c441998c661da43a487390452330429a841a823f0f3c31987690e921ce40ce853905ae0cd454d40a3814600ca08dc477002100ce0088033014f166c73f40338022040c57c80330236029c08f81991e6622520ccc6330ed21ce462083bf198200fc3a480830ede1b0c0ef819b08061dc433e812f18a2392c0cc81a10a0223ea0ccc8ad136a04640d2411f935214047998b6c814f047c08180110066046c57c8199014e18cc3b7867b025e069c28087e71e6624a20d3c959116e200408c89eb034b167c6ea41998c661dbc33d819908f20e6a0ccc6330ed21ce462083bf0a72129c24590c5027d055e4b58501152d04fe39c8c41077e31440ab412d9e362a6a08fc103002200cc08d811f15f218cc3b8867d020204b40cc81a5034e26bc47f81191986083418d83dd1b562e443a587df03b604fa0d3c40315f218cc3b487490e7233046208083007e06c40d388ad0a0623f20d3c6330ede1b0c0ef819b0ee219f40d381a182321e2409f81a1035240520d3c119135a1e2409f81b3034e40520d8c73918820efc29c8af907ba129c24590c51c962cca0d2c9a9034a140c5b741a587ba392c5ba4199841a0d6c57c86330ede1b0c0cd87730d9a1da414a819903be029c0d285b71a9623d20d2c101025a18cc3b8867d0232100c6d58789027e06ac0d281b1006e1ecc80a40a795f2029a0efc5390b860f942b140a78c661da439c8cc1188200fc1df8749010614e420184a718a2122c862867106160c2405388f30a0222aa0cccaf90c6606643b4419b8a72171411241998a721ce457c8bd318820efc2538c51091643140abcb410a02265208fc9bd0021046e33780330a66040c57c86330ed21a2c1df84a718a2122c86282b71695029e31987710cfa1d9c39381190f1212ec09f81b1074a16aa019c10317b200cc5d789008067040c57c86330ed21d9c376803317b2055c39c8af90a6a31041df84a70916431447b87e7133900ce0198b94802300440818af90c661dbc33d86c3014e046c5698aeb15da0d4408f8a0d10023d64577411f84223d642b28aee8237029c008810315f218cc3b786c3078e047c0cc811b03362b5403183e304462b820cdc10315f218cc3b786c30022029c1e3811f0332046c0cd867b05c60f8c11180a7023e066429c810315f218cc3b786c30cf600441e3811b03360b8c1f1856721e2171416c87690dc6077c11386c90df23dbc2e180631432202c16242e3941e20047ac8afc85b3297c03183e314d2088e2d6859507960ff473b419b95f208447ac85651649046e57c86330236066c1118a0b1eea2b6a111c53915f218cc3b786c304460f8c2b387690dc61d9c87885c30b8a077c11386c91ede1be42b6880314260b1687883e30c661d9c39387690dc63e248318f31097633641b882d90cf1088e57b8f75141d066e29c876f0d861da439c8a5f0fb61f6453289fb07c643c466083c103ee07f42b385c514b6089c362866509220c343b1411b8a722be4319876f0d861da43a4873904461774162819b02362b8a0cdc3bf1fda310482c8af6823709f429c87670e4e1dbc36187690dc63e243b19065060a0c0c1b583e321e23cc42b384bb0b8a066c11386c90e2e3bd437c86dd02360dc433c8cc503620b8a1b5c7490e722bdc19ac41b19810b163a48739091e2992111c48f0ec106660538b22823f029c0818b20814f0044053810f023e0f6c53c411f8206004408f80a7021e2be431982c503320d447ac85390ede19ec16b89ff10022a420cccaf90e8d029e00880a7021e0cd206ec53905ae29ea053c01101ba3d641e380a7033214e408f810315f218cc11182d70ede1b0c0318aba844714e457c86330ede0b5c33d86c3153e20041b540dd878e029c0cc8539023e040c57c86330ece1bb43b786c30ed21b8c1f083e321e2159c2e185c500b2088c06e8f1b11be43a453840dd8c661d9c39387690e920a5439c8c4101060f042a1854507861e2408c81a5036203721f0c769052a1b8c1ef8a371536014c51043df8a8629b21e3c10f00210e6e51b880117a10da631987670dda1da414a819d0452150c2a290e914e508a61ed8ab0823f047c1148010858b37645474229a0860d42100c3db1505047e008810315f218cc3b48739014e043c08f82ef1eb237641008baf11c9080654d88351981067654e8543179d047e0818af90c661da43b786c30022029c08786e30332)) (q (ReplayFast.packedGroup 6 0x42c1998427015d0ade11c82e283c308a414484a703c219dc1de41e18cbe129c302863f0c1e182c19381010222042c44781e1045a0b6441c833310b641440d882b68667168c12282e28453042c1aa82290cba0ccc010866d0ebd0cce11485890b3a0cca132ca3100430994010428982160a22132c90b04c904e671881391b590cce68482cc85e3331c17843139c1e36041418e248617395472984071aa10c2642588ae860702c40e742e3861e18b45cf42d9903a3bbc85f42d7975634c45d942cf8efe2eea162c14907310af668d8d6a856f1e7426e8868856b044403d426584ca138c26a892284cb24d426e8bca84533ea40d0c3550d4d06560d088cb127223d40ca8f9e844f248c5e581ad1395089608c8b108447168c7434219992a38241d0420b817a0df2100cfff1e11077e31781250a21076e40d84df0f0d06ce3568505192106c6424878f09b61e2a0d4cbb509ce24fa0d3c7f1087221da0d2c8250f69068649e80631271055e63486af0d6105062c5805f057a1df208fcb051f8a0e9c228870a80a709941b3401180a62c8c0ab80110216014c58d805302821fc41df811e833711fc05041419c22014c00881050c6a323c3b48767077e1ce46288103165a0c04535411b8f6230e407d81090d59014e08d80531d4e2ae2029c1411ef600440a080530216066c30e86350ed21b8c3ae87f1077e132c78d8c8f07a9067604480850545066e30e86350ed21b8c3f883bf1e36323c62241998eba132c3f840838106169c58282b50b95050608d814102af04b400841418022055c08281411d4e2a6c4b884db0a020d447998aa482830044082861d0c6a1da439c8767191e3a9c08183bf060e31440a0415782ae004430e86350ed21b8c4cc8f1b077e3144082877882af3a9c55941438e9214da0a0c9650a0229ba09fc7b120da28ac611412d8b661ec41eb8c231f4628aa08dc10b0021040e29a854b1f0a17fa04ac53518f5014e082801180a62514081801109ce014c5dc87f1077e0fcc65080948207004426f8bdb00a7014c47881030022139c029811b0eba2bc208dc4e709be260457285011e662bca081c01100a6137c27384e5020604b47bd811a825b2bd46508ae682070044087805309ce040c3f883bf023e1d74574411f99fe29aa081c4df09ce1394081811b88ee2b92081cb0b15ea2b9c1f987f11fca2c3206ec1f51b4d014e008805301ba046c7bd811f042a040a08fc61d0c6a1da437183d3094e03bc24b813f0f6204b208dc0dd00a60044087814308ee3dec081c103022f3d340fa85588207236426d88d681bb014c06e861d020618d43b48739052a045c24984a7077e31040a0411780a61874008811b0332055c08b811e83330044029811b0c3a11dc0cd413f9e663c6c46d411b8206014c06e810f0235047e488891e8237187431a8769052a3a9c2a2410380a623fc02980dd118a187479188d5021e22b464783bf0a02314447d405380a63dec008810302362a4c00884df09ca014c081811b08ee047a096c20b0229047e7bd8b428207014c00884e709be040c6508b6a820718745b483d318a22db431a87690dc63c6c53d810f0a0226a2029c01109ce014c3ae835080a7004430e81990c6a1da426f80dd02060a5402941038022040c087861d033218d43b4811b09be04fa06ec11f0626037208bc631191e0efc2808c510fee136c48d40dd825a045c49f812d0c3a03746478307077e140462888f2822f04b408b861d116e037418388aa833724b464783bf18a2066c2818950833722d426b88b0825b0044273811f0336046c0ce812d167d067600884e706a21d740ce801109be2f4c0cd80110236137c30e8c8f077e14046288b40833b066c008811b09be045c3ae89948337047c18981998022139c1a8875d0022137c30e8b7101ba0c1c595412d87a6086208fc117002204b430e86350ed21ce475389bd11ae136c46c87f11ef6047a0abc8b109b622ba096c01109ce137c08b861d0c6218d43b486e3025a3dec1e88f1b101d04b630e86350ed21b8c39c812d0fe20efc6208f1b137a2a32096c61d0c6a1da4371812d191e0efc6288f1b02ad045e08781170c3a18d43b486e31e3623920a1c61d0c6a1da439c8ea711ba2a64270849311ae129c1e9811f877e310446f411b8c3a18d43b386ed060e0d9419981371849045e82181038022139c318810308ee2152081c4e50c3a18d43b486e30e72040c24984a7077e3c6c6208aaa8207187431a87690dc63c6c54c40dd8c6a1da429a8c8f1f0a1d8a053caad12e9028e08680ff0f621ab2035d0ed0b1500460358b2300223dec31c87690e721fc41df8c411949025660b868b182101ae03582cf021e18743a3806b80d63dec008406b812a004475787690e72043c03587f1077e31043ae80a280d7004404a810f00d614ea051c4cb21390256008861d0c661da4371809500d7187431987690e7201aa04acf1b156501ae7e68c4080672d1c2038d5e802300440538033164600cc008809500d60f3c628857a80d7025403580a300660044081847715f218cc3b7867b19ba03741f8880108f2268206ec35b04fa2be431987690e723104660803f08061dcc36687710cfa1dbc1e285b7070e0e1416982ad0d8e16ec67e814308f223ba04ac10f00d7028c01980110806040c57c86330ee61b343b8867d0ede) (ReplayFast.packedGroup 6 0x42c05490d70ba20c3c85d85a30fba37c411886990706393c19d81ad105201da08ac30f02161d7c0808329206a04541188200806739dc0198e6e84af090c137807a83b702b403d4185803a2d1c14440fd83b61f32054c0fd01510526018878d01d21332054c2150152007418781850342095c0a48027005202dc2a388a119210526085810f08f218bc2d7830f022204045a390a9051200bc1e4820108921dec66b84270be209140a48342851300c4216823103b62232137c73d0685095e0c2847904ae11f4085890a84af061423e8185003a043c23c832d0342042c0e88257010e00540128085015a209403d812b0349095e1878101168e01dc11890350c060814114cbfd0511080608881010705076e2f8825483630b442f941a58a3630ea0c2c0a9003a0c3c0c286310216069410281b10052022c2a38201192106c610281010c5e0c3c3f8822904021d0a0d2c49302220c3c0d0877b0c96324425383b10a8e08c40d287dd04ae107c12a41858216061400e830f034206c41378087011200940ed90970e3209141a6426f86aa06c60c281a102160074318830f02220404146826f0362425c09590b31e5d0a3611881a5206a1f7412a82570c0a3ef2137c631003a0614087810b022204043bd835d0c9e0684146826f0b46242c3ee80f7046a097c17d8fe302a50d7624a8c511692178411883cf0fb906967fe86f31c7e07ca0c2c0a906d60d940fa810f06ba04041948185034a0dc43f8435d8f560d7484e436586d608140fa801d021e0c3c1b486170c661da43a4835d06c90dae087863106d61c3c23b8a308707192c32883670a8e00c430a84a520a90dae00e810b02020444087830f0c622094848889f04621f743ae90350c0607cc7b5871886d312545bd83bb1a6d0d9e32883c9077242aa1b2cc0d18262d6c5278f9f182106160c2835d8c661a943b4873918ba305a0c2c5f703090d6e3ae892c866b06d40d589e28657004471d43258a06263a173c49305cd041e4838107136d01de44f83c90519007603b872500ee11f40d0801d06ba0c9421c8d3906550c9600e835b06ba044432890a9086e11220cac7f1004101de03b83cf032901de0ca801d0c9e20641b481a1032a00741ad832506520d9c2c981a10222040403b828d822218da0cac1a106ee0d940ca885306690656146836b06ca0e0c31e81a1003a0d6c4318fed077e0ddc08580f7025e0eb40b98195070e0ef20cac19512750ef66208d0f12810eb65af886f1d520e6e1f184dd1ce50e0e1b5801d0c9e31221b5c36506d306841bb838286cf00444514365803a0a3413381a101ee004471d837706ca042c097817312910cd62e8839a851b0074194828c8613074c704428d86d60da400e81a106ee0d7408581d1025e2d1c19a8d4506120d9c14684391a710a360e88d4502d2146c6b8844305190d9e0e8812f06ee35141db9047186e1cb41b34335866a3aa21b5c369034200741bb864f022a1a6c00885d11c7606b21b4c01d0c9e436c1b481a1003a0ddc1ae810b004204bc73181d106ee1c0c71d886f1d523fa40718e7f04a6140c80c8ad886d3068400e864f21b60d9600883250c962114088810111461aba1a8ce7f1c0204dc6e042b59a7e0dac6fc42678cae436a00ec10f003908365a98b8d06ca2c4a0d6c5a30fa50076085801c82e72e947314107835a06ac5c5401d803a11dc083401d820e0ad40b981a1040a084c18d801d041909365f684ff17fd083644f822d21bd05ce0d082b502e60944109820506ee083411684951cce204c4cb420d83420ddc08382b5041a07440b98251049a322c1028267010e399c3818f171026363441382db102905ce15a8213040a06840b98350851b37b47028d671b8e0a346cc432b802225ba15ac1071f920caa0b9c37706d1041e0b982b500de02b4083820506a10e6e1678e68870f1ce43ab8909119e3aac4a3417382e6068405681cd06ee2094655808701c63aa43c3878319721e4a0cac91f032a24f21c1c5d1002238ec86b8e6886e30f241c1436b880e37ea1b4c825195607441b48d45102620ba1b4c79509fe1e4a083c107065505ce1aa817286cf35c46b38e8d080e3a420b9c17306550d56102821306a3221c44f428d806a05c42b4828c866b074409780e2864f42443d1803085e3435c74241a182160682100c20100150ace6198fcf0e9d093e28d82f084031744003824f049a109a0d0c70d066a0adc1008327015e0f3c79781a10c0a182c3078497016e223c159824508450cd63ae80ae8667118c27c42f1843239f2162c4ff180d04d66af8e01026a370210ccc0b17f214245ef40af815e03de0858b4681730b3c6cb8a34815f043c1aa80f70cbe02bc16280af06aa1834195824f084d02be07b865f015e0d5405c40f7811e02bc64e870d21760d5483580f70e1a0d5483085a320e60814057830f110232441dd8547079242b413c82190a2e274c2e885a481ef1c3483980af01ee022c69c82f08623435c74342f1815225ba171c5d1059e3a1a16ccf0b1ff600b477442bd857a4142144c27703e502be08580af056a02b40d0422981160eb444f4201a0e61c320f0c2f10df502be14480af20e63c2433b8311113e0f2410080af815e219c17b83550452052461840af851202bc33b81a0815f078411480af0aa2154c2138a1c815f0784114865f18c6))) (q (q (ReplayFast.packedGroup 6 0x6340dd404b8b46097c09a804b0f42233a065c09101a2072c796838d01963fac1c585a30cbe1d7a065cc7701a20dcc048865f071a3cb41c5823108e23adc06540d18122197c068816d05d2057c29740d1877a31dc0488f2d01a205ee174850681a3197c59c889b01a20d0412a812b0056005c10f40d1846208d405f84750197168c1e5825e818f112c1ff85d91cee11547434005867e0012048cf2d06fe0084063816f06b203440488a310abe18b411c8383019605ec020810d00f60fac17a82510e3905ee6fe81a51c62356c0bd80c905da3e542778e470896287a0d2c18d031636f48428de282f70cb400986fc819738c41b9837f065a0e3472b82ab04561c5c36e80cb00823f0438e40cb9c62395c1558d5b04aa032c170827d1782012c709409186e60d640b7837f0cba0bdc61790e51cae02fc0488d5b00823f046c88e2120721c4c7b582a91c8d02462258e570cba17741bf80911c8e3ebc7b54091819601540b7832d0102075c1548a3f1c621b6c36c85c70cce1b3c6de8091032636440bd8de281a30ef478e8a30818f3cb4010837f065a03440208d91018e0dcc6698dfd018a06942af862d04720e0c71881cf04fa0bb472b82ab0771073e1bf832d04ea391c0ee87170dba41e41b78e56834b00842388a30818f00840208d91077a28c42ee82f71cae031c0d240d19e5a00846ad80d11462177417b8e57019606941b98470834b395c1bf832d1cc605b415683031df642d41728e7d0db21bdc15d85db1d0103463168383077a0dcc69182391c620dfc196842f0e2e1b7406883d5002630dc08990ef00920692068ccb7039e034472b90791b2108b624a8326843708b410d84a6845b16d42a082090ab5086e307821b045910ce2198c9a87df312c1f7879e876331841d844638f3e08b462a43b598ce420c1fe83b509ed088e319876f0cf642c210bc433116500ee2c3853d1f1608e4800846900760ba42eb403b847214f431685871f1643cc814900108d2088c10b83ab0aaa00ec85c43cd866e156462f8c2285cf125462886b9079a1414173426d9fe602dc05a808b010e1a6c323826d13bd10ce2498aa30f6d00160028f1302550c9e19383da885b193432883a0884f037c673442386e610c220fc4950c8a2a8c1f6441b8c1e184c44743f3a10a0f6a1f8c6b906490fb619b889287d71ef4316838304720f9425383d5206a00c41d587c887ab0c5c07483d487cb005c35c861320690f8651a81fb15290f761ee90b087bf1a54354844887bb1b4403141ad835a306a1edc49506650f5611c8f188797013410f43c78a0613fc26b89c2878b0c5485043c38112021415040718472407484b8070877b08e431690dd201204aa1dccf0105c10ec61bc90b2875b022428a438380560c541189034864b2ea431b42b3802203d600e81110566027c2db80f5038e321c1f540f582220acc19287690e720e0c1df8c410b6e027c55c80f50afd0e0e088903f05650d962208c5285670d94159811086e3036c03d436586ca0c941df87690e7231041c18ab886cb31441b883651d4e3ad2192c6390c6a187419243878c02194a1b2c365155d0dc61b88a6a864b2c4c27084d715e21d7457f415581da0c62088c011003a04440aa861d064905560888155075a14d431a87690dc63e243b182ff064b0c94589411182aa0e1c2db835702221de45968d490c3a309c87c4387870e0eb60aa8c75191e0efc628877882ab0eb42db89f516c62fac1ab83eb02223d3c0aa8bf4875b2ae41c3cf751d4e286a1c1cf7514a90dc67ba8a1a86d7197c75b436986d213fc280895686d328f4281895486cf0d2c1b043659eea292a0dec59303790d7617b858d03790d56016849e866f125c7e343318aea165a194c6451e16002c160860d1a3a18041be9011068d0c9e7be905285870b0c4184197803a1cd203fc19700fd0a3e1bf828e85f7178425042e798561852168cbc717450ade5ed84db17710a36459821485130a2426f84db12310a264c9892484d702f41bc422984720cda109c4950425088e2c381bc842b43d42498d87125e044a109d09f0665081610d8c6a800f0bb400340d981b20a92100c65f0a4214ba0ecc5b5054906861358774830b21bc42983e316bd04560ec85fd0cd5044632f876c812f025c71c4101875e01da07ec61503e608b207cc0f91c3e133203bceed1045008e1988be0803b00741878023047201dc31583430342425c011830f034218ac11c83431e323d040938111108d01de085801d056e008e00e830f00ee03f43138f2b10c61a6c3ae84930202193c7e38fa9004503f6087801d00ee18a418790bb0c7a04040859035046208043bd82450c8103de5f2850309fe275203bc10f00ed02a61f1891680ef01dc05480f71146007407e877b040a0b9a07ec1110202042c00e862f042a42ec23c830f0c9608041b38027030903de03b80f7040a084c080832901fa1914618832681fb01dc23c847d021602a4010824e81ef007485d807708f20c3c19681a10ef60444085864f0c96045430180f7045203f419f822308f205a423e90a903a200840d24229846208a20d6ce19177901de03b8205035a088e8488825113d06b605481ad044509be69286528447085405490d70ba2088a03bc21502220404085801d06ba02a40b48077035b11dc4b74077803a1dec10a81110202) (ReplayFast.packedGroup 6 0x37cc0908e2b094e314420283a5092613a40748e3308da1462090c0f91be638c400984430872360471783a9024205146a68409026e13a425490471c6505160a38268826f102409b4121887238bc2218d8101f237cc71880031b5a12cc0908e3501e210243478d4c81e336b400980fb020a053412882531c1e389c62386911f361b4c078412189660ea400984e90e2238cc2758ec681f338c400980f908860f3c21c8d811c5e048463b81451a9a36b409cc409096604de0a8908a824338c400982691a9a102448c40f99c62004c71584a718a2124c15f90f719a238cc6eb8dad09621c544a740e98e8a38b42028ba7095e3b8c71940cd81f21a0a009c003196604cc0098df3019a353409c8cd1080218bc09b80e903aa339c24984c3024103a665980131be603346a6813919a204dc001813301d205940c1887b1da505960e680af132104de0098df3019a353409c875d19a104868358e08819b04cc5a384211c6901f608980ef094d007e00f804080270334099807d1a9a000c021807b079e04cc3f8801280b3129c3f880591f6d03e634f817681e730dc6eb40cd9c6204dc6d640ad882238d2055c1691bad000e06a80db1b0235340558775000638dc06d8d4d015a033471840f182ca375a066c40b081238ac71a856b1c5902b634186670156000c71b80db1a9a03546c080e1015a389a060c5291bad02b66368c4704fa0a0470782c91c4902ae06d8d4d01be37cc03ec13b1c61000e71880031c56038471382af01b6353402a80d51b0200d403e80df1be6030420590a50d0202ac719845703221b3a055c0c101b603546c080df1be6000c7158d4d006a102c85286830cce02ac3bb8dd681571a0c333868101c2389c15780db1a9a015406a8d81006a01f406f8df3018202ac367818d1b5a03c4049816f02c902ae05880ad08a238bc27a85071dfd000e0708e27055e036c6a6805501aa360401a807d01be37cc0608cb3015638b422a8e310812429434086830d121ad406686cf0cce1b7c7148191031606347198dd71b5a000c7078121050a068a001c0f1015a000c25484c709820f9c1d187ac800703c4056875301e60cf43a183af03ce000a055d08d081e02cc1d58ef901c2389c15780db1a9a03546c0803500fa037c6f98e31027602ac2628dad01f2114411ac4391c5d03e60c680c11ebd02ae06d8d4d01be37cc718813b0952038471382af00aa03546c0807d018238cc292845703221cec055816f02e213ac07c8dd6845b0a1c37286d684571c1c293806c833f3e4437086f106020d7c02f858b04c20b4c1a98d8f029e067c43a41e38a0a0d22003c5b50c161804304860d0c96342c2e982110aae17440f18007001610fc1528253011d001e0038f40844f197487541e38ab6192430a41dd8c422c9a05cc0b91899076e22e80be83af100c1db41cf80320a4a0e5c0310a0a3fba0ddc591206106de2cc839e834b00540ed415f83060d82091ca951ee62cfa083c6350c322eda07bc2b30c5a0acc2a485af01ee041c82a879a820f04141e783bf0a920acc07b85310f3611f44278d1481ef16bc2c68107047208f407b90010af20f3c1ec83c908d21ef408281230d620de43a04123803a02b423e87e100f6428c12c41078cba33d475f40f78b1a129c23c87bc81a335646ae84f31a75032e3f982bc818f3e4c35a84b508a632c421d40b992621d92054cd8707f9019e48c894307c62492002c005002e019c3168edf07060084127805907aa1ae405484a680cf001400b8067004209941278059065a1ae41f9834106f21cf4175807b03aa1bf2033c0050c520e0c31483e507da019a054c3f305f63c7c1a040679b0e044c2828890800b0014118801707da242c79e4005800a3c3c00b8021049e08e41188021076a39cc1f6802103a237f40838227066a02a41474005800a08e41328d2b047209943148235002e092c12482450b16361c1fe80b9208e004c03380490a0a0de41a240678026162c0e885b704fa0a943d48cb521660ccc0338ce905ae074484082b480cf35c46ae8d931bb6019a05cc2650c520f6425280c70225001611c82651a5602e400b8239000a0ec205cc23107da02e2063c3171e2902e611a823104ea08e42d186290492092c00b8d8707fa151c2e886150a0a0f6402480b9061608b45bc80f705b60da2048c1e30245005e1e6801681030bb45ac407398ca0c8a01bc073003d005e01b801705d210c202cc605083500de01b8423002d012e2e8851b04320bc201bc16d006e33441a04037802e08d42184017806e08e4025805905ea094c03d8017003604ac8338f8080b3012c01b80910472004c78c874f20b60c5c0378112809700dc048865f0096034402c83890531016632f8c5b0c5a0e0c11c83cb04a9012e63b80d1071a00dc31683830472024412a83cb07160daa01bc0d101223cb4065804b006e0bd482d4037809600dc1b9815f0b46036c7f5404b806e0dcc196804b05ee13bc2d1844b1c6a096c6af8e0100b20a2c0648e49010210bc15887171f8606340c58dc1210a379a025c25d02be168a01bc65f18b60dcc1bf85c70d3200dc02082470496090c02582f91371012e6ca8e011c92031c72c8dc11c460aa402b818d036d00de32f8c5b0d32171c11883730a4600dc025815f890e26e201bc37f049209047008d5f1b8204d471180c9006e)) (q (ReplayFast.packedGroup 6 0x35f451a8a3b07ba2952074c7f508820e4205acc770cb2190c12980510bba3cb40b6820b0eb61222046c82117fd014602880f1168d014602887970cb21a6c43680a51fda018c18d863f0c0a3cb405a804f025e044c0758e7300ce038c6de8de3023214ac21c84f91cfa39e42798bc280a31e5c052831b0cb218fc321808d00a2094405a811319b600ac6d140b58cb21a6c79681c91b05023607886590c7e181432180a520ea1e5c34d886d1e5a03a435c8cdb016a023413480e3020502363cb831b0226009463b80fd0ce60924081808d1476137451a410391f2233c49f8811128903f60bd825480c719643218599001e3cb458d8533014a0efc32c854b0e6e1acc34d8aff10662bc40318b22814b1964624400f8cb218fc30284a701e60efc05286590c8621b47968599181a03f40078c4114a103f639f86cb199207ec78d8a1481e7196431f8601017503c632c863f0c0a129c3cb869b039211bc21c8d39040103a632c869b1e5a1d4a052c01d10da2ada039c64f0ca2192c760835703a214ac0a94061803a2aea01fc073007e041423b828880ab07d40a1403f80aa03a403980a509b600fc23b89c0807f14045fa85010c3618d43b487490e72136c26f8c8f198200fc08f82611256044426d810b01e211dc0308a8a81e3186c64783bf021218d43b48739198207d4253860f0c1618143b3810305fa16dc82a8a89046203f2052c0e9139a14045e1405581d2427402a801d014903a679982b71e6603a41448c5102160efc67f8d19191d03a67998c5107ae2ed426d8bd280e703a403984e109ae0f1c7998ba680e703a438786310c8a209462883bf1e660084168810b155e3a9c7528cff01e2156417381f50c2e01ca078cf61176903b67c88b5281d3041448640e5803a2aba066ccc11571032601580251511012617f872b1e35007e024801e818f3bac3ab8eaa800b18a431890871a56166400286470c7d02961eb80a50ab103161e9821a812f0d7c04b40c18f620f3205bc3b308c23dc43824045808a095a019c403006502d6024819a8103191c10b40078c8e001a01dcbb515e2433c040803b016a2eec18d8bb9018a02dc06040c58422342c08d8bb7051a0a2430c82228187085400b403b816a2eec18d90430076030c7c58ce30b7207d45b58a350246430c3aa40c3816a2eec083876f0cf62dac7558a3481830c6c31a810710b6186c2c38f8b047214f46718ba70f7a43cc81082070d56129a05bc7690dc63e4459f408190ae0f3201dc0811776216c59f8a35177200ec131874b176d02d623e8f0f1eb20f5c2c1815b03ea15cc08387690dc63dcc41e40ad89260fc202cc59b00b102ae1128bca814b013403e40a39d2a37246b48d9b1d2604e474c40a1816a02dc2ed4093866e121203fc4fd1b0d01a656882a080bb00745344059814633ba02ac3d70b66042419b813f1d8a028477390aa807b00bc00d821e807310447f6403586960762009c61903b9000e71d8df68003000c71680010241003600e8112800700047158e31006a03a42918013080a129c07780031b5a12cc84787290d6a3e4c063906f0da638cc0608e2e8007000425380ef0fe238ac7188405002633446f9812b028e353401c80c9019a01a2000ce31006a03a42918013000238b42218d81087238bc001800d1a9a422c09b8687095e1a84719852b1be6353c079400d8006000471684391c5e113401a84431b0238c40748523002610740a28c771b5a37cc25980c5001a2e9c0b888770155000e0008e2d0886360471884030812353471a814504d231dc6d684b301e1000601e8d4d08260eac027800300f6051c01a80e90886360463b8df30002042c659821d0ed611041b38ed0807b110c6c0803d0756013c0098cb300ca4234765862b094a308c0d0827d032e096c189856f011207bc018403d875602b407780ed196638d422d8708806b00f471580351b0206046f9817d1bae062c074816f0a46004c02a8d4d007203240dc86bb0d0a01a42058e3080ab00d46c0817d1bae061c024816f01d2000c7188055082e01ec0a38dad01ca148c659843d088a38bc7688e3309e612c4227850a80ab38c401e8e2b006a36040be8dd7030e01240748003196638b4202843d08ee1114717807b1da2051c71984fb09a212bc02e403d806a110c6c0403580fe375c0bf80551be601646a6803d1c5603a4718816f006a030c659844101263b443498e330d42106203fc0551be601646a68035018603a40b7852300261d446a7405580b2353401e8e2b02de03a40bc8dd7014a36b466884a90bce070406180550a46004c29584391c6638c4717813700fe13cc71682a70f26116c0e240a58026064c2958e331c62351c3518f83014a13cc11a400d831a36bc259800d0d6d016601e8e2b020a09a201ec0e9007a030c0628d4d1be611dc63b403d9c620efc0b78cb3029a36b401e8d4d028e016201ec03d0026102c08e414d807a05bc07485230026054425484b3096238b4719815d02f205320aec467007a05bc6eb819301ca024c346816110e605720a8c03d02de31f40b780e90a46004c77a86a10da636bc6eb81791be505366f987511b5d047684580c30e35003635a8f9307ce003408e40e9800603a4716845b02420f3c76584890b1a38d2090c337094e124c20a8e3481f30864159824c81d30cdc718801301f2) (ReplayFast.packedGroup 6 0x41400384930c4e434c1d580ff001e043c1a5810d008e195c84c80490f5a1faa010c105000e124c043903d021a03fc0be81790042189c3f884cf190e0eac02380310f5a193404e4021821e03fc0868087020a1d740038493004218ac35780250f82023c422831903ca0502012c34b000e05f40bc8021004a00441bb802d1c7633aa016c087021a03fc357862b021e05f40038493108a0c640f28aa6804b05b4216806880431fc4010817902fa0414003903d0eba321c0128ecb069613446d485b71da10096010817902fa0414003903d010e1d741a580250b9a00d41048204804b174481e85a306a200940b680110621009656882a1085a00444a4402185de16c40be834b054a03fc1508021000e009432a81f5021e053c0088261010900967a38ec08043412c7a2400d9f960a92001c3770005001e3ae806300be001c04480210c5e124c006802d004a010c03b8101103a089c2d180328087191c62d8fc1011d0096016800d00c6017c00380210c5e124c0128c911dda04041dd905e806700cc046402d801a00741464025808a023a006c05f041e0084016800d004a010c3f8400d805a0d2c75b85b70042018c42383c30bda3ea42968ca3001900b602f8063009a02b405a8029005a023c1288243097d02d6304862f017640dc6418339016a023a05dc0b31926023a05ac2510af902b624983f507ee129c03180ad034a023a056c01d206e1914056851d00be01343178203029102b602f804d00c6141c03882c1058e1d62031c0210696312c38f84670eba22cc03186490c8a0ca428e83c30ae2141a031cc4b0926429c7e8405f80be04943ae85b70fe20f64031405f8eba16dc87a805f0fe2018e1a5819d004218bc24984cf113a0eac2339031008619141949037053a0b1c283851c8087124c64881570f36010a02fc34b033a00843178493024e1fc40278063011e0ebc01881f100be0074038409d83e22cda003c3d121ea008424980071eae324429f834b0b6a08440ce83550365022600780210c5e124c04481250d3609b41a386471e7e1eda044c4930d721fc4317801d00e2022432283c9013e3ba43908c868113008431787f1075e324424986b90696007403880ff001e218c34d80491f3219340f381f103da078c379829c80e3010c0894021861e0c5418b8071004216dc82a809d09fa00c408983b320bd0086625807100420c5c18a830f0c2216dc82a809d0062044c24e885f086a0222042cb6717de2af2038c0ad062a0c5c0388085100901c60568021062e0c3c05a81a71952044c42c8ce100e20a3205ac315061e0c5c1a584930eba16dc04987b104f63ea443883c2815b0c5404e4021862a008404ec34b0b6e0274026827a804318341a580211d6d02362d182e2804314b4326834b004214141e183950119008618a830f005201fc326860d00420e4c18a8029015a1974317834b09260604150877d017a3822010c31500521edc326834b03a206040ea90d501620082046cfb5215d022618b8f4480c7010406c807a809300c47cc811280870f3c021404786963ada021c0c9003a0f5410a40379caa39841c08dfa8043440c150401f810a0224043834d0f421f2a009c247003e092c32e8243001e004c01081c703c20e6434c8037010a35fc73f87d50fa213943c24037859611c2010c013003e19741cc8cd30042120c0d2402181ae0b2c4dc8cd2802709a400f8243002641cc1ac838b094e3c14859401f8496197412180131b420e8459d845f06ba40cc7ec401380860074009835904d201f2009c247011a10b400e824300260a9404f801e8027090c2ac808d048e007412183a10cbe02d400980f5006e328c121802100860c940f4835b204d00860208020806f007c01b855900432eb482040138486091c00e808d02da0e8405a865f1ae6010c007801300fa073c00f84a5008e43246ba9041006e0082009c08d048e0074651822102da0d8c1d0864700c6003c55e8b270092004c0528c1b0f36211205ac00f14b2156407a8a4e811b010c123824301ae31dc05a80ef092e0234018822f08da02fa05acf2f18ed02962c28bde811b350c1d6837480c700740f5815480a319b423284b30cc5003e32c86430b3a0074419800f00a2196434d8aa1152a018c1ee8ab880c70074052808d00a2003c43686590d363cb453488e50232018c1f184dd014f075c0978dcc814b0144085810501e2029a046c0510cb21a6c00e8a9e80a30144052406390662eea028c6590c86167403180510cb2190c2cc8c1280c70efc0288f2d00c63eb40798dcb1431018e17f800f0a660efc680831e80a320cc03180a5001e21b432c869b1e5a3fb4028808d016a02ec5e6839b126d02ee79686590d3621b403180a51fda014404680b5001e18fc30080bb124a09a4220812f01c6109c62b40bb87c6135473940b5974e24645d9811909b221aa046c051011a0414432408d8cb2190c05d825300a2018c17f800f0c7e180405a8c77085a3af45258599011902d605a86590d36135408288c6817702ec0df80510cb202942ee863f0c0a1a5c21c84f70e1d02ee32c869b1e5a360a05ac6590d363cb405a8d8300a2018c05281bf0cb218fc300886d0c861a6c79680c9026203a43398245049202ec75e8f37042635f41b440bb8cb2190c12482451e5a21b4339800f0c7e180434d80bb088e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ccc012401181820042024c04d032d0046008804901ea3a9c58d4049815e03d4559403b803a2aca019cbfb002a291200fc01f1dbe015200fcbb700c6012402a803b10b6007c012850109fe27045d9809f06be000c32b83ed07be04340828e7b174e3d446318033025e014200fc04900aa191400f8e7b06be017e24a84371a6d007e322885b16d6157c02480551766140c4e0809f06be310c082810d0a26007c48c8163036a17441678031001a4354701403b80be2cfc51a801d152a0c0419688210075017e5788a35003a2a547df80c11769012602480690b6e28d40318b6b00be2bc40368bbb10a617ba036c6510c92313c02a405f80aa017c2db8a3500c6031c5b540698b662ed2031c00f00a9017e7878bba80ab007454a8bbd00be2ed415980430ed21ce45dc8c41077e01544e0850118a2009202acbb50566010c3b48739177231041df8535003a0c8402a83e080bf2ef40248549022e00ea024c01d152900b63fe802d0aee3622022caaf180629241168b528087010c01f863880871fc41df80070c6a17e42fb8f7b0086293c2a5873f0d960074003831f140d010e7bd80430c721d7400e804503be0414023c7791eea4272022c0451eea06a2022c8e509ce2a52021c00700863dec0204043808a001c31c84e109ca3dec0218889119e005449f4045800e124c31c86350c32185c44b8a531802005427084e5181a2edc4a185591e963bb41f74043976a005451a404197fe0054525403d9dda0f2a00dc01b0b9d00e600d8664806b43d40384025804a2eac01a875d178500d601a8bf9004a2eac2d084a9007a146c01c8b090c460cc45f6801d15523b7c5f885331cfe3a0c2558730807b00d45fc802517560cc45f6801d155200e4584858f17e200f47868605094e3c6c1df86e70d7e343a01ec03517f200942d08baa807300d45fc8025210e2eaa01ac0350072290c01e8f7517d900f601e8f4d161200945d583230d961dcc31a861921fa08a45f8403d804a03745d5403980722fb40128bab1106031201cc025175611dc5f4832100722e0c0fa870f0b160b4c177822b17ed00e619081f5004a2eac07a82ed037a2d3c4288bf0804b01145fc802517da1ccc3928bc317ee3b7c0238bf0804b01145fc8edf004a01145fc804316123fcc5f48105009100965f8804517f20074020803d1cfe00e45e18863004a3d92024c50313b100e620184a907c639cc01c86d48087010c5fc80458082007455483e9169d010e022804317860074495886d00262fc45fb804787ba2fd2022cb83003a010c5e1892b110601145f4800516121bfc5a740458086099c7f98bc317e20f8c495804116120464053404390c624ac3138be9001e2e0c0da8f2b17ee01b416d8a4300061c3a020c04117da010c49584e709c613745fc8be9036e2f0a021c04117da010c5fc85990e663c0c5e184d517d1010e0208bed1106136c5e1855921ea081c2314041808224ac27384e309ba2fe45f488631785010602180411611010e441804317f23fcc3148d2b17d218fc26a864708662f0a021c88309b62f0c1e287b680830cb4020801d15523b7c5f885330086343c1df84a709163ca2021c73f0d963c6a01ecaa9065a010452181fb1de61b9c35f8c5d007901061598bf8807b3b7c5f84035803a2aa2016c7fd031e0a0c70b401b805a006c416402d803a1fb200fc02507b5006e37a885c802b00540878f75155e006c1df84ff18a22aa200dc2b31eea1fbc3458ab709fe107c5544015802a3dd400e8978802b3dd428180e48027004c099801b003e023c00a802d0b1a165417b8f1d072e0d640e783cb04aa08fc23e8302802b023c2c6859f05ee197401a90b91d7e030c00a8b80806b023c016c5af0721007e00d80130b1a165417b865d026630bc62d816d06b2073c1e5825519f6038a00dc0130b3e0bdc099801f003605b43ad905a803700b4009824b0002167c099804104a2003c17b80d70d1e01ec00d886108fa06542f28d911c4239cc72b81151d0100b609980130b3e0694016401f8b3e069400f802d817a11c200fc2510b3e010481c82f70d3a006413c806f034a092c2f2801f06e602fa00fc1b10681004e17b801f0266036c00984791fd5004e00f81330025007e00f82f704ba1f8c11b8f69005a30f401a860702d900d62e3842901c500b61be90b8803f078417b802d04be0b3412e8231003e00540509071043d007e17b802d04ba0b346ee801f06720cec0998035011e097c0f0865d002e010c83885f5007a10b406f81db0fe6134a021c02d059a3774377401f83c20bdc78e816d003e17a459d4035859a37740f082f7006a30f40508472806b09741188ddd04be16b410f801508e500b623c8133005a036c649402d826601040f0802d05ee0dfc72c8d951c9241e436d8667188e388a016c699012100860768aae80070d2c3ae8105004204340198025000e00b4008894906ee38ec7318d5302e604ec2008002805b0cdc0038d2d092600b407f80350f5a050201accdb0042001c01a840110bd00d624984a71d9a00d401081c30eba3b5a01ac34b005a0094003822700220ddc71d85eb1ccd00ce63b807b019e0622016c1050eba001c2498cbf0c8a180486982d900161d6c14f905b099a0ca415c8296804b04143ae80070926189c00790d3004a191c3068377073a02dc00540258fe2) (ReplayFast.packedGroup 6 0xd42c8863b0c8e00fc00185d50f3601241198fa50586175a01fc627066e00f4003802909261ae4253801d1ef6003c046853106ee0efc01f817503a24204703403f80421b9c35f854b17fd00f600386270052339401186571e1a06ec72d402990c6189c7958029069603ec24980230c4e1fc42db8fa901261a6c1018c9908860a8a014c03f092600747bd86270d36191c01e8edf10c63cac07d8105004600a47d4904d0126051c3f2403f8c4e3b7c4318f2b0926041400e802300521fcc6d484c8806b021c045803e800f3dec00e80a10fe2010c01a800710c6003c84c869a800f028400386470d35001e05087f1008600d42498007009e03fc007862f0092421c1e480930a0a072c11881290e7a0de416080e68087010c6318c4b1a56104404040a1800e010204ec4ff00b1026e6998dbd00ee36e2048c00f0f2e006a047c013006207ec01c8013006208b4030408d873a191c139408581723514490407f8066011a00fc40d003d01e6203801e80ef102400f406f8816007a036c405003d017e26e801e80ab0f8c00f405389aa007a028c4eb1e89009632280248097008c63b4029805201fa022c1c706c9010e64e826c807f147c656851c807707ec6978d6c8037011403b808d010a11f403180850a020094322803b0106008c00f807900b6007426e80610a9200e402880131f22213402086e70dc21ba437181ff03f20bcc35f867b0de219f43808069078219d40d580531e22006c09e403b8076017c012403b825a01e4280803f00961234036803b060e00e4008853500f201542ff86e10076042c78d804280db02140378a890056006403b89bf009604b400883370072007431683150476010c180884d1d3a07d403681f31dfa216423f8271039609ac2f9408d9a6a004203cc085033201e2044c01d002501de03b8079804a14040224077810a066401183b500f211f403b85d10182168c751404d86020bfc026408580b2140c022407f805e01fa008c0111829015600880548083004402040518022014200bc011002d020e008894880fb00440524079802206b203bc01121ad01c6008902480df00443e1406d8022257a035c011149101a60088b9c80c70044610406180222d9a02dc01117bd01660088c0a80af0044593404d80222b3a025c0111345011600889f8808700444bb403f8022272a01dc011131900e60088c1e8063004452c4013957a004601180110062010c3b486e31f22004a018c0c1006100ce24a802480270304009803a8063004c5ad40158196007a009c023003e005415980430ece1c9c3b487490dc61ce4009827d00620f0419081f503fe00e429a8c41077e14dc01980071a723e2401f8425063e17e4182808300ae016c25d881680730acc02187690dc600547c88b62806300c4019c2b300861da466580148063005400982b300861da43b7867b165a027c1af87390b6e15fc0fa827b005e3b141df8c4103ea162c177806b16c1005615980430ed21ce400e80cd03ea1d2455c80130a6a31041df85370ef2007415980430ed21ce40188ab8802700cc01c8015008a11f400e8013119a291c83d82de808b007400a803301ea010c3b48eeb1571005601c803301ea010c3b487390ece14d466081f520e60d740228015140e28a4529861920c5011623e8039808a00cc07a80430ed21b8c7c88038808f13dc0124039807228a2022c01d140e00e601980f500861da43a482950e723bac0228047003a2ae40668c410b7a16ec0fe81f70fd22adc11c800114ee1c8c41b82630d8a0e9c7cb803908560c340ac8352808f00cc07a80430ed23bac0304045806603d402187691dd6018401980f51c7a010a019c01d008e011401982b300863dd43b78abb0cf63aaa023c047003a2a1a023cf75008b28a415980430ed21b8c00e8f91140d00ce022803308fa0052019c47d003a03dc0238a070a92012c01284ff16a62144019404b8e7217246208f76808f1da402182b2808b04440218047008a07ec6668a28808f007408880430ed21d242a48ab90096009428080471295012e69c842514ee20dc5034045803a044402187690dc61ce4660854d0bf60c7455c40318b923102011c0231e5e18147934023803a01340188477008a0acc0258f33004501362d9804d00960f3c253807d0c1e333a026c47700621d740228059009a401c7c6829080b3042c23b8f33009625b2022c04b08ee011202ac98d0c46272a028cabd06022d9a025c47700b20414087875d00623ccc07c851b025e009402580511b7d012e01f804a80a3252427f80aa808301045b3404b856618e43b486e31dba2aca020cabd182a29644088c1e806311dc01880430ed21b8c026801d004100c61e7804120aa00c403c810518a2042407d8a89094e0cdc23d8ec50a0a08c43078be301a61e9412a4031806211dc84380459e6625ba018c0410eba421c1e7905508ee005c23c8030802f007400b86450a36086467940319e6611dc84386610eba146c10c8041008a012c04d83cf20aa03fc0c38031070e0e0a025c041210e3f4c2e890d7030e09ba022c61f00833ccc8438477008216cc4eb8041210e009400e85b708ee16bc324875d058a13fc4b78a49155e221408281fb002e011416d8b8a80831d7401f8e7f009616cc2db8477009a0102025c59308ee16bc84383cf0eba3144025404d89fe)) (q (ReplayFast.packedGroup 5 0x411c03f8051012e00446a280850172239449f80711ef22322012c0b100c602cc017800f07f6009425380110065003e00180b3005e0fe4007401189fe0272007c079002219a2004c00f0011001e0078184800b001400340a1801e0c2204fc00f02bd0276007820c812b1c940034093801e074a048d0e1000d023e6958006811b3fcc003408b801e1cf2044c00f2015021e73d80068107218c00340819e06001a03ec657000d01ee314800680f318940034071801e2dda035c00f06f101a6007837680c7003c1bd40618c82001a02dc63f000d01660078ae280af003c5cd404f801e2e62026c00f172d0116029802080833b7c0034031816602f422e80308043001c392801d00821b9c010404380060eda020c67b000e3b7c6008c092162301201fc0030082010c472804903562a840268ab70046017c02a803f001e000c5508ab700aa2aec472805f105639941ff85d9008a3a82026d11304ce001a024c00f150d010e0038edf008604b45594043800e003c55b804115762a1c02181af155e059c30284a7077e1bac022c5bb1571010e2998503155e001c7f98043077e3ac42534043801e2a1c2a5873f0d9a2f9c1c2404188fa444a01fc0a91c1500f60b38006807718842dd853900aa2cf201cc5a1000d00d62cc8006801f003c00340318e9a01fa016c16b01a100a68078936804b00940148d6300de3a3a014c06d00f23592012ce8b1ac201dc744401b9aa6398c03b806f1cc23fb472f4013806e01b480c40118b22001a006c59d000d002e0298e72801304d475480a2800f030400d8089000e0c6c020400780c2001c0088301033e07d401e400780d2024404e802300360074006800b000e00e400980630066129c1eb8011077e05bc001807d009a025429a854b0e6e1bc402d84910e721d5c35e85e30bbe00c402b806105ba0b542de834f007620dc1b68008801b001c00d83570b6e3ea404f83ed05da003200bcd5b1cda01e4739400b800e008c7d480030036041400b40078b5e016400d84ff004a386a001c01d1f9a000c7bd802903ea00442a7873f0d960c8c0094003803a00a400d80291ef6008c0038493000604140868035007e21ec3f88045088610e413480431c121a5c05e820b008e09dc005839309fe00b4035404381060a7c071403f821a04140118371000e00a47bd800300220cac1bb803f04aa0b4c047403f8d3201c472040358b5e120403d80351c360cac1bb8e671c3a17c472882550d32390413f8030806b00d4287403d909a00e201ac011006207ec00940298926001c3138029006a0a7c2664035866e00f424986b9000e189c0148ce51e56008c7bd84672062) (ReplayFast.packedGroup 4 0xedc0038dfb1ce60054099813b04d2355a00ac095003a00544728105007e25d200ac07d00b6181425383bf000e020c04a8f1b0dce1b044a3801f00ca360a008c09500ad001e00a8007011a0092003c0190006005400880390082082c02580070035009604481050125006600880390082010c00a80950d2e11640188e7509da39c200bcbd9077e1bac2dd8bda802b00540088039008202547048697010607041ff8017004a01dc0a58019019210e4016807e804b004401c80170382025434b814b1cea355c0378e6b019210e4738807f09e605ac6ef401980da01dc6aa40178382004401c80950d2e39f463b8017019210e473c807f09e605ac6f14015802200e404a801d1c1201f402d86050c0200542538441013e021a00ac01100720254704807d00b618042db8073010d004604a8081002202240118e088023020404a8023020a0282007d04709121164023400d8102010464f84ff1801002606d800d0006037c004808f1b050026007800d0166000c06a801d005e005404583fb01be00ac013812b087211fc0028008801b003400c802f004e141403d823101160d0a006c0df0006360c00e847f039e037c01a800d0006360c015801d016600bc00783fb002210e401240118166000c28f809900fe01446468449077e000c09880b100c6))) (q (q (ReplayFast.packedGroup 3 0x3fd2000cbd9000215843758bd2801f001c6c1800d025e003a00ac07d0a5d003e0038041076e00dc0718066801b038400a8253048e0204851809501020184302800f00820edc006401581c2001c04a801500c202043028da9001e360c3a980e300523a0a00ac24900820edc0038d83025e038c00d809b00020cbc4784011802201040018043012a010460c802117ba014c02a8e728023010404a8c1900fa016c302804101060edc0408011000e030404a84a708de0efc00a8b1900ba2bf46e58055143239cc02f88ef1b06110c03a825104a60a6c1c78036802b020c04a801500aa2f7200ac07d00b6181425380410106) (ReplayFast.packedGroup 2 0x3402a8006801b0004020804c800f00040388041076e004404a801d00b2012417f85d1009e16ec01d8ea1095a3742000c0690006003c06d8041076e001c006803720320044060809500023b5c01e8605094e051425184b3002e2f4a000c00f00820edc003800d006e406400980110182005402280010496)) (q (ReplayFast.packedGroup 1 0x2547d4801d000a01ec544800904620c542448343017a01aa000c00300020104026800100e20154003800100e201041db800b0041001e048800100e2) (ReplayFast.packedGroup 0 0x8c0018001011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27309 : (runProg 6 (evenMask 217) (s27309,get4 s27309 0) p27309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h79 h84 h92 h93 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s27309 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4346,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z5199,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1817,(R (R Z5846 u63 63) u127 127),Z1817,Z1817⟩,⟨(R u121 Z2954 121),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4646 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5346,Z1079,Z1079⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6264,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3351,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4833,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u57 Z1242 57),Z5481,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6592,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3615⟩,⟨⟨(R u74 Z689 74),Z4957,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨Z2665,(R (R Z6961 u28 28) u92 92),Z2665,Z2665⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4396 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5226 u93 93),Z917,Z917⟩,⟨(R u104 Z1863 104),(R (R Z5872 u63 63) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z3033 57),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R (R Z4730 u63 63) u127 127),Z294,Z294⟩,⟨Z1126,(R (R Z5389 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u121 Z2126 121),Z6348,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R Z7829 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z519,Z4873,Z519,Z519⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5502 u63 63) u127 127),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z6696 u52 52) u108 108),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3666⟩,⟨⟨Z759,(R Z4976 u93 93),Z759,Z759⟩,⟨(R Z1658 u92 92),Z5673,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u84 Z2712 84),(R (R Z7178 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),Z5289,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6028,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R Z7643 u28 28) u92 92),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z334,Z4768,Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5422 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2228,(R Z6444 u52 52),Z2228,Z2228⟩,Z3495⟩,⟨⟨(R Z571 u28 28),(R Z4894 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1388 u92 92),(R Z5551 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2542 121),Z6793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨Z797,(R (R Z5001 u63 63) u127 127),Z797,Z797⟩,⟨Z1715,(R Z5792 u117 117),Z1715,Z1715⟩,⟨Z2832,(R (R (R Z7255 u28 28) u52 52) u92 92),Z2832,Z2832⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4594,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6184,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3315 u127 127),(R (R Z7734 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4794,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1203 u20 20),Z5440,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2259,Z6512,Z2259,Z2259⟩,Z3563⟩,⟨⟨Z625,(R (R Z4936 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1547 u93 93),(R (R Z5581 u93 93) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2632,Z6848,Z2632,Z2632⟩,Z3833⟩,⟨⟨(R u65 Z840 65),Z5039,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z5817,Z1771,Z1771⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7356 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4356 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,(R Z5208 u93 93),Z897,Z897⟩,⟨Z1827,(R (R Z5851 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2958 121),(R Z7464 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4672 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5354,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2081 104),Z6284,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3357,Z7769,Z3357,Z3357⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R (R Z4837 u63 63) u127 127),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R u57 Z1250 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,(R Z6616 u108 108),Z2402,Z2402⟩,Z3633⟩,⟨⟨(R Z702 u110 110),(R Z4962 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1634,Z5635,Z1634,Z1634⟩,⟨Z2697,(R (R Z6982 u28 28) u92 92),Z2697,Z2697⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4416 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,Z5972,Z1888,Z1888⟩,⟨(R u121 Z3048 121),(R (R Z7588 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4736,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5396 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6376,Z2189,Z2189⟩,Z3428⟩,⟨⟨(R Z540 u79 79),Z4877,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u74 Z1331 74),(R Z5509 u93 93),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u104 Z2488 104),Z6717,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3725⟩,⟨⟨Z769,Z4982,Z769,Z769⟩,⟨(R u1 Z1672 1),Z5685,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7204,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4480,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1003 84),Z5296,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6052,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z3197 126),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4775,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5426 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u108 108),Z6460,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3503⟩,⟨⟨Z577,(R (R Z4903 u63 63) u127 127),Z577,Z577⟩,⟨(R Z1392 u92 92),(R Z5559 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2560,Z6800,Z2560,Z2560⟩,Z3803⟩,⟨⟨Z803,(R Z5025 u117 117),Z803,Z803⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5799,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R Z2850 u63 63),(R Z7263 u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4196⟩⟩,⟨⟨⟨Z163,Z4616,Z163,Z163⟩,⟨Z1044,Z5324,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z6204,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R (R Z7740 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4807,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1213 84),Z5448,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2264 u42 42),Z6532,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3569⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4940,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1558,Z5589,Z1558,Z1558⟩,⟨Z2642,(R Z6854 u52 52),Z2642,Z2642⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R Z5043 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5822 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u104 Z2914 104),(R (R Z7361 u28 28) u92 92),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4366 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5215,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1847,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1847,Z1847⟩,⟨(R u121 Z2962 121),(R (R Z7502 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R (R Z4690 u63 63) u127 127),Z268,Z268⟩,⟨Z1108,Z5360,Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z6304,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,Z7779,Z3375,Z3375⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z4843,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R u121 Z1270 121),Z5492,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2428,(R Z6640 u108 108),Z2428,Z2428⟩,Z3644⟩,⟨⟨(R u7 Z714 7),(R Z4966 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1642,Z5640,Z1642,Z1642⟩,⟨(R u84 Z2701 84),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5249,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z5988,Z1897,Z1897⟩,⟨Z3071,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),Z4742,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5403,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6408,Z2196,Z2196⟩,Z3443⟩,⟨⟨(R Z545 u79 79),(R Z4885 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1363 u28 28),(R (R Z5517 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,Z6748,Z2507,Z2507⟩,Z3754⟩,⟨⟨Z775,Z4986,Z775,Z775⟩,⟨(R u65 Z1695 65),Z5691,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),Z7235,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4490,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R Z5303 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R (R Z7688 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4784,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1177,Z1177⟩,⟨(R Z2240 u108 108),(R Z6480 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3521⟩,⟨⟨Z603,Z4925,Z603,Z603⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5569 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2602,(R (R Z6829 u28 28) u92 92),Z2602,Z2602⟩,Z3823⟩,⟨⟨(R Z807 u79 79),Z5031,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u102 Z1750 102),Z5804,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7277,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4228⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4628,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1050,(R Z5334 u93 93),Z1050,Z1050⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6224,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3325,(R (R Z7748 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4812 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R (R Z5453 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u46 Z2304 46),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3589⟩,⟨⟨Z654,Z4946,Z654,Z654⟩,⟨(R Z1579 u63 63),Z5619,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2649,(R (R Z6879 u52 52) u108 108),Z2649,Z2649⟩,Z3863⟩,⟨⟨(R u65 Z856 65),(R (R Z5050 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R (R Z5831 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u104 Z2923 104),(R Z7397 u52 52),(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4386 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z5219,Z908,Z908⟩,⟨Z1854,(R (R Z5867 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u57 Z3020 57),(R Z7518 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4709 u117 117),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1119,Z5383,Z1119,Z1119⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6324,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3385,(R (R Z7792 u52 52) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z503,(R (R Z4848 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1282 u93 93),Z5496,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2449 u79 79),(R Z6660 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R Z4972 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u92 92),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u84 Z2707 84),Z7006,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4454 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z5280,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6008,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7608 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4746,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6424,Z2212,Z2212⟩,Z3470⟩,⟨⟨Z555,Z4889,Z555,Z555⟩,⟨Z1384,(R Z5524 u93 93),Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z6767,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨Z780,(R (R Z4990 u63 63) u127 127),Z780,Z780⟩,⟨(R u65 Z1703 65),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R (R Z7250 u28 28) u92 92),Z2825,Z2825⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z5312 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6096 u52 52),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3303 126),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4790,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,Z5436,Z1196,Z1196⟩,⟨Z2249,(R (R Z6496 u28 28) u92 92),Z2249,Z2249⟩,Z3545⟩,⟨⟨Z618,Z4931,Z618,Z618⟩,⟨(R u126 Z1542 126),(R Z5574 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2610 u122 122),(R (R Z6842 u28 28) u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R (R Z5035 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5810 u63 63) u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2876 u127 127),(R (R Z7333 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4253⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4640,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5340,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6244,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z3333,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z5476,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2344 u110 110),Z6572,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3610⟩,⟨⟨(R u74 Z679 74),(R (R Z4951 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5625,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2661,(R (R Z6907 u28 28) u92 92),Z2661,Z2661⟩,Z3875⟩,⟨⟨Z873,(R (R Z5056 u63 63) u127 127),Z873,Z873⟩,⟨Z1813,(R (R Z5837 u63 63) u127 127),Z1813,Z1813⟩,⟨(R u57 Z2941 57),(R (R Z7445 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4347,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),Z5203,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,(R Z5848 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R (R Z7452 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4648 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5347,Z1082,Z1082⟩,⟨(R u104 Z2073 104),Z6268,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3352,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z478 74),(R Z4834 u117 117),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u57 Z1244 57),Z5482,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6596 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3616⟩,⟨⟨(R u74 Z690 74),Z4959,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5631 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2693,(R (R Z6972 u28 28) u92 92),Z2693,Z2693⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4406 u93 93) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R Z5227 u93 93),Z932,Z932⟩,⟨(R Z1868 u108 108),Z5956,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3034 57),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4732 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1127,Z5390,Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z6352,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R Z7832 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z522,Z4874,Z522,Z522⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2454,(R Z6700 u108 108),Z2454,Z2454⟩,Z3668⟩,⟨⟨Z761,(R Z4977 u93 93),Z761,Z761⟩,⟨Z1659,(R Z5676 u117 117),Z1659,Z1659⟩,⟨Z2713,(R Z7184 u108 108),Z2713,Z2713⟩,Z4056⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4465 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z999 84),(R (R Z5291 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6040,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z7645 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4769,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5423 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2232,Z6448,Z2232,Z2232⟩,Z3498⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4897 u63 63) u127 127),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1389 u92 92),(R Z5552 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2547 121),Z6794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨Z798,Z5021,Z798,Z798⟩,⟨Z1728,(R (R Z5795 u63 63) u127 127),Z1728,Z1728⟩,⟨Z2837,Z7258,Z2837,Z2837⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5320,Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6188,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z387,Z4796,Z387,Z387⟩,⟨(R Z1205 u20 20),(R (R Z5442 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2260,(R Z6520 u108 108),Z2260,Z2260⟩,Z3564⟩,⟨⟨Z632,Z4937,Z632,Z632⟩,⟨Z1553,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1553,Z1553⟩,⟨(R Z2634 u52 52),Z6849,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3835⟩,⟨⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5819 u117 117),Z1773,Z1773⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R Z7358 u28 28) u92 92) u108 108),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4359,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z5209,Z899,Z899⟩,⟨Z1833,(R (R Z5852 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2959 121),(R Z7470 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4674,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5355,Z1103,Z1103⟩,⟨Z2083,(R Z6288 u52 52),Z2083,Z2083⟩,⟨Z3359,(R Z7772 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4840,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u57 Z1251 57),Z5488,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2423,Z6620,Z2423,Z2423⟩,Z3635⟩,⟨⟨(R u7 Z707 7),Z4963,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,Z5636,Z1635,Z1635⟩,⟨Z2698,(R Z6988 u108 108),Z2698,Z2698⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z5235,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1893 u38 38),Z5976,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3058 121),(R (R Z7589 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4737 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5397,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2190,Z6380,Z2190,Z2190⟩,Z3433⟩,⟨⟨(R Z541 u79 79),(R (R Z4882 u63 63) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5512 u93 93),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u104 Z2489 104),Z6719,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3727⟩,⟨⟨Z770,Z4983,Z770,Z770⟩,⟨(R u65 Z1689 65),(R (R Z5686 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7211 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4482,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),(R (R Z5297 u63 63) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R u126 Z3199 126),(R (R Z7651 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4778,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u108 108),Z6464,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3505⟩,⟨⟨(R u74 Z583 74),Z4921,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1393,(R (R Z5562 u93 93) u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6805,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨Z804,Z5027,Z804,Z804⟩,⟨(R u102 Z1744 102),Z5800,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2851 u63 63),(R Z7268 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4618 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R (R Z5326 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6208,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R (R Z7741 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4808,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1215 84),Z5449,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2295,(R (R Z6536 u28 28) u92 92),Z2295,Z2295⟩,Z3570⟩,⟨⟨(R Z650 u93 93),Z4943,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1559,(R (R Z5597 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2645,(R Z6861 u52 52),Z2645,Z2645⟩,Z3860⟩,⟨⟨(R u65 Z851 65),Z5044,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5826,Z1790,Z1790⟩,⟨(R u104 Z2916 104),(R Z7366 u108 108),(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4368 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5216,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1848,(R (R Z5861 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u121 Z2963 121),(R Z7508 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4693 u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1113,Z5361,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6308,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3376,(R Z7780 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u74 Z487 74),Z4844,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u121 Z1271 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2429,Z6644,Z2429,Z2429⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R Z4967 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,(R (R Z5642 u63 63) u127 127),Z1646,Z1646⟩,⟨(R u84 Z2702 84),(R (R Z6998 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4020⟩⟩,⟨⟨⟨Z35,Z4434,Z35,Z35⟩,⟨(R u84 Z947 84),Z5250,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1899 102),(R (R Z5992 u28 28) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7594 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4743,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5407 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R (R Z6412 u28 28) u92 92),Z2198,Z2198⟩,Z3445⟩,⟨⟨Z546,Z4886,Z546,Z546⟩,⟨(R Z1364 u28 28),(R Z5518 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R (R Z6754 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z776,(R Z4987 u117 117),Z776,Z776⟩,⟨(R u65 Z1698 65),(R (R Z5692 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7238 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4099⟩⟩,⟨⟨⟨Z88,Z4494,Z88,Z88⟩,⟨(R u84 Z1015 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7689 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4785 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5431,Z1182,Z1182⟩,⟨Z2241,Z6484,Z2241,Z2241⟩,Z3522⟩,⟨⟨Z606,Z4928,Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2605,(R (R Z6839 u28 28) u92 92),Z2605,Z2605⟩,Z3824⟩,⟨⟨(R Z808 u79 79),(R Z5032 u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u106 Z1752 106),(R (R Z5806 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7287 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4632,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1070 u93 93),(R Z5335 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2062 104),Z6232,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3326,(R (R (R Z7750 u28 28) u92 92) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R Z4818 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5473,Z1224,Z1224⟩,⟨Z2310,(R (R Z6560 u28 28) u92 92),Z2310,Z2310⟩,Z3591⟩,⟨⟨(R u46 Z656 46),Z4947,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1584,(R Z5621 u117 117),Z1584,Z1584⟩,⟨Z2655,Z6903,Z2655,Z2655⟩,Z3864⟩,⟨⟨Z859,(R Z5051 u117 117),Z859,Z859⟩,⟨Z1799,(R Z5832 u117 117),Z1799,Z1799⟩,⟨(R u104 Z2924 104),(R (R Z7413 u28 28) u92 92),(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4388 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R (R Z5221 u63 63) u127 127),Z909,Z909⟩,⟨(R u104 Z1856 104),(R (R Z5868 u63 63) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z3021 57),(R Z7520 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1123,Z5384,Z1123,Z1123⟩,⟨(R u121 Z2121 121),Z6328,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3386,(R Z7796 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z514,Z4868,Z514,Z514⟩,⟨Z1288,(R (R Z5498 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R Z2450 u79 79) u127 127),Z6664,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3656⟩,⟨⟨(R u7 Z723 7),(R Z4973 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u92 92),(R (R Z5651 u63 63) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u84 Z2708 84),(R Z7007 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4457,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R Z5284 u63 63) u127 127),Z958,Z958⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6016 u108 108),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7633 u28 28) u92 92),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4747 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z6428,Z2213,Z2213⟩,Z3471⟩,⟨⟨Z564,(R Z4890 u117 117),Z564,Z564⟩,⟨Z1385,(R Z5525 u93 93),Z1385,Z1385⟩,⟨(R u57 Z2524 57),(R (R Z6769 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3778⟩,⟨⟨Z783,Z4994,Z783,Z783⟩,⟨(R u65 Z1704 65),(R (R Z5706 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,(R (R Z7251 u28 28) u92 92),Z2826,Z2826⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4512 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5313 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6100,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3304 126),(R (R Z7696 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4791,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1197,Z5437,Z1197,Z1197⟩,⟨Z2250,Z6500,Z2250,Z2250⟩,Z3546⟩,⟨⟨Z620,(R Z4933 u117 117),Z620,Z620⟩,⟨(R u126 Z1544 126),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2611 u122 122),(R (R (R Z6844 u28 28) u92 92) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3829⟩,⟨⟨(R u1 Z817 1),Z5036,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1757 102),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7351 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4255⟩⟩,⟨⟨⟨Z189,Z4642,Z189,Z189⟩,⟨(R (R Z1075 u93 93) u117 117),Z5343,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6248,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3335,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4830,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1232,(R Z5477 u117 117),Z1232,Z1232⟩,⟨(R Z2345 u110 110),Z6576,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3611⟩,⟨⟨Z680,(R Z4952 u93 93),Z680,Z680⟩,⟨(R (R Z1604 u79 79) u127 127),Z5626,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2662,(R (R Z6949 u28 28) u92 92),Z2662,Z2662⟩,Z3881⟩,⟨⟨Z882,Z5193,Z882,Z882⟩,⟨Z1814,Z5838,Z1814,Z1814⟩,⟨(R u57 Z2946 57),(R (R Z7446 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4350,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z5205,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1820,Z1820⟩,⟨(R u121 Z2956 121),Z7458,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4668,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5349,Z1088,Z1088⟩,⟨(R u104 Z2075 104),Z6272,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3353,(R (R Z7767 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4835,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u57 Z1245 57),Z5483,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6600,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3619⟩,⟨⟨Z692,Z4960,Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2695,(R Z6978 u108 108),Z2695,Z2695⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4408 u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R Z5231 u93 93) u117 117),Z935,Z935⟩,⟨Z1871,Z5964,Z1871,Z1871⟩,⟨(R u121 Z3046 121),(R (R Z7568 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4734,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,Z5391,Z1128,Z1128⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6356,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,Z3425⟩,⟨⟨Z529,(R (R Z4875 u63 63) u127 127),Z529,Z529⟩,⟨(R u74 Z1320 74),(R (R Z5507 u63 63) u127 127),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2461,Z6708,Z2461,Z2461⟩,Z3670⟩,⟨⟨Z764,(R (R (R Z4978 u63 63) u93 93) u127 127),Z764,Z764⟩,⟨(R u1 Z1663 1),Z5678,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R (R Z7192 u28 28) u92 92),Z2735,Z2735⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4468 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1000 84),Z5293,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6044,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7646 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4771,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5424 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,Z6452,Z2233,Z2233⟩,Z3500⟩,⟨⟨(R u74 Z573 74),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1390 u92 92),(R Z5553 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2548 121),Z6795,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨Z799,Z5023,Z799,Z799⟩,⟨(R (R Z1734 u38 38) u42 42),Z5796,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2838,(R Z7261 u108 108),Z2838,Z2838⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z4610,Z141,Z141⟩,⟨Z1038,Z5321,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R (R Z6196 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R (R Z7738 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4798 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5445,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2261,Z6524,Z2261,Z2261⟩,Z3566⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4938 u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1554,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨(R Z2635 u52 52),(R Z6852 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩,⟨⟨(R u65 Z845 65),(R (R Z5041 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5820,Z1782,Z1782⟩,⟨(R u104 Z2910 104),(R (R Z7359 u28 28) u92 92),(R u104 Z2910 104),(R u104 Z2910 104)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4360,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z5210,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1841 u40 40) u52 52),(R (R Z5856 u63 63) u127 127),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u121 Z2960 121),(R (R Z7484 u52 52) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,(R Z4678 u117 117),Z247,Z247⟩,⟨Z1104,Z5357,Z1104,Z1104⟩,⟨(R u57 Z2095 57),Z6292,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7773,Z3372,Z3372⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4841,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R u57 Z1254 57),Z5489,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2425 u63 63),Z6628,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3639⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R (R Z5637 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u84 Z2699 84),(R Z6990 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5244,Z943,Z943⟩,⟨(R Z1894 u38 38),Z5980,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3059 121),(R (R Z7590 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4738,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5400,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2193,Z6400,Z2193,Z2193⟩,Z3437⟩,⟨⟨Z543,Z4883,Z543,Z543⟩,⟨Z1341,(R Z5513 u93 93),Z1341,Z1341⟩,⟨(R u104 Z2500 104),Z6720,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3742⟩,⟨⟨Z771,Z4984,Z771,Z771⟩,⟨(R u65 Z1692 65),Z5687,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),(R (R Z7217 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4090⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4484,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1008 84),Z5300,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),Z6060,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),(R Z7663 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4780 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5428 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u108 108),Z6468,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3517⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4922,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1461,(R Z5563 u93 93),Z1461,Z1461⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6808 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R Z805 u79 79),(R (R Z5028 u63 63) u127 127),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u106 Z1746 106),(R (R Z5801 u63 63) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2857,(R Z7274 u108 108),Z2857,Z2857⟩,Z4206⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4620 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1047,(R Z5331 u93 93),Z1047,Z1047⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6212,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3323,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4809 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1219 84),(R Z5450 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2297 46),(R (R Z6544 u28 28) u92 92),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3572⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4944,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1565,Z5617,Z1565,Z1565⟩,⟨Z2646,(R Z6867 u52 52),Z2646,Z2646⟩,Z3861⟩,⟨⟨(R u65 Z853 65),(R (R Z5046 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R Z5827 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u104 Z2920 104),Z7367,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4372 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),Z5217,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1850 104),(R (R Z5862 u63 63) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7510 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4706 u63 63) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,(R (R Z5362 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6312 u28 28) u92 92),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3382,(R Z7785 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z497,Z4846,Z497,Z497⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2432,(R Z6648 u52 52),Z2432,Z2432⟩,Z3647⟩,⟨⟨(R u7 Z719 7),(R Z4970 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,(R Z5643 u117 117),Z1652,Z1652⟩,⟨(R u84 Z2705 84),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4446,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R (R Z5257 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1902 102),Z5996,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7595 u28 28) u52 52) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4744,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5409,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,Z3446⟩,⟨⟨Z551,Z4887,Z551,Z551⟩,⟨(R Z1365 u28 28),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6762 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3757⟩,⟨⟨Z777,Z4988,Z777,Z777⟩,⟨(R u65 Z1700 65),(R (R Z5697 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),(R (R Z7248 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4506,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3301 126),(R (R Z7690 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4786,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1186,Z5434,Z1186,Z1186⟩,⟨Z2247,(R Z6488 u52 52),Z2247,Z2247⟩,Z3528⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨(R u126 Z1539 126),(R Z5572 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2607 u122 122),(R (R Z6840 u28 28) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3826⟩,⟨⟨(R Z809 u79 79),Z5033,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u106 Z1753 106),(R Z5807 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2874 u117 117),(R (R Z7288 u52 52) u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4248⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4633 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1072 u117 117),(R Z5337 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2064 104),Z6236,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3327,(R (R Z7751 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z428 65),(R Z4820 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z5474,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2336,Z2336⟩,Z3593⟩,⟨⟨(R u46 Z661 46),Z4949,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5622,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2658,Z6905,Z2658,Z2658⟩,Z3866⟩,⟨⟨Z864,(R (R (R Z5053 u63 63) u117 117) u127 127),Z864,Z864⟩,⟨Z1805,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1805,Z1805⟩,⟨Z2926,(R Z7442 u52 52),Z2926,Z2926⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4390 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z910,(R Z5222 u93 93),Z910,Z910⟩,⟨(R u104 Z1857 104),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3022 57),(R (R Z7522 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1124,Z5385,Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R Z6336 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3388,(R Z7804 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z515,Z4869,Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5499 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6668 u52 52),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R Z4974 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1656,(R (R Z5652 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u84 Z2710 84),(R Z7012 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5285,Z961,Z961⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6020,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z7639 u108 108),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4748,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5417 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,(R Z6436 u108 108),Z2214,Z2214⟩,Z3472⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4891,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1386,(R Z5529 u93 93),Z1386,Z1386⟩,⟨(R u121 Z2535 121),(R Z6775 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z784,Z4995,Z784,Z784⟩,⟨Z1706,(R (R Z5707 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2828,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2828,Z2828⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4590,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5314,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6172,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3305 126),(R Z7708 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4792,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,Z5438,Z1198,Z1198⟩,⟨Z2251,Z6504,Z2251,Z2251⟩,Z3547⟩,⟨⟨Z621,Z4934,Z621,Z621⟩,⟨(R u126 Z1545 126),(R (R Z5577 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2612 u122 122),(R (R Z6845 u28 28) u92 92),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3830⟩,⟨⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1758 106),(R (R Z5815 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2878,(R (R Z7353 u28 28) u92 92),Z2878,Z2878⟩,Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4644,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5344,Z1076,Z1076⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6256 u28 28) u92 92),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3337,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z472 74),Z4831,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1235,Z5478,Z1235,Z1235⟩,⟨(R Z2346 u110 110),Z6580,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3613⟩,⟨⟨(R u74 Z683 74),Z4953,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5628 u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2663,(R Z6955 u108 108),Z2663,Z2663⟩,Z3895⟩,⟨⟨Z883,(R Z5194 u93 93),Z883,Z883⟩,⟨Z1815,Z5841,Z1815,Z1815⟩,⟨(R u57 Z2947 57),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4354 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z894 84),(R (R Z5207 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z5850,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7459 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4670 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5351 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2076 104),(R Z6280 u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3355,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z480 74),Z4836,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u57 Z1248 57),Z5485,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,Z6604,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u74 Z695 74),Z4961,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5634 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2696 84),(R Z6980 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4412 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z5232 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨(R u121 Z3047 121),(R (R Z7578 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4735,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5395,Z1129,Z1129⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z6364 u28 28) u92 92),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z535,Z4876,Z535,Z535⟩,⟨(R u74 Z1322 74),(R (R Z5508 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u46 Z2467 46),(R Z6712 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3716⟩,⟨⟨Z765,Z4979,Z765,Z765⟩,⟨(R u1 Z1666 1),(R (R Z5679 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7203,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4478,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R Z5294 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1969 102),Z6048,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z3195 126),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4772,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5425 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,(R (R Z6456 u28 28) u92 92),Z2234,Z2234⟩,Z3501⟩,⟨⟨(R u74 Z574 74),(R (R Z4902 u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1391 u92 92),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2556 u117 117),Z6799,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨Z800,Z5024,Z800,Z800⟩,⟨(R u106 Z1740 106),(R Z5798 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2848,Z7262,Z2848,Z2848⟩,Z4193⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4614,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1041,Z5322,Z1041,Z1041⟩,⟨(R u71 Z2021 71),Z6200,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,(R (R (R Z7739 u28 28) u52 52) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z405 1),Z4806,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1209 84),Z5447,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2262,(R Z6528 u52 52),Z2262,Z2262⟩,Z3568⟩,⟨⟨(R Z647 u79 79),Z4939,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1555,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1555,Z1555⟩,⟨(R Z2637 u52 52),Z6853,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3858⟩,⟨⟨(R u65 Z847 65),Z5042,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5821,Z1787,Z1787⟩,⟨Z2911,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2911,Z2911⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4362,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5213,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1845 104),(R Z5857 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2961 121),(R (R Z7491 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z259,Z4682,Z259,Z259⟩,⟨Z1105,Z5358,Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z6300,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R Z7778 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4842,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u121 Z1265 121),Z5491,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2427 u63 63),Z6632,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3642⟩,⟨⟨(R u7 Z713 7),(R (R Z4965 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1641,(R Z5639 u117 117),Z1641,Z1641⟩,⟨Z2700,(R (R Z6994 u28 28) u92 92),Z2700,Z2700⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),(R (R Z5246 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1895 u38 38),Z5984,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z3060 121),(R (R Z7591 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4739,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5402 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6404,Z2194,Z2194⟩,Z3441⟩,⟨⟨(R Z544 u79 79),Z4884,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1358,(R Z5515 u93 93),Z1358,Z1358⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6721 u28 28) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3752⟩,⟨⟨Z774,Z4985,Z774,Z774⟩,⟨(R u65 Z1694 65),(R Z5689 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7227,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4092⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4488,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1009 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1992 7),(R (R Z6064 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),(R Z7687 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4783 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5429 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u108 108),Z6472,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3519⟩,⟨⟨Z599,(R Z4923 u93 93),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5565 u63 63) u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6818,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3821⟩,⟨⟨(R Z806 u79 79),Z5030,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5802,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2858,(R Z7276 u52 52),Z2858,Z2858⟩,Z4224⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4624,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1049,(R Z5332 u93 93),Z1049,Z1049⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6220 u108 108),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3324,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4810,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1221 84),Z5451,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2299 46),(R (R Z6548 u28 28) u92 92),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3579⟩,⟨⟨Z652,Z4945,Z652,Z652⟩,⟨(R Z1578 u63 63),Z5618,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2647,(R Z6878 u108 108),Z2647,Z2647⟩,Z3862⟩,⟨⟨(R u65 Z854 65),(R Z5047 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,(R Z5828 u117 117),Z1793,Z1793⟩,⟨(R u104 Z2921 104),(R Z7392 u108 108),(R u104 Z2921 104),(R u104 Z2921 104)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4385 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z5218 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1851 104),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3018,(R (R Z7512 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z287,(R (R Z4708 u63 63) u127 127),Z287,Z287⟩,⟨Z1116,Z5382,Z1116,Z1116⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6316,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3384,(R Z7791 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z500,Z4847,Z500,Z500⟩,⟨(R u121 Z1277 121),(R Z5495 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2438,Z6652,Z2438,Z2438⟩,Z3649⟩,⟨⟨(R u7 Z720 7),(R Z4971 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u92 92),(R (R Z5646 u63 63) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2706,(R (R Z7000 u28 28) u92 92),Z2706,Z2706⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),Z5279,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u117 117),Z6004,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7596 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4745,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,Z3469⟩,⟨⟨Z553,(R (R Z4888 u63 63) u127 127),Z553,Z553⟩,⟨Z1379,(R Z5523 u93 93),Z1379,Z1379⟩,⟨(R u57 Z2515 57),Z6765,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3775⟩,⟨⟨Z779,Z4989,Z779,Z779⟩,⟨(R u65 Z1701 65),(R (R Z5701 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7249 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4104⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5311 u63 63) u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1997 7),Z6092,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4787,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,Z5435,Z1191,Z1191⟩,⟨Z2248,Z6492,Z2248,Z2248⟩,Z3530⟩,⟨⟨Z615,Z4930,Z615,Z615⟩,⟨(R u126 Z1541 126),(R (R Z5573 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2608 u122 122),(R (R Z6841 u28 28) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3827⟩,⟨⟨Z811,Z5034,Z811,Z811⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5808,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7322 u28 28) u92 92),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4636 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5339 u63 63) u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6240,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3328,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z430 65),(R Z4821 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z5475,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2342 u110 110),(R (R Z6568 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3606⟩,⟨⟨(R u46 Z667 46),Z4950,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5624 u63 63) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2659,Z6906,Z2659,Z2659⟩,Z3868⟩,⟨⟨Z871,(R (R Z5055 u63 63) u127 127),Z871,Z871⟩,⟨Z1808,(R (R Z5836 u63 63) u127 127),Z1808,Z1808⟩,⟨(R u57 Z2939 57),(R (R Z7444 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R Z5223 u93 93),Z915,Z915⟩,⟨Z1860,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1860,Z1860⟩,⟨(R u57 Z3032 57),(R (R Z7524 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4726 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1125,Z5387,Z1125,Z1125⟩,⟨(R u121 Z2125 121),Z6340,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,(R Z7812 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z518,Z4870,Z518,Z518⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5500,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6672,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3665⟩,⟨⟨Z758,(R (R Z4975 u93 93) u117 117),Z758,Z758⟩,⟨(R Z1657 u92 92),Z5672,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u84 Z2711 84),(R Z7031 u108 108),(R u84 Z2711 84),(R u84 Z2711 84)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5288 u117 117),Z969,Z969⟩,⟨(R u102 Z1957 102),(R Z6024 u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z7641 u52 52),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4750 u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),(R Z5418 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,Z6440,Z2226,Z2226⟩,Z3489⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4893 u63 63) u127 127),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1387,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1387,Z1387⟩,⟨(R u121 Z2541 121),(R (R Z6783 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨Z796,Z5000,Z796,Z796⟩,⟨Z1712,Z5789,Z1712,Z1712⟩,⟨Z2831,(R (R Z7254 u28 28) u92 92),Z2831,Z2831⟩,Z4112⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4592,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5318,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6176,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3306 126),(R (R Z7733 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4793,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1202,(R Z5439 u117 117),Z1202,Z1202⟩,⟨Z2252,Z6508,Z2252,Z2252⟩,Z3550⟩,⟨⟨Z623,Z4935,Z623,Z623⟩,⟨(R u126 Z1546 126),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,(R (R (R Z6846 u28 28) u52 52) u92 92),Z2613,Z2613⟩,Z3832⟩,⟨⟨(R u1 Z825 1),(R Z5038 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R (R Z5816 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7355 u28 28) u92 92),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4645 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5345,Z1077,Z1077⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6260,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3339,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4832,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u57 Z1239 57),(R (R Z5480 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6588 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3614⟩,⟨⟨(R u74 Z684 74),Z4954,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1606,Z5629,Z1606,Z1606⟩,⟨Z2664,(R Z6957 u52 52),Z2664,Z2664⟩,Z3939⟩,⟨⟨Z884,Z5196,Z884,Z884⟩,⟨Z1816,(R (R Z5842 u63 63) u127 127),Z1816,Z1816⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7450 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4344⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27309 ok27309)
