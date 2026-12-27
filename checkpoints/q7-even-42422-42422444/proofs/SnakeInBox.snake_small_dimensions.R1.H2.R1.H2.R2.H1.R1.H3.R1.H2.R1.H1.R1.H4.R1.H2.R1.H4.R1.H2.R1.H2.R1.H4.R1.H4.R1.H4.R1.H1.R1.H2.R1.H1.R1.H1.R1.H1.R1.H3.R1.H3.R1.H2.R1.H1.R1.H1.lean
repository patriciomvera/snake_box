import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s18822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 8191237162221244547104) (lf 130303739076749) (lf 130303739076749)) (lf 1117015867454570708) (lf 3244337)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 8560262142076933308496) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 128653330300956)) (node (node (lf 18143888187405) (lf 9150639026026098540640) (lf 18143888187405) (lf 18143888187405)) (lf 120410416439491) (lf 1071985919098699946) (lf 105564659515436)) (node (node (lf 3557138469) (lf 7674611221371986198536) (lf 3557138469) (lf 3557138469)) (lf 123709085556881) (lf 2007221) (lf 126455917625396))) (node (node (node (lf 4630585349) (lf 128658296356966) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 8191291207615796346916) (lf 62126769446957) (lf 62126769446957)) (lf 999920078253801626) (lf 3293515)) (node (node (lf 14161191059) (lf 136355548954736) (lf 14161191059) (lf 14161191059)) (lf 12953452704) (lf 1892455) (lf 9150620974244193681436)) (node (node (lf 6375612447) (lf 1103469879568367636) (lf 6375612447) (lf 6375612447)) (lf 42336164282380) (lf 132507192090831) (lf 9150449846254446313516)) (node (node (lf 126455112851618) (lf 8781559980984648679432) (lf 126455112851618) (lf 126455112851618)) (lf 14698602707) (lf 1121531563521933528) (lf 8634040095779488186420))) (node (node (node (lf 92368641532036) (lf 9150503900445091135552) (lf 92368641532036) (lf 92368641532036)) (node (lf 1080961228892078224) (lf 7453376409769309945894) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510338139) (lf 7822176177757792567324)) (node (node (lf 117108525670533) (lf 8043744303011894837332) (lf 117108525670533) (lf 117108525670533)) (lf 5704884293) (lf 8781695141208057757862) (lf 1376296)) (node (node (lf 10625612834976808796176) (lf 1103496269055787046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8707854109071898132620) (lf 132507192074449) (lf 9150539918246993887276)) (node (node (lf 97318121824421) (lf 7674638245168773726220) (lf 97318121824421) (lf 97318121824421)) (lf 9002984002601856041108) (lf 3227907) (lf 9150666023434607001652))) (node (node (node (lf 647215) (lf 8855491103254022799424) (lf 647215) (lf 647215)) (node (lf 134152566751380) (lf 8191327243009885143088) (lf 134152566751380) (lf 134152566751380)) (lf 53332690018385) (lf 1277980)) (node (node (lf 87970997764232) (lf 8634085150467459645526) (lf 87970997764232) (lf 87970997764232)) (lf 126457663250626) (lf 136904835915945) (lf 126455112319016)) (node (node (lf 1335331) (lf 6125039683181291503624) (lf 1335331) (lf 1335331)) (lf 13893198023) (lf 811059) (lf 123157382692916)) (node (node (lf 15771984035) (lf 8781532965983954173972) (lf 15771984035) (lf 15771984035)) (lf 9076798002144061472918) (lf 3326223) (lf 1966192)))) (node (node (node (node (lf 548883) (lf 128657222615126) (lf 548883) (lf 548883)) (node (lf 1062946280693858444) (lf 8560262115688654241824) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 51683154083866) (lf 3227961)) (node (node (lf 14026940557) (lf 123159932829786) (lf 14026940557) (lf 14026940557)) (lf 12886466718) (lf 7181492323) (lf 9150503880653881835548)) (node (node (lf 17594132365324) (lf 1103458883646619656) (lf 17594132365324) (lf 17594132365324)) (lf 981897982156300482) (lf 16175177933) (lf 117659287601196)) (node (node (lf 99517413531813) (lf 7453277314084833198088) (lf 99517413531813) (lf 99517413531813)) (lf 1008921229322190992) (lf 974951) (lf 8043699249423435006004))) (node (node (node (lf 11074084997) (lf 136355146301546) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491159056) (lf 7231916401692590342182) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 14832853205) (lf 3318163)) (node (node (lf 14161240211) (lf 8486466156383682871372) (lf 14161240211) (lf 14161240211)) (lf 5033746499) (lf 61029808136231) (lf 94569274638376)) (node (node (lf 10805829787) (lf 1103490770289606676) (lf 10805829787) (lf 10805829787)) (lf 114912724082829) (lf 131957436268750) (lf 123156845821996)) (node (node (lf 2751782949) (lf 8781623031379431981064) (lf 2751782949) (lf 2751782949)) (lf 14698569875) (lf 136905574121688) (lf 8486484157588052852788))) (node (node (node (lf 9887652997286160605188) (lf 9150539929242110165056) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3557187603) (lf 8191264187117543702566) (lf 3557187603) (lf 3557187603)) (lf 123710025195735) (lf 94568469331996)) (node (node (lf 152837887868951) (lf 9150548947436481200212) (lf 152837887868951) (lf 152837887868951)) (lf 116561924366530) (lf 1908841) (lf 123156577386536)) (node (node (lf 12953329823) (lf 1103509466014089296) (lf 12953329823) (lf 12953329823)) (lf 5436465223) (lf 132507057856689) (lf 8634058105779951190060)) (node (node (lf 128104447385737) (lf 6125039689778361270292) (lf 128104447385737) (lf 128104447385737)) (lf 52232775721031) (lf 3211529) (lf 119859653066816))) (node (node (node (lf 1695903) (lf 126457528238156) (lf 1695903) (lf 1695903)) (node (lf 8120606761) (lf 8560199085085080240196) (lf 8120606761) (lf 8120606761)) (lf 53332622901328) (lf 126454307012636)) (node (node (lf 118757994446984) (lf 8855491115348650704982) (lf 118757994446984) (lf 118757994446984)) (lf 58829979623499) (lf 136355080093864) (lf 9150539916047970631720)) (node (node (lf 11476967587) (lf 6272640657369000624136) (lf 11476967587) (lf 11476967587)) (lf 16040714439) (lf 2007267) (lf 136351522422836)) (node (node (lf 26941055131661) (lf 7231871356900223533078) (lf 26941055131661) (lf 26941055131661)) (lf 66526426882133) (lf 3293463) (lf 119860458373196)))) (node (node (node (node (lf 1597573) (lf 126458467762266) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 8560036937906308562980) (lf 7449485359) (lf 7449485359)) (lf 121510733439179) (lf 3309887)) (node (node (lf 11879587985) (lf 136354072559706) (lf 11879587985) (lf 11879587985)) (lf 35738356162593) (lf 15772442819) (lf 9150539909450900865052)) (node (node (lf 720662262378037388) (lf 1103463281961631756) (lf 720662262378037388) (lf 720662262378037388)) (lf 1053962173398212802) (lf 1957999) (lf 128654404042796)) (node (node (lf 810742502202319010) (lf 8781442887394336833544) (lf 810742502202319010) (lf 810742502202319010)) (lf 1728595) (lf 16712130775) (lf 7896161325630509187124))) (node (node (node (lf 11074183301) (lf 119859653066816) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 7969786164642314584102) (lf 106114751766673) (lf 106114751766673)) (lf 15101305037) (lf 3252619)) (node (node (lf 12147925139) (lf 8634058123372137234508) (lf 12147925139) (lf 12147925139)) (lf 15235326147) (lf 131407277777095) (lf 7527082322370501181480)) (node (node (lf 10671579287) (lf 1103496267982045206) (lf 10671579287) (lf 10671579287)) (lf 121510062301381) (lf 62129856913489) (lf 7896125292435443646508)) (node (node (lf 7046766631) (lf 8191075021639542636556) (lf 7046766631) (lf 7046766631)) (lf 48933972254741) (lf 16376496348) (lf 8486511179185817124916))) (node (node (node (lf 112711552868493) (lf 8855401031261475225664) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 8191327237512327004198) (lf 1466531) (lf 1466531)) (lf 122610245099727) (lf 9150359765465805717532)) (node (node (lf 10134659209) (lf 8634085149367948017748) (lf 10134659209) (lf 10134659209)) (lf 1468220762757849154) (lf 66528037642343) (lf 8043645199630836695080)) (node (node (lf 15100813469) (lf 6124949611188743929864) (lf 15100813469) (lf 15100813469)) (lf 6375989323) (lf 1085498367919587504) (lf 9150620983040286703660)) (node (node (lf 1044928033423917192) (lf 7969714097152671875092) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 135804250415303) (lf 3178765) (lf 131954281152576))) (node (node (node (lf 2214731789) (lf 117661971955796) (lf 2214731789) (lf 2214731789)) (node (lf 1405189058732654632) (lf 8781695121958818873412) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 123710025113761) (lf 7822284264148849655836)) (node (node (lf 10671595675) (lf 8855446081551400173658) (lf 10671595675) (lf 10671595675)) (lf 12175328513094859710530) (lf 61030076604459) (lf 8634085125178692206632)) (node (node (lf 12013854883) (lf 7453232278088559411208) (lf 12013854883) (lf 12013854883)) (lf 62128917192781) (lf 2023635) (lf 8265006135112823734324)) (node (node (lf 26391299260428) (lf 8781695096670051434518) (lf 26391299260428) (lf 26391299260428)) (lf 14564384981) (lf 3326241) (lf 131955086458956)))) (node (node (node (node (lf 106663500726404) (lf 126458870415456) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243495) (lf 7305793448880598712356) (lf 4228243495) (lf 4228243495)) (lf 122610245001371) (lf 3227975)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 106115624206496) (lf 6980124740) (lf 8634085118581622439964)) (node (node (lf 990879889489035404) (lf 1103496267310956556) (lf 990879889489035404) (lf 990879889489035404)) (lf 42336231399437) (lf 7449960551) (lf 7527136367765052981292)) (node (node (lf 810742502202318980) (lf 8560181037701221892104) (lf 810742502202318980) (lf 810742502202318980)) (lf 5704933395) (lf 8121147497) (lf 8634031088580233429044))) (node (node (node (lf 145136608681988) (lf 136352327729216) (lf 145136608681988) (lf 145136608681988)) (node (lf 132504104607913) (lf 7305793449980110340134) (lf 132504104607913) (lf 132504104607913)) (lf 14832738461) (lf 6641584557038233780252)) (node (node (lf 12147990677) (lf 9150593979034708475980) (lf 12147990677) (lf 12147990677)) (lf 14161633475) (lf 127008828350631) (lf 8633886966795087544360)) (node (node (lf 14966579351) (lf 1103496268653133856) (lf 14966579351) (lf 14966579351)) (lf 121509793800333) (lf 62129789796400) (lf 9150503889449974857772)) (node (node (lf 3288670217) (lf 7231871351402665394188) (lf 3288670217) (lf 3288670217)) (lf 48384216432660) (lf 7919747134) (lf 8634112153373526245428))) (node (node (node (lf 918820095555379332) (lf 8855419045659984740416) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557072917) (lf 8560172049193664806954) (lf 3557072917) (lf 3557072917)) (lf 1008928926708908190) (lf 8043591149838238384156)) (node (node (lf 10805747849) (lf 9150666041026793046100) (lf 10805747849) (lf 10805747849)) (lf 127007486173379) (lf 66528037642281) (lf 116559507521576)) (node (node (lf 12953329809) (lf 7674476113383164837896) (lf 12953329809) (lf 12953329809)) (lf 14027448523) (lf 974947) (lf 112162266251316)) (node (node (lf 1342097980676988962) (lf 7674584206371291693076) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9076798002144061571270) (lf 3162383) (lf 1785946))) (node (node (node (lf 3288473609) (lf 131955623329876) (lf 3288473609) (lf 3288473609)) (node (lf 12752142506) (lf 8781560015069509140550) (lf 12752142506) (lf 12752142506)) (lf 1013431976714764448) (lf 116558702215196)) (node (node (lf 981871590655615122) (lf 9150639022727563657306) (lf 981871590655615122) (lf 981871590655615122)) (lf 129206509478091) (lf 58830449360938) (lf 8043591158634331406380)) (node (node (lf 1351717) (lf 8560036922513145774088) (lf 1351717) (lf 1351717)) (lf 123709085573325) (lf 1728691) (lf 116560312827956)) (node (node (lf 130303739125925) (lf 7969786161343779700768) (lf 130303739125925) (lf 130303739125925)) (lf 136904298930389) (lf 3244331) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 119861129461846) (lf 286725) (lf 286725)) (node (lf 1062946280693907620) (lf 8191291205416773091360) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1794139) (lf 3260721)) (node (node (lf 9731940489) (lf 128657222615126) (lf 9731940489) (lf 9731940489)) (node (lf 4362592287) (lf 8560289163674697580624) (lf 4362592287) (lf 4362592287)) (lf 843875) (lf 131951865233436)) (node (node (lf 17594132414484) (lf 9150639029324633423974) (lf 17594132414484) (lf 17594132414484)) (lf 129206509461699) (lf 16175177963) (lf 1409068)) (node (node (lf 3557072901) (lf 8560054936911655288840) (lf 3557072901) (lf 3557072901)) (lf 132505178579089) (lf 2023543) (lf 128654940913716))) (node (node (node (lf 4630618117) (lf 131956831289446) (lf 4630618117) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 8560289139485441769508) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 990912328639266970) (lf 3178833)) (node (node (lf 10403111059) (lf 8634031101774372962380) (lf 10403111059) (lf 10403111059)) (lf 1597507) (lf 61029942616135) (lf 8855491083462813499420)) (node (node (lf 4228112411) (lf 1103473178103300116) (lf 4228112411) (lf 4228112411)) (lf 43985633050636) (lf 132507192058063) (lf 116559775957036)) (node (node (lf 15436415143) (lf 7969930263337716285448) (lf 15436415143) (lf 15436415143)) (lf 14430134467) (lf 136905708437736) (lf 8855401024664405458996))) (node (node (node (lf 1155085) (lf 7896161332227578953792) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863632) (lf 7674737338654227218470) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 6510338135) (lf 8633832917002489233436)) (node (node (lf 7822230220957683957892) (lf 8265105231896812109908) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5704818693) (lf 9076843046387410583718) (lf 116559507521576)) (node (node (lf 10625756967207516225552) (lf 1103496269726875696) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 8707854109071898083468) (lf 132507192074417) (lf 8043744281021662281772)) (node (node (lf 92919941079177) (lf 7969786150348663422988) (lf 92919941079177) (lf 92919941079177)) (lf 9003002017000365523092) (lf 3293443) (lf 1572928))) (node (node (node (lf 1216014783430770704) (lf 117661435084876) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 134152566636692) (lf 8560262124484747264048) (lf 134152566636692) (lf 134152566636692)) (lf 53332690018337) (lf 112160655638556)) (node (node (lf 972865490509791368) (lf 8855446079352376918102) (lf 972865490509791368) (lf 972865490509791368)) (lf 126458200121538) (lf 136905372803241) (lf 128654135607336)) (node (node (lf 2885984291) (lf 8560009900915381501960) (lf 2885984291) (lf 2885984291)) (lf 14966972619) (lf 679987) (lf 126455917625396)) (node (node (lf 128654404575394) (lf 8191291198819703324692) (lf 128654404575394) (lf 128654404575394)) (lf 9076798001593970114710) (lf 3162391) (lf 2031736)))) (node (node (node (node (lf 1161964990027153412) (lf 131955757547606) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288719403) (lf 8781695102167609573408) (lf 3288719403) (lf 3288719403)) (lf 51683154018330) (lf 3277113)) (node (node (lf 10805715081) (lf 126458467762266) (lf 10805715081) (lf 10805715081)) (lf 1581121) (lf 15772475619) (lf 8486457122796149047324)) (node (node (lf 88521223397525) (lf 1103463281693196296) (lf 88521223397525) (lf 88521223397525)) (lf 1053955576194228418) (lf 16175177901) (lf 119858310889516)) (node (node (lf 95119098552453) (lf 7674638242969750470664) (lf 95119098552453) (lf 95119098552453)) (lf 1080978823360118928) (lf 974935) (lf 8265060178308352278580))) (node (node (node (lf 13221568645) (lf 136355548954736) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766697) (lf 7305703377987562766374) (lf 106114751766697) (lf 106114751766697)) (lf 14832853197) (lf 3228009)) (node (node (lf 1220629) (lf 8634040108973627719756) (lf 1220629) (lf 1220629)) (lf 13356277955) (lf 4353927054535982596134) (lf 8486276985408123666472)) (node (node (lf 10805829783) (lf 1103496267847827476) (lf 10805829783) (lf 10805829783)) (lf 112713566560397) (lf 131957436235982) (lf 126455380754476)) (node (node (lf 3288670247) (lf 8560289124092278980616) (lf 3288670247) (lf 3288670247)) (lf 8043744303020015894674) (lf 2007277) (lf 8634058110177997701172))) (node (node (node (lf 9887797112474236461060) (lf 8043744292016778559552) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1482931) (lf 8560199068592405823526) (lf 1482931) (lf 1482931)) (lf 123710025195727) (lf 7527046286976412385308)) (node (node (lf 14429708439) (lf 8265123246295321624660) (lf 14429708439) (lf 14429708439)) (lf 112163408068740) (lf 7584161895) (lf 126455112319016)) (node (node (lf 15100813471) (lf 1103503968992739416) (lf 15100813471) (lf 15100813471)) (lf 6376005711) (lf 132507057660081) (lf 8855419034664868462636)) (node (node (lf 128104984289417) (lf 6493974571253223391252) (lf 128104984289417) (lf 128104984289417)) (lf 48934106488855) (lf 3227913) (lf 123158187999296))) (node (node (node (lf 13825720464) (lf 128656551526476) (lf 13825720464) (lf 13825720464)) (node (lf 8120705065) (lf 8191291225207982391364) (lf 8120705065) (lf 8120705065)) (lf 53332622901280) (lf 128653330300956)) (node (node (lf 118757994430600) (lf 9150639020528540401750) (lf 118757994430600) (lf 118757994430600)) (lf 58829979639883) (lf 1117024664621465768) (lf 9150548923247225389096)) (node (node (lf 12013838499) (lf 6494001586253917896712) (lf 12013838499) (lf 12013838499)) (lf 16040845519) (lf 2007251) (lf 105565196386356)) (node (node (lf 24741897609229) (lf 8560036930209727168534) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769431) (lf 3277083) (lf 123158993305676)))) (node (node (node (node (lf 1335443) (lf 128657491050586) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 7231889378995314442276) (lf 3154468903) (lf 3154468903)) (lf 121510733439131) (lf 3350935)) (node (node (lf 14027071633) (lf 128657893703776) (lf 14027071633) (lf 14027071633)) (lf 4362477601) (lf 15772442787) (lf 8634040082585348653084)) (node (node (lf 990879889489084564) (lf 1103469879031496716) (lf 990879889489084564) (lf 990879889489084564)) (lf 1679437) (lf 62129856929895) (lf 131952938975276)) (node (node (lf 774711505958748292) (lf 7453367386077380771848) (lf 774711505958748292) (lf 774711505958748292)) (lf 5839167571) (lf 16577781975) (lf 8043735278220454035508))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 8191147093527231856678) (lf 132504104607917) (lf 132504104607917)) (lf 15101304989) (lf 3187075)) (node (node (lf 14295408787) (lf 9150566957436944203852) (lf 14295408787) (lf 14295408787)) (lf 13624729795) (lf 131407277777063) (lf 7896017203845363302440)) (node (node (lf 12819095707) (lf 1103472079396962336) (lf 12819095707) (lf 12819095707)) (lf 130306155323589) (lf 62129856913457) (lf 8486421102795223040044)) (node (node (lf 2751766537) (lf 7674584201973245181964) (lf 2751766537) (lf 2751766537)) (lf 48384216547396) (lf 7986864223) (lf 8634085131775761973300))) (node (node (node (lf 112710479093893) (lf 9150548936441364922432) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 8560262118987189125158) (lf 1466515) (lf 1466515)) (lf 122610245099679) (lf 98966515908636)) (node (node (lf 14563860629) (lf 9150621005030519259220) (lf 14563860629) (lf 14563860629)) (lf 1468229558850871362) (lf 8121098345) (lf 8265006128515753967656)) (node (node (lf 106113677893777) (lf 6493884492663606050824) (lf 106113677893777) (lf 106113677893777)) (lf 6375989319) (lf 1085498367919390896) (lf 9150638997438796218412)) (node (node (lf 1044931881915957384) (lf 8191075026037589147668) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 118211661586583) (lf 3195149) (lf 1671244))) (node (node (node (lf 3288473613) (lf 123159530176596) (lf 3288473613) (lf 3288473613)) (node (lf 12819259563) (lf 7674755370644922777670) (lf 12819259563) (lf 12819259563)) (lf 123709890961617) (lf 8486367050803601473564)) (node (node (lf 14698127515) (lf 9150593986731289870426) (lf 14698127515) (lf 14698127515)) (lf 12175328519692063694914) (lf 60480320979018) (lf 9150593959243499175976)) (node (node (lf 15235080355) (lf 7674593206973476683784) (lf 15235080355) (lf 15235080355)) (lf 12396644407632502292496) (lf 2023603) (lf 8633941016587685855284)) (node (node (lf 97318390292645) (lf 8191291202118238208026) (lf 97318390292645) (lf 97318390292645)) (lf 136904298930391) (lf 3162407) (lf 136353133035596)))) (node (node (node (node (lf 1089541) (lf 128657893703776) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 7674728330355460833316) (lf 7449600047) (lf 7449600047)) (lf 120410684874907) (lf 3260743)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 12953567408) (lf 6980124708) (lf 8855446047466539712540)) (node (node (lf 1302559) (lf 1103503963892465676) (lf 1302559) (lf 1302559)) (lf 44535388872717) (lf 7449960495) (lf 8043645201829859950636)) (node (node (lf 1324083581899038754) (lf 7674755336560062316552) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 6107619411) (lf 8121032793) (lf 8855392017465150701620))) (node (node (node (lf 145138219294724) (lf 8043699256020504772672) (lf 145138219294724) (lf 145138219294724)) (node (lf 132503030800529) (lf 7453367402570055188518) (lf 132503030800529) (lf 132503030800529)) (lf 8265136760400524181660) (lf 92369446043676)) (node (node (lf 14295474325) (lf 8855473095452583051340) (lf 14295474325) (lf 14295474325)) (lf 15235375299) (lf 135805726941383) (lf 8855247895680004816936)) (node (node (lf 14966841503) (lf 1103500666699710496) (lf 14966841503) (lf 14966841503)) (lf 8707854109071898132676) (lf 62129789599792) (lf 8486457131592242069548)) (node (node (lf 7046832169) (lf 7969741114352389636108) (lf 7046832169) (lf 7046832169)) (lf 119311307530437) (lf 7919616062) (lf 9150620987438333214772))) (node (node (node (lf 918828891648401540) (lf 9150566950839874437184) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 29140413874196) (lf 8560262121186212380714) (lf 29140413874196) (lf 29140413874196)) (lf 1008928926440472734) (lf 8633886960198017777692)) (node (node (lf 14563942549) (lf 8634058128869695373398) (lf 14563942549) (lf 14563942549)) (lf 127008023044291) (lf 13282196226605860044840) (lf 117659019165736)) (node (node (lf 15101075617) (lf 8559919828922833928200) (lf 15101075617) (lf 15101075617)) (lf 14027448519) (lf 974931) (lf 116560312827956)) (node (node (lf 1342130966160039970) (lf 8191093040436098662420) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 8191327264458147414166) (lf 3211535) (lf 1835104))) (node (node (node (lf 5435957257) (lf 136353669906516) (lf 5435957257) (lf 5435957257)) (node (lf 12752142490) (lf 8191327255104513048646) (lf 12752142490) (lf 12752142490)) (lf 1013431976714698912) (lf 117658213859356)) (node (node (lf 1286173) (lf 9150666044325327929434) (lf 1286173) (lf 1286173)) (lf 120410282221763) (lf 1071986469458690250) (lf 8264952087519248678956)) (node (node (lf 3557072931) (lf 8781397851398063046664) (lf 3557072931) (lf 3557072931)) (lf 132505178595533) (lf 1108019663920054450) (lf 117659824472116)) (node (node (lf 97318390243469) (lf 7969849211738563002400) (lf 97318390243469) (lf 97318390243469)) (lf 15101272277) (lf 3260715) (lf 126458065109076))))) (node (node (node (node (node (lf 548869) (lf 123159664394326) (lf 548869) (lf 548869)) (node (lf 1062946280693907596) (lf 8560226086891635212320) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 50033349713947) (lf 3178809)) (node (node (lf 10805715085) (lf 131955757547606) (lf 10805715085) (lf 10805715085)) (node (lf 1432179870104141854) (lf 8560289168072744091736) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 876643) (lf 136349911810076)) (node (node (lf 17594132414476) (lf 9150666050922397696102) (lf 17594132414476) (lf 17594132414476)) (lf 129207314800843) (lf 15906726093) (lf 112161729380396)) (node (node (lf 99517145063587) (lf 7231916385199915925512) (lf 99517145063587) (lf 99517145063587)) (lf 132506252353681) (lf 991351) (lf 131953475846196))) (node (node (node (lf 9463472261) (lf 136354877866086) (lf 9463472261) (lf 9463472261)) (node (lf 91882494649641645491191848) (lf 6494019617145101828134) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 999919527894007962) (lf 3211601)) (node (node (lf 12013723795) (lf 9150539935839179931724) (lf 12013723795) (lf 12013723795)) (lf 4765294659) (lf 61029942616103) (lf 9150638988642703196188)) (node (node (lf 6375596055) (lf 1103478675661520916) (lf 6375596055) (lf 6375596055)) (lf 114912724082885) (lf 131407411994831) (lf 117659287601196)) (node (node (lf 15436406946) (lf 8781587002582412951560) (lf 15436406946) (lf 15436406946)) (lf 14430134419) (lf 136905708437720) (lf 9150548929844295155764))) (node (node (node (lf 42333143932933) (lf 8634031095177303195712) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466419) (lf 8191246172719034187814) (lf 1466419) (lf 1466419)) (lf 6510338127) (lf 6641602571436743295004)) (node (node (lf 152834129715218) (lf 8634040113371674230868) (lf 152834129715218) (lf 152834129715218)) (lf 117111747289283) (lf 9076870068535266164902) (lf 117659019165736)) (node (node (lf 10805829789) (lf 1103509463866605616) (lf 10805829789) (lf 10805829789)) (lf 1695823) (lf 132507191877809) (lf 8634040091381441675308)) (node (node (lf 97318121808009) (lf 8191291194421656813580) (lf 97318121808009) (lf 97318121808009)) (lf 9003002018649834291348) (lf 3350935) (lf 112163071557696))) (node (node (node (lf 1302673) (lf 119860458373196) (lf 1302673) (lf 1302673)) (node (lf 4362510377) (lf 8560289146082511536176) (lf 4362510377) (lf 4362510377)) (lf 53332689952801) (lf 116558702215196)) (node (node (lf 118757994446996) (lf 8634112172065223917654) (lf 118757994446996) (lf 118757994446996)) (lf 126458200178887) (lf 136355549880550) (lf 131952670539816)) (node (node (lf 2886000675) (lf 6125057697579801018376) (lf 2886000675) (lf 2886000675)) (lf 16040714443) (lf 64877763379250) (lf 128654940913716)) (node (node (lf 1417261) (lf 8560009908611962896406) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3227927) (lf 116561923440716)))) (node (node (node (node (lf 1204357) (lf 136353804124246) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 7231871364596804927524) (lf 3288719399) (lf 3288719399)) (lf 50033282596890) (lf 3309881)) (node (node (lf 11879456905) (lf 128657491050586) (lf 11879456905) (lf 11879456905)) (lf 4362592305) (lf 15504007363) (lf 8634031075386093895708)) (node (node (lf 88521223397517) (lf 1103469878763061256) (lf 88521223397517) (lf 88521223397517)) (lf 1053962173398221003) (lf 15906480301) (lf 123156845821996)) (node (node (lf 99517145063557) (lf 7969786148149640167432) (lf 99517145063557) (lf 99517145063557)) (lf 1080987069898670224) (lf 7986798679) (lf 8633995059783214399540))) (node (node (node (lf 10000375941) (lf 116561118134336) (lf 10000375941) (lf 10000375941)) (node (lf 97318390276241) (lf 7453277330577507614758) (lf 97318390276241) (lf 97318390276241)) (lf 14832853149) (lf 3285391)) (node (node (lf 46732801187861) (lf 9150548943038434689100) (lf 46732801187861) (lf 46732801187861)) (lf 13624713411) (lf 128108608643271) (lf 9150359772062875484200)) (node (node (lf 12819112095) (lf 1103503964429336596) (lf 12819112095) (lf 12819112095)) (lf 121509793849485) (lf 131407344877774) (lf 128654404042796)) (node (node (lf 26940786663433) (lf 8781695088973470040072) (lf 26940786663433) (lf 26940786663433)) (lf 48933972369477) (lf 2007261) (lf 8855419039062914973748))) (node (node (node (lf 9887797121270329483268) (lf 8265105220901695832128) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170915) (lf 8781559997477323096102) (lf 12148170915) (lf 12148170915)) (lf 123710025195679) (lf 7822194192156302082076)) (node (node (lf 117658348609682) (lf 8634058127770183745620) (lf 117658348609682) (lf 117658348609682)) (lf 116561454579844) (lf 8121032807) (lf 128654135607336)) (node (node (lf 10805813393) (lf 1103509466953613406) (lf 10805813393) (lf 10805813393)) (lf 7449747535) (lf 132506789224625) (lf 9150566939844758159404)) (node (node (lf 792726454291169416) (lf 7010483405318030360596) (lf 792726454291169416) (lf 792726454291169416)) (lf 52232641372183) (lf 3260681) (lf 126456722931776))) (node (node (node (lf 1187857) (lf 131955086458956) (lf 1187857) (lf 1187857)) (node (lf 171528109326376) (lf 8191327254005001420868) (lf 171528109326376) (lf 171528109326376)) (lf 53332622835744) (lf 131951865233436)) (node (node (lf 1269787) (lf 9150666042126304673878) (lf 1269787) (lf 1269787)) (lf 58829979607107) (lf 136355549880488) (lf 8265123222106065813544)) (node (node (lf 15235063971) (lf 7231871349203642138632) (lf 15235063971) (lf 15235063971)) (lf 8781650092566125297862) (lf 2007219) (lf 7527136372163099492404)) (node (node (lf 26391299309604) (lf 7969786155846221561878) (lf 26391299309604) (lf 26391299309604)) (lf 66526963769429) (lf 3293467) (lf 126457528238156)))) (node (node (node (node (lf 1597587) (lf 131956025983066) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 8191120070829955956772) (lf 4228243499) (lf 4228243499)) (lf 121510733373595) (lf 3162439)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 35738289045536) (lf 7047241797) (lf 8634058096983858167836)) (node (node (lf 990879889489084556) (lf 1103478675124649996) (lf 990879889489084556) (lf 990879889489084556)) (lf 44535388921925) (lf 7584211051) (lf 136350985551916)) (node (node (lf 810740302977712260) (lf 7674728314962298044424) (lf 810740302977712260) (lf 810740302977712260)) (lf 6107603027) (lf 136356019618006) (lf 8265096207105371308084))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833297) (lf 8560081975002093977638) (lf 132503030833297) (lf 132503030833297)) (lf 14832804045) (lf 3219847)) (node (node (lf 117108525670547) (lf 8486511192379956658252) (lf 117108525670547) (lf 117108525670547)) (lf 14161600707) (lf 135805324288199) (lf 8043591156435308150824)) (node (node (lf 14966579355) (lf 1103478676466827296) (lf 14966579355) (lf 14966579355)) (lf 121510062301325) (lf 62129856716849) (lf 8633995055385167888428)) (node (node (lf 7046766629) (lf 8191093036038052151308) (lf 7046766629) (lf 7046766629)) (lf 48384216547348) (lf 7449862207) (lf 8855446060660679245876))) (node (node (node (lf 112711552966797) (lf 8265123235300205346880) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 8560289140584953397286) (lf 1482805) (lf 1482805)) (lf 1008928926708973774) (lf 7527082315773431414812)) (node (node (lf 10805764233) (lf 8855491114249139077204) (lf 10805764233) (lf 10805764233)) (lf 12027736550504854511682) (lf 7584161833) (lf 8633941009990616088616)) (node (node (lf 123705863938193) (lf 7231754255613330292744) (lf 123705863938193) (lf 123705863938193)) (lf 7449731143) (lf 1085498367650955440) (lf 105565196386356)) (node (node (lf 1044931881915941000) (lf 7231862348601457147924) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 135804653068439) (lf 3244301) (lf 1736788))) (node (node (node (lf 5435957261) (lf 126458065109076) (lf 5435957261) (lf 5435957261)) (node (lf 12819194011) (lf 8191264204709729747014) (lf 12819194011) (lf 12819194011)) (lf 123709890896033) (lf 8633941003393546321948)) (node (node (lf 14698143899) (lf 9150621008329054142554) (lf 14698143899) (lf 14698143899)) (lf 113813212455107) (lf 60480320978986) (lf 8634112146776456478760)) (node (node (lf 12013887651) (lf 7969741112153366380552) (lf 12013887651) (lf 12013887651)) (lf 12396716465226540220432) (lf 1859795) (lf 8855301945472603127860)) (node (node (lf 97318390292621) (lf 7305658338692754096160) (lf 97318390292621) (lf 97318390292621)) (lf 15101272279) (lf 3260711) (lf 117661971955796)))) (node (node (node (node (lf 872488965) (lf 131956428636256) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 8191237164420267802660) (lf 1450033) (lf 1450033)) (lf 999920078253867210) (lf 3293511)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 12953567392) (lf 6577225764) (lf 9150593952646429409308)) (node (node (lf 2214846487) (lf 1103509461450686476) (lf 2214846487) (lf 2214846487)) (lf 43985633099844) (lf 110620845065368920025317422) (lf 8633941012189639344172)) (node (node (lf 10847144907794660253730) (lf 8191264170624869285896) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 14430150867) (lf 66528373178456) (lf 8043744285419708792884))) (node (node (node (lf 145138219352073) (lf 8265060184905422045248) (lf 145138219352073) (lf 145138219352073)) (node (lf 132504104607889) (lf 8191237165519779430438) (lf 132504104607889) (lf 132504104607889)) (lf 1826911) (lf 7084306414808068325404)) (node (node (lf 12147925125) (lf 9150621000632472748108) (lf 12147925125) (lf 12147925125)) (lf 8338874188302428700867) (lf 9076870068535266394310) (lf 9150395800859894513704)) (node (node (lf 1318945) (lf 1103503965234642976) (lf 1318945) (lf 1318945)) (lf 8117504253868195217548) (lf 62129386946608) (lf 8634031084182186917932)) (node (node (lf 57727649128457) (lf 8560036924712169029644) (lf 57727649128457) (lf 57727649128457)) (lf 9003002018649834406084) (lf 7382745150) (lf 8855491096656953032756))) (node (node (node (lf 918828892453732493) (lf 8634085138372831739968) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 99517816152213) (lf 7969849220534656024624) (lf 99517816152213) (lf 99517816152213)) (lf 1004422578034032798) (lf 9150395794262824747036)) (node (node (lf 14563844233) (lf 8855419057754612645974) (lf 14563844233) (lf 14563844233)) (lf 127008023109831) (lf 136905372803303) (lf 119858042454056)) (node (node (lf 123708011454609) (lf 6124994647185017716744) (lf 123708011454609) (lf 123708011454609)) (lf 14966989007) (lf 974899) (lf 117659824472116)) (node (node (lf 11611234467) (lf 7231979442191768993812) (lf 11611234467) (lf 11611234467)) (lf 9076798002144061571222) (lf 3244303) (lf 1884262))) (node (node (node (lf 3288604689) (lf 119861129461846) (lf 3288604689) (lf 3288604689)) (node (lf 12752076954) (lf 8191291228506517274698) (lf 12752076954) (lf 12752076954)) (lf 1013431976446263456) (lf 123155772080156)) (node (node (lf 18143888236557) (lf 8855473106447699329120) (lf 18143888236557) (lf 18143888236557)) (lf 129206375243971) (lf 1071986469458690218) (lf 8633886968994110799916)) (node (node (lf 3020234789) (lf 6494019600652427411464) (lf 3020234789) (lf 3020234789)) (lf 132506252353743) (lf 2040053) (lf 119858847760436)) (node (node (lf 130304007577765) (lf 7674728328156437577760) (lf 130304007577765) (lf 130304007577765)) (lf 16711885013) (lf 3309867) (lf 128657088397396))))) (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 8191327234213792120864) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 51683154083914) (lf 3211577)) (node (node (lf 11879456909) (lf 136353804124246) (lf 11879456909) (lf 11879456909)) (lf 12953575583) (lf 811043) (lf 8633995046589074866204)) (node (node (lf 15944663597068) (lf 9150666053121420951658) (lf 15944663597068) (lf 15944663597068)) (lf 129207314768067) (lf 15906726061) (lf 116559775957036)) (node (node (lf 99517413499043) (lf 7305703361494888349704) (lf 99517413499043) (lf 99517413499043)) (lf 1080987069898670284) (lf 8121147479) (lf 136351522422836))) (node (node (node (lf 10000343173) (lf 131957099724906) (lf 10000343173) (lf 10000343173)) (node (lf 91882494582086001678942224) (lf 8560054953404329705510) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15101305051) (lf 3342673)) (node (node (lf 14161207443) (lf 8043744298613848326220) (lf 14161207443) (lf 14161207443)) (lf 5033730115) (lf 57731273252903) (lf 94569274638376)) (node (node (lf 6375858207) (lf 1103486372243030036) (lf 6375858207) (lf 6375858207)) (lf 121510062301387) (lf 131957436268774) (lf 119858310889516)) (node (node (lf 1384489) (lf 8560262102494514708488) (lf 1384489) (lf 1384489)) (lf 14698569923) (lf 1121531563521933528) (lf 8265123228703135580212))) (node (node (node (lf 42334217805837) (lf 8855392024062220468288) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187619) (lf 8560181054193896308774) (lf 3557187619) (lf 3557187619)) (lf 6376087639) (lf 7084324429206577840156)) (node (node (lf 1252047977422446610) (lf 8855401042256591503444) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 117111747289221) (lf 9076870067985174806694) (lf 119858042454056)) (node (node (lf 123705863954589) (lf 1103509464806129726) (lf 123705863954589) (lf 123705863954589)) (lf 5436465227) (lf 132507057856721) (lf 9150548925446248644652)) (node (node (lf 128104984289445) (lf 8560262104693537964044) (lf 128104984289445) (lf 128104984289445)) (lf 1761367) (lf 3178761) (lf 116561118134336))) (node (node (node (lf 1695889) (lf 123158993305676) (lf 1695889) (lf 1695889)) (node (lf 8120705077) (lf 8560181070686570725444) (lf 8120705077) (lf 8120705077)) (lf 53332287299617) (lf 119857237147676)) (node (node (lf 118757323341960) (lf 8855473100950141190230) (lf 118757323341960) (lf 118757323341960)) (lf 1663051) (lf 131957033582760) (lf 136350717116456)) (node (node (lf 11208532131) (lf 8560027915313891016712) (lf 11208532131) (lf 11208532131)) (lf 14966972615) (lf 2023669) (lf 131953475846196)) (node (node (lf 26941055131685) (lf 6494001593950499291158) (lf 26941055131685) (lf 26941055131685)) (lf 53332287348821) (lf 3277079) (lf 117661435084876)))) (node (node (node (node (lf 1335429) (lf 123159932829786) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 8191102056431446442020) (lf 4228259887) (lf 4228259887)) (lf 423388398255423514) (lf 3326265)) (node (node (lf 14026940553) (lf 131956025983066) (lf 14026940553) (lf 14026940553)) (lf 4362592289) (lf 15504007331) (lf 8855392004271011168284)) (node (node (lf 88521223348365) (lf 1103496267042521096) (lf 88521223348365) (lf 88521223348365)) (lf 1053962173263995074) (lf 1080994218401956012) (lf 126455380754476)) (node (node (lf 99517413499013) (lf 8560081958509419560968) (lf 99517413499013) (lf 99517413499013)) (lf 1080987069898653840) (lf 16712130791) (lf 9150503893848021368884))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (node (lf 132503030833321) (lf 7674638259462424887334) (lf 132503030833321) (lf 132503030833321)) (lf 15101305045) (lf 3309935)) (node (node (lf 10537312403) (lf 8486484170782192386124) (lf 10537312403) (lf 10537312403)) (lf 14161584323) (lf 135805726957799) (lf 98967321215016)) (node (node (lf 14966595743) (lf 1103512760522489876) (lf 14966595743) (lf 14966595743)) (lf 130305886871693) (lf 1974385) (lf 136350985551916)) (node (node (lf 2751782921) (lf 7674566187574735667212) (lf 2751782921) (lf 2751782921)) (lf 46734814781461) (lf 1941725) (lf 9150566944242804670516))) (node (node (node (lf 112710479126669) (lf 8634040102376557953088) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 8560226090190170095654) (lf 12148170899) (lf 12148170899)) (lf 123710025162911) (lf 8633850931400998748188)) (node (node (lf 10805764245) (lf 9150566961834990714964) (lf 10805764245) (lf 10805764245)) (lf 116561924366468) (lf 7047274537) (lf 7527136365566029725736)) (node (node (lf 12953329821) (lf 1103512766159634536) (lf 12953329821) (lf 12953329821)) (lf 5302214727) (lf 1085498367919587536) (lf 8634085127377715462188)) (node (node (lf 1044931881915957412) (lf 7674566191972782178324) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 119311441748167) (lf 3293449) (lf 128655746220096))) (node (node (node (lf 1140957193) (lf 136353133035596) (lf 1140957193) (lf 1140957193)) (node (lf 171531867521076) (lf 8560262135479863541828) (lf 171531867521076) (lf 171531867521076)) (lf 53332220182560) (lf 7527136358968959959068)) (node (node (lf 1270031589472165906) (lf 8634085152666482901082) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12175256455500821782594) (lf 1925227) (lf 9150566937645734903848)) (node (node (lf 11476983971) (lf 7305658325498614562824) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 2023651) (lf 8043645206227906461748)) (node (node (lf 24741830492172) (lf 8191291199919214952470) (lf 24741830492172) (lf 24741830492172)) (lf 136903762043093) (lf 3244321) (lf 128656551526476)))) (node (node (node (node (lf 1597603) (lf 136354072559706) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 8191210142822503530532) (lf 7449468971) (lf 7449468971)) (lf 122610245066907) (lf 3211591)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 106115691323553) (lf 7046996005) (lf 9150566931048665137180)) (node (node (lf 990878240020267148) (lf 1103486371706159116) (lf 990878240020267148) (lf 990878240020267148)) (lf 44535388921869) (lf 7584211047) (lf 105564659515436)) (node (node (lf 810742502000967812) (lf 8560172030501967134728) (lf 810742502000967812) (lf 810742502000967812)) (lf 5704933443) (lf 2039929) (lf 8486457135990288580660))) (node (node (node (lf 1188972292932182020) (lf 128655746220096) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 106114751733905) (lf 8781442903887011250214) (lf 106114751733905) (lf 106114751733905)) (lf 14832803997) (lf 6346436651858344083484)) (node (node (lf 10537312389) (lf 8634085144969901506636) (lf 10537312389) (lf 10537312389)) (lf 15235342531) (lf 128108608413863) (lf 8264952085320225423400)) (node (node (lf 12819095703) (lf 1103489671583268896) (lf 12819095703) (lf 12819095703)) (lf 130306155323533) (lf 62129789796432) (lf 8855355984270085161004)) (node (node (lf 57727112224777) (lf 6494001588452941152268) (lf 57727112224777) (lf 57727112224777)) (lf 46734747664404) (lf 7919747166) (lf 9150593965840568942644))) (node (node (node (lf 774704907479523460) (lf 8634058116775067467840) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3557187605) (lf 8781695105466144456742) (lf 3557187605) (lf 3557187605)) (lf 1008928926708973726) (lf 7822230220953321111580)) (node (node (lf 14563942551) (lf 9150639019429028773972) (lf 14563942551) (lf 14563942551)) (lf 118211393151171) (lf 8121032745) (lf 112161460944936)) (node (node (lf 123708011454621) (lf 7453115184498247565320) (lf 123708011454621) (lf 123708011454621)) (lf 7449862223) (lf 1085497268139327664) (lf 1474612)) (node (node (lf 1400875) (lf 7305649324896429572116) (lf 1400875) (lf 1400875)) (lf 135804116066455) (lf 3293453) (lf 1753174))) (node (node (node (lf 2214731785) (lf 128657088397396) (lf 2214731785) (lf 2214731785)) (node (lf 12013887643) (lf 8560199086184591867974) (lf 12013887643) (lf 12013887643)) (lf 1013431976714764496) (lf 112160655638556)) (node (node (lf 14698111123) (lf 8855491117547673960538) (lf 14698111123) (lf 14698111123)) (lf 120410416455883) (lf 60480320782378) (lf 98967589650476)) (node (node (lf 15235113123) (lf 8191102041038283653128) (lf 15235113123) (lf 15235113123)) (lf 101553901350691461298487312) (lf 1859763) (lf 112162266251316)) (node (node (lf 95119232770189) (lf 8560036935707285307424) (lf 95119232770189) (lf 95119232770189)) (lf 16711885015) (lf 3309863) (lf 119860995244116)))) (node (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 8781532974780047196196) (lf 35737416605713) (lf 35737416605713)) (lf 999920078253867162) (lf 3195211)) (node (node (lf 12013707411) (lf 136355146301546) (lf 12013707411) (lf 12013707411)) (lf 106115624206496) (lf 6979878948) (lf 8634112140179386712092)) (node (node (lf 4228128799) (lf 1103512759985618956) (lf 4228128799) (lf 4228128799)) (lf 43985633099788) (lf 132507192090855) (lf 8855301941074556616748)) (node (node (lf 11275657378) (lf 8560199052099731406856) (lf 11275657378) (lf 11275657378)) (lf 14698586323) (lf 136905775456473) (lf 8265105214304626065460))) (node (node (node (lf 11342585993) (lf 8633995066380284166208) (lf 11342585993) (lf 11342585993)) (node (lf 864788446778294416) (lf 8560172046994641551398) (lf 864788446778294416) (lf 864788446778294416)) (lf 53332690034775) (lf 92369446043676)) (node (node (lf 14295670933) (lf 9150639015030982262860) (lf 14295670933) (lf 14295670933)) (lf 1613893) (lf 9076870068535266394278) (lf 105564391079976)) (node (node (lf 53330676293661) (lf 1103509462792863776) (lf 53330676293661) (lf 53330676293661)) (lf 8707800064226900869260) (lf 132507192107185) (lf 8855392013067104190508)) (node (node (lf 7046766601) (lf 7010555458514021908492) (lf 7046766601) (lf 7046766601)) (lf 9003002018649834406036) (lf 3195139) (lf 9150639001836842729524))) (node (node (node (lf 918828892453707908) (lf 9150593972437638709312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134152566751396) (lf 7969885249331675054128) (lf 134152566751396) (lf 134152566751396)) (lf 1843297) (lf 105563585773596)) (node (node (lf 14563942537) (lf 9150566962934502342742) (lf 14563942537) (lf 14563942537)) (lf 117661570228418) (lf 132506789404841) (lf 123156577386536)) (node (node (lf 8265006124671624773776) (lf 8559964864919107715080) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16040730831) (lf 811091) (lf 119858847760436)) (node (node (lf 15772000427) (lf 8191237155624174780436) (lf 15772000427) (lf 15772000427)) (lf 9076770979996205891734) (lf 3293455) (lf 1917034))) (node (node (node (lf 5436088337) (lf 123159664394326) (lf 5436088337) (lf 5436088337)) (node (lf 11946770586) (lf 8781695125257353756746) (lf 11946770586) (lf 11946770586)) (lf 1013430876934635680) (lf 126454307012636)) (node (node (lf 15944730714125) (lf 9150621011627589025888) (lf 15944730714125) (lf 15944730714125)) (lf 129207314784459) (lf 1062978719843958954) (lf 8855247897879028072492)) (node (node (lf 3557105701) (lf 7453250292487068925960) (lf 3557105701) (lf 3557105701)) (lf 132506252353741) (lf 2007253) (lf 123157382692916)) (node (node (lf 130304007577741) (lf 7969876233336327274528) (lf 130304007577741) (lf 130304007577741)) (lf 16711950553) (lf 3178801) (lf 131955623329876))))))
set_option maxRecDepth 524288 in
private def p18822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11944ff4b83810e07d402d4b818b1216e25bfc09116fb04b40354b7b86d20b9251ac50309f5263e5bd898f035e28d25bdc1bb035606e44bc4b7989a622625bbc3a11661176e242849c83b3176c168416382c607ac0ec4b7580ce14a25b9c2310a1a2dc6028820485a70d5425182d2845314d41144b6f8262028c0664b6d86ce0b92170c36105c12ba608e8ae901912dae02383228f8313d414081d704f11af62ac85b683ff07fc043805a8d771aec26984d50d791aee3e084d70d752da630f82a096cf0ffc2d44af385022bca167c15b085e0b3a30fc61f08fd2d9628b853896c70e4c1f383b496c3120c24d4b5f87fe10cc23c4b5d817209825acc57316b12d6e26b859c96b302fc1304b578ae609825aac3a1083d2d4e1cf83bc96a3140c2d842e185660b82167c47f08f20a8430f829c85930b2400882ce969f022402d4b4d8b2216925a5c44108d52d26214839f077d103e223840e968f092c1304b45847215425a1c39d07812d061ce83be967f16042d84b3d83be09fa59dc3e508ed13de28a84f6967315b42d84b3782ae0a7259ac42b05fe1072599c42d166303cc20f440b8882102a597c23905412cb62b585b082ab05540a3806a965702ec1df4b29815a041a593c23305412c960ef84fc9647077c13c4b21849609e258fc2330aa52c761b8831e963704fc0824b19890a13e2206c39508192c5e215842295430c3418882ad154111c60498470962b174c30b49c180f601bc03c89c0937f084410d89be8c2b04bc049861494eb16040ca4611804201e40de80368bbf122c27d4291841e0a44142c5df0c220a122f5c02105a6176e2ed80388a63009402c441788a20e8420e40a9882e02a228ec53109461472224c3a1084e112420e402380ea008c18d804c8927124c2f54a7394ea0d2c1a98a7294eb29f41a48a74962710dc2d84b11856e0ad42bd4b0f86b60b82586c36905c12c2e09b806a9613141427f4b078a9616c2582c06f003a00e222bc09107120e2c2a5845688e311c40af4b03886a16c2580c28700d5187e09d861e95ff04ec5544ab3854a0b4231ac52100d5026e04d80cc8c6300a4020462f855e0b322fac50309fd17662fa85d88c5b10d41df462b86b60e222a3c5470b61175e2be85b08093175c02445f58bea18a62df826c87c30aac16642b18a0e0812157c2b1055e15ea100c2010b6103be0498388812f025c0774215817a0f82077c21501dd0dce03d8372818f04740634003823a000a313c6310c55182631886088c27184c313460d8c5218ba305c6290c1916fe316860a801718d42df800a954715f455143bf8afe0efa1e2c57f07890f062bf83c0877b15fc1de43c38afe0f0a130c58104c1098e2c082628b4715f42d145a78afa169a2d0c58f0b412abe2c08ab28bf70acc55745eb89220062091c5050b6103be09180ef03b617ec2f546118c52184257ec1ab035e262257dc4430e85071601481c495db059c0c94ae586be14a2202c4050ac918ce26f80408bc302542f0462387362a5230fc0950c2b0d7403540078016001c2ea45d18ba201322fbc1cb0a9a139a2f4c53506e9176e30a85c680c7018c2e085da8bb3084c57245cf8c2e170631a861e835b08d4035400580720014168419b803a01320ccc0630bb218cc3118374800f18c42e0400380ee06b410685cf0c5217dc0cd8007000606622e7c5cf0bd22bb22f6c123050a03bc30886290bd917462e8806295f3019411f46198b9617522fec39b087e10222fdc62d0bf5175e2fe86290bad07ee04381fb0c312bde0a7811295eb056c23f45c58b8a189a579c13d0539170e2fe800b0c52170a06bc3e301ae0f622efc5df00c52bc62c58aef888616ea087c085021d2b8e1b584588bff019457145cb8c62172a2e9c6350ba5089e2ff82268c3300bc02b45e186b601aa2eec157054117462ec86330ba1171603185c50bc1067603182d30bba18c430c416582ca0672576c03700020312575c35900d52ba657480628bcb18c42f24ae98bca18c42ee410f821e2b8a2f1c6330bc52b9e0a782a08be718cc2f946158c6618520ccc0c5006e178c31985c683230644007819895cb05940cd45ff80c617fc31985d895c700b402b4ae182ce067a56fc15b05412b761af852c82e705c40b9857a82a710e40a94adb87fa169256cc57f0b612b5e0ac806a95ab16142dd4ad38126057a568c4e3047d16862be85a0959f00bc0c94acd81722b2e2be824b04c12b2605d811287e315fc1ce83f1086e02ec1df4ac78afe092c05f8260958b16441fb85a58afa1692561c57d09ba163c2d145a189ba1682560c27b04fa09440f14abf853e2af611e806a957710e402781550229054e0a9804f02290e3e2b48a96870f0e1c033838e82d705ac0b4827e957309fc55bc16903c52ad61b082b30621097e2c0825e8bcf18b42f34ab38496097a558c12f08b12abe1b082de955b164422a4aab8a9e2aa61b5806a954f10c41a04aa58ade15d41ee4aa38b1e169a550c43106852a7e28685b08b5315f42d441c5811a071402043e18162061c00c43db87c215c41ed445788ea16c222ac45700d2115254ec08f00812a6e097847106ba116254cc50d0ad62a5e21c85b0952b0ba42034a938ad61434548c4310b612a3e174840c815302a407c4a8d82de0692545c43f0736101a544c7d707d61f6a543c22103d9) (ReplayFast.packedGroup 6 0x1ada498c1c901c118ce1738799081a1eaa2d6c37f1541000e00d8311002a03e4094813100ca0ae455a82e706520cb423d80030967075c58c40038022000a233c85d0816215a001c5530aae16c4296857d0ace18cc25983e3000610042338892895f0e545c6429f846624ac188801505720aec156829f126224cc2d683270aa6155c29982730af612bc29649338b620d0c2b68383160209ea498c23312560144196806b0b620a1c497c56d04f50a7e13a80f902520a7a495c37b12430d942a9401b9242006a0aac15500d524961f683b88137026c0744921885603cc54c841e923314545f5401b8036246248fc2df098d06de34988e1121606da48ec7bd1237134c2ce49198856245e596841e922b134c5e1491387ce220a378c0ad07691aee13386748d37099c3e740f7841e03dc5788267109d03de57888ea803703dc00d4357921a211211ac15b08f5086e28b8b8081ef10ac17b82fb01ee077448780190702014423d83430122086a116c2671201086e01a8208841f2404026c26710b9006e026842b03ae0b9c2d8801b1632234200dc57d03ba09d407b893105ee0bec18981e5045a243c00c806d012a024c0478383003608242948031031613b4107821b06ae1aea116c1dd04ea03dc026893108560bdc17d82e7062607941a1890f00322f4401a802b041208d4116823112261bc40cf8915015a2ef434d491592722442378c6f104ca2172489c7b3177a1ed2486c26711ad242e1f6889e92132c643cc468f815a1a0e09f81028c2305fc24f45d1963221da071c04101c514ce119829a89b304fc2374227815a04fc49041bd815a04fc4e5828d139906de056813f13a1057e1f683e7110d049e094815e809b24c421582f705f60b9c18981e501ee09d40ee85b10afa243c00c806d003606dc04a8093064a023c1c182090a5200c40c584ed041e1aec10d8357024e01342ea85cb037a040434741bd926e24d4308890c824f245c484891b123e24544df8127037a089a1abc57d015a18fc34184d90d09086e4968927121624bc4928127037a086c113c3570a66089a107c93f128e253448e8945129e048410783570ba106de00d806d0afa075c18981e5068600cc01a802b0412024411a822d09da24ec35d8913009a17542e58919125606dc347c6410d22136434741b78202243449981b7007524ae0568b190d012466496892b08ca2482489c91912361194489493b927e25342328948927324b449589271246242c1a58075024e08645da493185ee0144487c0f500d519c6133867088cf24ec2308467127916ae13386a4800724c44a089391286000c48743b187ca16ac230846713fe0ec44e945ab8b5629ac23189fc93c70fb41f387a4927724ec232894a8c370fb43c345ab8762278c23189ce8a3b16ac30d400580f60012114c08104510d561aa851c97e7141c5f94bc58a2a2f125afc15116bd2de62668b78881f0e6c2074c29885a30a25ffc42917fd2c361a38b0c883304d420c4be788722f9a5bbc4cb16c111c62168b76825f04bc238419b80de066a054c135015130766108c1c98570c34185839f055a0f0a598c30d06160ae45984c2981e61082613c5af184b03cc611c41f0af209fa610c067183f078c00b830a983b016c60dc00f03c530661fd8476982f055c5e34bff81e62ffa60ac18103dd304e2708ba6982313242d14c0f802600340ca41a182ce0682606c1c115c1026e04d80ea88b30dac09d845898170b042ed4623888e188a604c27f03e62ae2603c2c10dad301626584d3113514c604185309807192c160864c980305a40c94bff873e107a5fec57b055e123e247801897f70fb42ce4b0d854e0c5417744b189622c325fcc50509220bf427d46378c6e05f40bf86448c6f18dc0c0863897df10cc5f74bf7826e0a225fac16703492fce0ef820297e30e541d94419883203e22e2c4730b610d06215834086ef17141bb409980ee0262062c57307c5026604c80c482cb084c0b24bef8a1616c24acc11d028503f64cd831912b1031607e80c497db15d42b783de898b160454b44c1898a15bc26045e5886a2d02062c01d009617542f280c497d716142db4be985fe13ea5f3c50d00aa0d0a5f2c2a905dd2f8e0c0849e97c31424281830a97bf120c24c4bdd88562cfa5edc13d08d52f662c585ba94eb16442d145eb854a17aa184c4150611186e53a8206800b173430d800497af019c2964bd5855a0c220b9c173033d2f4e042810d00ad2f46156803300312f3e0b781e2979b10ac17b8416953f160454f4bcb82ba0e0423d4155870205545e34bc9890a12625e3c43308f52f165dc855f09e52f0e2c2859c875f157c1d7849c978316bc5dfc115022600b402d4bbd8a2a2eee24284f2977311042034bb78a1a01541024bb5803a17425d9c57904bd2ec61318baf81b20a825d6c4f1146d2eae160849e9753120c2b24ba78b1e168a5d2c3ff0b490fce1f98b4c974708e456f4ba182b60a725cfc2c109312e760bc849e97370b041d94b998156045a5cbc48509352e5600e8036972710f456a4b91872a110454a4b8f838a0a825c6c4410811186600e80390c32066a5c5c14f05392e262198b8782a204525c2c395076905de0b381c1034105d60ba81770af529b62bd817704fd0b561a782a905aa173c1794a01817a098a4ffc9ff08c2119c50049ff94da)) (q (ReplayFast.packedGroup 6 0x4cc09b827f0ae60f8c49c8af11005119e13e80ed1652103433341b78a222eea07bc003121e01a418882b90bae080455a81b7050204cc09b827f0ae60f8c07b41b78bae08040348311055a0ae455a82e704f209f42b6857301da04c454c83e30686083c0218467036e04fc3354659921e2e1c03483110572175c0018ab505ce19641408133026e09fc2b983e3139a24e43af465980d20c44156820105ce09e413e856d01da2a641a180430ec2103432c8b1b0edd2e1e0018b87167209fa5c3c003121e080407c825313fd21562208ad4909b21544e7884c96e313245cb49cd8f6e1e9c3cf858513992a4e22085ba840308cc101820512560cb410083110ada005413f8279026603e2487c0030856308c07a890f15252cb61028207045e065254cc329160e0812549c5b10ada27fe1448278921f10ac17b85b116e615ac487841e93fb137c0ca41ad835a2dc403549d38b1e131a4e8c35908ed1e162698784939f162c4e6c4470b75272e27085a6929b003400880f900d20c424a4c4d3113d251615683fd077924ce06583da923724fc480479984ce09a4368404d84ce24e442e401b80220652001c0030036089c026468f84ce1f1a026c9310f321a3c49986d50f321a3c499805508720b9c48d8939009a054408a8945178d246e3478799123624ce43b893300aa10e4173814f12960452499c05511ee25242c284d317f623ba347c43912661a3c2eb88d68d1f015421c82e7127225341ca805508722ad41738901081a101c0768447022e23840558591076e0ed415f83e517ce0f641ac868e9393033c1ed49bf87460062499c4390bae23e248ec3b9076609641d742279262089a192c9330649089e00d8003126610e42eb879903ae0b9c48e89bf11ae0c941338226937f24cc21c8395137e0dfc5f38477057e0f941d949bf8872175c1738939064a083a4a7c3950872175c1738bb91201247621c85d7123a1e624a2c359070225123ccc1d705ce2c6402a843905ce1eac3cc890d129b2e1c4a5c0ed0819252621c8157179604545e380f115d5251e49c87b69267015421c836506220ab45f3838300d616c4078856d022a04b413d414d829a0452192c055087208cc58f892b064a0e0c499894581e201aa4a1c4310bad25062c983d8927b16441ec44ab835212aa48ec8f904ce215c119829b054205644958b7c9237099c42b489587da2252474c4c91785028e09880a301f123562b183b49133024c1c6468f87460c42001c8990006006c55a82e703ae246c21885b10ada159c48e84b30862075c34788d511ae134c5e183e504ce11e40ad82268d1f2a4c34788e90d022a4c21880ad127a0e541da840d07ca03b423b847904f60e041bc8b7c927b24541f283e907b2236a474c8f90d4a0e5405683b5080e0f9422383d911d51a3e47b868f120e0e541da83e507d20f64474491d92362a4c58c87bf0f32161448e83e507d20f643d0491b96321ff440d893d123624fe49c88f8927b24e447b491b8b0a0fb448d493b8b5619d249bc0ed04f524d624184cb09311f3e3e788929133006c44c492f848a09ea486c7b30f3224e43d548fd8b12145c2db489983ae0b9c58c82e70afa16c4218889310ee1f3e49c888c8ee305fc37146a38b1e12f2347c6a3015a2352319c5150a32226226cc5150a3223f20eec44108862302001c01b053e000c1bd836503ba154a1d8c3eb10e10e9649c877083bb08bc0eb82e7126e2c640ee4357874a15ea13bc28904f507d613388f8823700d4166400380360a7c00181f50b5a08bc08d893103bb20dc13286cc82370b9c25982e703ae2424071c7ab00a324e43d9400383ba006c1888011000601440fb819501c6046c18882ad06860e0c49740e383ee16b4188801103ba038c00a80c3053e0b9c11684b3106e083c3fe85ab027e02b413389d3088223e2116c9310f05046e193811a837b15cc13d411b8aa6155c26f852c80a3077400d83110022038c00182b9053e2ad40eb82e70412010c1948051065a01ac49a811b027a2df4095827b0ae60f8c26c8b190f9e0d5c11681b78d1e18ca08dc2e700362ad414f831105720aec15680150022030c00181dd01c60824194832d00a201ac49a811b03ae06f4140827316160ec458c87cf041e24342978313036e19ac056813f04ee2bc44e98a8d0882164c46d43b183ae2c643cc87ab0cb61dcc3d983b1088204fc23541bd83ae24dc58c81bc92730e545dc41bd8f9e206c0de87fc926f2c643b2493588f624be2d88b7d125d1a3e05681088c671a54545869289b32c643d587b315161e8213bc0ad027e274c4e589c9139e0d2c1068199810206620dec1bd0b55038e2eb84d9065a0654104400380360c4400a829f03ae0b9c076827701f201940988129000607d40f9822f0b5a038c31984b3002a0044061868f06ad1b5613388448d1f1b542d5868f041d1b5633a885d10ae1b5422080ad02fe276a071c311002a004406182bb057215f42eb857b064e163c296854f0b3e038a113cb191089000e00d8003044e24c60eb890b85ce2c6226cc4e30bae0c9c2ab4227926a0824188801501f204a4098829f03ba16b418880150022030c0ca893106de0c9c2eb8877106e083c48584d90b5506de41b857b07c610040db889307ce089c4a584410d2924c64988556926b03b40eb863385ce2c6431946b784d6) (ReplayFast.packedGroup 6 0x195432b864d05ce1a34349868b08ce12140c08bbb0936144426486410daa1a42320c4c909ae19045a286708cab0a1443b828502121952331cc110935195617387790e0e192e3f28411808e0c7c1b7818117762e5c0f88511099208742aa4285835a210423381090822195414285ab8d0e193c0c082c10b561a9424e855f09060ecc34f83e50b4116ae24f84cd093a1a7c2af85ab07650a1608481ad10821044173866305ce192c60182848cc707ac33146558cb619541738328921319540f5c2c116320c840f58c0a908310b461244118212104417388bc8e6b02b423382e710821cd43a982c107720edc1f28391072624f43a248bd8e22210631e87ee8ea31a4c3a847b38d2622f2208c35302121042369c0670da5104605682e708221ce419487b2907b138c2d147b383022e5c12d84c90ac60ed41f285a90fe51ce6173832908ce0b9c39c8bbb0d26144439984dd0dab19642a782bb0d45104605682e708221ae60c08b9704b6158c347c59b07691046194870486a70b9c3bb832985820a162428bbb0a220c744e684988433307459880f3022a01a4560814f051106b60848c1d035a08643bc89310d1a10b407981150bae235c0a786d4843306b408481d7050a24c410c428585ce075c0d6890884331cf43d988a2835b06b410c810903ae0b9c498865b0c9e1a1c0c082c1093e13240f6831d043a0dbc2ab42198652042435d8c1b03ae03ec0618219050a24c40568467107a175c21384110fde0b041dc83e5127a244a142c2e712161a0a10cc1d705ce1a3c25980ad183a2f3c2338219084e1fbc16089251035086614585b10ad624a4491892d1222107c1a980ed04ea040c493812100e2086414246758302302a194c109183a075c17388410d720ca458c86a5117e10b407981170582107c0558391076d0ca635c8109183a075c173890f163220fc33a842d01e6045c160832901560ee2487c6b9021230740eb826705ce2c6432d842d01e6045c20f8329015623a61c883b48d73042435c884103ae0b9c34789311079210661086d3183d20f63a987b3117d1b4e1ac836507b22b442a746b98212075c36982e70d72242c38e883f0f67060437ec04703dd1b4e08482670da50ca61f282e7083e2d5415c832913a20c2a369c2e703ae1a3a367c8e90a9d1aee00981e28d1f2c64341c6fd0f1a18f61608415808e0c82116c02f00b1042648781ad045a04242eb841504fa09fc12886830c7a0a22341c06500d20c2c0088059165919be347875a8213243c0d68109045a18f43bc868f1001174613486d28213243c0d6822d0c7a042421385d1184615b407a89fe8213243c0d6822d021218f611983d904060814185802f002e01640448b1f0aae27f42964109845a243c17381090c7a240442e82670f6518f6337863d117119be337863d107919be133863d0f15042648781ad021220a433786bb0cb519be31c8773107e02b416089248c73099c3c14109845a243c0d682e70c72042431e86888213042431e8840821304fc33780ad0d060424076804304fa08141408b868cdf1e3c31ec2c1064225042ed4639845a243c0d686cf0c72099c33784850582126426484d7153218f231cc655090a0b0424c84c909ae18e454cc22f040608142ab818b01120162367c3ed05ce2a643b580ad17762f0c288826909921544492822f05821b3a54cc13f07da0b9c54c4b87843a0a5254ccbbb08de2f0c28889cd86de13242a7494182f2010c103492188862b52427c4cd17851a4e28c8bba8ba3109c2d843d986b22482116c1d705ce1744116823303ae243c1738b190fde0b041ec45ab87ca0fa42d586928d470d6418545ab874225021ecc31d06420dbc0218557041213245ce422d83ae0b9c2e885ab074208b40eb890f08ce06b417383d911e62c6435182c1077202b449d46a3917e099c41f43d987ca0f641ed85730ace2fdc13d84150b6116ae0eb82e70b56174232cc4dd0d4516ae11681d7121e06b417385ab0bae109c32c8b19109e0b04489869907ce1a4a489c0ad1532244c470484f91560f9c45b465983ae2c644e680ad0cb2213c5b1885c939b1a4c42486868cb32c6405689cd0cb12ca611785568cb322ac32c88b68b5708b40eb890f035a0b9c58c85ab129a1a9445f88eb015a0b0454cc393076d25361f488828b572c642d5884f129a19d22d5cb190b5602b413388bf139b0b041dc494d87261bc248bc393076923ce2c883f707b1213632a82c1179121261c98b9a8d732c643b9466789ae1ae232cc13f0a3b110c235446785660d84185432987da0fa458c88e0835b10b4098c0f3122d03de13286f2818b000c4878201018a0cb41028207045e03dc144806902660c440b5801a81ef09e413e8251129a0652062c003121e080417385d7018a0dfc23d84770b6204f428e83e50ada09fc13c80ed050206b41b285530a9e087426480f7052a2f0c42440f7852a103441840c58006243c55a82e7170e01a418882b901ee031419487f8818b04c40998137018a09fa098c27904fa15cc09883e286531fdc54587f481ef000c5c3890f00d20c4415683290686010c15c85d704022ad4173865901ee199c2338281026604dc13f82450ae60f8c42688f3072a12142b28585103d23ce13388f28a3b04a4096827c8653004400b832915320814117851c8ccf0d0c02184670502))) (q (q (ReplayFast.packedGroup 6 0xe6634988fe872f1a4c47a422781da075c13f40ff8aca095c1da40f78a3216242db40498016011455a82e7009203dc07f8227072e24e440f43978e9a1a5c0c081eb17762e5c45985110a3213241c7843911ea16c42b384bc844f0b9c11389390e1a19945dd84c909ae14445a286c8844f0b9c38586651776132426b8511168a1b7207fc2e70efa24e43bf40f78092011417380f701fe0e542428bbb1632075c203840d0b660e5a07fc0ff0e36216c0c08585090a1a2c12b83af0ac903fe133881681ef1d7c4a383950b0a121427c856503ae09141cc4049808a012411983d9061a01460628003176d0126005804500a2012407f83c90d3a217c1138bb7045e03da1e4c04505ce03140018bb7045e24e442d82650ddd03fe07f80c500062edc11782670ba103fe02282e7018a000c5db8939045e1e62024c1e505ce0c341ac836501fe0f2402488b88793079449c83a5809222ca07fc0ff063f099c41940ff92721214133883b0582126426484d70aaa08bc3684051808a0b9c02880ff008a0b9c0628003176e08bc18f89390d6e0e9218fc76f04d61ad2028c2e7061a0d641b2805101ff251c3d740518efe0fb45e184c909ae24e42aa822f0d69002e07f831f008a002c07d82e700a20f242cb873506a61f3a1e4c051015a03ec17383c906a622f21e4c91b069716b40c0825b0ac2158c347849a80a303ec17387ab0d060d4c02840c386fe0c32005c0fb063e0b9c02280ff0f0616d43698311061a005c00a8011032e030c005837f0f9d002e3698311055a0a8c0568ab50e5a06044ec89d713aa276c1a582c304b6158c1248247076a002c1e48617156518f63698943061916d605682e70d361d4c47c863d072a24fc45f8901076a10c434845ad8e9224e43a740ff808a03ec062830f002a0c34034835906ca2c7c0b1831f0022030c07c82ad05ce03fc056827704e61fbc16089e113be16d44ee40ff8f561e341ca82c1076e103407f8320863f0c7c07d85ad018a192c48780ad05ce1a3458c8bbb0302075c2888b9704b61324122854f0aa209e41ac828715791ab6076827c8d1b0b9c5dd85190a22248c19386778aa6153c11c84c9172e05fc35684dd0d550d4e218837f06a616c423d8069125615b414b8ac104f21aec07c464b8c9603ec2d680c5063e0114173867706fe250c498872e8cef02b41738bbb0a22146433b8181172e096c2648563076a0f942d488971272224233bcab50e5e1b4c18882bb0cb21caa332c181172d195e04280568c970c7c05685ad01f6031434545c387ca2f0a2d6c31f015a03ec022830d061e01a41ac8365002e005407c85ad03c6170c2a9854f158209fc2648297048a15b412d85b1087611f41f283b50ab616740c087388b8701a407d81628b5b01141878015061a0d941ac806901f60b9c58f817a86a70c4400884310b5a2f2c02b431f808a2ad418f835305ce2eec28885c30a9e0c9c2d886570ace15a425e45c38a321e0426e87868b5701a4173817a863f011417384851632075c2c2831f0efa0e664a5827e872f1594076824504fd0c7e1228565072a1df20c1c2e7061a0c3c034801502f72c640eb816381f2040a084c6930f5224e43d84103851209f2022c0450212142428585af05ce249c081816311461a3439e8047030207bc0f8831f03ae08741b78c2301da041409e847b11a22c6c150884482c704242858509124e01143328103008a042428482e70c96142c39141038ef20116084850908ce142c1738927008a040c2d5865a820714242858683015a1c440c0863d04b615842b1849b076a13241f2859b0b5222fa022c2e7008a07ac084850b0a12249c08185090ced040e42e8045021214242d782e7030202b458c8b9703ae132461186b904b603b42b182450aba040c1da8279027a0f9414085a908f216ec23188b8808b21740bd804505ce01261608bbb1632146c6058321063a060c0b18075009101160bd82c1008a21720bdc1090a161424382404585ce02b4190804505822eec58c851b18160edc0bd8163072e0e642e1493d8d261cca42ec10905ce21740f585090eed217642e81089253110c2db49278b5e0864613485d8a161bda420c1d709f11a965d3852c821304243ea464984720a6a20dc26710f506b620d857a821321740d6842b021219244208131124e24a40c086a506fe235617388d49263060446a492d8a2213742a746a58bae1a92494c5d70ca1249e2eb865c9083192442e81ad0856210434080f308e2175c20f88eb124e2402420c85d05ce19842598840924f15e42c5844304f6244614085ba8c9321740d68649085604c43404649924e244442e81ad0856042409882e70cbe2eec288864903022e5c26484d7168a18fa493c267122321740d6842b0262194a46ac485093613242a7851109e50536035804f029921760d682f702121d5c488842b10ba175c414485d815a10ac133885d06fe11ec0ad869a90bb1c440c0885d0b6215ac20f80f5157a2b5c150485d90ba0fb446a825a924b08e42a94911821206b43ab80ad085624444918181172e096c2648563076a0f942d487e29247175c397491385360a841438ad6922304243ab890f815a1ae438146d5957a0a82348c37f16751a2e35c867184ce1c5a32bc5d70cab14643dd464d86fe153a320c23b00d50a1628c87b0835b06b44208109050a) (ReplayFast.packedGroup 6 0x2140aa830f002a16aa11ac56104b502160a381b70006021418782b9055a0a52042c147036e058c1878015061a01a407c801705760d9455a82e700920e5c3d983990ea2104404286a083070a24560402d805a021c02b4163828e06dc18782ad05720c341ac81630006060c11a8295061a0c3c00b836506b2055415d801500d22ad417380f91582012414086930f6221543d44183828e06dc18782ad0572000c14a8182809301240dec1e304fd058e0a38003037a058a11ac42f046906f60bd830f055a0ae414a817b061a0d641b28155061e005c0f182ad05760ae400a8069156a03e413f857300160d641b2815505ce06f42d7854f07b2132411c8665172e1a4c0bf86aa837b0b9c1e183bd01b60a8411c869304d21b2a0b1c147036e0c3c15682bb05720c341b2806902c62ad400182e7052a005400b80f904ce1a4c3398289037a002a14ac43701760f0a12bc5630189058e0a382e701f612140db830d061e01a400a884102c508fe1f2859c840303b40fac28104f906de001817b8afe142458140c584b6031424e414780062ffc0a38653028e000c214857f0b62142c37b82e700060e7c214841f01da15fc2d88509020e1dda0a3c003028e2ffc3304147800615fc21485b10a12142c17387d308221c0a08dc3fb059d041e0238321020e031615f80ab078501162148ad88007000c43b8147018a011408d800315860b9c0db850902f60b9c0fa854e818b0114284811b0afa03142d84147808a142408d800305ce175c1938147125a2eea022c11b00060114100420f8472073a100cab5061a0c3c1b282bb0cb20b9c349887483eb132434986650e75051e34987968237051c107811b008a14241008003156a08fc1b28311002e0aec0fa8383064e2ce412b41f58a1214b40fa8557047208f40cf82570ae6130a11fc0450a12080411f835907060c9c18885b1002e15b412bc06b03c60a1c13c423f808a142410080030a9e07d626481f48403142411f829f040108fe2848324841f051c0018045156a0b9c186830f06b20d9400b801500220aec156815503c61de410781550e822eec33285190992234c2aa84c10472067a107c35906ca05543bc8069041e305c07c827f0ae6002c38387fb099a1992107c35906ca1de4033815500b6065c3f287f70ff21c1c0c084411442287418d89b483eb199438341558a162c7a0a3c0030236106c00187c68237000c3bc41098866013607c827e80070114001850b0a120c34187801703c60d642d7804d08f601a40ad801502a2058a026c0030a160114284830d061e005c0f18011032e0ab4151836506b22ad4173804d0f060424160872d0302287c50c8a1b1426127c10b82d306aa183430e4109916e24e445840518d261e02026c2e7008a000c2858509009a24e438681eb0fd5013638581eb0fd101262b9800b897a131c26f819e8007011408480c3009a000c0058ab500a218f40248c17061a0c3c32d864f0d0e0d941ec801700220aec1568181058208e40cf81970cb2286450f8a0d09521a7a028c0450212030c026857d0006002c2d880c508660c3432d836507b2153c11784c900a104260228003009a15f400582e70236051c54b8108828f1a6449c869482130c3418786d307b2005c00882ad0472065c446878301c604242238441158a238208dc045000601342be8ab50b620314186830f07b2005c00882b9055a08bc0ca888d0f06038c0848447088223cc47041098ee22872071c2c110d501360058003009a0114061811b0d010146343864305821842026c003008a013417380511272224a028c7490f5623e447781810b0a0fb41a5805104ae24741d784950ac9014647c88ef0b0a2fea026c0450006038c02882330099038e186835906ca2c7c071404d808a0b9c001800b021224340a3804d129d038e17380e3028e24e4107414783ea215a084c93b0cb5040e055825a8007000c005804502060424061863d0092305c186836507b2153c11c8146821315f40848a9702aa05ee19385d682ab05542a783650d49055627181478c6e2dc2084cab505ce0c34187835906ca0aec32c854f099204242428665173e24f2081c0030afa011417385b1018a0c34187806906b20d9400a8b1f02f6040a062c4390189040e55a82e7061a0c3c1b282bb0cb20ca408189390d2622d2081c693115d021622080f68093030c60b83528007011402480c30016000c042810281870d640614085828e10c423d808506ca153c264815502a2199432841558992099c0a883530cca191a0a3c2e7061a0c3c034836507b2005c00a81e3043a153c2648147047e305c0aa423f82aa10cc5e385b1027a15b413c8281052a199439041558d1207ac32841478992051c60b80f904fa0a5c2e1847c828f2f0c1f284770866058a081c0030092002c02282e7020610c41bf847b08ee0f94042806706ca0f642a786cf0cba055c11f84df0caa2eea042c311154200440428057028e0552081c0030092002c02282e7061a0d64081811b82a22f1a081c9090c89000e024800b008a046c00182e7061a0c3c034835906ca00542a784c9163e07941e483a502062c621e4cbc307ca11dc0bdc43302f5046e024800b008a000c173830d06b20d942a784c9109a10cc23b83e517860ca43c7400386fe000c0628be700aa0ab408d82068207075c20680ed0205)) (q (ReplayFast.packedGroup 6 0x1a1c15f868d0651040e60581810f3a0f9c1d540c185d207aa04bc00705f62b3404b80c104020a5438884410b2214bc081860d04ca1b341fb89ca843f110413c827f050203b42dd855b0811040e22088fd04421e341b884690a7a0f9426481028403080414a871084031104110829511fa1fbc1b884690a7a0f942648103030207b40eb8145154623920a2c5fd04022bc2081caa30f71030617d8007111a14bc1cc4097818220c404b84410b2214bc14a883f0ee6191c0c0846907ca0fc414f8bab108903061a5827d052a20da04bc71907761c72029c4410d7a0302003c4390186014c2c8831305f6025c0818acd07ee0d4c41383f107ee16440a28713090a03ec0fa80c105da13c425780ed0ece060416985db03da07bc12482470586087c003804a828b1e6c0a2873e86a7030c3ba8861028a1c7a081c5910e9623dc56687ad016b0fdc0a24097812e1c4414a80b4812f02d456680970872014c110829507e21ff425780ed0eca060454381f103ae010c08142958882121428a85bd06aa16da05ac2fb0e4e2b3404b843905f6204c28a8bbb032e06043be409780a6164417d8acd07ee0a5438b844107ee2b342c8843901f602d41a98773030212bc076829f093615642b084870b76096c04b82d286a7121428a80c0852b1c6c42b81450edd030622085bd095e13d41408352816b20dc2c884390afa20b41ce83ef064a2d0405a80c1058a0a543b58835099619920cbc2e7044207c40218a870bb613c415f86550a75040e13f8117048a040a0a2c29f0cc9014e02980ed0872030c17d868f028a1a2c40a85fd095e102446383910d0d051634881450bfa1c220a2c1450e86065c3a4469188721a4422085fd095e10241c8855b0d0e16dc28a88c48d232b3421c86910d2b200c2c585b70a2a204a348c2210886106c46d81810a2a07c42ed8bbb0a76010c15f82e70ca91a3e34788510bfa2162347c34b04fa17f420484af07221a1c421468b8882110c46e427d9096215c0cbc58b08dd014e17d868b0872030c029828104f609f412281d705a61c4438985150ced014e17d8455032e014c3478bd91011065e17d81450b76162c384414588822bea029c68b0872014c5668181028a09440cb868f142e09cc50a869103ea13c42de469197b2200a347c4410886200a0a2c181087209fc13b81d7028a045402181ee8d1b13245e4468b8d160a04560468b959a1a2420d85ba8d13162c3ae42d383020b4a343c0bb07fa0efa1a5c441069519de24284f485f703cc17d867708e21a0e229818287bf033c1ef467781e60ec42bc865b84fe19dc10c42fb885a03cc2be865b0b220e8458b82fb0ce6014c129467394da06f232dc0f30cb615e43398677861e09da339c0f30cb615e413f81d70fbe19ae21680f30cbb242c2104219885a03cc10c8420876310b40798b3308460c3c1d84053816e014c08b4659885a03cc13b8145061e196232dc0f3162e2ccc17b830f08b51966210832f022919561b7833c8c6f03cc31b431d8fbe0e543e982c105d22a545f884610639194e0bc8aae87571e74424878882eb06f413f8013002e0eac0ba465185822fc2327c0ab07ca0ed2325c06708b5191e4308371107d191603483888c87092c5ae461d851e16ea30dc61b07690e6643287271062223c1cc861c8c7b092c31bcab9155d187628a853b844214ea30dc0ab04c1185e20887828c2309dc032812d1781183641388fd104117461408b8a88df14542db444586c60c2a148cad5051e11aa03ec7e91026161413382690f921b1c0a78b2f102a0dc428a846f08d216e429d811f088a01f414845b5829e2cba2d9cb2f0d8d16b6357826b0ea916ae3bf861b0ef1159e13382690d7d0146028830f09a301441d8c36308b5057e268815f076221ea2b1ca811412119454244f984a609e2268c87309a2225a27bc14f02262dbc07244d187d221fa0dbc43701760ff40db83be89670dc43bb449d88821eaa24cc787092b0fac3bd44898f5e0fac3ce44778b0e1d7220dc44308821e72208c2e903e9103e57887a283ff07fc150440b8e9a17f43a3425384a2094c00c44078b0e20121e4c80f151e1faa1ddc2e91789031621b80c4874b0fc446f439986e2223a1cbc4890a321f045c043558ab60a0427a840906a7075c356434b8886212a194c5710776169a192c39d07de0ef2190c51709a214da188c36905bd0c3e09d8ac083eb11042058bb901da157c2ad84f90b76075c0fa430d89ee0c340eb82810d5a203c2078804818b0ff4062430d8a2a13cc2ac85b8829b0d840a6846685a7096c0f7804317310b3e2708aa285772bc4404429f8992169a14ac01904a22ff2103c0db053906de2b88ada82c7162428b8928828f134c44e4107821603e2062c0bb0789030e28485d680a3000c00581b717fe19ac214839f083e03b42bf84290b62142c1cf82e70fde041c388400b8016000c0a38ab502f60c34187806706b20d9400b80110576196406185af086e153c02c84e3032a0b9c02882e7018a0d641b2854f099219942cb82e70da61a4c33b40c58966081a061c1470006002c0bd830f05722512042c1810189002e0018147001610bc0618c188017051c0db830f0576005c186836502c62ad417380850f5e1edc34987bb0016164c54587a4810b000c04282950a1615fc5894295828e06dc186836506b2) (q (ReplayFast.packedGroup 6 0x7d40018585090a21cc08f839501fd047e13486ed029e047c2ce4073863e012c00180f304fe2ae40fa82690d922f0c26484d300e6207218fc04b05a707d4001831e841f0fc43d3879f0736111c48c87b502f62a543c5405380a6083a0facb5d00061dfa08fc4d3165e23c2081c0170325000e081800305a6047c1f583ed03ea1104197874507e21cf2197c585030216ec140827b01da10242af859b093507d6081811f07da0b4c10c81f507e21c1a175c59317f907d61f58724823f0b4c0018103023e1a6c0a0c441178611ac13484d3027a1b345978826823f0b4c001807f020503ee2208bdb065d01fe1338441123203ec0fa841115aa11ac175811f08d201fc0a083750c2617c21a5c713165e1a9a197c4410b0a06040fa8ad5050216dc14c84f106950b4e0818b5d05a60fb4003849907e21d6a176c51505d90b4e169810316ba0cbc0a78bc309a6199c59787bc84fb09f41ccc4410f460d561cd840884fb05ec59786b104fa1aca197c2d30006040c5ae8585088224645ad814f065d0cee3c28bc2865f1d9c185cb2f0d5d0bee07685fc85a70b4c5ae800705f60fc424c42fb85a62d7400385aa85a7000c0818b5d0587110412bc2910ed5087e2bf84770eba10fc1cd859d152a134c3ac82490ecd08662cd86648007086400180530fb105365e184d709a601f635a85b50f59000e0818b5d0006083c3be807d07d6200a03ec5850b3a134c40a817b00f9000e10c810316ba000c3be814d043e16142ce84d304d2205432486c6843f0a0449088028007040c5ae80f3157209ec13f821f00060fac1f687f48007000c1348bc30d4e132426980730e25000e5e781d7050e0a041d885750ae2000a10fc007043e091e1f589e30f21087e140858516b62f0c269814f15e2103c59786b2829b0fac1f688c08007060421680f30b0a0b4c2dd8561087a110c24d85b90842133426985110006053426388e68433040c5ae8219057603cc12384708433040c5ae82bb01e610b41d8827b04fe09dc2b5830f025a108410c8115065e16c2081c04b07e20b0c201804b086e001c5ae81030882087c0eb82fb01da102c20481810722157c12b42fb84f60a044e785bb0e8e157416941038f7e1e94242810315150b0e025800705860bec02983c70749014e079805303790bee0258007041e205a161c0070586012c0038277061e2ffc40b42c381e6205a123c45304ed083e1cf83b082a706140c6801880e72f3c10740498492119c024404b800e225c02580070e29014e079801704f60a1c216847107421144211806b02a60c2a025c33b05f6190c0398245000e0e6412388290302096c1d780fb090a302c2b28589102e012c0fa84f100a5091e0c0825b015603cc2168af680e70bec3218007048e20a400380fb07320d541cb804b03ae087c40b404b8302176c1618665090a13d460a81ed0a2a01cc02585d50c4e06ec26d4399800e1e1a1a5c21d03d9091e41480f304fe075c13d8281085a1da41698b190aba0b9c123433b800e1c5418e800705f6190c19d82451052205c25780ed069610e40fa805309e20b4c3b4433b800e20a400382fb063a0d2c00382fb063a0cec07684af11210cee003864306750d562088353981606043d7434b902e03043f9433b887209fc0eb827b04ee04b408a8043182a1da218ec31d065303cc2bc83b10d062cca192c0db07bd0c76079827f063a08641878182863b10b407982770cb20c3c098430d8a2a13540f342fb800e2002176c4d303cd0aee3e482670ebd079e5cb853903ce19da14fc8d506750a560c087c518161a6a13ec2e9151509262848a9680a30b044364007800e224c5628050844f065c5dd409789c2098432785a680a3001c0288097159a203c07d828b090a20142c5839b088e273c2b287610b6e1024124851b0bd9025e0038051012e203c3f586231009025e0038acd00a210e404b41eb844e2c6204bc0c30f961c3440e8097061906de223846e812f065c0c0876080a32b1421680f3000e15f4028863d0b62025c1d8850f0aea15e40a9827b04fe0a1c0eb8bcf00d60bdc614836b06ce274c0db405181e601440c141b789b219da028c0f3076215e413f81d7085a0c3c32e4007958a001c02881eb036e09f42e882ba84fb121413e80b5052a110420881f501ee040c45487310b1e06043314295852a1d0c4608675114d0a563f480c50fed09f6242827d052a07d4081880a84fb200c22186951029025e07983b10af209ec143857d085a16c426880b51852025c22d41eb81e60ec42bc827b05022bc440480f304f60a04578827f03ae0e5c33b851503d62b0c4034051800e2b34028841b0d1217442dd4051800e2b3434480f3076215e413d828104fa0144123427d850e0a042be842d0b6203cc287815300d60bdc123cc29087a16ea100c23912220a6a0f5caf1101505163ce87930f1203161f38848816b10e40614097829e019c5e04007800e025c56680c5028a02d420886170e5a164418e8877086e0fbc19285a7057e13245f140b58fde110407b80b50e6e1ccc1fb85a0816b164405a8776828b07ac20888090882162c5788145151617f42db8281179e040c07685110902120c13d8827104215cc26e84be83d71fbc24281f50fce040e2c58af10bfa101414080ed125d03165628acd000e0bec38587e91026040c3fb8437018a) (ReplayFast.packedGroup 6 0x5440eb8043122a07ac133876683d71dd460a871e83cf054c12f41bd922a21620dbc1571666113422586d480fb0b043f9405380a601f43f141838af2000c0798b33089a060a03ec0030ae62e92029c05300fa1f8a0a8cb890005047e1ca861a81f70d3c2f5407d87e6000a039c1510005014e02980fb00e601f408f88eb109222fa08fcb5d0fe619441a9874c80fb000c02980fb00fa055c21980f3023d01ce02980fb00fa235c452817501da03cc4678073151d05d600181570866047e0de827f022a003c5c182a080fb20040ba807d0ca2047c456417581e6196a07dc0030866175c28780fb02ae05d407880f308662d7c1ff845d06fa11fa0bac00302ae10cc2eb827b17820a1c0a2c0670da903ee07d80ed01e605d40db814503ce194445541e7872a111c20441b79162236c42488cc82eb03ec0798acd02ea06dc3fa865110c506de07d80ed088e0d520bac17511821d0c45386750f3905d63fb839300fe0eca07dc0030866175c308827a80a7014c07d410d81e20c3a07dc0fb021a047c443410d812e224207dc829000603ec28484c50262002c28484c506fe013c0868073086605d43d288c90e8e05060c0814082eb047c086c04308661d343d7818102ea03c4086847b16e22aaa0bac18104fe075c0f741418a120ecc15f829e82631424098800281f7000c219817501f6079c0398141023e23b20a0c51502821d1c0db885283cf237c47d858b0a2a16e4140827903ae19da0dbc2270766125c0f341978b1620320bac8c911b2162c07d81b7119d002e284837f154e002c1b18aa0826310cc07981311576112c226806a81f7000c079827f03ae03ec226866a810b1704312405380060214201805302ae05d4078843316be0ffc22e837908fd05d600181570866175c08a833707fe11fa029c08500a6047c4414145823e2312029c0030866030c0428053023e2212029c1450b1e14540a0872500a622020a2c145080615f4001843302ea03b428a840d028220bc392819703ce125c5f84145800610cc0618145023e231a0a2c51510e205062c584470b6d021600184330186021404b81410b1e2234447872700a6222a0a0cba50005045e033845c812f03cc13d828701f5021600184330bae1964042858f10260e5c4084085800610cc2eb86591026000c21980c30bae19644188085012e1c2c40a81810a2a089a04bc0030866030c385881510061d7c186805307261b1c04b8810810b000c21980850bad03ee00180f3157601ac17b844b1851021632c87f680ff0b04432407d91be21244594073872a0e6c46440538996144c0f3404b87020de40354049886e0efa003c169159d000e003881b0096012421b8007000609142bc81170e19012e0398049000e000c125820f00060214024c0530092012c10c80070e19014e003800304961d82024c04b000e000c12280490e1a12140c086650ff216642b283af0d71012602580070006092c2b686fb0f2a01243d3839505da0ecc40e82c104921e2a024c04b000e000c125848504a215dc2b6857901e610b45998423087a0b9c48c84f30f6a14440248284800f000c2bc807f086e001c1f28b2a800f000c03e807f01f6001c02981410d35014e21b857901e62ccc211836300a5001e03e8007105103ee03f807d0006092c00387bf01f61274148877307e2092c3d584370f4202ec0a782fb022503ee001807f010b15e41f883b080ff01f4025807f07da1ff203fc04b00fa01fc04280fb0283050440940fb800601f402580850af22ccc21e85850b3a135c26986cd0402209a042c07f009601f434d407f8006092c3b2807d80fa0fc4042807f00e603ec1f6870704d21b0c176814f165e1ffa07dc085028a01fc03981eb01f61f62042c07d07e201cc001824b010a01fc0398003049616145ad814f06160cea0a2c07d07e2000c03e8471087a01fc039814501e610b40a78113015607d448c8269069507d6122818104b50516001807304960214001824b00e603cc216856d00fe053c08980b7022a2f0c3c2824903fe16c203fc07d07e201cc0a28671028a000c1948073049601fc15d414580060ca4125807305760b0c042c3ed0eb501f603e8003010a15e41d88073028a07ae3858441123209a40a7834a828b01fc3ec407d8006092c2bc80850762106c0a2807308ee001c03e849916b6246421b80bb029e044c076827c80fb106c23b848916b6246403e4145800615e404283b100e6092c2b6841b028a1be448c81f504921bfa0a2c14505da07d421c824903d507d63ad8b910eb107ae1cc879b0f4603b40a7811301562d8a0a2c2ed0f5a09240a2408583d610dc0398485000609142bc81f5010a19c20fac1eb063a01cc001824b000e0aec24c821e83d707ac18e80730006092c15d867100ff19942cd807e83d70c7403980030496001c123841b04ad014e05d8052822f12140424073800e1c540038003048a092c242804b0af21da421b808480a710dc1e18117065630aa001c07307e2000c0f5807305a6238402988ef023f111c08f41eb80e60fc403982d303ea000c0298805101e0e6c1ba84d3103a05ec3f583c905d207aa1bac407086e16741f280bb09ed0b4e16981f4865f164c2bd831f891a123a0fac0070006225a08fc39b139e0a0449b840880e7000c40d8073009607d400182190e1901ce039831f0096))))) (q (q (q (ReplayFast.packedGroup 6 0x51c4a4890689330fdc55140438086228426a86e6885f071424282a0878b10bc1e244978af60ea61d483a70031123e1ee83650451065e0cb89aa8563077c158448d821211ea1a4c349162a008a244ca7114b213c45344463824204944f2438d871a28142308562871b118c2b14111815e04420ccc34d03310d3e09b812b053a2be204ac09507190aa61a785cf05510b7e16f84c6890b022c318445380de2e52191c517081504060808322814b02941d5409381261212202c4e308a50bee21382fa81030d3404042d18a060b421a7c34f17c90fe621783f8806f025401b434986922aca185c50d17b907de2c98404800f07dc0034243812a090a104c233061504a628582088217042c094433b8a060cea124c57f04910dce2c7891e8133047404c4109884e04221a8c87d08862222042c351062a1194586808506e50fe61fc83be890f10cc5b48b36851b0a3429c434b88660d2a242c35f16f912062c785a488e306045b043b38ece1f44133882a819303244828519120d032628a8517120500de1af83b2803b01bc00e80370b8e178c09283cd019107c602381f088df14ac27d4435886a0ef2234c1a50399119e09982888183030412f445d804a0382208c4930be906ce0d9841080a3014443c44558b0e1672000c3490001114e1178550862f265418b899285bf2c4416f444d806618ba216cc070db1028605089be8837141c2eb409d813a03e2094c09d025203e20d9c1b1036510460d981af0352259a207c50517d11036009800d0325102e1b885368813142454844078a1608cc2ab4405891a0b6c25e4029806200a407343fb86de11f21f7c68b11e10fb6285850d07150f7e5b7827a812f025c07043dd8a0e077c27f43cf85fe2c22083c129168e027408342438a8a090a1a1c0050a1a2ad4215834287932de460288a08787149c295836509fd0eee21782c8876f0aac25843b38a8a0e321d8c06900ca0e321d7c1f304810eae09b80cc874b16fc30141998a6a06621d0c46510fd0b561e682d4811f08ec2ab808f03a90e7e1e883cf0af50e660378618805700ac02042ad855a0b320d9c1b3142206fc4b241b3836606d44bc439784fe04cc13c4381829611f21bcc3ff07ee11521bac5a901ba2d5c2d1419d92d213c44bd407580ea06721aec50b0bad07865578b47006207821abc44b08f50be617c84fa86ab056c2004353815a19821a5c15708f1049e093827a83c3077c0f0819285870874161422782e6131a0b8cae1033e05c412f4135826a089a105c2170426082c51b433f884e10cc07c405b8b5e0812012c02500b506b60d6827e867b0dac29440c78916031a19dc51f0bbd0cae1ad82e48653138c2d4431d863a292c53b84a914fd0c7618e8a410946293218ec4a7094a29e2187c06500d20e2a053c0a701990b2e006801505950c3604682a082df05bc0cf430b8a16080a17dc44b13a2107217bc1ef003202c413042eb8b3a156424d42e98af215cc1ee42d187b2148427d42c3890a0b0c24d4081810217a20e1c1c315c10aa61a782a905a10b4e2458228858719dc0bc81d70405091e28582330aa108a62838b248433084411441d9887a0862063c503048d00262148b52800b0cfc2d7833c800300142f380c7001200040ec42bb8312097a127c0cd049e098214fc189155d020e034852880b7020c02d429581be0462148c157165d05d60ba8a5d052627ea147c1bd0f850a161ca83b684fb0d641c4425787460af2124c39d05d5091e28f84fc848b164c1ab4227827609ea07fc4c101fe17ea10fc0650c890826119820884330d44539420f86f6154a029c5790aee014a08bc065022d080657886de83ff1f543ed83ed0fc507762ab81dd0aa107d615581ef849a093c00c41eb827203a20eec35f071106de1ae8388832f257c1e6899882a307740a8418384ce1f8a0bac28d051e27e20a8c8c3088e232a0a6c5950af505064c781bf037606c44b5409f813e02842bd41318b0a065a08fc5670b5904364a6887681ff164c25f40f3956e2c8204bcb6f022501ce21985b08017002c04b83f1000610cc0398ac916de02ec07240c18ae6169204bc00307f6002a029c2bd04a5013e15582e28087135c26986e480171f7c001804300a6002c2bc82450ada092c0608249036e03cc027870b072a0ecc1608704809f0924242804f029a060460587e8809f0e542c285648017010c0298b5d0182025c242800301e6047c1ca858516b603fc32880970006055c0058b2f0d61002e2c280030a120dfc0058c17009e04342ce84c91555047e0ab858516b616ca079c1570b0a2d6c59786c28183014c38182ed0fc1025e079809702e9010e0298043049607ac08f8043049615b402981310492060c0a082670eb20b040608bf10df1030606082ba8283050414a870082831dbc328876c8263010c12580530262099c0a089150dfd050613382ed0ecd04c6021824b00a61c043aa866509a61f4208fc0530086092c337404380a6010c3fe81eb0c6e047c409404380a6010c5ae81bc8087014c02181510e022d7409880030f92050432882950eb105061ca843306fe05043b5415182a2014a098c0f30262196a0f5c6390d361dca0dec2670ead05465ae866e8087014c5ae804302a206f4133833a837b1dd442381bd10c20e542c2848501fd054648a805280872d7402980f304fe) (ReplayFast.packedGroup 6 0x13c00280fd10da132c43440c185460af4164831305de0c744b8816512fd00ee2d9803b0103304c1958567084613cc1c385590b4a0d642b8856f03ce158c15e403b8102007e0d3828b04aa108c25782710b7e1734582803b007a007c060829f00ad030603d89c1038e26ca040c4f30182071c060818905160a6c55b85a50ae60984150810f025a06346098527034e095425781e704e20a8c303860f0b82184c55c806b013a0d1420183010b4e020418982c901f9020617789a1010226222dec1c70b55050e03b8142806b17342df8270806700cc01a82628b6707242d6c0c101ba098a279c4f30b570a8406d8aca8b4f26944cd84f1130115fe4cf898309e226b210cc9a3131a08644d442c3821e0b0c02b43ef8d160fba2bac4cb0fb9159e56f83ff0182071422e456386660cc42eb455d81562b2a2acc09511320a821f7c8e3088e0fba113c581098e089c6068bb283f32d1c557824b013a07e41f8453d910621dc1f388928a77220c57888928a6f03645c741f983f209fa289c483173d0fae2c383eb0b3914363ef828f008e194c5cb44bf87d21672233c24b08cd12762ae84be800301dc0004405889e1272108c50b08090666108819884cf099c41243a987520c0430a841c821b02fc5638aaf02f21614023859d172e0432028c59700a111ae52d85d914a5079e0f781e6812f053c04b41e785ee004c0f344678a262d1a22ec15b174210de04d813701d1108e0c68a0087bb056c07540f581ea0f72210c0f5084610842bc8134884703d421144078a16101c10441738ada05ca214c09d1571099e3e682670ec50fc6557824b0afd0f8e11c82ed83aa2fd40e942478aaa3034260420384962abc12381198496046455741f785822daa08ccab704f1044e1438b20820b092414d82ed0aad03b62038202808f011c26687dc808f011c56381f6808f165c2b183e30b2e01440fb8ac7051e011c5d1850c808f166c0fb8047158e0a3a023c4d7000607dc0bd87030d8219843ed87d3008e2cbc09e8b4b08d6147408287d9087a1f5c076842916a902ee21b83f10176053c08c845d022508b6044822c858f2c84123c467157103ce14380f283ef165c02881f7048e092c3ea85590fad091e0fb828f0a1a16143248ba305021f6c57787d683ef0b1c0fb859700a2091c14f811a87c7165c1238050858f07dc2cb8051048e158a0fbc50d017e166c29b850d0b2e014400585630b26132411c82a1095e2c0429182c705ba07dc5a282490aaa15d42bb85690a121a8c30a83e30ce6105c05145378a1a165c02886490ac514561438b0102b21b52286c4d70d81136e29182dd098112ce14d829d02922af221ac29d0c3e11e21c2c38506fa2c2a212c21f15a5101e1168204848f2c9c2648093848e101c049853288170e0c1bd806a87f708bc5f943dd87521092008c0170022064a1d1c58502de16ea190c0e501d2009c54e42ed81260a82163c52305ba12f2032c0650c950656101819504090b162d784730a9d094e284864c849316bc2a8411b8f8609ac36040518a76014205fcb470496097c0c2818d0b0202ce05080b1065d01463f080bf0e06014417687de80a3014405f87030b420e8c1ee8661023616142ce83e507f6060424a839d064210d42f282bf058e0b14059893504a609243ee43218efe1ddc259840b008e2c741908b6b0a220b9c3ee82bf0bbe0ef62d783bc87f716142ce849f09360afc2b083e50eae2a242b3825a87bb053c05d843707e2044c5b785c301c90e8e2c285a10b3a0f940ff815b15be0a7410e82810a7a0e8c2dd423f8b0a08fc1a540518b0a2abc0bc83dd158e21e42ce8b97093e225444e84db00a10f762c285a10b3a2b1c0ff83e51742056c56f8281043a2b5429e83a3887a0fea169c3a3065d05760ae82c3846e0a8205fc7e10b420b4c05f87df0b4e1454205850d05850b4e2c285a107ba169c2ce82d30fb614dc2308bea88171f4c20587da8b4f1d5c1348adf04561b021eec64307b902fe2c28b47017e169c0ff859c8b4f2d1c0588aaf0496160456f8ba103fa3024143833f0b610f760ef824b155e2d1c59e8397042a0274248830707b913e658084f88b4314ec3e185a1158e158a2d0c7e10b0a1f542ce826704d60fa43ab86c10fae16041258b47155e06340c280b102f202841978b770fb90b4e28885170a2a1f7416987de86a3147c5a2416f86a20456220844710fd015602a8439022903fe0b780fe890f08ac56f42c38a2a0b0a1a5c157090e0d2a043c0870cf1166616482bc8a4b14940354195805e06522bfc55b1571159e0558b428acb08dc0354563851e1f8a18bc4930a0103f618b80fd062a0c6c4ab455f887e11b224ac4950efd157626b84cd0dc1156e07c809d081a098a043c68507d219ea02ec08700b915661c983e90c3514e628685d686ff0f941bf843115e90e561ca86f085870b0c29c453b8fc2134c3f14535831208ac1318baf03a914a659a857508560bfc1e782750841146e21384788a2702c40f343a1879a0e8227bc18502a6124424b43418a0a0d0227ac42b02450d261e68348862f0c5c4aa44f3838e2aba26dc50508622cfa26cc509167d13462678bde898b120427344af846e12ba25fc6e7099e226a258ca27035e260a257c159054105ce2bb85730af205cc26144a589da130a22ecb6f08b912761fa8380828f)) (q (ReplayFast.packedGroup 6 0x1be4bc898312c6256c4af8197042601c45744063937a29544fb8a4b144e295c037812109e20bcc10b806280b712245338a7109521bd2003c01f000e0324027c263004e036459782f48073097c1268468800f001c00f84e3165e04f45d1815f09922f0c1854007955e001c01c8adf0802057c14d828115c2016a01ccb47003e15241198007099202c402780390096034c014404f803e08cc12e8ab88073056c3f187db07d61f5a010c077028617bc2e58b05007200844dc404b853a03a42008133067e2cfa003caaf1596159c00380ab110609b443b4007803e13742b38581000e0f942d28ae10ae60984018804b05420a6c0ac80cf0502020c0c981031802043c00b82e3033a013c2a08aff16fa0d940768005035e03ce07e87d281db00140848a2f145228ac4f38a2d062a0f2c431404f89ba013c07980ed0aa614240d581af130a262c4c3899112a60c6c254886881e706ac0d782c2809f14bc02780ed0aa614245f08445068a03cc084c1b912da25444bb897312de25744b481e9069103ce5178a2912d626dc4f38a25146601ec230831b041604941bb40ed81da151a027c1650372013a076c3270d45020e14d83e50b4a15cc13082a102b205242b3850b042a2df41ec808301da075c0aa85110ced012e1f285a50ae60984018823304620a5c6008b20800f007c2b3804b0b4a2b842b982610062001c0148c01003a0a6c140805b833a016c0d581af1319016e4ba81b91461007614b8b20800f16942b982610ade15c457084dd0ace165c297828b04aa07941198b270a1614cc10a814902b2033c5be83d90106001c076815516f62aa415e82c9062600744ba83991375007600e820d0356016c112401d931a27b452f8a61138606bc00e40ed8ade15c4205862b0b31020e076820104fd012e0258aca80b70e94138404b803e167c26e804b0b0200c406d825d03260a840b685490b6203cc55c83f1082615ea025c01f04662c9c0c3818f0a1614cc0ac80db05ee09842bc857704e60d74203805b040a0cd4196815500772dec15e401f803e012c01d8083021a227a070c42f0601020e00f80830392072c5d84083803e0c04217801e809703842d98374803f2abc00f819b1742056c05280b102ba121c55b845d04ba16040798ab9021201ac02583570139007e557803b0a7a020c200819b003e051c0c48423034e0a2c12a824b01e62ae404d8bd3075e18a42e64083803e00ec11185a8803f2abc041803b113e0a640cd81a70516095401d808304e2182430081c715be14f404084810a4e007c10c42998336071c56f85ab0801093e12780e684db2d8c449419b955e066c136803b028e13b4011831c84db13142d4410382060b320cdc3e50076066c02384551105088e2d1857304c2081c140853a83370f9401d889f110621dc1c9855d0769043655780470b2e0a2c12a81c503862b7c0af840114a6298c0d5842f03122adc23540c9839210ba01dc051007501e656f8299080210da014c43704620a62011c15b0802057c4d38149051609540118a63037201e420680cd00522bb4600846a80f3298c03c81b9051609540f28187033e294c10682230c021824136402382b605640fd824102be10044e389a703ca008a025c5c50096143a011c02305920c4c1cc402382be271c4d3837314de17242e9802303362a0418983868107165c272810d09d900ee55782df031a06140c4830d15be2e840ad81c50382029455b825d08ba0a2c0ad8ba1014a117c12a81a704e218242f782ef0076034c04183c90192149c50589f1135a01dc4ac408382b62e8405280b102ba0bbc00c808305b22c02041c4c115ca020c19e848c861b00ec0af830d171e00ec19943af934e114c4e342df85de00ec02182df02b212140ad815f0802269c24b8297075e2c8216fc42f09e62e8405280ab08ba00ec1f282de89e700ec2178332892f298c0dc86e686e7057c20089c7160a269a19cc35b01290bbe1778aae8667100418ec43705390bbe01d82ef038e2b7c0af82a1061b04f4185c8870a3a225a180c263004e036417ac30d00810bbe01d84ec85bf221c48b887a846303a41a7809a809b0b7c17a403b8076038402685a30ae6097c1308ba7034216a42b38207050208c417742f58afe06c40b242ef8a4e18cc0ce89ad036225ea118c28104610b7e0df81af0962295c2788a4a8463149c319819d037e06bc52b420186160272070c42f0b59013655782010b1e169402682071595013617782010b1e00ec2c08297014a097405880bd063e01345ba8083075e090413f8187092e0272026c297014a02c405e831f009a019c1188aed0326005c1b9404d852e029405880bd063e09742c78581075e09040c3804d15c20b7a026c0a5017a02c42c7858100d20c7c24b804c814b098405280e085df08042c785ab0b490b0e57e899109e225f202dc2c9153e0ce402d42018076139a0cec2010db5013e5128bad145900ee01d85a30ae6097c1308537009d05960ce8970818306940e9404f807614d42d1857304be063413082c3030a15bc2b885a91826069c2b384af01b6079c0d28ab7009e0cac1c383b10ab20bd413f82bd013a0ccc5ee404f8516095413885bf0b9a013c582803d00f601dc4d7404f8516095413886050be6181c2e0825f156e0a841308527181203cc035809d068a100c180857f0182) (q (ReplayFast.packedGroup 6 0x15e42b980d68047033c06d83da8003016c034809f000e08cc11c8aaf168e00c400082dd06c20da416b82f702d613a42ad8071082d000604f800700b601a45a38aaf0062092c00080b10046114401b809d09263022011c09f047a08cc02d8069168e2b1c557800102f208e40b882970046017410e836d0a8618d42918ab700ea034c03287db0106011c0304083871a01b203ac49d00ea1b8c36c8c0b0dad000604f80070466016c0348b47155e00c40bc824b047205c414b83450046017410e82e706c60d940588063010609fc04e830509d21274049806d0002034c1c6867d0e5207c443340938dc61a4c3704083846608e460040638b260c7c263405b813e08f458084b2806f01a41b58451013a28d46044033806607d2011c09f047a001c31581b700460a5c5a382071391008e04f823d0712153401b854b0b02001c1198239078e05c45578b4709b600c456380b100462adc049843b080608f41c4834506b2153401b81b70c560dbc119805d0472016c15f80630c7e1b5c5b586a880c7020c340886b16d61cb202dc49d014a016c0318a3f054e292a02dc1af085a016a052c95b132e267c4cc83190551027e1508159053604b4003824b0a2a2d1c55780bd01b6033c04c809f05ba0da416b855503ce13a204fc3db17da0dac22882d102aa10a204cc62b036e0f6a049cb07070d024623f847d089e0cfa042c16d073d0206245807b848a0b4c00c407997aa11ba03bc509167e0cc42ab83b70aa500a602886e6800f01dc014800704c6071457340778172001a014c007029e02e401440718b5e09242a7821f0bc101be28f833b01fe031a003cac7000d012e028872f10de1bf4342403581262c9a010c3710fb5001e5578021000d007e17e81e6800f2abc00f8007006a140c59784af0292012c31a8b4480972cbc0a484af174608e4281842309c6100412780b103ce18d4249892517f20b440774035803e06142118007009600d40e9806f00f205640a481e709220694035852505b20c0c25e8bf90ae21662037cc13018100d601a804d80a21f8a01ec38b06be2bac18b4035803e07ec11b804b0846069c00384ef051609542cb8c130ace168c2d485710ae615bc0f382610546036c10380d300de013403882c9062614145fc8bdd08de2bfc0b78345006a021401e845300ee26c2038c005057a2db45bd84fb0a0216bc13a841f02de00d4079807100f600f2038ca6b14fa280c4f989ef138a0c6404c406f870e00dc5fc404b803e071c56f804b02be0a8409e80510615012e00f81c715be062421181a7000e13bc14582550b2e020460984af0536015c0f382a30922012c2d2806f05920ab4189850517ba11bc556834502de00d40388085933a0bc4138860b0c4101be02b8597051601bc2fd8005006a03cc038c9c1007901be2b88491057a01361818b00809716f400fc0e1155e007c026804b016202f4003850300de05640a480930c6a008a037c01f009a012c05880bd000e140c593829d0046148428a406d935606bc52a404f8a06153c03884fa809b001c00f8aaf00da16045a8804d02b2056c0a48355049e00c4058806f09d2140c28f804f067501be28182330a86008a036caaf0a0601340ac81491596036c2d2856f0c6a078427e404f80e2154a026c503054200a45938543006202c4011cc01009d007e557801f009a2d1c06d85a90045019631f86a903e21b5a026c04d000e2d1c01880b10926092c0bc858103c22c84089827f086e027403c8401079e087421385b10a0e0144030c68510de07c4397404d800e2d1c01880b10926007c5d381e100be141c0c9801705c6007c5d3829d0542001c5a380310162124c0f0805f0a0e09042b38065032605842c08287049609fc04e84f5070e07ec14081a30b52034c2cb84ef051609540ce804d0962000403081db0bf21824137405f878613f200fc24b000e13bc2c084ed09ce1284245858f168e07842d2857b0062027c2268b21022609fc05380a901f20a0457085290ace036c00f8403035a0e9c02f838705421404188824100da067403780fd10c62bc4433406f835e01bc51e8a4501f62922037c1d900de17ac4fa8a43010a2902037ca3913d20b5451d404381220902011c0430045013e24984fc803f122c2838215057213fa003c01f000e013c010c537168d001e557801f000e012c0108239030a030411c8b2f02920614257825d057600c4058815300d62ae416c85230216091c12483a8809709842b985a3005205240ad8401049d00a6052829c8043001c00f80210126046400f80070042036c2d4815b006202ac12a8093156e0a5c0af828b15da050423580470de61ba45b186ea8043007c5938029003e0a84593825d0162034c01085670096160400f82a10042001c14e806f058a153c23d813b157a112c0fc404b8a7e012c55c4075800207645398347150501be2a585c48043034c00f829d05020a840fd823d164e2adc0188007051616042008ba702ee067429d808300422dec57f852d068a0004026c1bf036225844b7895d12e60e844bb400180de06bc5278a4714aa27dc4f583cd000100862a781030326005c1718021037e06c44b0896f12da25ec4a8895d12d225cc152834d0946085c08e807480431424026844517c20d1403781af149e29544fb846508c60082041cb070a8a0134038c32704f9) (ReplayFast.packedGroup 6 0x200200fc013053e108c000801f040500765a380170142092c2c0857b0922080a009c021053e108c557817908ce0054563824b0002160401882b3162200cc01c85a9002600742ca833b0a1a227c025887a803b2b1c2d48583168e02ac55781790496164c1eb84490032052c10180e9082207140eb87d500b60a0400e803b005a01f401b402d899a00b201dc8690e561bf433f402d893e126c2b0802c806f200414288168067092c2c0846716220ad41598015155e00040e484b5006600dc1f9832b05ca010c17d8018806f00cc272859500761014224801880670fd41ff859480632b1c1648021155e05e42338b47053e092c0008013006600c401c8037038a0364068804f0faa04c402d828104f200740eb808700ba1cbc37e886e80bb0fa43eb405b8b7216ec288843d049211e2027c01517da0f6c12b8135083209da01bc467002e0a7c0098021006200dc0d280390b02013c1be81d308ae2c1c32080e9084e032c0084037955e000401b84c1038215442818202809f119c00a829f049600042c0804304ee0cfc5a88202807300c4010801300662d1c0558aaf02f2119c00a8017158e0a7c1258423000216041f283f5007211cc5a881e3058d00e63ea80390a1a227c025cc0b10dd00e6281854f11d200a2018c021002600cc5638aaf02f2119c00a8b47049600042c084c9039200e401d804304ee0cfc5a88030808704d41c0403b8a8e109c23a801901d204dc06583de8073132401c401380422abc0bc829f0002004c5b3803a80272b1c55781790992010c27080130fa9010e557829f02f2000401dc5a10e5e1a144378839114208840f8403981560f94025402188ce005c5a38ac7053e00042c08021007220f419484e30ae215bc2c8858f01ba0b240d281d30476080c5a8843b009e0c1c01d403980022b1c0108b47155e119c00b824b0b0200e40d2804300b62c442c1859507a20f5c16b8061038a036402e85550a22018e2dc828103fe0072030c1d301d208ec5bf812680b7119c56382c900020a7c3ea81ff168e02ac02d820280bb2d1c068803f01ba008401c8467002a2abc14f824b084600042c0821f013200642ca84f70405016e24883b507722e141c882bd060e01fa021cac7168e02ac26487d503fe010a025c7d500872f0c03e83b880732abc2338ac7053e000405f84df080200dc01c82b30676080a01cc4c1048e070c212821f013500de28f82028027004c24f4021853e2b1c01087d48027004c5bb82c110d100863818661004207dc3e94011802204b421b403387fe0ca2018cb97093e038c43b402d875a0b040168ba90fd900b62c287f28053124c28f814c8047048c101401d82ea1f0a00cc0f904ed004e24f8b61058222ea008c24b04f62dbc08380e8800f0d8c2804001968e000429b8aae8003190c0008adf0002056c557800700020044119829d04720fd407580e904ba00c41c280128023000456f8001155e00440f981fd167e109c00e8b4704ba000400383f501d2028c13f401180022b7c000800700220fd41ee4013980210341fa809104fd00465578011052e000412e8179000e0fcc1fa80b101d210d40658431067e09fc0eb804a80232e84000c007158a0064000850909b20044082802309d22d1c00c8023002200e40c4801305c2000414d82a100ee043c002838306f62c02011cb47000e000400c80110542036c067802304ba00c42848bdd02160a6c2c08037154a05ac03d402385360a842848bdd04be00dc17440118032004c00082390466008c170802904c609840fd803300220012014c023003208cc11c800100262b1c0168aaf006200a4008c011161d00a617081030009008e5a38019047208cc009800705ba2af41a78581155e00c412e81930292021407440198032008c02d806080472d1c0038013003200a4018802305b608542768aed00b900a600382db00e1008e2c08023006209740c2807b095a12e40e9402383aa12dc0e64019968e0004563801306720064170802303f600c41f08004804700a4170822b005a01d40c683e10672001200cc013158e000400385810b260b7416d809500ca01c40fd803104ba00640c380810c5e0d0a00cc25d00621604206831f065e0e7c1e9804301d1004e0008007003214245ee80130542008c14d40378a12116454d855280272d1c56380190002004c01b8233047a2abc01881fb00223004031837b09f1018e28484e900223004081854f000a0d9427c40378a122f740038b2f04721924011cb470a12008c22c820f15610066009824b04be05e402888a116ee226a009c0070b26000400c850917ba02fc01b826104be00c45708093002605b403184c30a86148c4894037800e164c2bc857701060c940a4803704c62b8457184c6810705cc2bb82a10a86089a00cc0070b260194041801904c200c4049816d02ce129200cc0650031024e2c0825d0165020e00c825e80431f8401087d280030004562800680eb139412f81d1049a0692038c25f017a07ba000c001009900a6275802904be06cc126819e80b7016c01c4065817e001a030c4eb155e068402ec1410051016e0c284e50181006627681728003001c562800700b6000414e805d06ce0b5c5a380cf01b602f405882e90032097c0b48b2080bb016c04f8001053a2b1c11980070b0200dc228843b16a2046201bc02304c2)))) (q (q (ReplayFast.packedGroup 6 0x9843ab80ab008616a42d285710c5a0f0416584e3169a001c01280d5006d010e3ea80430b52132424087dd0a261f4a021c0ad016a1982006c5a50ae616a45a68b8b029e10dc15080e5006e072c0468b6f001a04441208055170609fa01bc0370539010626587e0807f142c2718b28807b0ffc23f847900262a74190800d0272033201dc52f0015003e1168089001e2baa01cc6fd00721052003cadb07fa001c2b883c0804f2d34020800d004e00de1d580e4806b304c018402186b60084315807300b1008619b83ed169d006e19883bb0711003e034838917de0c3a005c04d00162b143eb400b8016006c24083e507fe003a00dc7e100161f7447e8163087a111c3ed87d902b60ffc28d400f80421f6a005c7e1001e1f0c3ab803500362d9c3ed80370fba15d4005403583061f0a00dc7570f86132413286c109c2002c3ee400f800a046c3f187c30d8200d43ed87e1001e006c24087dc80370ff41fb801b0fa900de551849907ca00443eb4035800a046c3f183ff174a00d42d4401b80361f5a01ac58f09cd00c619484e3165e037c1f1402f89c600d200bc50303be08cc10482b1032a303c00b802f02da09440b58411091e00fc184402980521f8a016c42b0a71008e0d58a64801f13542c4800e8043110c2c5851d15e616ea00dc3e70021002e28b800a8023162c221861d0a39002e146821a8013060401b40078046039a001c0010012000c26b80510b6a1b02001c0030012053c59380508007000c00480bb00360d2c1fa800705220082003c009003610cc001834b00220fd41f28b370bba02ec010815d012e00b405780b70266159413a800b007a124c60b8aff000d006e0048003017600ec5e14003801208fc004814f0012000c00d80508007000c004401b8a0a0e3c00d8287028a0a1c2828b010c6a0be200dc43916a215b414d827b047a03c4282838f0c6a0be455f4017802e006a004c031008a00c402d8047099a134c2cb83b304ce031c0ef800900b6132401884d30b2e0ecc02384cd04ce0cec17f851f04a6031c0eb804b0f8500c6000805700a2016c26980470516133426b80430b36132400480310faa1d5c1ca87d880b70174002805b02350176147805b80b6015e02b800880b72f0c01d800917860dfc028405782f60142027c18103d9012e00483130e0619843ab87d90fb606040f68585027e110454985b708da0a0c0cc40318a0a10ac27a82ff0ad615a42108b35081e102c018403f83be2c8c2478b7316010026004803f008b001408d403f800200263e981bd008a13343e1800900a2011c2648035032200fc3ee40458f8600240bc8045172e1f7a022c00902f20114175849f09360f9415f82c10ac2096c055804b0faa2d0c544404b878a1f52022c04b008a00aa025c00902f2126c2418780808b00fc02840438c76197c334803f0cd900e617381d709fd00de11a849a8013002401b8aaf023d00de0048005051d003e28b848309562d82004c009155e00aa004c0370b36014400481290a62082411c8035039a137c54640098e06003c01b83e50072010c11c818117c6126c15f85610012096c0558b4305360a041d14043808600dc002800f0072012c3c18bc9057e0f940028495008a0e741de404b8a0601162c280050c9201141408a930ef9010e00780050efd00de5e1800f006e014201fc50309be0d4201cc0510072003c01dc59703fd00e60078bc3006f08e42648047006e140c0ee4021807209a401086c5097e1b0a01cc75b08ee16741f4875c801f003c0284037807e08dc0ea400f806e1324023800f09162e8c037400f806e165c24e80370992011c2818239011e073c5a28a8d034a1484007801709f100c61b58030806f2e8c5d0828102b62f0c1f28b9308fa0e1419040338a0e077c11483970a4a017a018cabd0aad00b60ab8433177d004606e801080571d5c014c2690d81009607580e702560332011c02b01160392010c5870d89007e0be849a803b08845b2401984f20e5c144401587fa0ca2009c1eb0135001632180048023009414a40058002160414f8013000a10c4011400588ce004c14f80010062000414f801f0026119c00882ab0b02108c1258b47002a2c4425d8019000a090c1b48511003a160c563852b0652150417680d900c5006602b85ff17ae13d400c401d8496160458882b7073e080c5fc84bb16f500460008011002610c414f85810045004600f801308ce005c5a38aaf158e0a7c1258423000200740198069026a03d4016820317f200440e281c9038603640108329059e14aa010c491168e02ac00a824b0b02057c01b8571057a00a415f85a1004100de0af84c302de2a1453d8a0714c229442538293106900ce00a824b003210ac1d3841d08b60dac018cbf9040500b65a383e5003a007c00980ab08ce005c563829f0496108c000813501ea080c5fc84910a2200b42b88583057a0afc1dc81510b6d00b6233829f0026007c563824b168e17fc2c082af000a100441e83b0803b2d1c23380150496004c000801d01ba00fc0188019179a01aa00ec00108460a7c2338013003a2d1c00b80a1003e0054125802d00620064215841d07aa03a432b812f0682080a018c135126500b600f84670002108c14f801d0ade095c15f85910b022d1c00b80a1002a092c19783e5168e02ac56380210772213c43a40218772) (ReplayFast.packedGroup 4 0x1324005875715861f5c21f87dd0b1a11c438189110a6500360d380290ead00260d3802b0fc61f6456283ff174e0de408a81a7034600340d881a90012288a006ca55036a06fc0dd8a0f12ee0714519400980da29540e280228007000c14780030089001e5a687d70b52002c27186c10b52002c00084e30012001c26485a50ade1204009877f001a120c00f86f6801b110c000801701ee1e0a004c00b0b52132400384e30d8205fc5b04007801a00cc00385a9004a132400440258d8200cc12a85a9099216942b784810e1e05fc00b8b971041005e20d8017091e14ac11440138b52138c5a6815b004a004c01e8427053a045c0134033890200043c0402582b612042d48b4d08fa0a842fb831c801b0ca40054007801a00941a980370066009400385a909922d343fa87ff007211c45bb870702fe121c361403982c61fe2006c0ab000e003201bc033004a001c05584810ff602b400686688067001c05585a50ae212045a6804907f218b45a483c1057e00cc40386690fda208c40c881106e204042af40338b4a15c405583bf0b5e2d2431683f90782012401280070ade15cc24085a9169a1f6c15f8037101619b43f883ef102a0e6c54a882700f2019c019871304b200e201bc4c90646058c3f34025815616942b982610ead001e2d285730156)) (q (ReplayFast.packedGroup 3 0x540054017808211c200ac003094200c2009c00300762b0c3f04009801216bc001803b0fc2030c3e94009800e000c01d87e109c6002400985a30b5216441f280150fae0044062882c8027000c01d87e109c600365b387da801300ec3f08007006a000e00187e2800f1b04000c0090fc609ac3e18001000d002600380090faa00340058581158a1f5c20487db0aba2d8a006c0070012002c3e987d515860b0426887dc800f1d5c134800680132d6456d40078fc60954006800b000e002456187d50fba133c2418471173e1c0c01687d2801b09943e1400787fa001a004c009000e0032004c7d90012003456283ff0fb6) (q (ReplayFast.packedGroup 2 0xac400c833501120084007801b00a50036002800107f61b02002c0070e060014004800308e2005c264800d0a2214642a887df043a013c0eb84fd0ade20f2006c0030b1216dc0068003088629d43eb4005802a001437b80110fc2010400e4011800a000c1948ac507fe0f943eb80110efd005600087c30d82) (ReplayFast.packedGroup 1 0x261f7400380050942000c000800b0d8200fc56e8210800f002c003800d00060014017803f045e08440c585210012000c2be85b103be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18822 : (runProg 6 (evenMask 217) (s18822,get4 s18822 0) p18822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h63 h64 h76 h87 h91 h93 h94 h100 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4321 u27 27) u36 36) u91 91) u100 100)
  have u67 := (R (R (R (R Z4322 u27 27) u36 36) u91 91) u100 100)
  have u5 := (R (R (R (R Z4323 u27 27) u36 36) u91 91) u100 100)
  have u69 := (R (R (R (R Z4324 u27 27) u36 36) u91 91) u100 100)
  have u50 := (R (R (R (R (R Z5448 u27 27) u36 36) u91 91) u100 100) u114 114)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s18822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5471 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1121,Z7465,Z1121,Z1121⟩,(R Z2289 u100 100),Z3547⟩,⟨⟨(R u7 Z344 7),(R (R Z5675 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z7844,Z1553,Z1553⟩,Z2507,(R (R Z4998 u36 36) u100 100)⟩,⟨⟨Z663,Z5848,Z663,Z663⟩,Z1908,(R Z2771 u125 125),(R (R Z5209 u27 27) u91 91)⟩,⟨⟨(R u50 Z882 50),Z6824,(R u50 Z882 50),(R u50 Z882 50)⟩,Z2071,(R u126 (R u121 Z2998 121) 126),(R (R Z5358 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5499 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z7558,Z1197,Z1197⟩,(R Z2345 u125 125),Z3668⟩,⟨⟨(R u65 Z422 65),(R (R Z5705 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2613,Z5049⟩,⟨⟨(R u7 Z714 7),Z6110,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z2854,Z5245⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6873,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u121 Z2121 121),(R Z3118 u128 128),Z5386⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5606,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R Z1231 u87 87),Z7612,(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u63 Z2404 63),Z4911⟩,⟨⟨Z484,Z5753,Z484,Z484⟩,(R u50 Z1729 50),Z2662,(R (R (R (R Z5090 u27 27) u36 36) u91 91) u100 100)⟩,⟨⟨(R Z779 u12 12),Z6430,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1974,Z2910,Z5275⟩,⟨⟨Z997,Z6987,Z997,Z997⟩,Z2186,Z3321,Z5415⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5647,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z7727,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2459,(R (R (R (R Z4954 u27 27) u36 36) u91 91) u100 100)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5798,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R (R Z1814 u67 67) u100 100),Z2701,(R (R Z5133 u36 36) u100 100)⟩,⟨⟨Z811,Z6780,Z811,Z811⟩,(R u71 Z2016 71),(R u57 Z2946 57),(R (R Z5320 u27 27) u91 91)⟩,⟨⟨(R u93 Z1067 93),Z7151,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2240,Z3390,(R (R (R (R Z5451 u27 27) u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5477 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1128 u94 94),Z7484,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3583⟩,⟨⟨(R u71 Z364 71),(R (R Z5680 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1604 u87 87) u91 91) u127 127),(R u57 Z2518 57),Z5010⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5954,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R Z1919 u69 69),(R u126 Z2812 126),(R (R Z5213 u27 27) u91 91)⟩,⟨⟨Z901,Z6833,Z901,Z901⟩,(R Z2078 u100 100),(R u63 (R u57 Z3029 57) 63),Z5365⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5504 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1207,Z7580,Z1207,Z1207⟩,(R u126 Z2380 126),Z3756⟩,⟨⟨(R u65 Z431 65),Z5720,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1672 1),Z2632,(R (R Z5061 u36 36) u100 100)⟩,⟨⟨(R u71 Z733 71),Z6142,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1954,(R (R Z2875 u87 87) u127 127),(R (R Z5251 u36 36) u100 100)⟩,⟨⟨(R u28 Z972 28),Z6880,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2128 121),(R (R Z3123 u92 92) u128 128),Z5392⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5615,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u57 Z1245 57),Z7620,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2428,(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),Z5759,(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,(R (R Z1759 u100 100) u114 114),Z2666,(R (R Z5095 u27 27) u91 91)⟩,⟨⟨(R u76 Z790 76),Z6682,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u7 Z1984 7),Z2917,Z5288⟩,⟨⟨Z1012,Z7069,Z1012,Z1012⟩,Z2194,Z3352,(R (R Z5435 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5658 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1409 28),Z7806,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z4961 u27 27) u91 91)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5811,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1879,(R (R Z2716 u100 100) u114 114),Z5155⟩,⟨⟨(R u65 Z843 65),Z6806,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2022 71),(R u121 Z2951 121),(R (R Z5325 u27 27) u91 91)⟩,⟨⟨Z1079,Z7219,Z1079,Z1079⟩,Z2245,Z3428,(R (R Z5456 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5483 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z7499,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2326,Z3611⟩,⟨⟨(R u71 Z368 71),(R (R Z5685 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1614,(R u121 Z2550 121),Z5019⟩,⟨⟨(R Z699 u94 94),Z6030,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1923 u69 69),Z2825,(R (R Z5218 u27 27) u91 91)⟩,⟨⟨(R Z912 u114 114),Z6838,(R Z912 u114 114),(R Z912 u114 114)⟩,Z2083,(R u121 Z3047 121),Z5373⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5590 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1222,Z7584,Z1222,Z1222⟩,(R u126 Z2388 126),Z3854⟩,⟨⟨(R u76 Z469 76),Z5728,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u65 Z1695 65),Z2645,Z5077⟩,⟨⟨(R u71 Z742 71),Z6214,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1961,Z2884,Z5259⟩,⟨⟨(R u28 Z979 28),Z6943,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2151,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z5398⟩⟩,⟨⟨⟨Z289,Z5622,Z289,Z289⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7627,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2438,Z4935⟩,⟨⟨(R u76 Z574 76),Z5770,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1787 u3 3) u36 36),Z2671,Z5119⟩,⟨⟨(R u76 Z797 76),Z6718,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u7 Z1992 7),(R Z2926 u128 128),Z5305⟩,⟨⟨(R Z1020 u92 92),Z7078,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2223,Z3372,(R (R Z5440 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5663 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z7817,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,Z2489,Z4981⟩,⟨⟨(R u93 Z628 93),Z5820,(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1894 u5 5),Z2735,Z5174⟩,⟨⟨(R u65 Z851 65),Z6812,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2044,(R u121 Z2956 121),Z5345⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7292,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u76 Z2272 76),Z3475,(R (R Z5461 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5489 u27 27) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1146 7),Z7539,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2336,Z3645⟩,⟨⟨(R u1 Z398 1),(R (R Z5699 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1653 u92 92) u94 94),(R (R (R (R u50 Z2581 50) u54 54) u58 58) u178 178),Z5038⟩,⟨⟨(R Z704 u94 94),Z6082,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1931,(R u63 Z2836 63),Z5236⟩,⟨⟨(R Z916 u114 114),Z6867,(R Z916 u114 114),(R Z916 u114 114)⟩,(R u57 Z2093 57),(R u28 Z3080 28),Z5378⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z5596 u36 36) u100 100),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1226,Z7605,Z1226,Z1226⟩,(R u126 Z2394 126),Z4905⟩,⟨⟨(R u76 Z478 76),Z5736,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u65 Z1703 65),Z2655,Z5084⟩,⟨⟨(R u71 Z749 71),Z6330,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1968,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5266⟩,⟨⟨(R u28 Z987 28),Z6963,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5408⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5629,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z1302 28),Z7665,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2451 u127 127),Z4944⟩,⟨⟨(R u76 Z583 76),Z5786,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1803,Z2684,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u76 Z801 76),Z6726,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u71 Z2007 71),(R u57 Z2939 57),(R (R Z5316 u27 27) u91 91)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z7090,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2236,Z3382,(R (R (R (R Z5446 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5669 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7822,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R Z2503 u128 128),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨(R Z647 u69 69),Z5833,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1900,(R (R (R Z2744 u54 54) u61 61) u181 181),Z5200⟩,⟨⟨Z864,Z6816,Z864,Z864⟩,Z2058,(R u121 Z2963 121),(R (R Z5353 u36 36) u100 100)⟩,⟨⟨Z1109,Z7440,Z1109,Z1109⟩,Z2280,Z3521,(R (R Z5466 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5473 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),Z7480,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2295,Z3548⟩,⟨⟨(R u71 Z361 71),(R (R Z5676 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 Z1563 63),Z7846,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u57 (R u50 Z2509 50) 57),(R (R Z4999 u36 36) u100 100)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5864,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1909,(R u126 Z2800 126),(R (R (R (R Z5210 u27 27) u36 36) u91 91) u100 100)⟩,⟨⟨(R u50 Z884 50),Z6827,(R u50 Z884 50),(R u50 Z884 50)⟩,Z2072,Z3018,(R (R Z5359 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5500 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z7564,Z1203,Z1203⟩,(R Z2346 u125 125),Z3689⟩,⟨⟨(R u65 Z424 65),Z5713,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1659,Z2619,Z5051⟩,⟨⟨(R u7 Z719 7),Z6118,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z2857,(R (R Z5248 u36 36) u100 100)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z6874,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,(R u121 Z2123 121),(R (R Z3119 u92 92) u128 128),Z5387⟩⟩,⟨⟨⟨Z247,Z5608,Z247,Z247⟩,⟨(R Z1232 u87 87),Z7613,(R Z1232 u87 87),(R Z1232 u87 87)⟩,(R u63 Z2407 63),Z4917⟩,⟨⟨Z491,Z5754,Z491,Z491⟩,(R u50 Z1732 50),Z2663,(R (R Z5092 u27 27) u91 91)⟩,⟨⟨(R Z783 u12 12),Z6514,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1976,Z2911,Z5277⟩,⟨⟨Z999,Z6988,Z999,Z999⟩,Z2187,Z3325,(R (R (R (R Z5431 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5654 u36 36) u100 100),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7728,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2461,(R (R Z4955 u27 27) u91 91)⟩,⟨⟨(R u76 Z594 76),Z5799,(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R Z1815 u67 67) u100 100),Z2710,(R (R Z5134 u36 36) u100 100)⟩,⟨⟨(R u1 Z817 1),Z6791,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2018 71),(R u57 Z2947 57),(R (R Z5322 u27 27) u91 91)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z7164,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2241,Z3422,(R (R (R (R Z5452 u27 27) u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5478 u27 27) u91 91),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1132 7),Z7488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3585⟩,⟨⟨(R u71 Z365 71),(R (R Z5682 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1606,(R u121 Z2544 121),Z5016⟩,⟨⟨Z679,Z5958,Z679,Z679⟩,(R Z1920 u69 69),(R u126 Z2813 126),(R (R Z5214 u27 27) u91 91)⟩,⟨⟨Z902,Z6834,Z902,Z902⟩,(R Z2079 u100 100),(R u63 (R u57 Z3030 57) 63),Z5366⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5506 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1219,Z7581,Z1219,Z1219⟩,(R u126 Z2382 126),Z3795⟩,⟨⟨Z440,Z5721,Z440,Z440⟩,(R u65 Z1689 65),(R Z2635 u179 179),Z5068⟩,⟨⟨(R u71 Z736 71),Z6150,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1957,(R (R Z2876 u87 87) u127 127),(R (R Z5253 u36 36) u100 100)⟩,⟨⟨(R u28 Z975 28),Z6881,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2131,(R u126 Z3204 126),Z5393⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5617,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z7621,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2429,Z4926⟩,⟨⟨(R u76 Z526 76),Z5761,(R u76 Z526 76),(R u76 Z526 76)⟩,(R (R Z1761 u100 100) u114 114),(R u50 Z2667 50),(R (R Z5097 u27 27) u91 91)⟩,⟨⟨(R u76 Z791 76),Z6690,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u7 Z1986 7),Z2920,Z5289⟩,⟨⟨Z1015,Z7071,Z1015,Z1015⟩,Z2198,Z3353,(R (R Z5436 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z5659 u36 36) u100 100),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u28 Z1412 28),Z7809,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4962 u27 27) u91 91)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5812,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,Z1885,(R Z2717 u100 100),Z5163⟩,⟨⟨(R u65 Z845 65),Z6807,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2023 71),(R u121 Z2952 121),(R (R Z5340 u36 36) u100 100)⟩,⟨⟨Z1082,Z7225,Z1082,Z1082⟩,Z2248,Z3446,(R (R Z5457 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5484 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),Z7504,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2328,Z3613⟩,⟨⟨(R u71 Z369 71),(R (R Z5689 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1623 28),(R u121 Z2551 121),Z5025⟩,⟨⟨(R Z701 u94 94),Z6042,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1924,Z2826,(R (R Z5219 u27 27) u91 91)⟩,⟨⟨(R Z913 u114 114),Z6857,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u57 Z2086 57),(R u121 Z3058 121),Z5374⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5591 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1223,Z7585,Z1223,Z1223⟩,(R u126 Z2390 126),Z3866⟩,⟨⟨(R u76 Z470 76),Z5730,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u65 Z1698 65),Z2646,Z5079⟩,⟨⟨(R u71 Z745 71),Z6294,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1962,Z2885,Z5263⟩,⟨⟨(R u28 Z984 28),Z6954,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R u63 Z3228 63),Z5399⟩⟩,⟨⟨⟨Z291,Z5623,Z291,Z291⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7628,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2440,(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R u76 Z576 76),Z5781,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1788 u3 3) u36 36),(R u50 Z2677 50),Z5120⟩,⟨⟨Z798,Z6720,Z798,Z798⟩,(R u7 Z1995 7),(R Z2928 u128 128),Z5308⟩,⟨⟨(R Z1021 u92 92),Z7079,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2230,Z3373,(R (R (R (R Z5443 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5665 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1484 93),Z7818,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2491,Z4986⟩,⟨⟨(R u93 Z635 93),Z5821,(R u93 Z635 93),(R u93 Z635 93)⟩,(R Z1897 u5 5),(R (R (R Z2740 u54 54) u61 61) u181 181),Z5176⟩,⟨⟨(R u65 Z853 65),Z6813,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2052 u36 36),(R u121 Z2957 121),Z5348⟩,⟨⟨Z1103,Z7389,Z1103,Z1103⟩,Z2274,Z3498,(R (R Z5462 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5490 u27 27) u91 91),Z35,Z35⟩,⟨(R u7 Z1149 7),Z7541,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2339,Z3647⟩,⟨⟨(R u65 Z415 65),(R (R Z5700 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R (R u50 Z2582 50) u54 54) u58 58) u178 178),Z5039⟩,⟨⟨Z705,Z6090,Z705,Z705⟩,Z1937,(R u63 Z2840 63),Z5239⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6869,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,(R u57 Z2095 57),(R u28 Z3091 28),Z5379⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z5600,(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨Z1227,Z7606,Z1227,Z1227⟩,Z2396,(R (R Z4906 u27 27) u91 91)⟩,⟨⟨(R u76 Z479 76),Z5744,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u65 Z1704 65),Z2656,Z5085⟩,⟨⟨(R u71 Z751 71),Z6334,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1971,(R (R (R Z2902 u54 54) u64 64) u184 184),Z5272⟩,⟨⟨(R u28 Z988 28),Z6967,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2164,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5410⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5630,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z7683,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R Z2452 u127 127),Z4948⟩,⟨⟨(R u76 Z585 76),Z5792,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1805,(R Z2691 u36 36),(R (R Z5129 u36 36) u100 100)⟩,⟨⟨(R u76 Z803 76),Z6729,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u71 Z2010 71),(R u57 Z2940 57),(R (R Z5317 u27 27) u91 91)⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z7092,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,Z2237,Z3384,(R (R (R (R Z5447 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5670 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7827,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R Z2504 u128 128),(R (R Z4993 u36 36) u100 100)⟩,⟨⟨Z652,Z5835,Z652,Z652⟩,Z1902,(R Z2766 u125 125),Z5201⟩,⟨⟨(R u50 Z873 50),Z6817,(R u50 Z873 50),(R u50 Z873 50)⟩,Z2059,(R (R u121 Z2964 121) u125 125),(R (R Z5354 u36 36) u100 100)⟩,⟨⟨Z1114,Z7457,Z1114,Z1114⟩,(R u76 Z2281 76),Z3522,(R (R Z5468 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5474 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),Z7481,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2313,Z3581⟩,⟨⟨(R u71 Z362 71),(R (R Z5677 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1574 u27 27) u29 29),Z7849,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,(R u57 (R u50 Z2512 50) 57),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5866,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1911,(R u126 Z2806 126),(R (R Z5211 u27 27) u91 91)⟩,⟨⟨Z892,Z6831,Z892,Z892⟩,Z2076,(R u63 (R u57 Z3019 57) 63),(R (R Z5360 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5501 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1204,Z7567,Z1204,Z1204⟩,(R Z2347 u125 125),Z3690⟩,⟨⟨(R u65 Z427 65),Z5715,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u1 Z1663 1),Z2620,Z5052⟩,⟨⟨(R u7 Z723 7),Z6126,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1951,Z2863,(R (R Z5249 u36 36) u100 100)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z6877,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,(R u121 Z2125 121),(R (R Z3120 u92 92) u128 128),Z5388⟩⟩,⟨⟨⟨Z265,Z5613,Z265,Z265⟩,⟨Z1235,Z7615,Z1235,Z1235⟩,(R u63 Z2409 63),Z4921⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5757,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,Z1743,Z2664,(R (R Z5093 u27 27) u91 91)⟩,⟨⟨(R u76 Z785 76),Z6526,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1977,Z2914,Z5281⟩,⟨⟨Z1008,Z7028,Z1008,Z1008⟩,Z2188,Z3328,(R (R Z5432 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5655 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1405 28),Z7730,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2463,(R (R Z4956 u27 27) u91 91)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5807,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R (R Z1816 u67 67) u100 100),(R (R Z2713 u100 100) u114 114),(R (R Z5135 u36 36) u100 100)⟩,⟨⟨(R u1 Z823 1),Z6793,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2019 71),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5323 u27 27) u91 91)⟩,⟨⟨Z1076,Z7200,Z1076,Z1076⟩,Z2242,Z3425,(R (R Z5454 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5479 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),Z7493,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3586⟩,⟨⟨(R u71 Z366 71),(R (R Z5683 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1611 28),(R u121 Z2547 121),Z5017⟩,⟨⟨Z680,Z5970,Z680,Z680⟩,(R Z1921 u69 69),(R u126 Z2818 126),(R (R Z5215 u27 27) u91 91)⟩,⟨⟨Z904,Z6835,Z904,Z904⟩,(R Z2081 u100 100),(R u57 Z3032 57),Z5369⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5588 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1220,Z7582,Z1220,Z1220⟩,(R u126 Z2384 126),Z3823⟩,⟨⟨Z459,Z5723,Z459,Z459⟩,(R u65 Z1692 65),Z2642,Z5071⟩,⟨⟨(R u71 Z739 71),Z6158,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1959,(R (R Z2877 u87 87) u127 127),(R (R Z5254 u36 36) u100 100)⟩,⟨⟨Z976,Z6883,Z976,Z976⟩,Z2138,(R u126 Z3205 126),Z5394⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5618,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u121 Z1270 121),Z7622,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2431,Z4927⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z5764,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,(R (R Z1762 u100 100) u114 114),(R u50 Z2668 50),(R (R Z5098 u27 27) u91 91)⟩,⟨⟨(R u76 Z795 76),Z6702,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u7 Z1987 7),Z2923,Z5290⟩,⟨⟨(R Z1017 u92 92),Z7073,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2207,Z3355,(R (R Z5438 u27 27) u91 91)⟩⟩,⟨⟨⟨Z334,(R (R Z5660 u36 36) u100 100),Z334,Z334⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z7812,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4963 u27 27) u91 91)⟩,⟨⟨Z599,Z5814,Z599,Z599⟩,Z1888,(R (R Z2718 u100 100) u114 114),Z5165⟩,⟨⟨(R u65 Z847 65),Z6810,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2024,(R u121 Z2953 121),Z5341⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7244,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2254,Z3447,(R (R Z5459 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5485 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),Z7509,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2330,Z3642⟩,⟨⟨(R u71 Z370 71),(R (R Z5690 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u50 Z2563 50),Z5032⟩,⟨⟨(R Z702 u94 94),Z6058,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1925,(R u63 Z2827 63),(R (R Z5220 u27 27) u91 91)⟩,⟨⟨(R Z914 u114 114),Z6858,(R Z914 u114 114),(R Z914 u114 114)⟩,(R u57 Z2089 57),(R (R Z3069 u91 91) u127 127),Z5375⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5593 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1224,Z7586,Z1224,Z1224⟩,(R u126 Z2391 126),Z3868⟩,⟨⟨Z473,Z5733,Z473,Z473⟩,(R u65 Z1700 65),Z2647,Z5080⟩,⟨⟨(R u71 Z746 71),Z6306,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1965,Z2888,Z5264⟩,⟨⟨(R u28 Z985 28),Z6956,(R u28 Z985 28),(R u28 Z985 28)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R u63 Z3231 63),Z5400⟩⟩,⟨⟨⟨Z293,Z5625,Z293,Z293⟩,⟨Z1288,Z7630,Z1288,Z1288⟩,(R Z2448 u127 127),Z4941⟩,⟨⟨(R u76 Z577 76),Z5783,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1791 u3 3),(R u50 Z2679 50),Z5123⟩,⟨⟨Z799,Z6723,Z799,Z799⟩,(R u7 Z1996 7),(R Z2929 u128 128),(R (R Z5314 u27 27) u91 91)⟩,⟨⟨(R Z1022 u92 92),Z7087,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2234,Z3375,(R (R (R (R Z5444 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5667 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1487 93),Z7820,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2495,Z4987⟩,⟨⟨(R u93 Z641 93),Z5830,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1898,(R (R (R Z2741 u54 54) u61 61) u181 181),Z5183⟩,⟨⟨(R u65 Z854 65),Z6814,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2053 u36 36),(R u121 Z2961 121),Z5349⟩,⟨⟨Z1105,Z7416,Z1105,Z1105⟩,(R u76 Z2275 76),Z3503,(R (R Z5464 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5491 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,Z7543,Z1182,Z1182⟩,(R Z2342 u125 125),Z3649⟩,⟨⟨(R u65 Z418 65),(R (R Z5702 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z5040⟩,⟨⟨(R u7 Z710 7),Z6094,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z2848,Z5243⟩,⟨⟨(R Z940 u3 3),Z6871,(R Z940 u3 3),(R Z940 u3 3)⟩,(R u121 Z2112 121),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5382⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),Z5601,(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1228,Z7609,Z1228,Z1228⟩,Z2401,Z4908⟩,⟨⟨(R u76 Z480 76),Z5745,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1706,Z2660,Z5086⟩,⟨⟨Z758,Z6338,Z758,Z758⟩,Z1972,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5273⟩,⟨⟨Z989,Z6969,Z989,Z989⟩,Z2183,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5412⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5634,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1322,Z7701,Z1322,Z1322⟩,(R Z2453 u127 127),Z4950⟩,⟨⟨(R u76 Z587 76),Z5793,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1808,Z2697,(R (R Z5130 u36 36) u100 100)⟩,⟨⟨Z804,Z6751,Z804,Z804⟩,(R u71 Z2012 71),(R u57 Z2941 57),(R (R Z5318 u27 27) u91 91)⟩,⟨⟨(R u93 Z1054 93),Z7137,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2238,Z3385,(R (R (R (R Z5449 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5672 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7834,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2505 u128 128),(R (R Z4995 u36 36) u100 100)⟩,⟨⟨Z654,Z5844,Z654,Z654⟩,Z1903,(R Z2767 u125 125),Z5204⟩,⟨⟨(R u50 Z877 50),Z6818,(R u50 Z877 50),(R u50 Z877 50)⟩,Z2064,(R u126 (R u121 Z2992 121) 126),(R (R Z5355 u36 36) u100 100)⟩,⟨⟨Z1115,Z7463,Z1115,Z1115⟩,(R u76 Z2284 76),Z3524,(R (R Z5469 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5476 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u94 94),Z7483,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3582⟩,⟨⟨(R u71 Z363 71),(R (R Z5678 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u93 Z1582 93),(R u57 (R u50 Z2516 50) 57),Z5008⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5869,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1914,(R u126 Z2807 126),(R (R Z5212 u27 27) u91 91)⟩,⟨⟨Z895,Z6832,Z895,Z895⟩,(R Z2077 u100 100),(R u57 Z3021 57),(R (R Z5361 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5503 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,Z7576,Z1205,Z1205⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨(R u65 Z428 65),Z5717,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u1 Z1666 1),Z2623,(R (R Z5058 u27 27) u91 91)⟩,⟨⟨(R u7 Z725 7),Z6134,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1952,(R (R Z2873 u87 87) u127 127),(R (R Z5250 u36 36) u100 100)⟩,⟨⟨Z970,Z6879,Z970,Z970⟩,(R u121 Z2126 121),(R Z3121 u92 92),Z5390⟩⟩,⟨⟨⟨Z267,Z5614,Z267,Z267⟩,⟨(R u57 Z1244 57),Z7616,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u63 Z2413 63),Z4924⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5758,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,Z1756,Z2665,(R (R Z5094 u27 27) u91 91)⟩,⟨⟨Z788,Z6594,Z788,Z788⟩,(R u7 Z1981 7),Z2916,Z5283⟩,⟨⟨Z1009,Z7032,Z1009,Z1009⟩,Z2189,Z3351,(R (R Z5433 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5656 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1407 28),Z7801,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2472,(R (R Z4958 u27 27) u91 91)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5808,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,Z1871,(R (R Z2715 u100 100) u114 114),(R (R Z5136 u36 36) u100 100)⟩,⟨⟨(R u65 Z840 65),Z6804,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2021 71),(R u121 Z2949 121),(R (R Z5324 u27 27) u91 91)⟩,⟨⟨Z1077,Z7216,Z1077,Z1077⟩,Z2243,Z3427,(R (R Z5455 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5481 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z7498,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2321 u61 61) u173 173),Z3587⟩,⟨⟨(R u71 Z367 71),(R (R Z5684 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1612 28),(R u121 Z2548 121),Z5018⟩,⟨⟨Z689,Z6010,Z689,Z689⟩,(R Z1922 u69 69),(R Z2821 u114 114),(R (R Z5217 u27 27) u91 91)⟩,⟨⟨Z907,Z6837,Z907,Z907⟩,(R Z2082 u100 100),(R u121 Z3046 121),Z5371⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5589 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1221,Z7583,Z1221,Z1221⟩,(R u126 Z2386 126),Z3824⟩,⟨⟨(R u76 Z467 76),Z5727,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u65 Z1694 65),Z2644,(R (R Z5073 u27 27) u91 91)⟩,⟨⟨(R u71 Z740 71),Z6166,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1960,Z2878,(R (R Z5256 u36 36) u100 100)⟩,⟨⟨(R u28 Z978 28),Z6941,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2145,(R u126 Z3207 126),Z5395⟩⟩,⟨⟨⟨Z288,Z5621,Z288,Z288⟩,⟨(R u121 Z1271 121),Z7625,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2434,Z4933⟩,⟨⟨(R u76 Z573 76),Z5766,(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R Z1764 u100 100) u114 114),(R u50 Z2670 50),Z5116⟩,⟨⟨(R u76 Z796 76),Z6710,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u7 Z1990 7),(R Z2925 u128 128),Z5294⟩,⟨⟨(R Z1018 u92 92),Z7077,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2217,Z3357,(R (R Z5439 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5661 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z7813,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4980⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5819,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R Z1893 u5 5),Z2719,Z5170⟩,⟨⟨(R u65 Z849 65),Z6811,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,(R u121 Z2955 121),Z5344⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7284,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2271,Z3471,(R (R Z5460 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5486 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),Z7536,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2334,Z3644⟩,⟨⟨(R u1 Z392 1),(R (R Z5691 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1640,(R u50 Z2576 50),Z5034⟩,⟨⟨(R Z703 u94 94),Z6066,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1928,(R u63 Z2830 63),(R (R Z5235 u36 36) u100 100)⟩,⟨⟨(R Z915 u114 114),Z6861,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u57 Z2091 57),Z3071,Z5377⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z5594 u36 36) u100 100),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1225,Z7587,Z1225,Z1225⟩,(R u126 Z2393 126),Z4904⟩,⟨⟨(R u76 Z477 76),Z5734,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u65 Z1701 65),Z2649,Z5081⟩,⟨⟨(R u71 Z748 71),Z6318,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1966,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5265⟩,⟨⟨Z986,Z6960,Z986,Z986⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5401⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5628,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z1291 28),Z7632,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2450 u127 127),Z4942⟩,⟨⟨(R u76 Z579 76),Z5784,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1802,(R u50 Z2681 50),(R (R Z5127 u36 36) u100 100)⟩,⟨⟨Z800,Z6725,Z800,Z800⟩,(R u7 Z1997 7),(R Z2930 u128 128),(R (R (R (R Z5315 u27 27) u36 36) u91 91) u100 100)⟩,⟨⟨Z1023,Z7088,Z1023,Z1023⟩,Z2235,Z3378,(R (R (R (R Z5445 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5668 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1490 93),Z7821,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2501 u128 128),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨(R u93 Z644 93),Z5832,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1899,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z5196 u36 36) u100 100)⟩,⟨⟨(R u65 Z856 65),Z6815,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2054,(R u121 Z2962 121),(R (R Z5352 u36 36) u100 100)⟩,⟨⟨Z1108,Z7421,Z1108,Z1108⟩,(R u76 Z2278 76),Z3505,(R (R Z5465 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5492 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,Z7545,Z1196,Z1196⟩,(R Z2344 u125 125),Z3663⟩,⟨⟨(R u65 Z421 65),(R (R Z5703 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1656 u94 94) u128 128),(R (R (R (R u50 Z2586 50) u54 54) u58 58) u178 178),Z5047⟩,⟨⟨(R u7 Z713 7),Z6098,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z2852,Z5244⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z6872,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,(R u121 Z2115 121),Z3105,Z5383⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5604,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1229 u87 87),Z7610,(R Z1229 u87 87),(R Z1229 u87 87)⟩,Z2402,(R (R Z4909 u36 36) u100 100)⟩,⟨⟨(R u76 Z482 76),Z5748,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1712,Z2661,(R (R Z5089 u27 27) u91 91)⟩,⟨⟨Z774,Z6342,Z774,Z774⟩,Z1973,Z2908,Z5274⟩,⟨⟨(R u28 Z990 28),Z6983,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2185,Z3319,Z5413⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5636,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1336 u92 92) u94 94),Z7714,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2454,(R (R Z4953 u27 27) u91 91)⟩,⟨⟨(R u76 Z590 76),Z5794,(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R Z1813 u67 67) u100 100),Z2699,(R (R Z5131 u36 36) u100 100)⟩,⟨⟨Z808,Z6762,Z808,Z808⟩,(R u71 Z2013 71),(R u57 Z2945 57),(R (R Z5319 u27 27) u91 91)⟩,⟨⟨(R u93 Z1058 93),Z7149,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2239,Z3388,(R (R (R (R Z5450 u27 27) u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5673 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7842,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R Z2506 u128 128),(R (R Z4997 u36 36) u100 100)⟩,⟨⟨Z657,Z5845,Z657,Z657⟩,Z1905,(R Z2770 u125 125),Z5205⟩,⟨⟨(R u50 Z879 50),Z6823,(R u50 Z879 50),(R u50 Z879 50)⟩,Z2070,(R u126 (R u121 Z2997 121) 126),(R (R Z5356 u36 36) u100 100)⟩,⟨⟨Z1118,Z7464,Z1118,Z1118⟩,(R u76 Z2287 76),Z3545,(R (R Z5470 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18822 ok18822)
