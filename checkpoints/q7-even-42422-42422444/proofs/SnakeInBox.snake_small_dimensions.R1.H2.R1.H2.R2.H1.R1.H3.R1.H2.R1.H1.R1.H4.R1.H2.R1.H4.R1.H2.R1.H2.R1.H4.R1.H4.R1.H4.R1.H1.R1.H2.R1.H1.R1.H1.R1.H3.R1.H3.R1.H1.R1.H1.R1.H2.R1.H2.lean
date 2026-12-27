import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24929 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954863185621057590) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 9150404814656219037748) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531337228) (lf 8560226073697495678984) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1085498367919587536)) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 972858889278324756) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 99516071190675) (lf 9150548914451132366872) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 8855473095452583051340) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810637) (lf 7969885243834116915238) (lf 1810637) (lf 1810637)) (lf 3391829)) (node (node (lf 118757524668552) (lf 7527082324569524437036) (lf 118757524668552) (lf 118757524668552)) (node (lf 13356277955) (lf 7010393326728413020168) (lf 13356277955) (lf 13356277955)) (lf 135805726941351) (lf 1008889885857349643))) (node (node (node (lf 1204359) (lf 116557292929082) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 8486421107193269551156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 8191020978444014092300) (lf 5302214727) (lf 5302214727)) (lf 991349)) (node (node (lf 647185) (lf 16644137080) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 954868679756480570) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 1044917583901622294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211553)) (node (node (lf 7822122132367603810436) (lf 774704904928591900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 123159530176596) (lf 4362526745) (lf 4362526745)) (node (lf 53332690018337) (lf 7969930285327948841008) (lf 53332690018337) (lf 53332690018337)) (lf 3514795)) (node (node (lf 121506572230797) (lf 864785690750566444) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758931077) (lf 8559955857719852957704) (lf 13758931077) (lf 13758931077)) (lf 136905372803303) (lf 954848891969896476))) (node (node (node (lf 10000343173) (lf 1116998270033264704) (lf 10000343173) (lf 10000343173)) (node (lf 127555161325704) (lf 8855446060660679245876) (lf 127555161325704) (lf 127555161325704)) (node (lf 123159329734800) (lf 972854491231813644) (lf 123159329734800) (lf 123159329734800)) (lf 2039929)) (node (node (lf 3288473609) (lf 7896017195049270280216) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 8855355995265201438784) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901717) (lf 7969930271034297679894) (lf 8120901717) (lf 8120901717)) (lf 3244337)) (node (node (lf 819738705199775878) (lf 7527091322972686172188) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094124061) (lf 126458870415456) (lf 4094124061) (lf 4094124061)) (node (lf 1859779) (lf 8560181070686570725444) (lf 1859779) (lf 1859779)) (lf 3506545)) (node (node (lf 35736342732825) (lf 8486421102795223040044) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294601) (lf 936823494652723208) (lf 4765294601) (lf 4765294601)) (lf 7584194605) (lf 954857688062918700))) (node (node (node (lf 1630343) (lf 1080980468130512980) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 8486367065097252634678) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 6272568606372032331796) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1933532)) (node (node (lf 10403094675) (lf 7822284261949826400280) (lf 10403094675) (lf 10403094675)) (node (lf 819754100241744018) (lf 8855446067257749012544) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930329) (lf 7010528450110397169700) (lf 136904298930329) (lf 136904298930329)) (lf 3309887)) (node (node (lf 1677893641) (lf 8855301932278463594524) (lf 1677893641) (lf 1677893641)) (node (lf 12886466734) (lf 74775045341192) (lf 12886466734) (lf 12886466734)) (node (lf 61029942616103) (lf 8560262142076933308496) (lf 61029942616103) (lf 61029942616103)) (lf 3441021)) (node (node (lf 11476983971) (lf 8855473077860397006892) (lf 11476983971) (lf 11476983971)) (node (lf 7047159817) (lf 8560145008904202862600) (lf 7047159817) (lf 7047159817)) (lf 16108085422) (lf 954862086377865268)))) (node (node (node (node (lf 286731) (lf 1008906381418037302) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1116991671687921716) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 5682263784414951669772) (lf 130306155323589) (lf 130306155323589)) (lf 1007735)) (node (node (lf 81000833945388945089052676) (lf 1117019160754192486) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 7674728321559367811092) (lf 122610110881991) (lf 122610110881991)) (lf 3162391)) (node (node (lf 117110136283283) (lf 9150620972045170425880) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 13691076684) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 8560226090190170095654) (lf 15101304989) (lf 15101304989)) (lf 3539285)) (node (node (lf 10404224882845061103626) (lf 810742498040643628) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 7969624018563054534664) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394278) (lf 1080947482513244184))) (node (node (node (lf 1597579) (lf 136348770959418) (lf 1597579) (lf 1597579)) (node (lf 11879637129) (lf 112162266251316) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 7453160222693544607756) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 647215) (lf 7895909108658213191704) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1008922871206674490) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 7010528442413815775254) (lf 1777753) (lf 1777753)) (lf 3309861)) (node (node (lf 7822230220957885309060) (lf 6715425576528734748700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705077) (lf 9150666041026793046100) (lf 8120705077) (lf 8120705077)) (node (lf 1585320401457315872) (lf 7674728344649111994430) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391851)) (node (node (lf 990878240020267148) (lf 1116987273641410604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839118407) (lf 7010438362724686807048) (lf 5839118407) (lf 5839118407)) (lf 1974505) (lf 1008892087766876188))) (node (node (node (lf 11074117765) (lf 1008918476045942860) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 9150620987438333214772) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 6494019602851450667020) (lf 5839167571) (lf 5839167571)) (lf 136905708339416)) (node (node (lf 9731940489) (lf 9150395792063801491480) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 8486457142587358347328) (lf 16174686353) (lf 16174686353)) (node (lf 6510288921) (lf 909811792090497050) (lf 6510288921) (lf 6510288921)) (lf 3391797)) (node (node (lf 963870385950048390) (lf 8855256896282189807644) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 136354475212896) (lf 4094074925) (lf 4094074925)) (node (lf 15638225093) (lf 8560262135479863541828) (lf 15638225093) (lf 15638225093)) (lf 3252619)) (node (node (lf 87045020344130017658339344) (lf 112161729380396) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047159879) (lf 7010510420318724866056) (lf 7047159879) (lf 7047159879)) (lf 16175177901) (lf 1035922481624170540))) (node (node (node (lf 10268778629) (lf 1008923973335646294) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651596) (lf 105565330604086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510599237829) (lf 8191029990041315360788) (lf 121510599237829) (lf 121510599237829)) (lf 3318163)) (node (node (lf 12013723795) (lf 864774698452910104) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 126456722931776) (lf 4094074901) (lf 4094074901)) (node (lf 1117012018962530456) (lf 7969786163542802956324) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3227975)) (node (node (lf 5972959257) (lf 112160655638556) (lf 5972959257) (lf 5972959257)) (node (lf 4362592305) (lf 936825696159399948) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777123) (lf 8781695132953935151192) (lf 131407277777123) (lf 131407277777123)) (lf 3383707)) (node (node (lf 15235113123) (lf 11543593004) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 98965375500340)))) (node (node (node (node (lf 548899) (lf 1080963975187660854) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 7896071253637961613364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 6272559594774731063308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111830139851395718072385586)) (node (node (lf 112710479093893) (lf 131950724382826) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 123157516910646) (lf 11879702699) (lf 11879702699)) (node (lf 119311441649815) (lf 7674755343157132083220) (lf 119311441649815) (lf 119311441649815)) (lf 3326231)) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 8265105231896812109908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 8560081977201117233194) (lf 1826911) (lf 1826911)) (lf 3162463)) (node (node (lf 18143888236565) (lf 819749694074175532) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 666607513789169672) (lf 15235375299) (lf 15235375299)) (lf 1908841) (lf 10201686040))) (node (node (node (lf 7158066364012550996100) (lf 954868683447631936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815461) (lf 8855392017465150701620) (lf 15637815461) (lf 15637815461)) (node (lf 6510223437) (lf 7010456379322219577356) (lf 6510223437) (lf 6510223437)) (lf 7986798647)) (node (node (lf 1433745) (lf 7895981166252251250712) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 15435874362) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603545) (lf 8781505945485701529622) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 84023517438318590189256710) (lf 7822230220953321111580) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058732671000) (lf 9150593984532266614870) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 123709890961617) (lf 8560199081786545356862) (lf 123709890961617) (lf 123709890961617)) (lf 3285391)) (node (node (lf 4228128799) (lf 7896071249239915102252) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 7674521149379438624776) (lf 127008023044291) (lf 127008023044291)) (lf 61030076604459) (lf 1080949681804935196))) (node (node (node (lf 13221798021) (lf 1080976069815566412) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 131953475846196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 7010555458514021908492) (lf 14295916691) (lf 14295916691)) (lf 16712007896)) (node (node (lf 14026940553) (lf 8486322012608304431128) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043093) (lf 8560262112390119358490) (lf 136903762043093) (lf 136903762043093)) (lf 3277113)) (node (node (lf 18143619768329) (lf 954848888547131420) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 131956831289446) (lf 35738356244535) (lf 35738356244535)) (node (lf 129757943185604) (lf 8191291226307494019142) (lf 129757943185604) (lf 129757943185604)) (lf 3449251)) (node (node (lf 87046201075363972785569808) (lf 9150539918246993887276) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7047094341) (lf 7010528434717234380808) (lf 7047094341) (lf 7047094341)) (lf 1957999) (lf 11543830572))) (node (node (node (lf 106507) (lf 1080981567373705302) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 8855355989767643299894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217476) (lf 7453178241490100633620) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 7896125281440327368728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148162724) (lf 9150666030031676768320) (lf 12148162724) (lf 12148162724)) (node (lf 14966939803) (lf 8781587017975575740452) (lf 14966939803) (lf 14966939803)) (lf 3457353)) (node (node (lf 119307280507029) (lf 9150593952646429409308) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362477601) (lf 972881980969123902) (lf 4362477601) (lf 4362477601)) (lf 131407277777095) (lf 810731504870522904)) (node (node (lf 11611185315) (lf 7084369478396991160372) (lf 11611185315) (lf 11611185315)) (node (lf 13758980291) (lf 7674737322161552801800) (lf 13758980291) (lf 13758980291)) (lf 13577312605488510992464) (lf 12080701492)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 8855301945472603127860) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 7305577262904345001996) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 7526974222789667537028) (lf 1117024658312331376) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 12214681654) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 855766396733489174) (lf 135804653068487) (lf 135804653068487)) (lf 3277083)) (node (node (lf 117108525670533) (lf 774704901707366428) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 8486511196778003169364) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321431) (lf 7969885246033140170794) (lf 15101321431) (lf 15101321431)) (lf 3375457)) (node (node (lf 33537319477269) (lf 7896026213243641315372) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931139) (lf 7305577260705321746440) (lf 13758931139) (lf 13758931139)) (lf 8121098345) (lf 819740903148535836))) (node (node (node (lf 4630585349) (lf 1008911878976176192) (lf 4630585349) (lf 4630585349)) (node (lf 127555161342116) (lf 8486466143189543338036) (lf 127555161342116) (lf 127555161342116)) (node (lf 132506252353741) (lf 765688905285763084) (lf 132506252353741) (lf 132506252353741)) (lf 16577781975)) (node (node (lf 1187857) (lf 810731499703140376) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 7822338327135587500096) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973401625) (lf 7674737329858134196246) (lf 5973401625) (lf 5973401625)) (lf 3195179)) (node (node (lf 100615582834835) (lf 9150395794262824747036) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178115550791936065562) (lf 14362165334) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709823844560) (lf 8781623061066245931070) (lf 123709823844560) (lf 123709823844560)) (lf 3408241)) (node (node (lf 6375596059) (lf 8855301941074556616748) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575395639430) (lf 7305604282303086018568) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584194667) (lf 819749699509993516))) (node (node (node (lf 581639) (lf 963886877818667092) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 7527136373262611120182) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 7969876222341210996748) (lf 1728707) (lf 1728707)) (lf 958573)) (node (node (lf 1543675923) (lf 864774695634288664) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 8855401031261475225664) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043033) (lf 972881979022753824) (lf 136903762043033) (lf 136903762043033)) (lf 3440955)) (node (node (lf 48929945346057) (lf 7527136358968959959068) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732412989545260630046) (lf 16643981418) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 129757942939812) (lf 8560289158177139441734) (lf 129757942939812) (lf 129757942939812)) (lf 3219847)) (node (node (lf 2886000675) (lf 8855446056262632734764) (lf 2886000675) (lf 2886000675)) (node (lf 7046995977) (lf 7305766411889671651336) (lf 7046995977) (lf 7046995977)) (lf 13503521126143398363182) (lf 98965375107124))) (node (node (node (lf 1155211) (lf 14362001419) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 8265096208204882935862) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573102740) (lf 765693303332274196) (lf 990910679573102740) (lf 990910679573102740)) (lf 3162383)) (node (node (lf 46732801155093) (lf 9150539907251877609496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 120960373571738) (lf 8560145025396877279270) (lf 120960373571738) (lf 120960373571738)) (lf 3391821)) (node (node (lf 972861642219094152) (lf 136349911810076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953567408) (lf 1071971068376105040) (lf 12953567408) (lf 12953567408)) (lf 131407143526599) (lf 864774700667502616)) (node (node (lf 1417381) (lf 8264961099116549947444) (lf 1417381) (lf 1417381)) (node (lf 44535388921869) (lf 8781541966586139164680) (lf 44535388921869) (lf 44535388921869)) (lf 132507192074449) (lf 864791188308672523))))) (node (node (node (node (node (lf 155653) (lf 954863185889493046) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 100067638165556) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 8560262102494514708488) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919587504)) (node (node (lf 42333143932933) (lf 15033524320) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 8265105215404137693238) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 1071938082556870676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326223)) (node (node (lf 117108257235091) (lf 9150593950447406153752) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 126457528238156) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810589) (lf 8191246172719034187814) (lf 1810589) (lf 1810589)) (lf 3424597)) (node (node (lf 1269787) (lf 7896017206044386557996) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 7231754255613330292744) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 1008889888743620632))) (node (node (node (lf 1597575) (lf 123154631229498) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 918833287144243252) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 8559955859918876213260) (lf 6375989323) (lf 6375989323)) (lf 958549)) (node (node (lf 647179) (lf 6641530511643681980440) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 105560230330426) (lf 16040583343) (lf 16040583343)) (node (lf 9076770979996205891734) (lf 7305658333195195957270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244321)) (node (node (lf 7822230220957885309074) (lf 8855211860285916020764) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705079) (lf 8855473099850629562452) (lf 8120705079) (lf 8120705079)) (node (lf 53332689952801) (lf 8560262124484747264048) (lf 53332689952801) (lf 53332689952801)) (lf 3359079)) (node (node (lf 86321998758028) (lf 954857684640153644) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295801989) (lf 5682272789415183171592) (lf 14295801989) (lf 14295801989)) (lf 16175145191) (lf 954848892238331932))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 9150593965840568942644) (lf 1400875) (lf 1400875)) (node (lf 131955422757008) (lf 7010501415318493364236) (lf 131955422757008) (lf 131955422757008)) (lf 8121032793)) (node (node (lf 3288604689) (lf 8264952076524132401176) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 9150503900445091135552) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385241) (lf 8191291199919214952470) (lf 5973385241) (lf 5973385241)) (lf 3260721)) (node (node (lf 963853893275631750) (lf 7822239228152575868956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575925) (lf 15033253984) (lf 4362575925) (lf 4362575925)) (node (lf 1859747) (lf 7969903274725300846660) (lf 1859747) (lf 1859747)) (lf 3359091)) (node (node (lf 53328528777241) (lf 918828889097732140) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973352519) (lf 972852292208558088) (lf 5973352519) (lf 5973352519)) (lf 7315497005) (lf 954857688331354156))) (node (node (node (lf 1122313) (lf 1117009264881107028) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 864791191127326774) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 7305586274501646270484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3187075)) (node (node (lf 12013707411) (lf 7896071238244798824472) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 7969759141945038684196) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3350935)) (node (node (lf 5972893717) (lf 9150449837458353291292) (lf 5972893717) (lf 5972893717)) (node (lf 105565935550638) (lf 76973665943564) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731273252903) (lf 8781623070961850581072) (lf 57731273252903) (lf 57731273252903)) (lf 3473789)) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593296452) (lf 8781505937789120135176) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 131957436235950) (lf 963869285364187188)))) (node (node (node (node (lf 548875) (lf 1035927978913873974) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 12080070708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 666609712812425228) (lf 114912724033677) (lf 114912724033677)) (lf 974931)) (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 8486511180285328752694) (lf 4228243495) (lf 4228243495)) (node (lf 135804653084887) (lf 7674737328758622568468) (lf 135804653084887) (lf 135804653084887)) (lf 3227927)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505322663) (lf 9150666036628746534988) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 8781587019075087368230) (lf 14832804045) (lf 14832804045)) (lf 3359063)) (node (node (lf 10537361555) (lf 8855247897879028072492) (lf 10537361555) (lf 10537361555)) (node (lf 14161600707) (lf 8559919828922833928200) (lf 14161600707) (lf 14161600707)) (lf 8781695141208057757862) (lf 1116976279532273688))) (node (node (node (lf 1335443) (lf 1105978) (lf 1335443) (lf 1335443)) (node (lf 15637815463) (lf 7896161325630509187124) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 7674521151578461880332) (lf 7449862223) (lf 7449862223)) (lf 8121147479)) (node (node (lf 81605370723245044590002182) (lf 8855139800492854706200) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 14227767354) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348821) (lf 7305766419586253045782) (lf 53332287348821) (lf 53332287348821)) (lf 3162407)) (node (node (lf 1237015) (lf 810733698726395932) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 131955623329876) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401457250336) (lf 7674737351848366751806) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3441003)) (node (node (lf 120956816359564) (lf 11543199788) (lf 120956816359564) (lf 120956816359564)) (node (lf 6912860231) (lf 7231799291609604079624) (lf 6912860231) (lf 6912860231)) (lf 2040041) (lf 1035913685531148316))) (node (node (node (lf 13221601413) (lf 1035940073541779532) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 126455917625396) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430150867) (lf 7010528436916257636364) (lf 14430150867) (lf 14430150867)) (lf 16712122600)) (node (node (lf 11879456909) (lf 98966247473176) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 954868681233039424) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769369) (lf 936833390257373210) (lf 66526963769369) (lf 66526963769369)) (lf 3424565)) (node (node (lf 1253401) (lf 9150404801462079504412) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1080990361923174502) (lf 4094074909) (lf 4094074909)) (node (lf 15906709701) (lf 8560199086184591867974) (lf 15906709701) (lf 15906709701)) (lf 3375481)) (node (node (lf 87046200935750735069642768) (lf 7896161321232462676012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973270537) (lf 7305658325498614562824) (lf 5973270537) (lf 5973270537)) (lf 1941709) (lf 94567328989228))) (node (node (node (lf 10268844169) (lf 1008923973604081750) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238057828838834188) (lf 7896125297933001785398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510599237781) (lf 6272586620770541846548) (lf 121510599237781) (lf 121510599237781)) (lf 3482023)) (node (node (lf 14161207443) (lf 8855301930079440338968) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 1080969471202246720) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570648) (lf 8560081973902582349860) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293511)) (node (node (lf 5972893705) (lf 9150539909450900865052) (lf 5972893705) (lf 5972893705)) (node (lf 4362592289) (lf 936825696562053132) (lf 4362592289) (lf 4362592289)) (lf 128108608643271) (lf 136348770959367)) (node (node (lf 8338730055520019054755) (lf 9150666019036560490540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175202411205714526218) (lf 7969876220142187741192) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129856913457) (lf 1080962875676033076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975456096310) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 8265006135112823734324) (lf 12282290339) (lf 12282290339)) (node (lf 8707800064226900869260) (lf 6493920523659648335884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023651)) (node (node (lf 112711552835717) (lf 136348770959466) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8855473083357955145782) (lf 11879702695) (lf 11879702695)) (node (lf 135804250415255) (lf 7969930269934786052116) (lf 135804250415255) (lf 135804250415255)) (lf 3490073)) (node (node (lf 117108257235077) (lf 136349643374616) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 8855401042256591503444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690001999) (lf 7674701312056231444522) (lf 53332690001999) (lf 53332690001999)) (lf 3244383)) (node (node (lf 18143888236557) (lf 7084369473998944649260) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 6051198663690790535176) (lf 1613893) (lf 1613893)) (lf 66528037642343) (lf 774704907143184412))) (node (node (node (lf 1089541) (lf 963875882702389312) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 9150539922645040398388) (lf 15637717129) (lf 15637717129)) (node (lf 7583965261) (lf 7453178237092054122508) (lf 7583965261) (lf 7583965261)) (lf 16712130791)) (node (node (lf 1433739) (lf 9150359763266782461976) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 868410) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 7305793441184017317910) (lf 6510288983) (lf 6510288983)) (lf 3309863)) (node (node (lf 84023517546404981246148614) (lf 8264952078723155656732) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 123159664394326) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958095064) (lf 7969930293024530235454) (lf 123709958095064) (lf 123709958095064)) (lf 3309935)) (node (node (lf 6375612447) (lf 8265006130714777223212) (lf 6375612447) (lf 6375612447)) (node (lf 117661100425350) (lf 7969669054559328321544) (lf 117661100425350) (lf 117661100425350)) (lf 109412288176133265261609034) (lf 10470121500))) (node (node (node (lf 73735) (lf 1080976070084001868) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 136351522422836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1761491) (lf 7969786150348663422988) (lf 1761491) (lf 1761491)) (lf 1007723)) (node (node (lf 14027202705) (lf 8855256894083166552088) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 8265105220901695832128) (lf 3959857203) (lf 3959857203)) (node (lf 119311441764505) (lf 765702099425329184) (lf 119311441764505) (lf 119311441764505)) (lf 3309881)) (node (node (lf 2214797335) (lf 85769020981276) (lf 2214797335) (lf 2214797335)) (node (lf 96111964126363120197550110) (lf 136354877866086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 129757943185572) (lf 8560226107782356140102) (lf 129757943185572) (lf 129757943185572)) (lf 3473785)) (node (node (lf 1335331) (lf 116559775957036) (lf 1335331) (lf 1335331)) (node (lf 5436383241) (lf 7305676339897124077576) (lf 5436383241) (lf 5436383241)) (lf 62129856929895) (lf 11543863340))) (node (node (node (lf 221195) (lf 1117010364392734806) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 9150503894947532996662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573217428) (lf 7674539170375017906196) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260681)) (node (node (lf 1220629) (lf 9150503878454858579992) (lf 1220629) (lf 1220629)) (node (lf 12148162708) (lf 131954281152576) (lf 12148162708) (lf 12148162708)) (node (lf 122060556353738) (lf 7010528451209908797478) (lf 122060556353738) (lf 122060556353738)) (lf 3490121)) (node (node (lf 119307280507017) (lf 8855473069064303984668) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953567408) (lf 1071961172771455038) (lf 12953567408) (lf 12953567408)) (lf 131407277777063) (lf 810731505138958360)) (node (node (lf 1351843) (lf 7527091336166825705524) (lf 1351843) (lf 1351843)) (node (lf 112163810721930) (lf 7969885227341442498568) (lf 112163810721930) (lf 112163810721930)) (lf 13577312605488510992432) (lf 12080734260)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 9150449850652492824628) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 7453151215494289850380) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 7527046280383705464964) (lf 16107233392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 9150666024534118629430) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 882787994900365334) (lf 122609976533143) (lf 122609976533143)) (lf 3375389)) (node (node (lf 117110136348821) (lf 7084324429206577840156) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526773) (lf 1008922871877861460) (lf 4362526773) (lf 4362526773)) (node (lf 15034212566) (lf 8560181056392919564330) (lf 15034212566) (lf 15034212566)) (lf 3408225)) (node (node (lf 33537319477261) (lf 8855256905078282829868) (lf 33537319477261) (lf 33537319477261)) (node (lf 14295802051) (lf 7674512142180183867400) (lf 14295802051) (lf 14295802051)) (lf 16175145191) (lf 819740903416971292))) (node (node (node (lf 1409392645) (lf 1035933476740448320) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881714614408) (lf 8855401024664405458996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 132505178579089) (lf 855760899175350284) (lf 132505178579089) (lf 132505178579089)) (lf 16577781943)) (node (node (lf 2214731789) (lf 7084360455804573614104) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 7896125303430559924288) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882073) (lf 7969885235038023893014) (lf 66526426882073) (lf 66526426882073)) (lf 3457325)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575931) (lf 9150666042126304673878) (lf 4362575931) (lf 4362575931)) (node (lf 1859683) (lf 8781695118660283990078) (lf 1859683) (lf 1859683)) (lf 3441009)) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 4228112407) (lf 4228112407)) (node (lf 5436399685) (lf 855758700152094728) (lf 5436399685) (lf 5436399685)) (lf 7315742797) (lf 94567328596012))) (node (node (node (lf 1122439) (lf 1008922873824018516) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 7969930265536739541004) (lf 1728659) (lf 1728659)) (lf 892989)) (node (node (lf 1812111379) (lf 1116976278525132824) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 9150548936441364922432) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 1071961172301299744) (lf 136904298930389) (lf 136904298930389)) (lf 3162431)) (node (node (lf 5972893719) (lf 7822284264148849655836) (lf 5972893719) (lf 5972893719)) (node (lf 106115691372719) (lf 136355548954736) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 8781695123058330501190) (lf 1892455) (lf 1892455)) (lf 3375485)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 7047159889) (lf 7453340364479616499720) (lf 7047159889) (lf 7047159889)) (lf 132507192058031) (lf 864790093830291508))) (node (node (node (lf 1269899) (lf 123154631311456) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8486457137089800208438) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 855765297221861396) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 46732801187861) (lf 116558433779736) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309031) (lf 8855401037858544992332) (lf 4228309031) (lf 4228309031)) (node (lf 122059885199514) (lf 8781505954281794551846) (lf 122059885199514) (lf 122059885199514)) (lf 3457357)) (node (node (lf 118757524684948) (lf 6715425585324827770924) (lf 118757524684948) (lf 118757524684948)) (node (lf 1581232) (lf 1044953869060997208) (lf 1581232) (lf 1581232)) (lf 131407143526567) (lf 954846692946640920)) (node (node (lf 12148056197) (lf 8486322028001467220020) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 7674755336560062316552) (lf 42336231399437) (lf 42336231399437)) (lf 132507192074417) (lf 864791193341919286))))) (node (node (node (node (node (lf 286725) (lf 963870384875814966) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 864790088797077556) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 8560289124092278980616) (lf 112713566560397) (lf 112713566560397)) (lf 1085498367650955440)) (node (node (lf 42334217805837) (lf 126453166194790) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 8486466144289054965814) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 7305793440084505690132) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195157)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 1080976068272013388) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 8781559997477323096102) (lf 15101305045) (lf 15101305045)) (lf 3473749)) (node (node (lf 85231410240267290920763402) (lf 8264952087519248678956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 7453115184498247565320) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 1035911486239457304))) (node (node (node (lf 1204363) (lf 131950455947322) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 8855355988668131672116) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (lf 958517)) (node (node (lf 385055) (lf 7084252369413516525592) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1116998268757737530) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 7969741119849947774998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277089)) (node (node (lf 7822230218758660702340) (lf 9150359765465805717532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 126458065109076) (lf 8120623129) (lf 8120623129)) (node (lf 53332287299617) (lf 8781623053369664536624) (lf 53332287299617) (lf 53332287299617)) (lf 3457383)) (node (node (lf 120956816408724) (lf 94565114003500) (lf 120956816408724) (lf 120956816408724)) (node (lf 954875284410613892) (lf 675614713043927048) (lf 954875284410613892) (lf 954875284410613892)) (lf 16712016103) (lf 963856091224653852))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 123157382692916) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429430928) (lf 7969732107153134878732) (lf 131956429430928) (lf 131956429430928)) (lf 13872496543863466164312)) (node (node (lf 5436088337) (lf 8486313005409049673752) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 7896161332227578953792) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865689) (lf 765696601867157530) (lf 66526426865689) (lf 66526426865689)) (lf 3309873)) (node (node (lf 7896026202252887867526) (lf 7896026204447548293148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 9150666047623862812768) (lf 4362575917) (lf 4362575917)) (node (lf 15504007363) (lf 7969930296323065118788) (lf 15504007363) (lf 15504007363)) (lf 3424627)) (node (node (lf 53330676293661) (lf 8855355984270085161004) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047094343) (lf 1044909887320227848) (lf 7047094343) (lf 7047094343)) (lf 1974509) (lf 963864887317676076))) (node (node (node (lf 9739988966106397196292) (lf 1117009265149542484) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538393350157) (lf 8855301946572114755638) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308436063486509076) (lf 7674521155976508391444) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195139)) (node (node (lf 14161191059) (lf 8265006119719660945432) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 123158187999296) (lf 3557187605) (lf 3557187605)) (node (lf 1008925627905638552) (lf 8560054952304818077732) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3547567)) (node (node (lf 2214797321) (lf 105563585773596) (lf 2214797321) (lf 2214797321)) (node (lf 12819284142) (lf 76974068596748) (lf 12819284142) (lf 12819284142)) (node (lf 61029808136231) (lf 8781650092559614853200) (lf 61029808136231) (lf 61029808136231)) (lf 3506557)) (node (node (lf 15235080355) (lf 1080958476085968940) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530699875680264) (lf 7305793433487435923464) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 16040902830) (lf 963869285632622644)))) (node (node (node (node (lf 286739) (lf 1035927979182309430) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 7527136372163099492404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 6051198665889813790732) (lf 130306155323533) (lf 130306155323533)) (lf 1007699)) (node (node (lf 112711552868493) (lf 15435874315) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 8855446061760190873654) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 7969885233938512265236) (lf 122610110881943) (lf 122610110881943)) (lf 3277079)) (node (node (lf 99516339658901) (lf 1116976278525526040) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322647) (lf 131955086458956) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803997) (lf 7010555475006696325162) (lf 14832803997) (lf 14832803997)) (lf 3408215)) (node (node (lf 85772310036618) (lf 9150395803058917769260) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235342531) (lf 5534689829625983565832) (lf 15235342531) (lf 15235342531)) (lf 9076843046387410583718) (lf 1116976279800709144))) (node (node (node (lf 1597587) (lf 1138746) (lf 1597587) (lf 1597587)) (node (lf 15637733513) (lf 8265096207105371308084) (lf 15637733513) (lf 15637733513)) (node (lf 1712209) (lf 7969669056758351577100) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 1187979) (lf 9150287705672744402968) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 14362001466) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973401685) (lf 7969849206241004863510) (lf 5973401685) (lf 5973401685)) (lf 3211559)) (node (node (lf 47832447000599) (lf 7084360458003596869660) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120705049) (lf 136353669906516) (lf 8120705049) (lf 8120705049)) (node (lf 1585320401054597152) (lf 7969885257028256448574) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457387)) (node (node (lf 2214846491) (lf 7527136367765052981292) (lf 2214846491) (lf 2214846491)) (node (lf 6912925767) (lf 7305586267904576503816) (lf 6912925767) (lf 6912925767)) (lf 16712081641) (lf 85771235967004))) (node (node (node (lf 11074183301) (lf 112159246598220) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 12080463924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 7969759128750899150860) (lf 1745107) (lf 1745107)) (lf 16712122584)) (node (node (lf 14026940557) (lf 7084369463003828371480) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 8855392024062220468288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120901657) (lf 972862187813208090) (lf 8120901657) (lf 8120901657)) (lf 3522869)) (node (node (lf 18143619768341) (lf 100066027552796) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094009373) (lf 15435907174) (lf 4094009373) (lf 4094009373)) (node (lf 15637979301) (lf 8781560015069509140550) (lf 15637979301) (lf 15637979301)) (lf 3408249)) (node (node (lf 87046201075363972919820304) (lf 8265096202707324796972) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047012361) (lf 7453232278088559411208) (lf 7047012361) (lf 7047012361)) (lf 1941677) (lf 1080958477897957420))) (node (node (node (lf 684626317392527492) (lf 1035945571368353878) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307602444) (lf 8265060179407863906358) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311307415701) (lf 7010456383720266088468) (lf 119311307415701) (lf 119311307415701)) (lf 3514795)) (node (node (lf 12013756563) (lf 9150449835259330035736) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1116998268758081600) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454554264) (lf 7674701308757696561188) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3342663)) (node (node (lf 84628054144109948558278664) (lf 116558702215196) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738356162593) (lf 891794098334777364) (lf 35738356162593) (lf 35738356162593)) (lf 128108608643239) (lf 702645113813434392)) (node (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 12175328513094859710474) (lf 8560172030501967134728) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 62129856716849) (lf 1080962875944468532)))) (node (node (node (node (lf 1106053) (lf 1116992772206690358) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 8486367063997741006900) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 7010429357724455305228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023635)) (node (node (lf 112711552966797) (lf 1138794) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 126456051843126) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 8781587009179482718228) (lf 122609976631495) (lf 122609976631495)) (lf 3195163)) (node (node (lf 117110136316053) (lf 6641602571436743295004) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 9150548947436481200212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12913153249393488019486) (lf 8560145027595900534826) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3277151)) (node (node (lf 15944730714125) (lf 7527091331768779194412) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 6272559592575707807752) (lf 5704884293) (lf 5704884293)) (lf 7584161895) (lf 810733703893778460))) (node (node (node (lf 872488965) (lf 1008911876090232839) (lf 872488965) (lf 872488965)) (node (lf 15637815433) (lf 116560312827956) (lf 15637815433) (lf 15637815433)) (node (lf 62128917192781) (lf 7674539165976971395084) (lf 62128917192781) (lf 62128917192781)) (lf 16712130775)) (node (node (lf 1433735) (lf 94568200896536) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 16107044922) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769431) (lf 7453367393773962166294) (lf 66526963769431) (lf 66526963769431)) (lf 3326247)) (node (node (lf 84023517546408279848181766) (lf 8486313007608072929308) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124558541550665770) (lf 8855473100950141190230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709958095056) (lf 8560226103384309628990) (lf 123709958095056) (lf 123709958095056)) (lf 3342703)) (node (node (lf 2080595991) (lf 8486367059599694495788) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 8559964864919107715080) (lf 126457193447558) (lf 126457193447558)) (lf 109412288176133265261609002) (lf 810742500255236140))) (node (node (node (lf 188423) (lf 13691347020) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 864791188308705334) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430134467) (lf 8560081960708442816524) (lf 14430134467) (lf 14430134467)) (lf 1007675)) (node (node (lf 936845489248239752) (lf 9150404799263056248856) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959873587) (lf 8486466149786613104704) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 972874282441244704) (lf 136904298930391) (lf 136904298930391)) (lf 3359035)) (node (node (lf 48930482233367) (lf 1116978477548388380) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732417495893935570974) (lf 1117024657037197418) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 127558517031076) (lf 8781587036667273412678) (lf 127558517031076) (lf 127558517031076)) (lf 3506553)) (node (node (lf 2617548835) (lf 8855401020266358947884) (lf 2617548835) (lf 2617548835)) (node (lf 7047159877) (lf 7010555456314998652936) (lf 7047159877) (lf 7047159877)) (lf 61030076833871) (lf 819754097288069172))) (node (node (node (lf 352267) (lf 1117010364661170262) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 112162400469046) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 972894631594852500) (lf 7969687075554907602964) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293449)) (node (node (lf 29139004497941) (lf 112160387203096) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517749035156) (lf 136352327729216) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060556353690) (lf 7305766428382346068006) (lf 122060556353690) (lf 122060556353690)) (lf 3195211)) (node (node (lf 119307280490633) (lf 126454307012636) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953567408) (lf 972891876976427088) (lf 12953567408) (lf 12953567408)) (lf 135805324288199) (lf 819738704125280280)) (node (node (lf 12148056227) (lf 7822239241346715402292) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 8191246156226359771144) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824) (lf 100064886734902)))) (node (node (node (node (lf 1597573) (lf 105562444922938) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 105565196386356) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 7674512144379207122956) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 7527046286980976582794) (lf 16107266160) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 936831191234117654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490077)) (node (node (lf 117110136283269) (lf 7895981168451274506268) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421721) (lf 8855446078252865290324) (lf 3691421721) (lf 3691421721)) (node (lf 1843297) (lf 8560262121186212380714) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 10478020865789331144716) (lf 9150404810258172526636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14295867589) (lf 7969660047360073564168) (lf 14295867589) (lf 14295867589)) (lf 16712016103) (lf 85771235573788))) (node (node (node (lf 2483134469) (lf 105562445267008) (lf 2483134469) (lf 2483134469)) (node (lf 127554490237064) (lf 117659824472116) (lf 127554490237064) (lf 127554490237064)) (node (lf 132506252353681) (lf 909804095509102604) (lf 132506252353681) (lf 132506252353681)) (lf 16577650871)) (node (node (lf 3288473613) (lf 7527082313574408159256) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 8486421113790339317824) (lf 11879686289) (lf 11879686289)) (node (lf 6510288981) (lf 8191246163922941165590) (lf 6510288981) (lf 6510288981)) (lf 3178801)) (node (node (lf 118209782161559) (lf 819740897981153308) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124085) (lf 131955757547606) (lf 4094124085) (lf 4094124085)) (node (lf 7181492323) (lf 7674737355146901635140) (lf 7181492323) (lf 7181492323)) (lf 3457393)) (node (node (lf 6375596055) (lf 105564659515436) (lf 6375596055) (lf 6375596055)) (node (lf 5973270597) (lf 882780298318970888) (lf 5973270597) (lf 5973270597)) (lf 7315742765) (lf 864785690750451719))) (node (node (node (lf 1237127) (lf 1008922874092453972) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 7896071254737473241142) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8560262104693537964044) (lf 1744981) (lf 1744981)) (lf 1711434936395595836)) (node (node (lf 1812127763) (lf 10201022488) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 117660629778496) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 972891874627551264) (lf 123709622493337) (lf 123709622493337)) (lf 3244351)) (node (node (lf 18143619751945) (lf 8265006121918684200988) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935550638) (lf 666607519896076296) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731273482311) (lf 7969930299621600002122) (lf 57731273482311) (lf 57731273482311)) (lf 3391869)) (node (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 5973352457) (lf 7674701293364533772296) (lf 5973352457) (lf 5973352457)) (lf 16108085478) (lf 918833289358835764))) (node (node (node (lf 1400971) (lf 1117015861950873696) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8855392018564662329398) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 909808493555613716) (lf 52232775721031) (lf 52232775721031)) (lf 3244303)) (node (node (lf 83418980732527781374738436) (lf 8265105198911463276568) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228309015) (lf 9150593979034708475980) (lf 4228309015) (lf 4228309015)) (node (lf 1843421) (lf 7453376409769309945894) (lf 1843421) (lf 1843421)) (lf 3490125)) (node (node (lf 972861642219094152) (lf 810742494819418156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (lf 127008828350631) (lf 963853892201398296)) (node (node (lf 1482917) (lf 819754095341912116) (lf 1482917) (lf 1482917)) (node (lf 44535388872717) (lf 7969930263337716285448) (lf 44535388872717) (lf 44535388872717)) (lf 132507057660081) (lf 918834388602028086))))) (node (node (node (node (node (lf 155659) (lf 1008906381149601846) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 1080962874132086836) (lf 12148056197) (lf 12148056197)) (node (lf 121510062301381) (lf 5534689831825006821388) (lf 121510062301381) (lf 121510062301381)) (lf 1085497268139327664)) (node (node (lf 80999653353768227677749252) (lf 1080990363735162982) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 8855401025763917086774) (lf 4228243499) (lf 4228243499)) (node (lf 119311441748119) (lf 7453367392674450538516) (lf 119311441748119) (lf 119311441748119)) (lf 3227925)) (node (node (lf 117108525670547) (lf 8855473066865280729112) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 1117004865827848268) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 8191291208715307974694) (lf 15101305037) (lf 15101305037)) (lf 3490133)) (node (node (lf 10404098780955983101962) (lf 8486313016404165951532) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 7674476113383164837896) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266394310) (lf 1035911486507892760))) (node (node (node (lf 1335435) (lf 131950724382778) (lf 1335435) (lf 1335435)) (node (lf 15637733541) (lf 9150503893848021368884) (lf 15637733541) (lf 15637733541)) (node (lf 6375989319) (lf 7231799293808627335180) (lf 6375989319) (lf 6375989319)) (lf 2023543)) (node (node (lf 647199) (lf 7526974227183351070744) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 963886874261880890) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 8560036930209727168534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293473)) (node (node (lf 7822230220957683957892) (lf 94568469331996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362510361) (lf 14227947604) (lf 4362510361) (lf 4362510361)) (node (lf 1585320401457315920) (lf 7305793463174249873470) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359083)) (node (node (lf 120956816408716) (lf 1080958476085575724) (lf 120956816408716) (lf 120956816408716)) (node (lf 1630279) (lf 6124994647185017716744) (lf 1630279) (lf 1630279)) (lf 16712081641) (lf 963856091493089308))) (node (node (node (lf 10000375941) (lf 954875280248963148) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 8855473082258443518004) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 8560027917512914272268) (lf 1728595) (lf 1728595)) (lf 136905775456473)) (node (node (lf 5436219409) (lf 8855247886883911794712) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 8265096213702441074752) (lf 16174817457) (lf 16174817457)) (node (lf 8120967257) (lf 855768595756744730) (lf 8120967257) (lf 8120967257)) (lf 3375413)) (node (node (lf 963870386017198214) (lf 8486322014807327686684) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575901) (lf 131956428636256) (lf 4362575901) (lf 4362575901)) (node (lf 15504007331) (lf 8560226106682844512324) (lf 15504007331) (lf 15504007331)) (lf 3473779)) (node (node (lf 53330676293657) (lf 9150503889449974857772) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436399625) (lf 6272640657369000624136) (lf 5436399625) (lf 5436399625)) (lf 16175177933) (lf 1008900883859898412))) (node (node (node (lf 9731907717) (lf 14228185172) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 9150449851752004452406) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530437) (lf 7969669061156398088212) (lf 119311307530437) (lf 119311307530437)) (lf 3252619)) (node (node (lf 10403111059) (lf 8486367048604578218008) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 9150620994035402981440) (lf 4094074917) (lf 4094074917)) (node (lf 9150593986187843240088) (lf 7010555471708161441828) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3162439)) (node (node (lf 48930482233353) (lf 9150503880653881835548) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 891789700288266252) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 8781695128555888640080) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539325)) (node (node (lf 12013887651) (lf 1116987273641803820) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098593280008) (lf 7453367386077380771848) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 1974385) (lf 1035926879670681652)))) (node (node (node (node (lf 548883) (lf 100064887128118) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 7822284277342989189172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898132676) (lf 6124985642184786214924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987)) (node (node (lf 95118293049477) (lf 15436177510) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 9150593966940080570422) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415303) (lf 8560181044298291658772) (lf 135804250415303) (lf 135804250415303)) (lf 3293463)) (node (node (lf 117108525703317) (lf 9150666008041444212760) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 136353133035596) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 7969786166841337839658) (lf 14832738461) (lf 14832738461)) (lf 3424599)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 5682263782215928414216) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266164902) (lf 10201653272))) (node (node (node (lf 1597603) (lf 918839886428602432) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 8486457135990288580660) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192783) (lf 6272586616372495335436) (lf 62128917192783) (lf 62128917192783)) (lf 7986798679)) (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333661712) (lf 15033172026) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426882133) (lf 8560145016600784257046) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 84022336846697872777953286) (lf 7527082315773431414812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405158271735988248) (lf 8855446079352376918102) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 123710025179345) (lf 8560181067388035842110) (lf 123710025179345) (lf 123710025179345)) (lf 3260783)) (node (node (lf 2214846487) (lf 7822284272944942678060) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 7453160220494521352200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 59930564976683) (lf 1080949681536499740))) (node (node (node (lf 13221666949) (lf 112159515033676) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 9150666023434607001652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 8560054939110678544396) (lf 14295916739) (lf 14295916739)) (lf 136905708339416)) (node (node (lf 11879456905) (lf 8264961083723387158552) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 9150539929242110165056) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 8781505947684724785178) (lf 123709622509781) (lf 123709622509781)) (lf 3227961)) (node (node (lf 1677910037) (lf 864776894657544220) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 9150666050922397696102) (lf 1564735) (lf 1564735)) (node (lf 15906414757) (lf 7969930297422576746566) (lf 15906414757) (lf 15906414757)) (lf 3424633)) (node (node (lf 87046201075363972919787536) (lf 8855392013067104190508) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973352517) (lf 8781397851398063046664) (lf 5973352517) (lf 5973352517)) (lf 15906480301) (lf 1116987274916986924))) (node (node (node (lf 1138699) (lf 117657073172566) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 8486421108292781178934) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 7305604288900155785236) (lf 121510330671253) (lf 121510330671253)) (lf 3178761)) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 12885770304) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967005339) (lf 7969930278730879074340) (lf 14967005339) (lf 14967005339)) (lf 3408201)) (node (node (lf 84122774184073) (lf 8855401011470265925660) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575921) (lf 936830094608564244) (lf 4362575921) (lf 4362575921)) (lf 135805726957799) (lf 702645114081869848)) (node (node (lf 1315079681447600132) (lf 136350985551916) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12175328513094792527882) (lf 7453376393276635529224) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 62129454063665) (lf 1116991672963498036)))) (node (node (node (node (lf 1138821) (lf 1116992772475125814) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 864790091615698996) (lf 12282355879) (lf 12282355879)) (node (lf 8707854107422429315212) (lf 7231790286609372577804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023603)) (node (node (lf 6346382602072256233604) (lf 1117024658043895920) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1080963973644107830) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 8560262109091584475156) (lf 118211661586583) (lf 118211661586583)) (lf 3244315)) (node (node (lf 99516339626117) (lf 6715389547731715719196) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 117661971955796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12913153249393488019486) (lf 8781505956480817807402) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3318163)) (node (node (lf 18143888187405) (lf 7822239236948668891180) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 7231790284410349322248) (lf 117111747289283) (lf 117111747289283)) (lf 8121032807) (lf 810733704162213916))) (node (node (node (lf 2483101701) (lf 1008911876090232843) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 8265105214304626065460) (lf 96768164659336) (lf 96768164659336)) (node (lf 7584096337) (lf 7969687071156861091852) (lf 7584096337) (lf 7584096337)) (lf 16712130743)) (node (node (lf 95667176423558) (lf 6715425574329711493144) (lf 95667176423558) (lf 95667176423558)) (node (lf 16174686383) (lf 16643981370) (lf 16174686383) (lf 16174686383)) (node (lf 8120901719) (lf 7674728322658879438870) (lf 8120901719) (lf 8120901719)) (lf 3162411)) (node (node (lf 84023517546408279781031942) (lf 8855247889082935050268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558541550665754) (lf 126458199326806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958062288) (lf 8781587032269226901566) (lf 123709958062288) (lf 123709958062288)) (lf 3375473)) (node (node (lf 4228112411) (lf 864785693569187884) (lf 4228112411) (lf 4228112411)) (node (lf 126458200121478) (lf 7010456377123196321800) (lf 126458200121478) (lf 126458200121478)) (lf 1941613) (lf 819749699241558060))) (node (node (node (lf 319495) (lf 963886877550231636) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 1116992771199549494) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 7674701295563557027852) (lf 14430134419) (lf 14430134419)) (lf 1007677)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 963875880487796800) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509721) (lf 936853181466918944) (lf 123709622509721) (lf 123709622509721)) (lf 3391803)) (node (node (lf 1677910025) (lf 10469457948) (lf 1677910025) (lf 1677910025)) (node (lf 11732417495893667069982) (lf 16107044970) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 129757540286628) (lf 8560262136579375169606) (lf 129757540286628) (lf 129757540286628)) (lf 3187075)) (node (node (lf 2885984291) (lf 1008900881645305900) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 7231979435594699227144) (lf 5973254153) (lf 5973254153)) (lf 110620845065368920025317422) (lf 819754097556504628))) (node (node (node (lf 614411) (lf 14362402902) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 7896161326730020814902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990909030104334484) (lf 8781343814799604269076) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195149)) (node (node (lf 46731190542357) (lf 8265096191712208519192) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148048020) (lf 8855392030659290234956) (lf 12148048020) (lf 12148048020)) (node (lf 122060556288154) (lf 7969849215037097885734) (lf 122060556288154) (lf 122060556288154)) (lf 3342667)) (node (node (lf 84122707067016) (lf 10469851164) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581246) (lf 1044949471014486096) (lf 1581246) (lf 1581246)) (lf 128108608413863) (lf 864774700399067160)) (node (node (lf 12148121765) (lf 7896026217641687826484) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 8560181037701221892104) (lf 44535388921925) (lf 44535388921925)) (lf 13577312604388730732592) (lf 864791193073483830)))) (node (node (node (node (lf 1138823) (lf 112159514787898) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 7896125296833490157620) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 7969660049559096819724) (lf 7449747535) (lf 7449747535)) (lf 135255098540210)) (node (node (lf 7527046286980775231620) (lf 16644104312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (node (lf 8191327264458147414166) (lf 972859988789952534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178785)) (node (node (lf 6641530511650192507012) (lf 8486276978811053899804) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120623157) (lf 9150593983432754987092) (lf 8120623157) (lf 8120623157)) (node (lf 53332690018385) (lf 7969849220534656024624) (lf 53332690018385) (lf 53332690018385)) (lf 3490145)) (node (node (lf 10478020867438799912972) (lf 100067101294636) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747289221) (lf 8191020976244990836744) (lf 117111747289221) (lf 117111747289221)) (lf 1908967) (lf 864776899690758172))) (node (node (node (lf 9463472261) (lf 1080969473014235200) (lf 9463472261) (lf 9463472261)) (node (lf 127555161342088) (lf 8486511179185817124916) (lf 127555161342088) (lf 127555161342088)) (node (lf 131956429430988) (lf 936825693675978764) (lf 131956429430988) (lf 131956429430988)) (lf 1117028512710705334)) (node (node (lf 2214731785) (lf 7822230218754297856024) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 918839884214009920) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769429) (lf 7674755344256643710998) (lf 66526963769429) (lf 66526963769429)) (lf 3211569)) (node (node (lf 118209782145171) (lf 7084369465202851627036) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 136353804124246) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 7969885260326791331908) (lf 1892579) (lf 1892579)) (lf 3482023)) (node (node (lf 6375858207) (lf 7822338316140471222316) (lf 6375858207) (lf 6375858207)) (node (lf 7047012421) (lf 891787497707929608) (lf 7047012421) (lf 7047012421)) (lf 7584194637) (lf 864785695783780396))) (node (node (node (lf 1368199) (lf 1080980467862077524) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8265006136212335362102) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623812) (lf 675621310113693716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1941725)) (node (node (lf 10134659219) (lf 7527136356769936703512) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1008911876761583680) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026649) (lf 1044953867785797664) (lf 136903762026649) (lf 136903762026649)) (lf 3277119)) (node (node (lf 2214797333) (lf 864776897476165660) (lf 2214797333) (lf 2214797333)) (node (lf 12886466742) (lf 675614719150833672) (lf 12886466742) (lf 12886466742)) (node (lf 61029942616135) (lf 8560262138778398425162) (lf 61029942616135) (lf 61029942616135)) (lf 3416479)) (node (node (lf 15235063971) (lf 1035922479409578028) (lf 15235063971) (lf 15235063971)) (node (lf 7047094281) (lf 7969849198544423469064) (lf 7047094281) (lf 7047094281)) (lf 131957436235950) (lf 954862086109429812))) (node (node (node (lf 1663115) (lf 1117015862219309152) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 9150539923744552026166) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 936830091722489876) (lf 48934106488855) (lf 48934106488855)) (lf 3260687)) (node (node (lf 86321931657363) (lf 8855401009271242670104) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691307031) (lf 1035940071595622476) (lf 3691307031) (lf 3691307031)) (node (lf 1810645) (lf 7674737338654227218470) (lf 1810645) (lf 1810645)) (lf 3375445)) (node (node (lf 118757524684936) (lf 7084360466799689891884) (lf 118757524684936) (lf 118757524684936)) (node (lf 5033746499) (lf 5534653800828964536328) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 1008889885857349639)) (node (node (lf 1351813) (lf 8855256909476329340980) (lf 1351813) (lf 1351813)) (node (lf 12249124496039062568972) (lf 8191291192222633558024) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132506789224625) (lf 918834388870463542))))))
set_option maxRecDepth 524288 in
private def p24929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b963ab8e368d9b1b94366471f8e421c7a383c7210e0d1bf639086fc8de71c84379469d8e421a72396c73f0e591c9639f87248df71cfc37d46f18e7e1bc2393c7690e4d1c8e3b487228dc71b8c39a47178e2e1cca369c7170da51aa638b86a88e2b1cc438a46d18e621b42352c7310d4919763b3865c8ec71d9432e475d8eba19723a3c7630cb918463a3861098fb02fc0298c7c9ccb0ccc0db828706a5375e02b8dd69be7037402a8df29b8b18d46e24da980fa36a2128c07d04a1398e0688444813f01e404f409b80f2026a597c05f165d0fce03f83f28443017c110425980fa0962129c07d04a5095603e82549afb01f46be425780fa095a1dac0610769050602e8140828f01740a3414980ba052204cc0790131025e03c8096813b01e404e414580ba05120a1c05d0285063603d818c876f01841db45a18c661682730c3891b2935c602f8d709cbf00fc064806c9cbb0a8c05b46b78d6e093a712c5cb0cc131f671280648d771cfc35d4c3d987a064c0c88c1a987b30f40ca8c7c9cb70a04061836d055137fe17d86ae8d7337fc35c4e59804200b41da43b980c20ee272bc51b1c67114c27c46e18e2e1b82718c0c11c651abe1458057036e1abc7184ded85fe1aca37bc6e30ded374e15080b68cf3030c03b8dd30a4a37b433c4e55827203c2729c0451b09391e2f384448cff015c72340ab8cfe02aa6e9c4191ba5394606780b69c9f034c05b46dd856e02da357c6af0db939360298dd09c970af405b4e1f80be387a710ce21039d0fbe1bf83ee9bcf379c0554dd7850a375a3acc0d31c911bd63ac86f49c9301f414880b69c8f0bec1084e45858602da6fbc0ab1bee04c2721c05f052602da720c3010d6538fe05c80b69c7b147428b46838d0602aa71dc05302a204c21f7c5b107dd38e61c185509c4705447114e378cf202aa71ac0ab0cf21d5c35e8371055937666ec820c9c67055c3594e2d80a638b2718c33306a538be33886c09c5b00dc0324e0382a202fc13f86b29bc70db415646b380a637d438b86b3041600340028de29beb014c33a868f1c05379e6fa820e8dbf1cc436f467b8156379c0e74665852a0d92009c013015619ec3324e2b852e1792714c05d091a050a376c6e30dd9389e14b86009c3b01f470e4e259c260722126c07504991b5e3af86d69c47014c05f81af039204bc710cdfb0d45387e2bb83b69c3b078414c82589b3319743a6875f0eb919b633687068e9f1d443a746818d0202aa380c75f0e011ade35b8d9905511abe3a486af1bad386e6f283768eb71d6c32e4e198bf21782703c0c91c0d385e0ec8565042138563a486ae9c271a8c338c7490ce138460a881c89c1f01540558df7026d374e06380aa8dab1da436a42ab8d7237fc15546778eb219da6bfcdd305551d0e308865d1afe1d0a3b0c7610cb938363ac86b89beb37d4357468b80ae1a2a705c5a90c0538260fc82729c0f01e401f80969c0b017405b467d8cfa02aa374c7490dd11a2e0ec820c8ccf055c6e8466380aa03040ab80ab0cf219f433186670cde1a2c701c065000604ba700c087055219dc6ffc7590d7d37f603f80b68d8b1b140554dfb8e921a2a6fcc0c306e237526fbc68b1beb1d2433e46c58cfe15d409746698cd21b12344c7570d11377e02a8037017e05446e8c0650156374433746998e621a62355cddf0d5537ce0da812e80db016c0364df186e20aa26f7c7570d551a563ac86948dcf1d5c373467b8eb219ea6f6c6630d3e072a6f5c05706e2082c0e486ab0eae1a7a6f4c1c90156379e6e8869e9bcb0d7c1b2829506f51a3634687310d61378e09780651bc31a246efc7570cdd1a1635087590d09377633486b29bb70a7c18b47298ebe1ca26ecc6b3015619a43404dd783b2082a6eac2a91ba702ac35e8dd18eae19e26e7c23106f537362d5864a8e7b17cc335c66b0e79372e216840e9b9307f41784da7898e10dc2cc8da69b8f142c2384dc589a219326e1c1e303ca187a336c66d0ea93706163837a9b7f01ac0bf4dbd827a0c5a6ddc6290b2e1912324c6490da91b263af86c89b7318bc1d684829b6f0b5c1794db58c6e19320eec1dd006136ce31a84d90c9936c622584d31b5f143408784729b5b04541794dab8a0219823a2c7450c211c0e3a887028d2719b4349474b8c66192a324c7690e9516862d086488e171bfc365c7690e150b2e3a886ca85730b2c15c80b684a30a6c1284da98532094a6d3c6450a4e1d3c3a8871c9b4b154432f84709b47188c256844908bd368600c802d0749367e24d849501e136766ce8bfd078a2fca6cecd9718020f245f84d9b85561aac6ccc7570d791b6e3ab86da9b2f0f6c1e18bf6876701841da8639076515d6398868c8ad70ed40efc56b0aea187a0eec1dd03be187a6cac0610765364e14b80b69b23141c20a4d8f8c66193a388c7570e21129614b85e2893f129430a849e9b1b07f42ac4d8b8942127c31c8d8980c20e041da4d8780b60ed26c2c05b01a201b26c1c2f103eb081c0fa80309b03143c3304d7f8ed21d6a6bec1e104a135ee32e86bb0e7e1d8a6bcc5070cc12cbe2c18d70963b35e458e84af165d35e625a84bf162535de2278451006135d62e082a70bed35ce32a82d506a20cec19a4d7183c20a641104d6f896e131c5694a83896e131c54146458c4219126b6c433086e2bf26b5c3ad07c5) (q (ReplayFast.packedGroup 6 0x3dc61a781e8985710cc2f84c279ee230ac1fb8c269ee30fe41fd8cb68a533cdc2944f6f89aa3bf220ac507082933162e18cc49d3f01e403d8e9e9edb04547754f6b8c360bc220ac5c708291f2e2dd87ca858307e4138427580f201f4160827499cf14142678ee898a3098412e8c509887310c12f8ce6882b01fc03c843908293d8e1238c2f80fa30bc7b18193032a31e27b1cc2f00f201f46088191187133162de884e98d701fc03d84ff18d512c622484b108c131ae22684f88ad315a430f417182e200940a0814918d613644504c6b804a05240b88c6a98db1d1c33585f084eb172413a473d8e7a1d1a635cefd114105c66368171069e0ddc6634c2f80f201f403d8c2f198a065c6354cc7998e206a393c7270b6907a632a833f03d105c663d81708beb1d1c33585f49eb316e42df884e9e9f1ed42de87e89013202444885c10f9520262dc85bd0f99200e32a81e88ff707dc13b417181660d747b18f5f0f3630ec059835d1ec63d7c3cd87fb1eb200940a0814900fe05c408a8ea7100620240e28cd8987701e403d8c31987630c263dc0b306ca0dda61dcf4f18f6065461d4cc786a22112618cc31198d3da6117837a9ecf16447b2c1fd04793d8e19188449ec301fc03d8e329ebf01e403d8f5d8a06069a401c803097e20227adc07900f614240d34f599eb21fec19487d69eb30c8c18f87da9eaf205c4208f5586361fba7a9c66d08c13d4618d87d8986b065c0c88c3498db02cc1b28c6c9daf3b5c3b04f4d9dfe117a636c3771e9930c6636819718613d3e0c88193182931060ca8c409e9b00940a081491e9a36cc4144f4d903a0c8c3fa4e6f827a112c2388d89094507a62de82471cdd079e0f381e90c3d3d2e03a827d0d013d2606e8df69e8f01dc21186e49e8b0a2c0df867c9e87044417b451f8a3e145a7a0c5ff08853cfe1fc83f7182d3cf6335875282b3307c0ac8c069e7701340924f398b06088279bc71f0ec53cd603e829b016d3cce06c80dd181137de02a8df69e6301440184f2f8a8a1ae631d861e849b09f415486b904993cb607381489e5712241db4f2984de032c04d4f278a1e02540d54f2594160d244d54f238a0a3c324a8c951068e2a82652c2fd19493c8622484ab08c1373e6e786509e3f0aec1bd4f1d8a0a198278dc50508e13b3631b8ecc9e33114c27a412981c20632091c1290032048a78bc20305e13c5630c85509e2711342384f1187120ed2787c5cd0cc13c3629c837b1d1a0dda785c5c50c0d3c263a3866b0bed3c1e066809a9e0b0e0c1d24f038b4e1942780c61b0aad3bfe38387629dfb18d43264efb89fe11342394ef9889a11da77bc20305e93bd610182f69de708e415085e49de318f42534eef8c7a0c52776c2c70c053bae0fe82f6870b18642a9855100a20e141d24ee9889611ca773c2d705e93b961ce85569dc718f409e83149dc313f43304edf8d3a1d8a76ec5410aa13b6e31e813d09a6128276cc54300613b5e38184609dab14047124ea98a863aa2393c7270eb53b4e22684f29c8b0acc7224ed18b8a1982767c2c106f53b362d3864a86730ce436a869a9d9736643224ec985a60ce2395c74f0e553b1e21e80b69d8b0a6c1b24ec380ae1bac3748ddd0cfa3b06004820c9d7f01dc21286e49d7b140427c46118e4a184273dc1c91cf6021a75dc04b01310d6619983589d730a041b686810dc20d4a75bc50903553ad601f80989d67039c0c64eb181621782757c2fd025d3ab616685fb04793aae076818c9d5315040184ea788a613f428c84f28aff05040a4848d03010aae12e81d7055515e62bc857f0c3d3a9628686609d470e341c5861e9d4337ac1d24e9f8a1a069a74ec44b08e131f61b58c7c9d37184c3254e9985ae0bc274bc50f1c493a56194883c9d270bec6eb4e9186ce31f22fec5fd0cc13a3e28586609d1b0a547274e8b8b8e3602744c1210252038c1784e87819e01b2742c0df02913a0e02883a49d03017472e4e7f8ab60ed273ec143005a365273dc6770d4139be73783349cf30e046ca4e7784fe15842f585d69ceb1a341074e7389360eda0e5ce13039536462e58d909ce3126c6ca4e6f8daa1d6a736c38109123652735c3810749366e13f85610bd6366c1064e69890204da733c2a30bc538ee1c083b89c6f037c0a042ab84fa0aac1274e1785fe375c3468df29c070d9c1ae4e01819a102c04d46b780ea09740eb86b69bd70e1c1c2861e9bcf01946f08df29bc71d8c38f85269bbf010c0364dd99c2a375a6cec1511be50c6612d8e5a86230c4430b83189b2f030c6f546b784fa1ada3b4c0711c011d9e02b8dd88ecb015c6f3456b80c215aa3afc04100d91d760d78dde8eaf0a046f143ef80ee0fba3a8c0591c2d1d262c88d9c8e8b0184727473f835e38ea39ac1af1c051cce1ee8d9680cb014c03245b58ca616d22d9c6530b65061603981848417015c105424f80ea093a0c3c073030d06260398188810f01c404343af80b20eba108c0570421083602b820c841f015c107413780aa04da098c055026104ce02a8132826b015409a412f80aa04ba1f5c07707d50fb603b83ec811301c404442ed8c4a0bb2231c62308c51196311846488c3188c23043358caa0cd219cc65506710cde32a833688bf188c22f47318ea21d12387c7510e1d1c863af875c8df31d7c37c46cf8e921b3a343c7490d0d) (ReplayFast.packedGroup 6 0x9e281dc327121940e61918a14a05f283c19189f49c7340bc509449d8c7212721c8c3911c712bbe1948aeea06f164c7c550358b321912819c53f0b3e161a818c3291591183e3078460a05f0c8c4fc502d86960d0c4b1502992720d1c50d459d8b3a14fc8144edf9dbe067a815c4371e6d40a63198586a04f03ec07c88ae8e93115c30f47338e921cca742ce8502fd3b2619e8ec8a04b0eb42b350238c8a18ac51e501d8b724072531c32914c540861948ad6840b0e841028556a02718843118a3292bb0d2c1a1895c940b071479b495ba02628141a0892c926324c41a5834312b524c64988347141d407e21b85f6a03b10dc78448a3838e228a80dc0fb038a320280cc0b104b200ac0c649ff81c2049a45dca1913fe0c8c527480190c60c7c40048b7919222ec19188b6a02f0cf41a58343129d0ce616983390339298e18f8a62a02b18b45015013868e0cec49550118646280a633c6531499072e05f81ca8ed302f43b44c5182ca319a621cc5118853d1602b8f448a3f107428f4e6f89a639ba6f8c0c31be10d6614383589c6309fc7184fd981a21d7a7dcc42d1f71036e06d8fd89f6f0f347db4f4181a63d02757c1bb1d5d1d5e061875687df10841f7475185121d422d9c5b90b653ce61508f38997b134465e47cb8b861f2a807c6551059168e2d183b4a01b189432a833d0e8d35ee6bd8268a01716943a5500985fe3ffa803c61b0b191aae10786ab00c9401630e83169d0b051c7428180a007097472d5001853a177a7ffc1d504153e460ec8f909ffb0134093495192a20cec1a0895a999b0cb419488b898830d2c1a6898c986f30dc6208ccc9ff714142394fc58c5e18ac5a9416382c62e327dcc3c71fb91d267dc87488e673ee4600873318053ee67e28fb89ff31a3409a4ff783aa0a2c1054eb581923ad27fac04101be05bc0904ff389fa3fc622684f49fdf187c6f58fed8a8e00c27f5c8d711960c7c4894fe98ae20ed27f3c1e11b513f9614582fb0ec93ef60b280bf00c931f62848fbc98cf06c463e4b9d83b60882434cb9d02ae319a42dc04500d9215e434885b096a215a434c4bf095e21a27ccc5651f31143e28781aa9fa301747e883c1078e32da7f1c50b08ed111e22384a69fc307547d04f379e6e14b27efc18f031914c629886609cf702ec73d4c37832e064461b4131837a12040984fdd9fba0f4c1ec8d529fbb34f41ef8d409fb7008c00a850108d20e927ecc03b032a03f27dfc023002a14147df4fd78aa23f5630c847697832ef45e083bb177d3f4e030805b1fa62f945f883d117ed3f4e7db8bed077630027e8c05d00b62eac7e7c3bb17613ede1e28fb69f9b008400a812709ba047a7e5c3010e69072e0a881cb00c93f262e5844288c71c04231466d8cda1912379c6f307c53f1e30e8617094d3f161e583c7079a35827e1c1d90ecd1a2e142868a9f8310242e284429cdf18f47374fbf8a0e0e927dec5c90cc12fee70a820c970f2fec1fd8b869f77008c00a85cb07493ee67dc83dd07be355a7dccd4f07c2354a5c9c54d17253ede1df8be89f6b14fc2a94fb38c32184c25146f38de61d522c7c6f50d59162e2c786130b153e8e2858ee89e93302c0d78c06980b002c1d7440589e210140d14bf58d1204ba428c6610b961714428480b836a3d22403cc05100d122e24585ab0c96202c5fa4d598b8a1542642c4491b712e5e0308b97078e0f4c6424b9780c2016c5cc83bb172d354602e805b1aa1301621b881097eb018402d8c051ab20f7c5fa4c05878e0f146024efd8c6a192a6d5c44908bd341e31b8fa6997b18d45d2c06100ba112c251480b8c6a146a245c48b0c9a122c5d280af0c6618dc32885ad088a341c65e880a974b3bf428d46cb82b62e92245c48b0d95354662f8d5102be35960a98b8c9aa3017462f805b17232e940a78b9098bf05940b0815718bd330e108868d026d2ffe05784411a0636aa245c51b09163732365ccc30d9602bc5ff84411d1e340e05784450b8e11025ffc05d00b62ffa661c6cb0296139431a864b015e340c7d24bff9986055c5ff4d078ab602d4057806100be11142f18d071aa215946b246cb8b561b2a681c5a7088932f602f805d1f451b2e3c784d909be12a47d8874b197a1b2c4054cbd89b2146c65e864b0c66222c1d68876997b018402f805d197a0bfc6814fb18c6e192a3cac15102ba31923b8c7950ee13ebe28186609f5b1e141d6877c9f5717341018fa99e020bc27d3c05f00ba0b5c18b4fa580ba016c7d28bb102a62f027d2c16502ae3272365c807100a1b2c40047198a7e1632365c4491b72149c36587189f47341c17f8cc29f4309fc3b34ded82ae37b27cfc49102e6050a7cec50303553e6e0ea8f99851a08327cbc01d004600a40178d7708e9229645688a50652228a7cac0b10bc937a60d8836b1bd13e4e1c8861e9f230a141084f8f837604da7c6c32914751dc63b6877b01f61dc23cacf8d0f2a03e43d04f8d81ee03d43ef4f8b8c5219127c4c44b1f0f18f430f4f858a1214d27c1c45309e63c442534f81869a3e02782c5530aa201447824f818b8602147bfc7470df610027bec2db02120bd22d9c5d30a7a16ca7bdc4dd1df53de6025809e8ff701e403e85cd0ff53dde26f864c9eeb01e403d81a29b23091c44a4cf380fe01e46c844b181ee12c2654ccf305fe32a27b9c50b1c49))) (q (q (ReplayFast.packedGroup 6 0xa6c12c515b8c3a0bca8acc47719ce11e430a861d08a235dc26e81db02860c5a8abc6190aad431e26390c6a027189480951558546179268cc3ad1a3145068a089eea2a72adc1a88a9ea2a3091c135514f8a06116c0c583f309f145362208606a27f07d489d913ea29718ec89c861ea2930e0489d48fd898e23f28a3c317228b03ac30f514381620d828a0cb59048e2ada89fc10505e544f631e87489ed73dac2a9513b85b20b6c01850c18736430289cc2dd2271448e02f80b5224538060258e0093a3276c25e89d0a2730b7c01850c1823644da0e3c1c7163f10c429644c3898643042648b1ea26f3df417a82d9006144d631e845705be187a516ca2d065244ca898d131219713048655079827a0c42547c10d05ed298e83c8a8f14c541e64778af506562872547c32920f129fe5478a7ea267432456784bd15c5432626090c8a2632cb425e8b48a25f42fc322512d886635aa66ac36906d6335246ec35111b944ae02783a5024a0b5c6f5512994d20cb446b4b0d88622c32071c0e301ca187a893c2df0625449628184f2a23710c488d512380ba0d84188512188b613d288fc4c1146944763148b36a2370e5425e8d44a1ff43fc5685119a16a1fc288bc4b715b926c64d889829397130425b89ca996f12dc5624cb3996e2eac1e38cb2a0ab19141949054a22b18ac59e50818c5a2a7245bc641116e0cb484051138a12198281fc0b106c5298e81f8a52942f08fc6ef823893fb285c191832913f9285e5318a16a2230ca4528510f8ca62c9a886cacd064629f2812c5d32049442e5688a3506362a02884c32714651936270864ca20f14342395105864e240a7f6c6390c3e15147f65103896e28da880c32d118542de1cb84769fdf18e47f749b1865226c2500d09314014046808831f065229a2856d0ad216d43fe1948a34a1fb294c57a831b153d320e6418ac2a1f718f46de509d88aa15148415059a0b2290a641cc83144d2616268864e8a1f42744c240918122143a87cc0f303da0bd287bc10f09be11ca87ac061016d350e75183b898b30e546a28d4307f23162879c7410a4d372e1f48dcaa1e318a444545f5854e0d142fa50ef83fa1552876c4550c3d1cf6153873ca1d7192c328863509c91d0638f87408e6f0a9c2f947238e461cda6bac4331ae943a604d80cb06f5439e3298b58a1cb18ac3368da2a1c70e546d150e18a7e155282ec5c520a5288e2e28558931341745118988a1bf006c01783a4a1bb011411d50db872a421286cc60b1e991ae629f86b8a1af16a40ff8558a1ab0e642ab50d38b32423a84bd09714360d144c644c389864302868c5c1211d433e316862914f543362a181f30aad432e2638b20951f12f454750c9898e2b1a516ca2d148612f45194a2d898e130451650c7898229e2860c903097a23e245bd093116d2c562248f4c96232c4425e84c716292c4658884c1218143160d28f2d02f52c4658884b7163d430e02e805b02f943062568b30962b12cc58a50bf8c5a18a454a50bd8c421c822dac53d0ba616d2500c8c914020c8450d509988e2426423b50bb8b1a161c85cc2190bc142de50e8345131d288e2e18a2291fb133425b88fc835301ec03c81a8a12742dc1b3909306360c9c46a50b7a126299c18e88ec919f42dc467832714bd42de18d831d11c942761a1909ca16b0c7c40c504f8b8a413a859c39d13db0e0c1f949e593ca16f42dc89eca16316443a550af86563faa856c343069226f24e1c9c30b7616f42dc89c493d327a42de85b913d5279e4f385bb0b7a271a4f3c9e70b862c1a4cdc5bd0b72266a855c10f035542a631d821b214f14fc2cf858893b316e42de89d8a14b416418f832914bd428e6ca858ca0c341844f750a1863e2a42582c2a10bc116962d28d8e93d32d542e089e693cb27a45ab49c393862c142e189e493d317044f449c38b7e17044e1509f8c52423a474c32b11d142761a489b2a1372a4418d8ae4924b0d244925099821e13aa84bc343069226ea2a3c63b0a8e187a82cd05915c5425619688c4930b26141a28a1295070c8c5415011a0222872849c329063e0cac46650918862149a847c6211d9542361ed83d5079234f2845c31d14e53c8e26e8f22a113150c0f98552a10f171429f859b0aa142163148b02a10718e430f5081864a27c282dd05b122a0d14496507f86860d2c1a4891aa0fb14ec2a8507b81e60bb283cca1d065a232a83bc2e50e8541d607b88caa0e73f8460750718ea61c942b34ed98ab2154c1d08ed89c4f389c303506f8b52181a715ce2b0c0d41b626c86350c9d3bf62d38efc9e9b188c7a6460f8c1e0bb215cc2b906f541ae1948992a0d310e430046dd85921b72833c1c50382230a832c31f1501418e024809e9f27185c325438f871e3e4a830c3291379417e2d48600a0bb16f42dd8980a0b70d341a3897e8dfb021413543ff810a1d8c37e83fea09f16a42a85043874a155a817d02f1466413c567502fa08640ba82cc31b151d415e15f8e08a0ab18ac56e4c83863629ca63bcc771906064c61250538a7e166c2a94941863e250277fceff08c941461c483f2a09f0c6c53f504d86562392825c5b30e5640da824c645208f18ac3168a88a077232c1928a0295db40ec576504586860cf455248e186520cac470504386520c7c52d504186560ca4475503f95ea0c9c489503d8576) (ReplayFast.packedGroup 6 0x6bc710812e9bab01d413e825d1ba9216e282885b09ba14e41ce91b4a36f09f415651b59b82110a67ac2ff19e946ce0738142a363010409251af87120ee28d6c00b00221d9a705c5c51c1545ae29f916aa357397c11b414581be051252cd1ab14b20ca44f951ab86460c7c50651a9827a05fa8cfc11505ed3e4e8ce913921f5118e386839308c527062c889c1138e27160fe8f9305e127062c8919f1382164c4e291a783fa46962e28f6aa347086405b51a1a27600c408082f2a33f07f482e8599138946762a283b10b190e1e2e281fd211236342a982f5070e013c0808030a33707b474c51998c3a185c25051958c2e0bc2308c3f70be1159e308856685cb112417251918c6a3732379c6f30c89382e1638e0aa2d7167c2a94ef3858e41742d48ef30c053fc680585ab1f6239a66b882389a0301441c143eb86fe108402c8077036a1a0c37b83ea905715dc6c447f781a2016c05b47f180fa0a6405b4777837a39a2384c0d10a5e110236cc4ff1fe1192638086ee8abb171c74744e789ce0c7419387f689cf1dd418d877689071b6424187f106561922241c8770db2120c01187f106560c7c079862b0c8212a428d805f00ba1e3c40c831710561874167833d0e12139c235855d09e91c2602f805b0e121c1c366875505da19140f6859104791b6636c887300463732398c31d10091b6636c8881113e1fc418e88191f6216b45ff889b0dff10dc7d246d98f1e120c32480f30a36008c4408021002a227c3f884df10ce049c79085030e0a1bfc33586d50db2206418d88430c9619842d6859106f616dc44d82a5203d1b6602f805d06220c5c1a7861d09ea20ac0c191908c931e3c265c05d00b605da241c7f11fa61e3c195831d113e36d440c4023910234048b58023090612d426588570aba1df2241c0230fe23404241855d06561e3a2aec05d00b600840c6810f02ed120e011818322d619243f88d0110ee219c24191952169120e22486210c4e0d3c85a863b111620ac32a82d323221b643a7870f0e6219142ae8482804745ac28d86150046465e27a84fb0a020fca8cac05f00ba0c428c8c2d3067a0cda324d16b10ee45ac3f88d010c821854440805f00ba12d418f832b10321e3c31d831111160d3c4158fd305a60cf432484e289cf220402e805b09ce219c7908fdb81e605da324c51109fe13d40c18dbb0c920cda7e9c05d00b605fa680cd010fe133d617e8cf49a03340444f916b2322191c030805b1fb619846818fbb1fa63f747dc8fb723270f046a34fdb8c26197c7ed8550a32318dc40c805b063a3a143c74d01a2d6227c440806100be017431b863310320c74445878f10ee0eb425984df1a020bfc65d518f89fe19828b5c63522d6227a8c6c0fb08c945ae3f8863d21693e9e31e8fa6a1ef017c02e902d8c36184c18b501785ae37227a9c5ab1f6121f67a9864490c711ec42b8863095621f24add01712b540a6816902886b306dc1ac4e3185fe38c226ac63509a9435e28690f6a0ff171486b505ba0fe416a102c5cf04093b962e58ee4a24313f48b54f138a06448275cc4ff1e25193631b864c8d8b01543624ead83623ae26cbc2971d59104e13f8d968823104c32f84109fef0bec7fb480b8d6219cc03280050419193e039880a83bb010c0ee44d589aa193a8c5c20304f1462602783a4a30f17142d48552a0fb13747fd4b558caa0d043904743856a0dca172c7610e0611847a682e5072641f43a14b1b8982131c58d4b07a30e2d542df8b06a30f16e42dd8b0a8c0317142d4860103fa3daa8c2c07900fe105a8c1c07b00fe13e28c0c13f076a128a8bfc63b043644f609f83169d1744e489e46019d1618028bec139062d459630a861701e142962e283a121ad424e29f8fee8c03171475286008f1b1e3442083270fdd414e19683290ee53fbe31d821b21450326064809a9e0b15041cd85508c0317142d49089070a180484390530a7e39ac0ff8f0522260e9401491711b420b847f78d1f8a36449266ccb3f095a2cb256dcadb159d180630085c52225335666a8d1f06e23362300c5c50b5218048b24e39a14a38e2300c5c50b520b2415b8600940315642a98541074922de5009093116d45ee0228241047a0a4c1648015002e02da8bcc5c50746435a1bcd15506f11e0e26384cd0f0545de18882230aa645d630d8613062945ce2a181f3042607aa7b0c5031ec116062c0861ea2e3005401183a4a2df085c2f24e6b8b521714829853f0436453c0ff8e6aa2db0d8483c515386c23bba8a7c63b0b1929fe8638a7ea1830e8c8604f3b8356069c0708f3a9ec33d848a780308c0311042f28600a27f454c57a4c4d8a86313288ec0af088143b631e90ec9cab03fc72a4c539f8a4472159c27704f20acc12c4207840e44fa56dc4ad15b504160d581a7020a314a133c24704cd32de2608cb6a2d7146478c46858d0a03f2821c5971495343e1d68b3e956719543298ab299d30e6c227847699c7170c2de8abe8e9318e43a44c5380f600c2626c5c520850e0e03f8382988b31146878c5304c233a2622cc4504ba098c6264c45988a097c6715169a2723e1a890c18b22413e1e2298f8689ef395c27b5167848e0cd28b2d14d1f2a180a8b1cf95229921a64348161029e2eca8b0c0e702810e0e1c180309553131c2608aa8a2bf0cfc19e898ea087006c0179042a2bb)) (q (ReplayFast.packedGroup 6 0x36a420c07f00f201ec61e88411992065c619484180fe01e403d8c3d18e1206e1a48792902f142c1ce9184901b004c19587908f970cf41a487ba8f2b0ca40094779a0a61de419587da8ed733143e589c8820b405c63d401f98d6007c03c8029004a005c0138121024a140c082459d863a205a27bc0291b29004e00988a087d701fc03d84f68027004c01490b1076902f603c807b034601f405e8b94830b173c6c04013830a405c059818507d6009c110801300c63d9a1f5c5910e9622821bfc6170c36161a160c2bb0f29092e10d823e849302142004185914216440c288450fe616440c280b306c2092431b8ecd1a0a22742ca888e84930c6c40d41878b220f347ee41859f6231ea05ec07d185e31e463081510edd020e6c8882c80df171477940138b22004c7d888a080271644009806f18f614fc3b680b3015a0b3482e81fd0e963d5a037cbcf002601bc05985e5101a06142ce406f80f201f403785cd03f209da037c0b3004e088403e8591045e01bc4e2881711261f3c4148171179e31ec123884106a232a2037c0b3015a164463d82cd0b8a154c309864b1ead004e059836500fe01e4037807d00f631ec1608bb90ed6205c449884102e220a444a8351176e2f445c08bdb17aa2ea4124824b017a10841bf81b501ba0fac05580130d32020c0c34bb9858216443a5888f101b02cc2f28027044220345e54185830a2034442489580fa01ec5e98c75177120362b1880c858335947098e211036225416087d2912b0d4444a807900fa091c6258d0d04c6338418d81fd0fe5388670985910fea27147a84e1398f621126b2c893102e02cc03e802718f6210416087cf1aca0884112905d11320a9c4148351048e34326b2cc7b102e164411c884103fa3d52160c07900fa0b025e7c0b318f60d725e6c617200d2f1e28d8baf89fa13e2406c0b30bca02cc013822100fe2f3403e880d179e157c442418582e202cc013822100fa17940c2880d0ac6223a406cbc70b622f3a0c2c0b3004e088403f8bdb175e2f340c283011019353622584cf0945341610d858d0c360c4a67ec7cd1122091c4134c7586662f625fcc45309f52f2e5fc856117952fbe0a98bbe8b3b01f45e9807f17de2fe42d888930b3a2212637c5cb1db131a6017802d05c1318e2e58550976707dc5474ba38a160e747ea8ee49743194c2dd8720973f00b422c818d1d792e6613b80cb01312e4e1a68720971f19bc0324b8d88163aea5b7ca3706522b4a5b6c03f03011f9619487e490af215c439496b92d603e449c4611856e085c11f45b38ba618442d949ed857a09e24e5c4331e1123962448e6081c7038c0184267867e099a455c047013d22a632a908e914f0ca4472479583f2173413c476d83f217342a947438a160e7423846a19d1600c2343c5c520bd1a162ca90248cef388471645fb8896032631e813d094500fe01f80c880930124783446788963b6a1d5cce70a0a133c0278470866f17ec80042b98b961562122c50d08ed0746145820e839b0a7412c41cb843608e20cdc6230e4106160c28cfd0abe34120c2c5630ac235320aec9cb0f9d03f60688d95005202dc1ad874281b7307c63a81931901036615185e081771a94361408982a605940b48bb2810f01641d586e480e301c4282846d1c2614e2040c1e704a501c6038815f01761a140cd80710076117428e836701b202043ca850503a21a8c35086870cee03f406d808901ae0fd4043846702ba27b4279415d8a5e38a45d88ba307f213c45d740878a0a14e42998b6f237a2e8a040c51d06ce02ec038803b033605745b681d080e31a143ca8ce7033614140e580710a6a14e47368035010205947484081835a06bc63791b3066e3192038c5050d0a066c6738795039614e429a851d00e202045c64071973639b45cc83c51742106c02c80bb00e20d9c8d98e2918de00ac06b81ad039a1a8434f86950cee1b940c28245010e00f45c9424584f6096c12291ba81031a140cd87950396020475b88a905720e7445342b981023adc3b7876d173610cc15c88aa915304ac6b241cb8d0a1e540408eb719ce066c28e8ff3030646cc5b7852f039631a46318b8d173e12045c788a898c700d405d8367039a1a8c3388fbc839746cc73c8b9918c600d40d781ca9fe73fcc2978efa992f0f2c1e68c96a37b339c282852f08e611440a14c69836606bc6344e2f880627b25b7c50516dd388671782a8833714140cd8e1388120dea5b7c53309de11ca5b6ce1300c9102633084090bf92d7635281ce8bfb17f445cc0d308851e5626e81808a9f03ac0a4419b8a0a19842e686850a0a14e423684cf09b613740cd8795073a153a3cac193032e2e3a2a7c8f3010a22ca19bc3c718c5066e28286610a0a14e426e846d099e14d47368685032e066c5b78b6d078e2d720cdc377069e064c0cb8b8f0b6e18840cd875b0daa38843ca83370a9e22e219bc2d5066d153e2a782f68f2b02ec3ca4e2181760c7c3ca4b8f82ca35948d98b8e8f2b065c0c980811d6e0d9c28e8c6f2366063406b8795171a359471051bb84a62e523cac1970f2a0f1c63181511c411e563ca8e2118c931be6378c73078e2e3a8dcc15f1acb317c6b251b5873600c242dc30906e509360eb825d049905366098c0d0d6e304206cc0d902991a1642d80cf06f505360d7814d032e00ec34281ce9c43) (ReplayFast.packedGroup 6 0x2df2406c05b01a20a8c72e80131c32308a3fbc4210836306c60e807f0fed14562018c1684ab030c60541d38bd615840e98075001230446cd829b04b609520e9c27f00ae1d9c6bf81d303b2096c1288c1083bb0e2403085eb0ac217440098f35182207643458d9b0d6209742ba8c0d20a2100c60b83d916fa36546ef8515076611ec229814b180e077417f80d70265200e60487ff835a302a3facc210fdb06cc60547e99c62301a3f0cc0702b2390238bc3c716f9176638b85d88fbb0a0c2f680c7045a08cc6078c0d0aca3e6c70a86c10fa70ab4397c3711815021e04381470282123400c8c1f07860f2c60e8d8516f9021e039805d0e5e2df40b98c1f18160f0c1e481ad183a308c0688233046a3cd4606822d1826304412e8c0f04fe030c6f8868b010e1af2397c3cb078e307c60e8713891a168e297851a849f07641278f991831093e0ec828d0466303412e820d0ab63c4460d85b1049e383435f8df11815147e147841f1b2a0ed423d849b0922156c6108c1f037e176428f87150e5d14566128d951b0e11ec24d84910ab6308460f842b0a2a305414781bf0bb21cbc38a85170a42302a28acc251b2a126c610842b0922307c6c3855b08f6034402e8f3518220a242d18577181e076460581b30a4214545fd87128b473094068805d1e6a30441448d95093630842158491183e361c2ad8c23002602dc14f8c0f03b2083435a86e30bae16c460d905108060f5460b437d8aca0df421483ae8adf11ec24d85a31842111421581bf1c7915a62b785688117022c0d547cd8f9a2fac1e38d448f9b0eec1e08bfc8987130c26084cd098e23da3d3c7a70f9a0cac1938ac28f9b28341968a2685ab0cfc16a880286a32ba45588351152912664de899f06a226aa24ac4950932370a3e5c8d711ba23ba365c6cb1786055c64f46cb82d61b2a3e4c0bf1c211f1e5ce82408f871aec47d47bba2723bba3d9c583076d1eae0b2815719351e9e47988bd0652237a3cfcf3f19111e763ce8c9107f630723cec3fd07ee306a3cdcc4501b6335448d479782a204d223fc1af08fe04d23c9c13d09c51d6e02781268dfb0d1c50246bba04e41d449d469d87d602da295ca8115560d44568435d955a2a241a88adc84eb317c8dc8b9084db0f1c1dd8bec84d70f446a742699e9e1e5c2de8e9484cf112c84141a98fba0ca441741a38f921f82041c11b0105067e3e587d9067e1ed2082c5e12151020e28681a8802731ac0d187fb0fa61eac009827503460d74807876b020a1e9c04182a50c42067c417879f010a20746bd419fa01e004c310875b0e8e1b5435d826904ce02140cf42678f3a1eb4191826723361e6a134c84f103e22541338d7303da3a643ff419f8026403c31087470d7609b40f682691d320c8c40782470fe904160868f7481071eac42287d30f6604143d5835d0ed6068c80780130c4202cc03f807b0e8e1d8c35d869d09fa0d8427c861d10aa0214041807900fa312c624836d04d643e40cf41058346004c3d5827500f201f42c886fd03da04143d1879f0f260c8c622879b0f863b9a082c35d0ed6068c80780130c421eac390871b00f201f43dd8105109220e443d8823010a091c6248371187104160d1835d020a1eac807876b00261884390871b0dfa07b43dd827500f201f42c8852b038a20c45c084bf188a1f0e0ba82408a57403c29547bb80261f0c4e087bf0f8e12fc3d4c1c5163d1bf61ae81050f56403c3b580130c421c8438d85910dfa1f0c3df87930f8e12fc0e287cd0a591bf60d1835d020a1eac807876b002618843a386bb0b221ea43dd86fd0a5714ac3e6c42d1e1514ae31087210e3601fc03d852b1e6e14445fc85ae8f77068c1ae876b201e004c31087ab0e8e1aec03e879f0f3a1eb4123826706e207f466947a9909221ec41187a9010a454237ec1c5105e207437e47ab86f60b1c082c1a3002618843fd8105202e166441f8827102622443e6833b05aa0d4440147a78f761e7419f879286bb0d7428087a6834701e4012801700f6068c6358f5d024d1e9e03d807f09f2186430a8e33002602cc01485911b2a17842c385970b32221a3cbc3290f7d1e563ca834b10351e563cb834d0f6916be2d784af097e21aa2d7c859096a21721aec501082a0faa0d1c35d0fe6370403c807b034631ac00987950f3e20f44188c2f10820d2c07d85af0b6231dc321883d0ca631ac41880130c421e9c3d590868f4f02cc2f247a398d61e8c03d84af097e1e9c89087a88f930ca441847b1889212bc230435d98d601e403d81a30166205c3f688910f622184617835d10811eae1c98efe86bb16c407d89c884eb004c03c807b0b22203413a888506ba1fb43f4801f0b26068c3f387970a7e30bc3b682470f690d7600f87fb110a09d4009859106ba164c3d581fd0f92197c17a861d230527262f08c76910b09d40098599104d1f260fe8fb48f5701e403d81a30f5622147b187c8902f166400947738b96205a1aec07900f6068c3d88cfd185d09d603c807b04ea007c0d14275901a004c00f835d0f2e30bc3b987db04ea1ed43ec82470fd11dce196877286bb007c4e48b951b6e20b400f80b306ba331c61d4b958026007c5c0832d0edd2e064e4879f103a30ba4e4cdb718f5207640e87fb107a091c3df489d8b8a3c7244ac81f048e213a3ddc34d06821fec3dd40db986e)))) (q (q (ReplayFast.packedGroup 6 0x126c60381af08f60ed42ad805b01a22b6c6128fe9101a308c60a8013060202dc09a829d0d1e30446ee8f9095b7302c60381af15b503160628c0a998b156c2f14cc3884e30642158423184a306c1c48fe89953079c12c4c9f84fa09746f848cd8506233264dcc171b123062060c0c106d20a0433b825b04ba3f9c6084c9182a6302a63cc165181531de214842b084a306463acc2111ca306a638c2fd1829147e5be8c1506da0a0405f851f181a19dc12d825d1afa3042466c5eb0559147e0958c150446304c1b9817706da0bf446641dd80c2004c05b8f3504f60a7c14a8c11181e304c0ec851f041a030435a86e307be39dc60e85b103ba306a017c289184a09f46098bb7005d1a6e2b9869a98bf08ac609469b8542177a1aac22d0b4507960f28c1d00b2302c0d78153083603141a98c0f05fa0dac6388c750d1e37ec37086d30d46237419781c905ce067403980ab0502317a0cec19d0d361b54764835498eb302c0d78059025e001c79980ab00f60a0460980cf1c8531c66058153035e15d409a812f09023ccc61084f118361f742d1c3c518450d4e17e81d50516082c3588e150aea19f419cc007025d079617e8c0b02a606bc0f28c0f03aa0a2c10586b10aea04d423d84810b45079606882fd18160dac1a7812b18e2305c114822d18260dcc19c8c7503ca45d44c9825d1b52304219cc0c305020bf41b581ed02a606bc12d82711cb6090c36086bd0d8637ec36786db0d4a37cc197835303920b9c19c4c7583da3f042a94c71845a0efc6114c6185fa301a62fc2291825312e6118013016d3126009829f016d30f673a813498773c4460d4c3987b20ed41c08c168bb3016c03e829d016d147e00985611cba3092063cc250bda107c063855b04f611ec28f8c0700aa06ec1088c0f053230442ec8f4a842306ec02a8301001219f47078e15001a0842004c0070012330a28fc3b10a3d30de03a81d91f41168661280b1083e10a42158425183a30646108c1b0912307c24490511f46146422285a1226130ce1ee8b7c985f179c2f6844518392fee0d781b117ab301c1848c14976f01d42c18c1900b215cc61180b9016202b45db8b7d01a2281460e8c0b1826106c2f7827d04ba35fc0d98c2110b20f0c60f4bb78b062eda5e9c30902921d76074914483af075c142820c805f033c5be80371816034c60e80b9016206bc0a88bd3181e00bc20c841b17aa306c60c8221235e0be423d80651bc21e5a017c0b9019e2df46058bd3181e05440d7803700ea02c45fc8c19005e088417c80650eba19bc1438689182a04d4181830b08f6350a5fcc0cf16fa034c5edc3c7183900be01783b497ab106420d841d183630646108495235d2f4e0d782851bd92f460a581510282301a5e7c27d04ba380c33b483988f6120441c4bcb853e078412c4bc38d122ee417c8309180e055c09a4bb9965e35c45dbcc190ae62e561e68c2289df13bc14d836506060c2c33ccea30c3e15f41da42bd80c23cd405c86791826033c5be82bd172337b460742bd857a3f9a33cc679171f13c460d46799e6a0a6c33c8c1f0912365401782588cf301540aa8679031e406256dc47b051a2e0456d8561184608cc8048c0c97031ac42ba82ff02692b6e14682ff041d2ab6006820c940b016c72849c9878e0f2c60e852f183d217642e8c229383034c4428c1c91ef06c414086e491e7052c05c8e2d10b9237e1b581b100ea0a1c0558de90dbe063c732818d1811237603a82870cf921ee2b985de861b0c340c0830d16fa04f443d8c1d0836306445ece79110b0f4c60b487b861a2df405080a9027a052c3558c19084e168e2d18c208d570be473c83b71b2a305c2ad863b1d4600e418386ab181d0c360b9830c8eb309fc1428c130eb23042186c13d110a307443d8c15060a0c344438c19085222563fb82a31849221e7518d94910b04f420d84191832398460d487b90f603440c0487b8302302c09e805d05f2307c1b580fd18321084213842918363084612807f016e0a8414e8c0f18221abc2d2c4f1181103f607e8d951cf20edc7cb8cb70b4a2b6a430cdeb1e61212602f8e2d00ca303401981db007200c46f58c168fbb016420c8077018a0f0c4248c1f184208d4609884f10b219f43728e150fb921762a68c0c90b306bc0d68c07181205cc24691b290ab307c0b98e28908b0c2460747dd883201dc1198c0d108a30643ee8c0a908b3cac2ad857720e51f761198c0d083201dc35e884f045a1f746078c2506e23fdc4228fe0909301dc1e28c23046a304c4278c0b018a106c02c81b30d021b946ee8848909f09fc4174849981606cc03b83c5184608d460980c508361af4119822d0fba30346078c2503aa0dc47fb827f1f4221161568c150ab6179c733484186e2073a41fcc0702e6307a41cc149180d11fe23f8c0f0dd60f2c5be46eb845a0f261e48c2288ff056c13f82ff1ffe1ac42ba847f18150df61be85650dd637747cd4831846a304a417c22d181d1f763ee8716904f0efc60b482380ea3f0a389c1b3035e30843898c06903f059440586a51bda0724603818f103e01cc7598c08903f1b943b3866f000a3ef240ec07510373cd46084817841e1d946f78001171d204e14685650852174410483a7008608cc0688c230b1622341e4806d183e05cc6058c07018606bc17f8764901f0f1461183c70466) (q (ReplayFast.packedGroup 6 0x6dc2148e71183106de02b82550372021c0738c0900e603ac0748285005a1a046ee81b7182a06e40738c0900e600b47388bb6836f0954058829b03a6304461181d9049e3e645be81b7183106e60738802836f077424d8c2303be0ee2043cc0b0ad2309436f80e7181206b40438c19005a39fc1978c0f01ce30240398285004a008405b80b9036e1a6460a40878372306c2b48c25004a008405b80b9036e30541978c0f01ce30240758285005a15942148c0b035a021c27a41b9836e30540dc813f06c906e62bc8c190ad2309421283e9004a008405b80b9036e30541978c0f01ce30240758285005a0ee42ad81b9178e30822bcc569184a0cbc60785650d8515a60128021016e06dc60a80eb01d200b48aa85e10ab615e42b48c1918461b0c60d83f308760f1460e46c3804a008405b80b9036e30541978c0f01ce30241428421037230843ff808780ae01cc3b2868105f2377404341b980e606e434cc76506b30be41b241b786b21a640738c09005619fc0db80d70666062227ac3f30a0213d21acc35910b6039c60481b7065e303c02b807301d603a4142802d01562b6c61086c30836106460c8c1b093615e48d746c386b20a141978c0f10b6009401086c30d6200ac60e8e4f1816304c1b682ad0bce178c2ad868b0cfd2b6e2138c190af20ed242dc021004a38fa1acc021004a38fc1ac467f84b230421accc2501ce30240db832f181e015c039828510b62b6c340867d1bba1ba41ac847b1cb230642b283af002219fa1acc32f181e00b41ac8565077230625dbcc190aca3f9256dc0e901ce10ac21484251842306460d8d9f235d216e2ad835981ce30241978c0f0056096460882fb06b11b7e07480e7005a10ac2148c211832367c6ca43599f221ac436f8358865f0cbc10d8021004a38fc56d8c1900b2039c604832f061230540db82f900e60a145db8c2510b6307420d86810dc230bc1b58c0a985f00ac73281cd839a304242dc32f0612305456d8c19027204fc0108025181602dc1b580d301a2216c5be816511ce0eb44714bb780b206dc03982850042009401584290d021b843348b81183a02dc0698c0b182637c41b5825b1cca094c6084b8186aa1c5a56dc32f01d203ac187861f027e00b42be83b8865f03ac074802b04420cbc60c856d8afa161430f40c3984a10a402c83a700e62b6c1168c0b1826308c0d6837101861a0433488cc865f008401280b7065e2df41aa80d118390cbe0128021016e02e407580e9005608841978c25085201640738c0900e60a142b687ff1ba20f3401b8b5d984621161138c0c8adb052c0a386390c3e15b45ca483f992204ba368cc1d01a219c61e68b7c8b0330341138b9488fb008401280d1016d0a16142827b0042009423e8c2505120a0c6088c131c963f9a23ec28504f60084012802b016e0964608827d182611f45db813088fb0b242ef432f8af61602142c27b004200940158c0f051a09fc1428c25182630441298e450bc10b9e02a8057108a301a145c3df1845067660581af1d5e04bc60a82f9207d03760dd867100aa031446e8c110cde001c00180dd0dca0a2c1408c0f182608a45be847d044635c460682f9181619cc368866f0db606ec0a8836b18a20cbc173819c88fb160c1e4c3c718310ce601b813184463032007cc0f03aa30647cc86b10d6a38546ee85750dda003c0988c2108fa120441f4131981e30640ea8f990d6215d470a8429051a052c02b8c0b060a30740628131183e05cc42c8c070cfa0bfc19c413187863062007c429051a15940a5805718160ebc005800f026230841828c1d018a0f0c3408859183d04c60a58c0b036604c433e8c07018605cc6098c1f046a0f2256dc2350452162a384c709101b08ac60747098ab615942528c24860b0af460c8c0b01a2203460f88590a5e11143848c0b0bfe304c06185f9184a0a0c2148233181a179c068805900b60c1460787f1182201d412e8d7e860b17fc60985f9184a0a0c1198c0d01a20c12384c0d1101a307c297844500b6308c00980b70e120adc609470998462b6c068880d183e14bc22287090b8e0a943014adb80b6034400980b7101a307c2978c0b10b20af460c82a1053a303c608851b0ac61a2c23d848d1702301a406c2bd18320f244188233181a034415e8c191816030c427822d181e0dc41828c25101a17e460a844503623fdc28e8b5d0d610c16605837103aa030c02d8f990d62385435286c1193e0ab46088c2f1e6a147460a81b1039d0af6605805b057a00b400e838107120c146118235182633246c28adb02f6307c1b8849b01fa0522664c23518260e2460d80770702305c60e841919920f3c60f4cc9909e302c0618f2b10b215c42bb8c25181e17b402b8e34860b0af41c08c17060a0f4460e4305857a0e241c58381005a302c02d8adb183e33246038e730936052407e8f2f06d60c1460a4cc9857a0e041c48adb01a20074036812b02f52b6e29787091cc6171c2808416857b016c1da8d950912307c15e8c0f0aee308c00983db183a03448d142bd876a302c56d8c1d1992334c6118571184a0a3415e4cd399922b6c60e8c0b00260af413d827f140a304a15ec3b50ab6365423d849b180e06bc0e88c15018a208c3278c11057a3022664cc0b1b2a126c60381af08f60ed42ad80a905fe30f20e8c3011ff2074256dcc0b1b2a) (ReplayFast.packedGroup 6 0x74c612829d1bae30420e9c0ef18320a142b2820e836b03b461081b5053230441508c2500ea0a141498c1304aa00446038055053e30540dd86830dee07360558c0901de306427883ef183506d60da81cd16fa03bc1aa8c18839b03bc60c83c7036906de0d78c0a836b03b4610885b015630240778c190022301c1428021004a307460580b7035e03445be815109e2306c03b8e4d007200dc368885d182d03c603b8b8e81db03bc60c80f1181e03b412a8c13045608a43388c2281db03b40da82f91d8a304403a8011180e06f40778c1909020a1406b8c911bed06d60788c0f01da0a7c0088c07037a03bc60c8481050a035c42d8e0f031301d45e58c1081db03c460780ed04aa304c149885a827708ac61140ed982a03bc60c80d70022301c09d87770d221bb46fd80f1181e06f424080ab181203b402a82850056383c46e800b18220ebc14c855b04423bbc43c41598ab63012078c20b01e2304c0778c1902b230942b281890022301c0de8481050a035c42d80091c1d06260778c190022301c06b8291052a304460a8301036e1dda0acc0f118260a5c0c181591815060e01580750cfd05660788c13052e216c0088c07037a03bc60c8481050a035c0c140f18022301c0de80ef1832120414280d704aa302c0788c2502b2060e0a98df682b300ac03a81cc81e309540088c07037a03bc60c8481050a03ae2b280e79d8646b41d740ab81e230540758c1301ce02ac607801101de306460381590fee2df460583590e6905660788c1501ce0d640758c1304aa0562078c0eb182602ac6078011180e0c0407840eb81d630940558c0f0022301c0da8285004a0a5c42d8a051bda2df2078c0e704aa02ac607802b01e2093c33f40f181de30640088c070042009420d80b7183a03445be8fcb1815039e0758c250156303c0088c07036a0a1406b82a3053a3054608833301ce0622075c0ab181e004460381b501de306414285650852060c0758c1304aa03c418081d3182903ae0c180ef183202ac6078011180e06d406b8291052a304460a8333060203ac3a8418390b6004460380ab181e0bfc078c0ef183210a40088c07036a0a1403980ab181e15943b240ab804a02ac05c82551c86304a055c183015609340088c0701e20a6414f82931822305460982fd049d03c60088183015600ac078424d81de3064008802b0852309415080f184420b7c22d80f082b3004460381b500e60a1406b80c399221b12055c18301560a7c42d8011180e06d403980ef18320154142824d184a05640618429044e2df43728c0d0cde055c716424d865e02ac14f80ef183200840128573049a308a197c0ef17023062055c0ab18460cbc12a8c5e865f02ac6118c5f182a02ac6118573184a04ec0778c190852093c70e8c10849f0044603807300aa0ccc7568c0a815730540c180ef1832004401080250b22056415080ab0836093636880b68157004407781830b220564150885b180e06d40398055050a035c0558575027620fa0acd16506fe161c30c80f081df03bc0ac813b1829056672c8159181e08641ac80ee8417004417f8c0683a70a5414d8c131822095441141598022301c17f80ee82ab30946118c7703a504de40d8c14826700446038021004a3a340698c151c860c0460740ef8022301c142802d003236541da847b0ab6055460e80ef16fa11f40688c0b00da06bc10c814b187a303a077c0ef182600b46ca845708f60ed40088c0701ae04cc2448c21037a04dc2ba815704aa156c0088c07050a202c607856d0b0603b46128c090856193a099c0ef1826095401683b50ab6365422b83b300220a1460f84a102b204cc2ba880b181e15dc0dcc3e1184503be0aa8c1d005a0ed46ca8021004a03bc06987451b2616820aac02d1b2a004460381b91842122460f8c33057a055460541df984212240eec3dd183d06e6062802d076a156c6ca845708f60044603828501ae06f420e8e0f00e600246048c0f01da15b2099c011180e035c23d848902b204ca077c011180e035c01680ef05260a541488c0f182a30446ca83b508f6156c7c781b78d1a3e42077c011180e0a1406b802d0042009405b8745140a02e460e8b7d181605440d786c500e6302407680ef07be15ac611413b80223182073c6971c2a0764043c301041500460438011184a0a8460782a3182a0a746088e93010e004461280e718120a8c60a829d18220ccc0dc80d701d703ac3564011810e0044609829505220a4c60a8c11181e04ec35681b70ab60bec7c841b782761ab4043801118260a4c6078295182a0a446088e5918320bec3a8413b81ce3024043801118260a5460a829118220ccc0dc80d701d71a540c4401181d630640088c0f010e00b410c83b481d7004460780eb16fa014c0738c09010e0a7c60a829918220ccc12a81b900e60a1421486810cd20da412a824d119a2d72075c0e71812021c0088c0f053e305414c8c1106663054605836d04aa09341128c0c802309540dc808701ce30240398285005a06dc610842b00222df40758c191cfe09544118c1105363f9460a40eb84aa15947f08c0d101e204c60e40118372015c0738c0900e60a1433e86e90d0237740758c190aca3e643b28011000a0be41d78dd108f6052c0a340eb81d603a4016813b0ad639f4611849103a70f8460f413b805a04ec6ca41b7805a))) (q (q (ReplayFast.packedGroup 6 0x162a095c427060a308202ccc0b02563054140805901a2095447b86bd1c8e028a095c05901a209540078c230026302c02d881d1d0230942f582830852028c35f86bd0dea1b940d981ad184230242788f3518360fbc608405584aa0a94605837100aa30541b9812b044a30340f2847f183d04ae60a82fd181606bc095800f1846303c18885630ff23f941d481d080ab302c0d78009183a034412a82a5001e308c02d881d00aa303c11c87590ac60bfc40988950ec9015602d80d1001e3124611400998160024607837100aa301c0d78153039e05a460c41cf801e308c2f782551816082c0e786a70cd246dc3ab82af1822305412d81e104a1082e6058523057a30820b4c00f0b4501566058009181e0dc40078c230022082c0b4814117f60c2460a8281050e01520b4c00f184605cc0b44009801e308c0088009180e0f1460c8f9f02d30f6c60f40fd8922050a051c2550fa500260078c23001201561e28c188013302c0d7827f00ae003c61185ef04aa002402a8c1f1c6a106420e8c7480ab003c1ed8c22801301dc60d80751822028c60581af04fe09547308f1108f6156c004821105f23b1460a400f9816003c6038055035e03f460e80c5046a08b41198c13181e30340a9884f06e20bfc7ff86b11c2a37742ba86a50d8204bc17382ad000e10bc34040fd906216440778c25001e301c60580d102a60c14610842b046630340d7805500b60954427822d181e0bfc7ff83531c2a305440e867c801f1644007847b01fa307411980ef181a30940b48c1f02e612447298c19045a305c1be8c0e82d3164407e8c1d01de30940078285184210ac154847b181605a4290823518260b9c34f87110a2d0b9e12a8840850b302c182848d05090aa660581b318422164182828582d2307a07ec00f18160a140d981ad1842302424d8c190fba2e3a007c0110286003c60e80fd1832302c3ee8c1b050a302c0d981ad0b4a3082007c0fd183205cc60f8591046603bc6068c250dd6003a07ec011029205cc60f814b1816016c15e8c2103660a1460e80fd06e220c2142c8310416213c1528c0b018a10b4008828518320dc4143814b02e60af40e78c210a6e1a7c20e82a91cc2052460d8f4705ce0dcc41a42a998160dc40a581cf0d3e213c152813d05521b9402b882e855301d441b8c1105233b141b942879816031421680110286124424d8c1f184214dc0b4841d0f021dfc33d428598161f7460d80110776305c02d80450706106c02c80c506e20f0c60f81730466050c6068493090e37540f38c108417302c00885230a4a215461041d3837a06fc5ea41c99e5607720c7c1cd1c8502f66088c13017a30541b6816517f60be412a805300c600441b988df0436074c46c88e7066630240c6818f03921a8c35386cf0cd2082c19840bd84fa01d40b28bfb05f20954031801106120c2c18180bd180e05dc3318371050a212410d8786850b0be433786730d121a9409a81cf08f61474289851b1841094e609837102ca2fec17c8255002201f41298c1506120c2c1818285180d094e10d8c13050e2234109821706e205945fd805300c60d3c140837304a6239c12d8177061a37e2143c213042e0dc40b282f904aa02f460a828104a6096c6f886770d82303436782270662165c61140bd86e205945fd82f904aa018c008830906160c0c60381771bea19a43698331041602f4142c8490cde19cc34486a51be6093e3e4824d9fbe3022105c37104aa46dc64f859316b9074e1868176839b04ec06983df183906d65e78c108307301c0dd87e082670f2c1eb8c9a81df03bc61181330bf23ac2099cc130bf204cc60f81b5039a02dc03e8c11030621ec60741cd983e016c0308b7d079630620c1cc1f036a17e40e6872f03050736662868a830709fc12a8182836b095413d82a3053a0a8460a8c11181e0bec1b48dd70307385436082a904ba30341198b7d07ae0f2c60b8c1907023fa2099c5f9088a304c12a852f1842302c66181b30d36303c02b81330ab6177c151829d182a304417d8dd911b905e63f48b7c82670dc412a805704fe30dc40f8c110bb22df2077cc230bf2034c07782350ae22df460c80f10782102460b40f18886141c22240ef984617e425240d796fa02fe05f8c0a8187014c6b88b9d1822303403a8287006e3742050cb7d0142029c05480d701da030c14b8e4e81db00a403f80131836308c2108fe91831035e02f8b908187302c5be8c130156030c60780ed182a03c4077852f1d8e035c2f140ef85f2302c1b68b7d015604ac053851b01de11ec31e845318121e5c34786e10cd239946088319010103c65be80ab02a2147a077c51b09e2306c2108c190b06122424a822101e2178a076cc0b16fa030c60780ab025603b428d80ef09e2306c2108c190b06122424a82211cce03c660f81791df63b3426140ef8a3611ec055815101420044799873f06ca15d4181830b0ce62122076cb7d0a5e3b1c73380d78b0615cc64b8c188187028405380a91bd902ae15082a3181e3f2c60a401181de30640558c090022109c2108b8f184100460da8c0f01da30840778c190022031412a885b183a304c09982970522309460885651f22163c0e640118022301c0db8011180e06d460782ff0022301c14280d701e2060c06140f181da30840558c0901e206d46078011180e0154142867d1c2a) (ReplayFast.packedGroup 6 0x303c055805704fe1a2c35686b50dea1b8c2eb85e708860fd41f64005817e306c03b80a3183202ac030805700b2303c13f825501da208c002813681db015c02c8c0f04fe095405f8c1b00ee00245be80530156028c60c855b1b120edc0998c17183e00e42488dd1180e054460540058156015c02c8c0f04fe00245be825500a600443b38765000a0be41808dd10256301a075cc150362302a05fc0a318323c442ad80590146306402b8c25017e30540558c0f04fe00245be82551cc211ec1088c070922307c0dc80bf182a028c60c8e610156015c12a8059181e09fc23d8211180e124460f838900122df4075880b0e2a15ba075c00902d62df205fc0a318320e24055806100122df402b8059181e095479a8c111b2a3c442ad8e2f186e305c1eb8c1f0922239460381bd184102ae0518c19015602fc6128425187502fe0518c1900c202ac6128425183637f42d08e608157015c02c8c0f04fe09540048b7d017e02ac0c18c150146306403080ed1cb902ae05f8c0701463064030805700122df463b8c2501d630842118c1b1bfa02ac60540eb98ee309405f8c07014630640048e6d182e03ac0508c1c81d700241e98b7c817f028c60c800916fa004407580bf028503ae0518c1900122df4008830d029202fe248849b183e308420e842b183a30941f080ee8147004407580a7014602fc23d8143061a0522075c0f1183a00245be80eb0796307c3898c0a81d7016460780f1183a031402b827f00122df412a8011014602fc23d814902860be40a58816818b159406240bf81d610842138c1b017e3082075c0f1183a015c02c8c0f04fe095407380eb018b158c0778c24817f03c460e800916fa0f044e485150881028e02b8059181e00240bc405980122df402c8c1d0792016460e800916fa028c41588848147016460e800905162df202cc059053230441508c2500ae09540048b7d017e308c2f580a3181a0aac2d88c1b1c5e0f6460b40a3817e308c0ed800916fa0164059805f00220f6460b805100620e0405140bf80b20a64608829f182a0a846128057017e30642bb8f11183616c41138c1104aa30341b486b6817f02fc0628e2f1835031602c829918220a8461285b1017e0a7c60a805704aa0a942a6814d06da302a05fc00903a22df202cc05f1bfa306c05f8059183102fe02f80b70052004c61185770769016602c8c1d00be015c05f8c210fe202dc608801301de30942d880c500122df44e48444818b004c6118c1104aa179c1558844817f016460e805700122df41e68c2301de30943f6828304aa00245be80531d7e19bc1138c0d18f238b202cc05f189604ec2bb80ba80af06b460e8c13017e018402c8057184608c41158c0d181e03143378def03ae392460840c580122df406280111c5a0f740a5815701fa307a0d6cc13017e018402c8057184600245be80ef184a392460882890456303c0ec8231041a30346f780370cde3ef460540bf80ae308c4068057184606b42ff8c1900122df405f8c1b039e07461e08c16839f100c22140bf80122df405f807700ae06b40778c25051a30642148c230bfe01640048b7d002211144e48c21181606cc3b280e705f220e20d6cc1d02773064078c0090e2d016602b800916fa016460780f11832159461280ef17b503c607880571846156c0d68c1d1e823624788813a835b00245be818f8ab606b2078c55b01e20ad40c780bb1831063e02b82c70e12308a07ec0fd180d03c60788c1d00122df42ad818f183206b66c48884831f197c0048057184608c402c8c0f0ab615946128d97066e09da078c057184617fc078416997a2302a09dc5cb082d035e35486748177018405b80290769016609d805780122df400980bb00ae004c2b08563184a306414b90f480af015c0048b7d00c2028a02bc057184a004c2c8800900b205a4607858b1c9202dc60880d7052a01d43458c151c2a00245be83d907c2305c60f8e6d18ee3d1461041698026390a095c14b028102ee0c78c0e80b300245be805901470f3460c4059801230e45be40578026364a007cbd3182900260048c130452303c0078c230026016c0678c0b002239245028c11052a305417d836b0d5e01566048f9d031900260078c230026302c02d8255001230740688055016e09ec02c8c25014608946ef8c0f0296015c2b0837105520af44668c210d8219a42158e151d821a02051c00f1846016461285eb0026016c0048c1d01a202dc13d8255054a302c60680a3181e1fc414f821906e630441388371055201d412e82ab0f7a35fc2ea89b48147003c61185eb04f60954605856103aa08346cd8e1504ba1b0460887570536305202cc00f1846004c02d8009183a034405b82a5054208e4605800f1846004c02d8009183a034405b82a3182a06c41b682a1181e0a7460881d90022377c0a582fb1bfe09342094055801230740688255001e308c0098c0b00b6306402c8055184a02dc150829d0546303c6088c1500ea07641b681b11f4210842138c1b184213c46ff8c0880ab015460c8009183a003c6118c0b0bd60a0c4138e5302960c1461081b3014602ec17340558012307460c8059001e308c28e80550296394c413405981a2003c611801300b6158c2af8c0f1ba6309202acc1900aa301c0048c1d01a2003c611801300b604ac02c8075111a304405b87f1053a)) (q (ReplayFast.packedGroup 6 0x88c6068037005e0194608866f03c21a2400682c51e660672001c00916fa00040018004801f00245be8001000a003c001cc1301aa0a0c0018c2518320f34077400f800e303c000800b180e00140078c11005e04c2007c00f182a001c607800b180e00245be8c0b02a2001405c801103c2003460483391bcd003e00280d3183a001c607800b180e00245be8c0b02a2000405480a501720a3c19c8c2500ca19bc06e8bf4801b063412885030115001e00880550016301c17f8001000a02bc3ac8c1d00122df460581510172379c01c8037182e30342a6828a800700041408c1504fa30441418c2504fe303c052800b180e001405c80ad00122df40088583165e0c0c1858d4302ae11ec4248bc30cdd0006000800900a6001406a80071836302c0078c190016301c5be8059181e000c33786891bde3984788847b0ab62ab439f40078016301c004842508460032001cc0b00b2303c0058c0700122df40a88005006600040078c19017201940038003182e362473c855b08f6202c2ba873e80b300245be80330002003c60c8059181a076c1138f3902a901660058c0700122df40a88053182600cc00280b9016238b433a866900b230448018bcf1829016633a866900a6304c0198001001e306400280b91ae22cbc2bb8c25184617ac466875706ce40fc60a40538002029c0058c07000a02e40048b7d01a630740298b9080670004053800b180e001405c800916fa0be40198c0f18160544359403385f2003c60c80a70016301c00280b900122df40198c0d00a630740698c0b02a238b405f8df5017a19bc79986690d1204d423d8e1f184601643d98c2480b300140298c1d01a6304c605800f183217ac2158757184213bc60a4053801e30640048b7d083a107c6108c250b060722019c223181600245be82530179003e0058c070012106c2148427183a003661280a1184100060058c0700122df40ab800b180e06dc000800d181e062400280b900122df40298dd1006600e401b8073182d00360058c07000a02e40048b7d181606bc6f64001800a02e40048b7d00a6002c6038c150376000433e8e151bf61b9434f866f001e001c60b8059181e0c043b280870156156c00683c71f1e306423d8e3a80b3003c0058c07182a06ec0048b7d00a6001405c80010dca19bc0038c1700b200cc01b8073981a076c00280af015a00245be801100620e041138b95183101660058c07182a06ec0048b7d00a6001405c80010ccd001e0048b7d00720162000c00f182a002c603800916fa000400380590cde1a240ab8eae80b3001405c800916fa00440b48064801f002c6038c150376001405c80af00122df400882f900b2303c007807500ee001c6088c1b03c201cc60b8d01181a302c0a880bf825e37847164073800a00245be80731826034c1e98c1c80e7003c0398c09000e0be40058c0700122df40088c0b06da3f7c71140ab8016301c0dd800500122df40088c1d01a6302c6098d9d06da093a007c00b180e06ec0048b7d05f2003c3318c128147076c430400f801e001202cc00b04120c42007c009039a2df2005c0050016034c60e800f00122df41ee8c1f09220f22005c00f00b230642488c1f1826002c607827f00122df400280b90146302c09986a502ce156c40540a3801e016460c849b1842124460f8c1300122df4605816703661484173405980122df4609800b181e003c23d8059184212341e58c1e80b309fc21387ed000a02e40048b7d01ce03145ed400b801e001405c80ad00122df4008800b028218f418380590cde31e4424405980b230640048b7d1826002c5ca86db002205041848c1506d20a0417c8227181a028c60f8e291842074c1ab40a380122df40b580c080b300440058141060e003c31e84970cf1002e00780090016306424881808017052c00280b900122df4005866f1c5a1602005c00f027a052c609847b00122df402c8c2100160a0c13e8c2517723042005c00916fa304c00280b90162028c60a800b0ab61f1c1138d71036a3032005c4270dce001405c800916fa014c1d7800b0fda1b92051c4270dce001405c80b100122df402981bf0dca05640614059801200442bf400f800a02bc056800916fa00440a48143001e306402c8c130146303c184830f060e30540558c0d03b621840e840ab829600240608b7c814701640078c19000a002405180c501a9028e02c8c1304fe00245be800f183200440a4814305f200141e0820f079a305c6f78c230cde23ca02cc00f18322fe4002400f800a00245be8e79001e270406a400f8022050c0a58149000a02e4057800916fa034c3558c131b2a0edc3ac82810a8a18ec0078c0e80af12d425f8ac4800b015c0028c1d0146306400488bd16f9015e02b8005183a028c60c800916fa016460381bd03bd01660028c1d014630640048b7d0922077202bc005183a00245be8885014630641c08059182201f40028c1d014630640308057076a3cd405b8d95182a0a740634059800a307405580a31832015c02c8c0f04fe00245be8255031e208a002c0ab01463064030805700b2303c13f800916fa095400280ef002602dc14e8c11017e208c2ad8c38817f00140518c1900c203bc00980b7054603aa002c0a3183202fc2ad83b7000a1fd424d8f48817f02fc60d8c2501463064030800501d63cd460885b100b2) (ReplayFast.packedGroup 6 0x210c44f8323103102d689185ab016a0d8c030805f00ba11f417e83cb08e60f3467a8caa88e7017c02e805b17920bfc5d442fd80c2017c02e805b08e60bf417d8ba7079a328a23ec27d0faa139c328906d09c2120a23cc05d00b61eac5d5847582a62ef2239c05f00ba0bf417d8ca68797017c02e83cb19f111be275807488bb16e42e985f088b7248c1a5898a88b318ac316880484db09b460091931aa5110608a8ef4885f04546db90c318f6045417b8dad0c3a11d402882db085e46d214dc29b055509b67dc826d17ed05a67968168885f0b646d6442b8b960e742858fd6877f143423c43698b7e30aa10acd3b1a6216c468a419584f23f9a0c8c191032a064c63f41918002064461f41498bd217bc69240e980f602da071cd890436038c6c48215029203a42a7856c842b08a40718d8907020114116822500b6124410a8e37085d038e1c083b501c60efc1148045045a089402d8215870210ac2c28d950896134c6c7842f022a040c6e1803100fa01e4009827100061ed43e7831f0f71038e1df8229008a0e04116822500b601b405683b3076a36542be82150062115c2b680e3085e05447368368885f10ac774865f1f690da61c083b508563654018845707661284268836888570e94214c5cb1f690da61c08d950062115c1d984a108ba11b423483811b2a0dec1b443bf8702086c1da426b877e09aa213cd491aae0eec6b044238c7a128c7d9861d084510966bb8476884743b435044218c3e107e22d8459006104ee613813b18520ff465f40e581ca3ff220ecffd0eb6155a20dc6371eed106620c83430696256220cca0d068e24ba209c341067a24e2204c2af11d60cac50c42af86520aba1ffc90f15e20c9c52743f99ae208da1f7c329147d0fb681b872b00710f2e17f8cae81c7016c02080e283070c240c143c99ac617ac69043af933a263418e88b28757034c22243a98cbe14e21cfc6170c3616221bec7430c323b921b6c4350bed0dae2dd814c80b3112c02c84d305120a8c1c0847086d322dc02c902e84f707e415f8a23053209ec13c43658b7216ec51243598d761f0c4b680f514690cbe666832e86af0ed47d9420f81420a7c1074339816644e419c43559416255c07d8aaa86a736843ad43398c7a376c3dd433781660d82199c44b1e350cc6198896b01ee03d4519433191f222b407d88c8865f282419388da86334414521419783361c6c3118395086212f40a6852d032e3dfa187c6230c4a283a0e2c1c50a51036e06d830d914a0c3449c832d12590c36452832b064e258a185c4390c0d0c162d5876c860718b453a430194b2320a17cc02317490b9e30b84a2857b0ca457042b394320abe19688c6855b12347598f188557185c30e8ca8831b063427c42a98b321bca151c103022600c214ec5c10e6d0a662e2906e84db0f14136428f87e22e7a0eec50503b902f631c80bc851b05d43af428b8a1642da144c4d30bf50a1e31c919c850b1904629428189fe3b4a13fc44b075509f62d589c484f703345c642638a0a456212fcda12255097616f914684ab172415942538b8217d2128c7790f19093e2e69056849b0b742a342118a0e14e2107c6152009025e04b87cd07960f0c1de8be8812f025c10783d7079e2fc2107cd3d07ba2f9204bc0971a7d0836309861b1a85082e08a80588413436407342018b9a3a920fac63513090796162837a81ab16fc06a41e18a7e42ea0efc6231dad077626d847283b7142478641d9821e06020ebc4dd1b5d0756284853883a714fc77240a98c4602a20e8c5090a65073e1a685c10ec107363858484839339ac84341bf8b5619420dec1f301b906ee25b908e812f025c6a741b98b9a0aec70441b7917606dc5328329153506de18d831f15e106d680890fc83632d4c5ad85d316b106be31c84a2835b2b4407d8964833b14fc841418f809e11b46d081248313169c2e2855283070a7c110417989b619420b4c03f02ed059e004858882c712340a341598ca640720aac15512360cec48c4155868a0cfc4a7415180c245220a6c6231dfd05065f483f917cd04ee6138cb4826f006c0158120826b069c02381a48267091c01c4131842e0d6c83c412f896e0eb48388dba8257141408a84730c3a113c22881f505e903f6754820300210156101805481e32b94077c3291489015632f805501db3c0417a40438c72086c6de9079027a187430d84a322860ec405b914b052a01a4021823681d738e482c40e7897e423a06ecea90aa9035621a85f0818f171c6bc40c58896113c7f740c3a2760bd2060c5550c360bd205fc39f1fc502f62a283b10b0d010e026804302f902e62e782788157141429c40a981ee3b5a053c02d003a047a052c9eb13b610d44e3400380063154623825d189d028e0518c6502c22ec2051c14f02ae2e6a050c6150c3a0c5204bc7cd07a62fca045cb6316ca3b7a043c5c90b9e110a03bc05f014501d604486ca80e716a41c3406588961d0a02cc4d31dd101561cd83a308de44da029c34d0b860ffa01cc5b90b6900ce2e985950be100be0f6907a802317342ab400f8a1a4262006c201023a0bd2005c0cd012d002630d86130625001e2e681f922d50016434815b02d6058a001c0031a220984675400384c6097c67240018016301c0078c71000e303c0058c0700122df460581510002001405c80110006))))) (q (q (q (ReplayFast.packedGroup 6 0x120e00286dc825700140954055800a015206ec00501b9030e00280c281fb001407e4073800a01ca240c0051fd9010e002804288ff00147c9447d800a1eea23cc005229511be0028ea888c3001434e4387800a0e1a22cc0052341111e0028f60870700141c14263800a098a217c00522d1081e00282068757001489d4397800a4302137c005227108c60028c6e83bb001479a41d1800a3c8a0dec0051cb905b60028e8c816f001405b4031800a00c20a0c0051aed049616b88868153131405440b58b9e025413b40af813e3de40238476812f0ca4526406189a63bea02fc0051b05017600281bc80b70e5c6e34023a06a166479e836880431d740a1401582822e0a002c0b5012e0014683849b09e1001601180971ede008c05a8097015e008400a8487000a016c26d805f0a5e0494325823109de1dc4889837b1d6e09bc2e5809a80b706fc04b40058046025c2238615002a0084243805f03a2047c0ee805d00b600143bd87710c6618dc03084591f5a12b4646405f812e05b402f805b0c8e08f2118c0231f7e152c3304023812e122c288816d016a008c1788493094a0dea011c023088d05b61d5842f02da08c422c80971ede32f42d590ea88b31df439887e28463025c31b844682db017422c805b00ea1164118809709b6145c0b64459885e1e3a118c3ab08f610bc04b8021002a120c09284590ee2111c23f80970c6610bc03082311aa2191c3c28fad0f1216546474459885e02d400a91130a120dec79d85cb1e51111e6e68096885f025c2438db309060eae13e809685f314f43424231816a373c04b4121976a059465040978242025c0b6842e8243048405a80970a1a198427882c7015e3f220b6c05d00b601d46a8846d02d9025e11882f909da13c405a82c707560484030805b012e3eec6c0917085f310bc09080b50a1213c416386611f7602bc17c816d88f2018402d8fa5091a0eec1e98bee824313c405a82c70462017402d8021002a05b4223878b112e35440908075099e22041d586fe888f111c0fe8231016a111c0b68fa708b21dd431684f1058e1e24030805d0042005417b82f10242185c2498d4d0a22369c4404459816a111c0b68fa709e20b1c118805d00b6008400a8d51024201d426783ab064a144a223c42f002a0084118811f1aa105b600a8021046205b408f8d51085f08c43c7416d9dd6405c0b642fd82ae054c5e2416d84621e3c17e84590462008400a8121016a13c415d82c7054a0c943cc87b7100a204425d842f0b820d3402e805b02da05945af90d2885f02d402d8325100a12ec27882c710220aec3db85c1069a1884030815702a62efc5b084810a5222041928805097613c405a82c710220aec3db85c108b20a942cc90350ea619ac2fb84330a2a1ff20b6c5c101e640d421787550d2605b2217c06100ba166481a87530cd617dc21683c7091a11b465d42fd8462008400a812110e6205423780b504621e2c09684f1058e02bc02e805b00ea11b424682f98a2a110a118c44705f2227c28e859109e202d416382bb046211f417e842f08c21282217c0b5088e0be42548495085e120a230c4610e9a188426581150905132e42f87c10f4217045aa882085fb111c17c82fc88fb13c428e8231016a0aec163844705f2227c2c8847d05fb0bf4241447d910212fc230874d0e021d3c23e80f309430bdc241447d897e18842918f2110e21f140e787a4888f147427880b50462128428e8591113e0be47e984a908c21d4c33584f1016a0aec16384cb01e611f41528fcd0a12111c42f87c10b8217dc21986610b96211a223c7530cd61d3438080b505760b1c3d8846510e21f141ca85c1088d1186322862b10ed111e2848591054a19842cf85cb10a2212c2f985d310990be627382f910ce227c28e8591110212fc22382fd08c219143a68701016a188427884f5086e0b1c11887af05ee03cc412846516aa0e4c2db8fa889eb227c28e8591097e118432287550e3e13c42938511092608c417844619f4e13d2223c2f90046220444f805d00b605dc07984610c16111a230c51d0b22227c25f84f1054a02d423087050cd60b1c15d889b0fa2170480f45238c12183443e45218892077a28ec89f0a3a3f4a28fc2030b9a3daa28ec51d00be016c7b2451d80c2017c28f851d099611f47e68509223243dc8a786611f76018402d888b0b2e09b228ec51d00462204030805f00ba016c010801509c6148487b914f02ee03cc09385031da243c4291444789e202d443382c7088d148e4338447888e226a290c5210a4642d4011888109e202d43ea82c70c5a111c3f5452380ba016c7ed452190021f7a28fc4f1016a02bc5ff82c70886172c298451d85f2120a28bcd031d1e447228ac5cb1af11236030805d00b63f44659848d197111be02e805b09060454237878a8a271dd44038fa485cf18741734447898e018402e85991b4e21f4288844689eb18b440c44f186f602d2277c06100b62e5c6458c8907822e6a273c4d71fa50be626982f91df5129605a848309433a6424dc66506ed00ee01d8e7a892b218c42b449380c201747e342fd80ba016c17e448d87a62eb2243c4e11fa511fe05a80af00be3c0c16385ad09c2285a23ec4dd1fa511ce30e8ffa879713fc77c429d8ba60a721b1c5191f0502e604a80b885f3045417c42fd821a05da05ad123016a) (q (ReplayFast.packedGroup 6 0x194c5514309887a2d2c2dd8b008573115c10e428d8b960ae210fc39d18c507be2cc852883af07f418440098b320022092c2e30692116a04dcf870a86111a00ec451070d00262cb8009003a2d42010c1d7001d007600e80090026164429f90a903de03147588fef016e3c141cd82970cbe11dc6d2828d049500762cc821f0012125c80b864100120e7c10f80210296131429485910c7614fc10d90a9000e1c647588fef1cc213a400e8381024a318c512809b08863162010c5990041087e2cc821e84732b042e189b8843f0cac010c009070a0e7c00480130c7614fc10d90a91d6202dc06c8297043e00842c8863b04361c6429f8013094208e4188824b070e05cc1c08c630aa20ea622183a8843f42a414b8591073e002458e891104360c441258173043e335457945298b2e291a24bd017146111e62dc85c113bd10f62dc85bf15fd10ee3298b4c8817194c5ab440386920cf44d343f78702108a1cfc00903de16641c2c59716a107be00985910a7e086c8548287226a07bc1c383850bc10e1e0ff81f300610e1614b90e1073e0fda0f7c21b2152036483c4077828201da06bc0d703dd05b61bd837702da14e218bc5cd23150c2600985910aaa030416bc5410a86129215bc62913c508ee5a585bd13c102f647082d680ef0a8c83e400980ee22742c885c50012389c34383170bc900263218077062e0e142c885c51b8208ec0ff82b70c060c248aa85e5042e00246d08311028608fc0b98cd5017900260048550861310f40098591061204f40368611016d08ee03b8317070a17142c885591402011415b860322de08ea164c64114c50ade15b82c9002602da18bc5910c76421c29f821b03920e6418b90a2870b164418343098c7a171421c8385061214bc77883b51b123b7218bd05d210e014429f8013085d0b5e45f832d141d036e30586291e9a2c9202bc05715a612bc56340778b8a036c03b85912112004c16b81fd1b1a154c17a8541094a4622184c5c5070a0d6c2518d5907020c2210ec63d230101de03b80db043a02f41949042861317146ac8e830aa508762e28591032b0b1c0f2914c81cb3564234866081b701dc18b85910b8a42248528387005a0ee4320860101ca065420588fd080646cc06f830903fa087472f80da843b004c2c88611043a1cca184c5910b8a4224852838701be46cc01683b90026156424382170612387410e87331cbe08a4138879a880716442e2860101ca01dc0ca8403081611e40fe8123092e09d46ef822f08763e5430244978b2e231419488e6870f004c2c8838688f317142c8855322ea15640728487042e01dc1b0840ba14a16441638e0b1e1610ec03686110bc9101e079814c88070e7478a8742862f065403b85c50026164484490a5062e04fc1c3c03108de0e646ac4317a14a16442e2908900260d6c2118d891ab10ae600985910ab20e64118419581ca19042ae84ec81cb19042e280130b220c5c20384e305720e641d09089006204e40bd81950b22102c1178f0b05720e841cc80130b2217140ca8601080e09bc1c389ff01ca100c75e440b8c820ae41d085c5080e16440098399062e138c8448031027205fa0cac2b907420e6400985910b8a422401881390c820c5c20384e300ee154c30984a102fe08a42e28591080e3c2c3208b1109c6102c0ca8271188a165c4f142b98b8a004c2c882b90aa2184c83f846f0942085c111821d0c0d101e00985911e0a0e7421585510a860a8a032c4d300c90d6e2a08356862f01dc009831707320e8413790fb042e3b8c10e91550d0d0c5e09e863d00ee171400985910572154430d90fb062a085c111821d22aa181210ec43b016d02f62cb8ae880ef171400985910c76421c82e853f00a201dc10e80bd0391087678290a3043a11e205ec31700ef1904843905d00a214fc2e280130b2201dc1ad80bd1e0a10ba03bd08720ba0144009839904de14fc31d80130b2201da18bd0870a7e16441cc8fee835f101c76840bd874a0e142768287035e02f203bc6b9226a01dc24b83168a4b239c1958a14860f0c1c2e384391c5514761a580fb03bd145e19490948a270ca451c44e78652292a0aac15509ce0d041a689a089eb292c195890a89e3137405544ef889a13fc0c680e109f1012e02581aa88f3050423c44a5823a1292273c34702a90c1e2e39068835f160c2bd81af060e3e1a24bc619092e453a1cfc05121b90d6e10d859121f641e41ad839f0bb60d821adc591058e092c00984e700d60d6c05b41c5868e0712273c21b0c76004c2c88313073e176c05b848300d6092a15ec2bd1481132e7c68ad88977444457944a5821200c210fc35b043e0dcc0b3c63b052a0a5c0b344a185be45f2240cdbf016d115622a8480886b10d47c0412b89ba04aa185c5c70615126e282849a8667133c199449b899e14ca108c4390421125608a8f7a891b0aec8d5903c83b73d6c0ed41e783ce095a045c08501150ff616282b5016d0086010831087ef02c4150806d0475005609d8157002a2e1c1fb83fd17090efe23b848d077d124e087850d09ba06ac29c8e01077d123622584ea8917086c1438478890f08f411c80451d0d109608d915a818b186406240cb81960272002c005084903a600280e8884700142114421800a108220fc005083d01660028058854700141514339800a0ce20edc00503b5) (ReplayFast.packedGroup 6 0x18b402b8055090606ec0c58407196e054432981d70c4219143a682db0bb604340aa819a837706ec18f8a108377075c02b8483094a176c82d86530c5a06ea252c483000e18b4320831f036e156c50885d3025f14f40974483894a101c02a83a5090510163d8839301e6101400843a583fa01cc2c98017005210541d244a5894a120e02a80570ca618b40eb831f14221f6c13d830b20b617640dd430b8b52120c18544a580aa062e24a840680ab015c316840703ae062c02a8d6f0ca61884322874d05b6055425285bd0bb6161e3df807285b71c043fd82031f560bc417b839305b60b640798111006211941cc895117422ae202ac18b00ae194c316840703ae0454006805502aa1292039c07303fa186c8c34581872603f2202c61b1ded015600685bd0bb21efc05f400d80aa1fec101800d1dee33a41d183aa8317015c31681d70c8218846b7831f125a19143a687530e021c94202897f0bd2001c817818b0b0d10163298588831719042e285a921121d343ed84070c42256c7828ba1054610ac1804057880e14b402b410d8b4a44341f68ac880af0c7c20380570c5a075c3208a110fb612dc08685cb0c0206dc81a87530e4a161c29f859f22d6318c21e908903fe0e1c07f818b083e3c4c2028bae821b0c7c508862d096e190452c810d0b0216d633690e2821b142408784dd2189015e329862d080e075c32085b500ae0c7c2f186450e9a1d4c3808725021a160407385bd0a5a17a62f4897e8b0314b4817410d8c5a16d402b81d70c8a1d4c392874d0e020c7c2038641021a16045d985e99422368c0fc80070726164c2c345e3880e190429680ea8b0314b4856410da05e043477a85808b6b35bc18f81d7080e18b42f1850d021e1904322874d19d2020c3ed85b5073a2e8c00e80208b6b194c31087210c0216d22f1c62d03ae19143a98725063e180404190ad000e161a05fc0bf05e5074e0f681d28b930eac17842c38862289208cc119020e11ba155c5c901620b0c1558272868f0d1c1a189288bbf0d0c1a2897a8bab02142ea45db8b7a16e44dc45d98b7a175e2dd89ac8bab10cc20045c7886e11722dbc5cb22d516d62dc85ad8b762b022d2caa1048e26ba06ac5d301a9168e2dd8a708b432a1c542829d1331166632987210b2f16f42dd89948b2716a4511433b868e0cec49e458f868e0d1448b4425a0ce10922c4c5bd17250da62e983688b0f284450a82f914310b5e40489c31dca0b5c5d1400d9efa03f4008861b001909ee2d4827a86b714fc1ad41678526059a0ecc4dd03b108c621e823088a30cfc2284037806e3ef221ec541087916163298726841312fc104447f8c7a11fa097c597025d00ce2dc803284cf099c4e840558ff6015207ec7fb01f90be631782f88b070d244c94425914624ca133c4c1098e2732027ceeb009e3a2208dc53f04cd020e08d8425048a07f404145818b0226bc19f8aa08b030d1419d89a28aff167c870457d82361094883457b927e0d344c9439794aa0d0449f408381060e5a2b9c4cd0ae510a62cf84288af315e44db834d12bd15e61a28347124109e613c8aa30682257a13cc3470676254a046c5cf011a27b213bc27904ee15de158825884330fcc27741518b3e14fc0fe90ef1f6a172c0a8919f232a0bdc8c483810b3e1c6410c903320ba17820a8c59f03fa405c82e853f21de15dc7758dc918f646540278151090e42e48194577a02e101a252c4a5211d15d626084cd11f515ce25b88e2880f101c894457183ae423a2b7c4b709822c5a145cab3211d02fe30e828b017d12965418d6e817f0b6425280bf075502a6847860b0c5a235c54080a9129900ae1d5802a80bf113c02f43c983f20aec120414982920f22201c403140e0cfc4c5402b88b200ac02f41fb83f63d0a146c28d122a0cfc495456d93f212fc4fa456b81f61ec22b4c7c7047d1536314854c8ab7156c18f90388ab7298419489fa86eb144c56a429f858e090411f8b9d053e0dd22a7c34d1355127e2298f1909e63acc828849e825304a41794207a2be3c9208bc20705e20bdc08b83aa8a8f151c1a2833b1321151e52a833f1325101e191832511dd0a361a6834112f908ee3298a9883df194c4bb41e1a0d625ea0ebc1ef0b22147c2a781e10b32165c0f781d700122a4c2968325120d075e2cc854f0b2e07840f7823b03ae2c8a11dc5990a9e165c0f089e112e607bc11d828d16020d340fe84c1072a101a146c1fd0a8e0a322a7c1ef0b22469a2a6c62b0c5a2a122a2c54514dd151e16d8dc88937146424d454586462af213dc5c904f507be2cb81e1001215144fd81ef0646370450a45458b2e16640f08009063e2a4c6e0832914c114de2778efa8a6314c41a28343131514c64dc8349143114b60fe8a8e83af004c0eb8eeb08ef372422dc39b05b212920b4c50d1b62043c0d581690349061e0c38fb717ca0f445f841e188b607f422d859121c211dc00982f105ee4654027815103c1101e17b840b080d10a60fe842888b7116c23b80090c8216640db452982460002262c653032d116e0048e1a824b116c092834d126d125e306845e88ef41740fe8dc108ed11e6194898888ef0024808445794ba0ca44fb418d89fa0632228c34d069224aa223c6550ca6269201fc03f035510f61cc8c6286cb0d94526439f8a7e1c641c090a2847711e411d43858caa))) (q (q (ReplayFast.packedGroup 6 0x115401842498f3a1e7c643420581ba08141eb83cf180108165f683dd1a8d04760f2806c81bb081406e83d107a6300a06ecbfd07b23582060c0c1023a0372108cbd907762f72105c4710cbe155a0aacbc102aa054c7e78bac825f23f409742098a16105a102cd491a8a0f7c5f5420384060bfc17d8cac8407329467b412185fa04820f0c54d211d02662e6809883bf16c46b441bb9d120bda0cdcdab13a906662e583991f5106360fe8e991c35026617b811101860c5c1398099016232a20c3c18704d905460ab81511965055623a8cb282a30f4c1e08cb881d710dc07541499ab6352c2d88d1a825f04bc26484b3120104be48184b9166104ae0a48d691a4617b46b040fd92262d240e1897881db10c458540eba1e617da06ac433072a0922006cfab08da0032063cfab0406013a05fc46f04de3e22039cb5113c635d458140558c5218ac56a403b8c5604ba019c03300762a62019c03b0066101c32981d70c42404420280bf018601544cd872100e502fe20290110076075c31080bf00aa1664039c7390e9a01cc01980ed0076075c0a880c70982296c4cb829d14f5031e2608a7c817f00ec01980eb080a4044076865304063eac17b839301fa03cc54084c10299018628c8ea708a60182039c151225d00ce203803300e6180426b8211037501ce06380ed0ca600ec20381d70c4204ac0cd818d00aa01cc0cc8721211e1ce405f80d502a9066620380c701da0e94019418d818e04ac0768033080e080c0618fab05ee0bc486f8da1022218741c1818c82ab12dc53b412b85ea031e07680330ca600ec0eb864103be115c817862b095e06640958155018e08120ccc0ed0c8240bc01d8457089212bc31581df0ca6075c0f081990c0208164cd908e83c33c9c079887c83bf03b401d81d70c82115c81783010c5612bc2da41998bbe160c4f840ed8066101c24a901081d716e42d140d5895e05442d040bf94b612bc52e40658ee62e8c7728103022611ba019c0d50076101c3208033017e29fc032840701aa00cc061803b0416194c0eb8073211e03ac3148151151501ce2de899b0f7201ca075c5cb0ca6082484783930c16077c07981fd01d9019620380d50066030c01d820b017e194c0eb8997218e16f413c908e8067035401d865303ae190403280eb033240bc0198155040a16f40f04205a11e082431483930ab614fc2cf8c6282ab1904329825b000e06dc2ad85b9213d00ce32080eb215a096c00381b70ab640dc21b8f3d0065019606a803b0ca6101c0eb864100ca055407584570c5612d484785bd0b7206dc12d81e082ab0e740aa810f0795035601d8641040a29fc06a82050076194c0eb862104aa0b6c2cb8763211e1c1c30582ab14f229b4191845e8557075c01d820501aa095432982db0b2e423c31482ab064605442a243238ca6075c847839504f10b6e0eb803b040a035412a865304063eac17b839301e60b6c53c836b14d90b6e7d583930ff6194c01d8407055616e42dd807314e10aae0eb908f041209e60a890ce84ab194c32080eb14b240bc2dd83950411035601d840701aa082e07e8bb30a8d0356102803b03ae42b4105825514b2001c06a855b0e761d3c7c54255841615b425f834314b5082e52f834313f108162038f6d2021066e0a8854c81ab190412d8007036e03542ad415580aa1104095c34713e20d2c49f40fd86760e5a02ac58f0af500ee191805502aa03f401d862d080e075c41e89b7033615e409580bf15960c2c575838509824342095c0fd0076066c2bc89b7107a01540aa862d080e075c671812b15960e1416d41558646055205fc773017d05560aa80fd0076066c2bc80550c5a101c0eb883d136e2b7c1c280bf1596039c2e0807315d502fe08a80be82ab0c8c07e803b033615e431681d7136e2b7c67181548337101c296805482ab0e14263908e81fb101c07e80c300a903f619180fd0076101c0aa805508822b2c0cd8ad709ae06ea0cdc62d03ae12bc336819a82ab03f401d8abf0c5a101c0eb8adf00aa080c2208acb097e19143a68701040a3bdc1c282790c360b6485e80110b7e2bac1558ebb04a903f62038bb300ab27f401dc32300aa4044203803b041603f432984050832176c56881550c5a075c16d4419880a03f40aa840700aa00ec808820b0c5a075c10890c90ca6423c2de8586880b404417ac52d080d03f6203803b2022030e3fd82030186044408080fd07321722061c2030b9e0bd4061861b21a9081607981110202160423240c384061fec17a80c30c360812094ceab0251082e285820a85b7130484742bf886e1d4c335845c8423135c108425b800e07e415f824f0b5239a201dc40700aa00ec26b84fd0a3214ca0ddc4fd0a32127a030d051093900ee191803b0c8244cc20380550076131c32080eb022a01820ccc64101d612fc817403b8646194c31681d7007617640cc8155211d0666203852d0076176431681d7215a194c847403b880e00ec22081b30c5a075c310864505b61d3201dc6530c5a075c32081bb0c5a075c32287550e3e1d3438086f90366096c203814b083206642028931072a00ec232419992ba284a01dc65b212210c458f8401033200ea202c5cd231d06ee84785bb060106ce2e68fae807706cc01d4055864601520cdc203080a36aa0c5c4c1096e28aa086c4b7154d015e2de898a80ab) (ReplayFast.packedGroup 6 0x3400190810816049401dc9c3211d00d618f8a708007270c0198367001a075c01d859f0afe0e4c7bc80712092411c3a687530e9e1be4378866b006a000c0b1c6210e42194c58440038afe3de41c9859f03ae008c21985d1055217dc1d382a50b163f9c0018447211d00d601a816512d100d63108023086610042fb83e704ca00d414181290ed101c62678c5d00e2337a01dc03313860d9c00681d7217e44bc3a687530e521c94335849b0076062c0cc81628077075c00689c3093600ec0cd83931d720f2c26e80a7043100ee24d8b09007629bc18f8a208077174c01d8a1f063e29aa0cdd12f0ea61bc40f08653087644b459c41998332066c1a4891d123e0be4490419b949a16cc49a4199869a0d2c52685b3130d062e0b28175928224ba0b2c34d069626020b1c6450ea619ac378874d0df2008c21983e70bee100401a828304ca1da41a58a4d08ba261a0a8c7010df21884390860d08be274c4b685d515f105268508a44828b1904857903a8253195c0e7834b131d044626391028187030c0948dab022104de65b8329031504460888afa8257117c08441298b8211946d5891d01f6260a08bc4970e41044606185c3033504265688b2b13a635d457c409b9f0e150404d41018202153c4ab4101867e0d0449340d7936616f456f40c788de1082061c0c315ee170c4e740c38b8216fc4df409f813e271c2df89ea8183136c6da40818b820202055c41f07e2347a006d017001902961d68148813f170c2e08b0a8133131c435408b8446089c301408388ba372c825400b8016103a00fc8ed003e258a040c3450e7901d62d48a0080cf12a474e812e809f45840b186d8801b003402785091da209f403385dd001a0634202804f036214b4202913f06be14244898cdb02a605946588be31cbe45840d340679b92167c805800d031a01d408b80b3080a178403340758b3e186c03a838121dd01d62cf837f160a2f32033c01300fe01f41af8893227e0852027c00d00ce0034300804f071a0e0404090ee809f02040c6835f001a1014027808b010609f4296913f036201d2045c37f1b910206027800d0b3e09f40c6840506be44fc0d880830a5a01d627684c31a71013e006804f00cf3d7c08b404f801a1804006804f0716019c2ee83b11a3d019e03f8389022d013e0068e9704fa0034296800d0c02013a02fc2970599013e006804f0afa130c21f805f1d6209e202fc18d06be022c019913e809f003404184ec8057013c846802b1a8e0f0c6a0404f884e09ac6a283c51a7d00ae1e783bd1aa50036006802b03f607dc06185cd007a3c5c16c86170c3a15dc04c404197c234d41e38d2e807b2e6413940379d6a0fe2015c02b03fa16a48d2402b801a06341af81fb006e00cc13e81fd085206640d8913f05e217740158b73059e224c41481e90f9d00de0068037092a06341af827d03fa0bdc17886170c360b640198257227e00f42ee8074807b15fc2cf9189070242ea01bc27d03fa0bc430d9187006e0bc416c800d05ee0444020818d06be013c89f8b5b04ae00f4214819916b206c42ee84591a2e1f3c1238828807b10fc04f8d6d19da34cc62b8d1304c2099a01bc2f10c36461c00682f702ea0bc416c8111020206341af82e3009e44fc5ad8257051e10fc04f8d6d19ae33b462b8d1317ba00dc01e826101ad013e0c6803280833db4006401f83860704571400d803e09e4033804f001a007c13c80d10156007c13c80670082013e0fe81ba8083007c13c8e5f0162033c0208f1703ee187430b82708083372400f827901a2033c14c801f04f202b403383ab001a1414674801f04f202c430e818d207e185c04082d902520034267814709b611b4177857f00663ac4110913f0362345c66d8cb1199e33ec0a98e16803f06341af804f003e0102027c05f018e3bac13e805f026e06341af81fd1d12013c83f857f0bba00cc12b913f00eb06c48a08d1680bf003403a805f08e60bca02fc075001a1414084805f08ee11c2045cd3317be0f1c696405f8c3a017a03aceeb001a133c0a2846d0a0a06340fe857f00ea14bc09486d880eb05447958534801b063400680ad066e09e40b887910422331c416404182e201e403d82750f9630c43b7400d8082031c0208f1703ee3bd4052800d0083022c0608eeb031a0d7c019807504f201047fa8fd9019e3a24119822502563c0c2618cd50406299a095c0331d6243ac261812b16b501d60c6835f006638dc03a87cb04fa130c45988db11aa24345b882d48183022c13e84ec81173bac0fe808b014a0bc2045c1fd01160bdc2368592811707f417b82f10116029630d861d08b6082a045c2f10c3a185c0f38f7d0c360bdc079818d06be00cc236820504f2397c06880cf1d623b94060857f0b560b5c0d8808b1a6e345c62180a48117022c24c420585ee11ac23682f11efa186c0c68ee5018216ac21f84eb055a08140a84211842205940a98ba8842332640ab8bba82a30d7c10881510f950a3e147850107d600c207ec5af10ca21fc2558874811725e407e8b0f069a022a13ccddf00da010417b4271995209c208ec041023909b61bd8377052a3d6c0f280b682ab10dc538415182a2055212dc5fd0a71081624490510501077e6af81df1a39037610280dd07c20f541ed8be88423096c10883c107a634aa12dcd2917ae0f1c69342558e92)) (q (ReplayFast.packedGroup 6 0x6b412290ad0406423c31487210e7201ca12dc1ad047742b4102421d827a05d426b8dbf0752155a022c0710366003403381ad0726000c0eb8245008a42b40948203211e18a40c19031145d011610e8137008a095210ed0ad040606b41c9821d0476011686f84d7027a46a40bd8045231200a41fb4255898202f2122c60100e108ee02a908e843b02f40fd8182827304e40bd40bf87360e8c22584cf043a02fa113c02700f209da047c5cd011d012e085804a811f00442a1846f011e09da112c5c10b7e26b20a4c149142104ae28b852480e3019c038812a8447003426684c7114e230a10cc4b7099a15cc19488c083f719043d380350b7e4102038c07100ce000c00681fb0432065c00681d7033201540fe820a8443058c56c8ad506d22aea10cc067001a000c03880a70432445c19484b71479086603381fb000600340cb8071014e085602a81d70417256c102d08f0407194c5778c6683f701c40338003001a075c0cc81fb03ef256c0fe8ab303ed07f66b78329022107ee44e807083ef0154847827b035b11e40d641ef8c5618a443641e9896e21ba0f3d1571e3507567ac8852839f3ae41e582a309d506b667185d7136d06662698198814f141473780a682932864506912d142902ee47f88b11aea23c2038c00d00ce02ec0cb807100aa075c09b814882c74084526414992b6423c0a4910e817709ec05d40718176019c001800d03ae09ec03881ad017a058c09441ad801a019c05d827b03ae1304038419786ca0ca40cb85ad15d5065e2df85b9157d01c64ad807121fe05260c190db029101c6310836506120ca47c5874d00e22bac5d08ac08307188408b874d0c8a182486c41178e02045a0b1c5cd02ea004486f835302fa3ad413b4151835a287205dc0bb00ce04ae00682c880ab18ac314851300a9030e2738ae88177019c006905b03ae030c09480bb138604ac3048629210a25d45928197168104ae4e186450292423c3a68151081504a63208a2c8187019c006800303ae02ec061863d027a04a205dc593001a0d4c05d85c5189a01d42d48045047a060c0bb40bb80ce003400181d70c8204ac06180bb145a270c82d86211566036c84787390c5201ce0398ae8818704dc06182851386416c0a4c6450e9a423c0b18395221d02ee31e813d09ae36fc83c80a1042e02ec251412b8b26019c006905b0006075c31083930292270c061813d014206ec55984a9211e1c843b0860b0e721c0c0954149829200341a980030c82171403a804503cd0526006839300ce000c0eb8149018604f426b80a1037505f609e84d702f905268c3861b0c2615248bd8ea0818704dc14286450ea619ac3a6870120b604ac30680c3211d046630c81190489036e4e181650e4101c62dc85bf1611019e1bd82bb00e212a41bd81490c8218040ea80032196143406d878311fa019c7748107039d075645c81d4839f0e8c05fc39b017d06662258289027a0ed41ad839b041505260cc814900e10666038857500e21904898807106f612a4001800d0ade05d409291a906a608d42aa40db821e2db406d4101885a14e2054c4c70151036e28690aa80e30dec15d8070816f294419e8ab480e301c4300837b0006036c038860113860dec152800d03ae188416282b5016e081c5598198816f3d6c05b407180e2417400180eb86f6036e85482b50bc101c61bd82bb1b82270c038800d03ae073a038c00d00060dec03880db054a075c6e089c302ca2acc080908f08ce18a42888b4101d62d4206dc4f101a60b1c221407186f60aec00681d7156601c406d800d02ca0dec15281d70c422acc6e089c30333423c3a38629210a19ac5a0836d16a1036e6e080db09ae0a1455989c3001a05942b840db86f6036c6e080031566270c006816503ae066411a85590cbe096a0ccd1a9033101c66e089c300e1036e1c9800d02ca075c5598dc11386036a0f3c1810f2605da0e5c59f0395078612a80310c3a0ec425341cf956601c20e0c4ff1cdd047e26e8536814f339c13f844b099e029c10e811e82032acc142810108a2423a038c621020201c42288d988337090450080450ab1036e06d908e820304040cd41bb9b1203220cdc2b7211d0666142908e82cb0594146418b9c3a45741894175827a135c1ad412989fa0d8a092c4d7027a05ea054c4b7166501c67c584f480c306e415d82908007000c70d8404806f0e4c2bf4035806a262c2e18a24806b16fc2e08980800700cc00185cd207a06e400382bb006d000e019806f006a000c03084c120c9018601a8003001a447a01ac9c3000600340eb806100e2049405489c3006a0c7c54b8a7d151a13144a440a9949a28c449b8a25098a2902038c12902ea062c847831f0c162a0428e894c80c3270c00681d700e2270c001800d03ae04a40ba818b0152423c85f904709ae01820c5c31f047505d66339015211d04a6094816586960d244934129a02a1914094893a800700cc037800309523bec75c839b043105262548efb1d7242cc2774003938600340eb800300e304942059081211d000e00189c3001a075c0388149060619120a4c1750e9a270c0b2816280e300340eb862100e244bc322857f0c1218b40a48393129a10d44cf40718c421d34038818b03de1c820c5c927069224ea038c74d00e204a63a78621025101c6310872104760c7c633400383ae) (ReplayFast.packedGroup 6 0x16a430081f7007613ac00e412f858e0de4705403b8266150c10f4021805a0024263809b222a008431d821b0b3e14fc075839f0a62318c0cb82048043026c01684c71ea600845a8840314a2131c3108b3d16562794156402180124454010840b080600ea028d0870b364174028811184360a1c137917f070d031e2d485c500de382c063843d0529031e0ff863d070e09bc09f9155062900b601682b4815318ec843859b027101d629e858480a713fc054402d9ea6294c7a98053025e044430081c5003e180414e8601038a439c312802d0396279c3b082cb00e9007e26184ed003d01d601685c50b524224300863d033601d406381ed059e25e40a48b2c833704f42e285a903fe01a40cd861106c245da0e5c5c50b524224852828e838b17142d4908908a618f40378e0b03fe071429f848a838b0a548aa85e5051e085c893412f81363d4c5ad85a9025e18ec843813984360e7a097cf5301362d6c2d485c5055e422412b8b3f09c62c448a08d1916a5014e2268053022216a42e291791e0a42241378031085e1ae409f91750672455477681ca8223026c02dcf5316b5014e04d8f5300a612a4259812f02722cea029cf530042189404d8b5b0b5217143008f0521120a740e78393038a016c288828107d2439c4f7897900a62c3a02dc5c50b5245e478290e7089a09bc35c860113ce0444218805a838b11342e285a91e0a45e413786b90529008622685cb003a0e7427590cd079600840e7811304a1007e0ed830d0662048c80d801f190105662cf9092827317142d4908922f23c1401882a3027104ce21e82a30855044656181c512cd03c67a98a6281530934737409b82b20adc0788a450bce026c19582c50bce03ac05489dd0692002408884c115522c6412d872d02662c6a088cb41155e18a445440a98bce03ac0e089048137179c07580a9146e28fc0888dbb0ea61c9404d40a98bce02a4162c9d90b82275a054c9dd069202a215cc2850572423a054c5e701d6002405482b98ca62d0a054c2850152423a15bc159056b3d4c5a442b38b3e011410d81ff08fd0a462cf853f087a3fba128c3f10015081e2ca825082b3081c1488158812f025c155429185221704152c9bd0652263a148c4c7001210dc148863b0b3e14fc85480450436453c2e881f303fe09742f880310e760ec43a781a08523002426390ad018618a4102428b886e0a447844159840e056431d859f0a7e011410d858d04ba0e1c1d8838107160e242a8865f0a3613ca0accf53212e05643128a5282b32d4c2ca8af513de0a9c0ac8b58840f179c0758f53054a081c2e0898e840f294c525820705150a962f382b313ca081c0048625086e0a2c4f18ab10caa0b4c78482a506e63dc45a6428b898e0024314828a8567179c7a989e91ea6439c31289ef16a60d242ca84370bce06c4636405b8a4e378c38e860d0e1e2d4c6dc8b3e803b016c1be801d0e850abe1068e3b0aa10ab6317840b16ae14f4130402d803200b409f821d08f90aae2ed89b70b822baa154c399074209ba0c0c8ab03010a766208924849b112c1268058852f0b7c89e4295858e458c776429186e240aa146d12702860c42141c32f154909fe4848ae7064e292213ec31915c509e65768a4c84ef22cc4c683271375076e47c9109159d032626b813d076a028406440cf801a135c0ed80ce84e304f426b8131090109ae2098a0906962552133c267131a0cfc504426786920cf44d44265a08a294a128c2510b8d098622490770a41096e8068aaa84ab0d0c1b78a4306da289a128c72305f1082605e853881db35b40768b448017142c0058208848b343c5a942279486286c51387a91271088e25a888284430ff41bd416d8952141c0b6411785ba045a0ecc329145100fe282810f007e076210ec33906c108663f28832840710440d440438436135c83c8337008508063c8832b0fe507ee098813d09a636fc27f8460839704fc8a940ab815600c20d0d055204504365778a4c81430d84050410b8652258456c856b1599023e047810c8123042c048414981f60bb208bc21321f504368268a12819f135c09291a900ba01a409340bf9d0a02f6068844280bb00b415c40219b62008200dc01b00b9016e227805a8043435c010405d804e017205dcc69071d01ce26090e480230044003805e80e31304086406789820e540c1405f8006019c0088045a0ba167c0e5821b215208f4067805e8047293419480bc802301c4008820100e2019c00681d70c8201143d3812b0c52180420480730432191401187530ba61c9433580bb017901ce038801100ce003402280730c0207ec095862903ae0ccc111823a817b23a4526408f86524402039c641000601c4008804500ce0034128860103ae01cc11180bf043101ce1c9812b0c5219043d386450ea61bc4392866b011e02ec1108073029102ee194832d055e02ec04dc2f91499023e1d1864104a20e6c137809a80e744b48204045802201c46d88067001a011424981fc808b0034033801100e236c402a81d704b500460088067001a09541228011008a019c001800d026e08740944011808a019c00681d70c82188400880bd0f4e04ac2c98629032e19143a68701072a045c23282e9149a0acc2e9802280230114038800300e6004430c861b0a8617347878277044e023c0d08e5480e7019c00681d70c42)))) (q (q (ReplayFast.packedGroup 6 0xbac50d88c90516071c3a08254803f0084028803f000e07e40468f531ee6130c276801f00ba02e405a8231056208ac0ee8e05062100fe0dc8091007d025610981b9057645741b94091822e04c412c4077841e0282034d1a9046a08cc116827321f60a6c83c405f8c7a0a5a028c05100b70084029c60104f50146029802103f2017c00880651e3e04dc0038055001201440b184cb06ea16e41f68243016a082a028c02103f2001c029805b1e3e017c0088065026e015425d81f90022141c03280091e3e173400386450e9a1c0487f80c31b560e4c028810c80bf014c02d864d00be2d6a01cc2430071017e029805b0c9a2cfc029805b0c9a01a466c805300b601a403b80211e3e19342e6800703f2155c29d8b590b72017a03bc05300b6193403b85b916b101de029805b0c9a008478f806907262cb48738265162901a6029802100b63c7c32685cd000e07e426e801d160e079c1d1839b00ee09bc8b9824304ca2d4c5298b590362189403a405fa0262cb45298fc521ce0994130405b9ea6008400381f900a60254588805b00d22cec5898b351476002400884cb1f16017c3a6896f0e0246341c9809680d301a4004805b1ea602545888021000e2ccc1428b3716720afc322406980b63d4c59f405b9ea602542718b110042001c0fc805b002210fc076806916162ca45a28b4f22360eb471d8d4e80d307e4008809080b7016c03480950042026c1c980970975026e00480731655016e02d8069804202547a98b110136002431586450e9a1c0400380690892117c1c98097030a02ae10585b90219026e7a980210123001c0488b52812f17340fc85570c26186c866818b037102567a9802103f2014c0328011167e00840298f5303f201940088b5b004207e4029806500223d4c0038b531ea6014c01081f900ca0044048cb49040e2d62034cb21164a081c593405f812a173c048903d1e4e07c407f80aa80b3008401a8a62808b04ac13f40358b9a00d201fc1f90b9a06e42468213042e096200fc12304fa0cc400f8c81084a286a01ac1f9037238742464021808a00d401084d70136010c01f805d0c02045c0ba85c500d100fe0108035008a135c02f80c700be00840228035027a135c01f8011022e026c02c804300ba3ff40bd405f804200d4022809b0086135c02e8175018100d601080350136011401f85a90b8a02a430090890616017c0ff8077035a015e09b8214806b026c01f8057012e00d419482250471025e01f8057013600840228097092604dc2848009019618ec10d859f2152128405b4057813600fc02b809b007e00840228097092604dc14880090197015411d40978136011401f80090042025c00881ff03e601dc09b81a10e9a1d4c380866b019600d419482250215032e82d86210e420424291806703b2054203bc50509ba01dc0a0839b08e1025e04d8045007e0024010829100aa007409b81a10e9a1c0415280970b82042c5284097a0b6081202bc0570b72025a00ec4dd003903161428645018a1d3204dc045004209c46e0802104da0084022803f03a2026c2b7816501d60a140e880090c8a1d344e180c58c421c8432a910f06aa148a04dc02102da03ac01f89e515660594310828500123b2a022c03f04420b2201fc221007e026c2cf80e70089026e06285a90b8a422401f80211ea6088430080a7060e026c26b817500ba01a2062c0211ea6088401f8053022e135c0ba805900ba404c0608af513de031403480c78a1208248d440c59ea6135c873865f03622d6c080825280d3016409e84d7083a05f4034803108460e042ab82330aa1030608b84d7235202062e58069006210f41cc82330aad00fe04080a9010200fc0108f5304420c2c5298b3f0b52171484b8b2d13ce439c7e29013095a0b92040c0210442020431d821b0b3e42a4022853f0e3207fc0f9825d006210f41c085510cbe02de10d80d90bc23ac418881670886050c12581730a71020601f82211ea62d6c7a98b53016e3d4c8098af50b2a439c0d88080816f3d4c4f7409b8f4e09dc18681230662026a029c22101e100fe01085051da200840608a53044200840609097007e18ec10d859f008a0e7c06281ed03fe1ae41318f1b059e03cc26e828305da09dc13c86c7048e1b5419a834f051900fe11080210182425c05b84dd003a00fc029809f0c4a2bd45ad897916a627bc1228b0f0b2a0a9c04289cb076e2d9a05bc0210182088453140598a0a016204dc0850002020e70380cb20c60902029ce070301014632287530cd6020a01dc9e90c4a06c4016cb59228201d45a94021804200b4028808f001200ec159805302522d042878629040a03bc06b403b80a23d4c04d802d00420af42e285a90a1e00240fe80a9055e2dbc01d84e31aae0ae41d683ef01ad00ee028802d0012008404d82bd015218042d4808f007607da028c051018e02a409740518042026c5a34021804200b42638009016e0444300805101860a94314820b0b7a0432088c0b7005a026c25d40578556025c1948056816f008405b80c780de16a406380e783fe044205bc021005a002404d80eb016e29445a88ab5065618a432a891103822cac4f280e68043008401684c700123d4c05485a90b8a180414282af025e416c09984e316f6355c8478139075a030a09cc1630b7a26c2099cf53004202a4097802d0012) (q (ReplayFast.packedGroup 6 0x1cc042806f00e2339c0ad816b1c6e2dfa039c0092116289a038c00900de339c2678e371712055c616406f866214a2001c04309aa007c02481e5002601a4004832b064a1f5c2668003079225ec28a809d13e602140eb80490086004c5c58c5d02c2133c294400380da377c00c80510005012602184d5031a007a021c043031a01240378071063a294a038c06f0092002454f403783da00da037c06f0656002481d406f831a010a034c069063a0c94006893880d300244a5832b001a24a2024c043002600240bc874b0c9606343098123009201a44a38945128624a41d680f9076e323c2ca8949058e0a7c8278e53053101a60248009151200243a58049152a0024021874b031a004c0bc81230092015c6e083ad076e323c2ca8a9c80af03dc07a89f480930c74021818d147a05e4021818d063a28d418e8043031a1d2c02483ad14950126224812d0026010c0c686510952192c313831d090a1c3438084b11275010e009801f0ca205e432586330952189c0068043001201141938a02808b00245344043863a0c844968a0f1422285422484b1025a0eb40e6401384da004c006802380460024501804186422872011c009063a0c9c534401384da007c26a864b0c66004c0208009028e02c40118ddf008a05e4284804305c6015c2ca8027087231f40248f3a80af002403440458012048447788d70636010e00688ca804709b400f864b0c2e0bc40bc85090086008c120404384da007c32580410c260a4c243855480830024136801f0026192c319804101a603442b440418a1209b400f80130cc203a40d38135019a015a011ce5f0045004e0048de506ee01bc325865102f2011426a83b70012051c02087cb0025010626a81790ca212a43258045076e01bc02140138082004c69583cd17b9010e1bb80091f0a09d4108851101e60d741a8852b0892010c231818680df05e42848e5f001a008a034c8d10636239a013c02711a5019e00481b680c7192c32886130c6a087c272405f8c96184c182405d973a0a84045405b9a12359c2b28d5280b3342c2b18d5480af10340438f0680ab13b428683be80a310f41c38230808b18cc31c84e8808712b4642403f801206d201dc009001a06d2014c0091c35009e463831b11d500962e2839107e5008e0d581a701c246c2010c249029e04ea00fc00d14c5005e1da83b3214d004e1ef83c517b10026006801f002e008c0098009008602cc01480c8802700240598013043645b2009c021001236cc012800900fa093c85685c50026009c09481a304d2019c0c181a9072614048c2402791420022010c009016604140048db3004a04f445081a30012004c05980ad00fe01ec03b84611d7a140c01081a912b6019a012c029076a0a22011c0250152005c00f8023004a00ec004864d00fa093c20a876b0b5202cc2f2860100ae009a01dc023113a0092013c0290772004c03f807d112622240528874804b00240148159002e007c011802500121934450801300fe01e409b80550432068c322874d0ea61c0437890e30352141c2e58cf3082e10b41c98d6b0fce0ca441d4025801219343b98f5b0012008400988a100aa086425b820a8047005c01180a900123b3401285a90166179407e801300fe01e403e807b09c618040ef8cd118ba1eb40c98cde804b00243b980091d9a004c30081f71141008e00b801f001200a40ac802500123d4c00980ad00fe01e422280230432068c0398393072a080a012c00900520564004877308360092011c0231111009600480210026223c01181fd00aa3a7c1054023912621d444c820710fd005e00f8009002602cc00b863b043600947ad8f1f0f2a167c8548719074e008c26b812521f641e42f091a901e60b3c1a7806f058e421c14c806303da0e4c21683e50dde1b2436b82ed149a1f648b387b4804b005c10d8009004a42a4011907901b207ec30081cb0391008e00b821b0c76167c38c84f70011005e00480231eb6005c05380ce802f00240118f1f1eb63d4c059807f0bca047c7058f5b114220240128017024e1e54013815d0f4607a47b18070804f3d6c00980c480473d4c0048023027a18f403e81b9016631ac2f28e0b00f201ec7ae8017004a00a401383b520262284807801308a60a3c25180db09521d347c5888e804700247a980b30bca382c03e81b91012067c8078013004607bc84782230131008e0cf803b0fdd007e006801e80433d640ea85bb1121007e0048f5304022282004c00d001100460c88ccb032230d4639400980b6008400480510022173426b813d06b601a43b6401180a200247b780588013008400f81f9002206140108051003e07e4008803f0976007c010805103f2004401f80070012008c0cc8129018618a40554023811e10240958023098e0afc6dd403f83f2173415d82c101260254246805f046e045c2378080803f0084028803f003e01140d9800703f236cc076843f20522c1c0cc9013027a173487385dd03622bd44bc872119e21c6c229805d0aae15642a083570b2212a463686fd168901761a98c9503760bac2548226808b07e408b813d0b9a01142ab8559205a08ac10b825904e5011601f813d05520e641d0821d1dc5007e0108051007e007c2e6800703f218f421f8f5307fe09f402287a701da16542df918f2026076c26184ed223633bc5ba825f1926) (ReplayFast.packedGroup 6 0xf6018843700dd00de037862505c6026401e859f0a7e007c008809d01221d8c38f8707007612f42938511006e03cc01f8f7503fe07cc00480450aa20e4c6d58f1300b20e1c170909c808b197c2e590e9035500fe8b5857f0cbe172c1bd81ab00963ca201ec0310bce007c047802c806300ec6e080768057063401d401f80ba16f400f802b0062014c0314031808a016a015c05d0b7a007c767805a803f01742de803100fa00ac32c865b000e007a015c031005500966d58649004900c62dc805c804b0eb42ca83e2803f3b3c03b805d0b7201d412181b88037021c03640179b8a005c2698048802f005c27f8ee8802f3714024844b09fe005c026810300a20e6c0f98387070601ec27c4017807a005c04184d306b6461a00bc01700ca020a00bc0171b8a007c6e28017022a00fa00bc4ff1b8a004404e80510736134c01e808d00364664173802501c601fc6df8017037a0dda012c03d1b8a004404e84d302fd006e6e2803d00220274269817f1b8a00f4008809d09fe040c08984d31b8a023404a843f00a20e6c2258d8b00fe00c4269835b1b7e046c6e2809b076a006c2ee837b0452009200dc01b045a07740f5408d8a7202f40bf40839b8a012201ecdc50142020c1ce83a305e202946d880970146029c2e6803d00ae001c1218625011a01d2053cdc50142020c1ce82f1014a36c404b80a30896024c0ce808f00ae189401640a5801238da051c083001205c406f83a308de461a050c083001205c41d1839b01be38dc0b7803103c613fc330854b0479020e27f8dc500a2012203fc07b00fe395a03ac09b00ea017201ac035010501d60478074813f00440b4809c810f015c07d806680f3000402440359f0201e2019c0350065011e0018046804f0024001802680d3002484d40138c4a004c5b4405f80be021a031d06100c500e616982d100d100ce0198038802700cc009409d8066244a04dc03316a500b6019802c813300cc1334097806609aa04ac03301d9024e019809e812300cc873408f806606c2046c033160d022e0199140811300cc4f440878066279a041c03315f90206019897080fb00cc4f540798066276a03bc03316b501ce0198b0e80e300cc55b406f80662d22036c033165901a60198a5680cf00cc4bc40638066263202fc0331d9e2c1a02ec03316b1016e01989ee80b300cc59f40378c4a1d8438182cb029a00dc30740578066294a024c0330091015631f80ba806700240194001800206fa028c4d31d39000627085ab000100ce70d8032808f011c46540498022244a011c43f0c4a2de40118a448073001c0dc803916a501162d4851e804b012402d401b846a0dca00cc01900363bf428d40198b4e006c328801909b2015a00cced50b4e00643258613209e18542e28651008a3b34006801b00aa009402884e5224a3cb41a98176808b169c11780448033169c00d85c50c0e0064068914d0c96184c0d7904e803317142d3900b047e0064120405789a243aa02ac025050101468cb839109f5012602c85610abe33fa020c4dd017e13c2011c4370585005626f81be8027289c49c808513190046006800380063704011400380060c74020801100060c7419280152016373431a804900262932024c003063a0122009ca4b040e28f2008c14b0026000c18e83250b560052001c00302960042001c14b0b56000a027c0b1088901260c68a50808f0c6c00140459d36062200ec7730039010e00488ce806b0aec0dc81f91fe100ae0068066804316fc06a401b8b8a3b8200ccfb100b900560068a528027000c0008013063a2412009c001001a2912001c0030012000454840118012051454f40038026063401a80130006000400480110c96194487581f50c2612a400a801b008600840a380191ed21552010c009006a0044001801b0086194400090eb03ea192c30980150e9600240a380a3031e0edc0c3401b8c96184c00090eb0ca2171407240158002002421f8d59028e063c7298274802300d40098001002217140ca4011800600d402280130002002421f84c90086005400d8011004238dc649402182be3372008c00922c20004276818f08d2018401081a5001245840084021834a3de200dc0010012006c0108e5f01ba061c24884ea804300846a28c5b07f63572010c001001238dc004916100aa0046008806880374144015804f09d90056000843f0006011400a8e5f00320474010905100560f2c27640198032063c00d8c9d029e31fa00dc15302be319200cccc102a6337200ac001087e000c02283c9014600540c7808919b90056000843f0006002406e818709d613b4244848f20a2005403c88ab008e041c08c81210036078400c4045801227cc1958a72808710c40aa4035800600040048e971c4a142c091806309da29fc03481c300ae320200cc1d716a6165454d4013800600240228327001a280a001c00911ad00060018013115e000c000851511e900060008019006a007a00cc05f0003000c45a80010032000c489400180260fd4041800d010a05e4091835900010066320801f031a19040048feb0007012402184d50012000c00c859d0fdd006602184d5003e0794038806d0032014402184d50092000c00f81e50ebe339c0098e5f00de01a40048073010a0b041d740718006010c26a801f0092079400983c90a2a00241d78069013a))) (q (q (ReplayFast.packedGroup 4 0x3e00280290022004c00784d915ba137c5688449001a0c3c254800915d229a450e83ad004a16541688d5307260e541068c6316122ddc00b4011800a00a400680110b56011c477401f886e2c3200ec64b0009006e006802900d2291200cc029001a002488540178c62174c29e83ad0acd000600080048027402c002400f837e0012005c0190009001e2d580058076006c00e80091b820014015801b000e0264005805700720e7400d80890122189432e86cd079603cc0e982ec8017003c01580070132006c22684ff012200246e08005012610fc04a80af0026197403980770d9a015c01c800b07260f2c017857e8017007c005400f8036113400b800f073a002400d809f000f001c002401f80b6019c0428b6b0869002e01a8080800b002c00282c7003e171470585a922c5002e00d855d000b012401580210036142c00b839d0ee601942e590cd03f207fc002810f0546002402a800a8043007c04785dd0056017c011800900c20264016401f8036007600b80791b82007c00d801d00f1007e0048040803700ec00d818d00ad006e03880370c4a007c19e86550062197436687470df60b4c17185e7006601b400d806700b60bb40f68021011601cc2db8074806f01c401b8033803e4034396803b006200cc02e4037807609b401e803700d9) (ReplayFast.packedGroup 3 0x13c00740038002005c005800d1bbe03440014017800e005c2a986130039005e000800b0b96005a007c00f0ad1005e00d843f003e001200ac00d0007000c002400f81a6003a008c01b086e294454e831b002d000e0018015119610dc00840158052009a008c0290085003e01482cc800b00140078011002a0062007c00520160014006800b001e008418d8a510022292c2ca8db30b5628f425683ad004a354c1c98395041a318c5144021800a402c00285ab004612b423d802100122a541d680250b2a354c1c98395041a318c53a402380122a248c88004804300240058a9c801f001400580170b56003a00bc02915e5)) (q (ReplayFast.packedGroup 1 0x4006844500090036000800b001a0042003c00b0002003400380110009001e00b81f9000e002c000800e8007005c0fc8007001600040018015001f) (ReplayFast.packedGroup 0 0x90026000c003806b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24929 : (runProg 6 (evenMask 217) (s24929,get4 s24929 0) p24929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24929 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4330,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,Z5325,Z907,Z907⟩,⟨(R Z1950 u46 46),Z6876,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2925 u128 128)⟩,⟨⟨Z247,(R (R Z4670 u63 63) u127 127),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,(R Z7078 u80 80),Z2207,Z2207⟩,Z3388⟩,⟨⟨Z469,Z4874,Z469,Z469⟩,⟨Z1358,Z5744,Z1358,Z1358⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7614,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3708⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5197,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),Z6722,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2657,Z4023⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4382 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5368,Z969,Z969⟩,⟨(R u7 Z1990 7),Z6898,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z306 7),(R (R Z4732 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5511 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,(R Z7200 u80 80),Z2238,Z2238⟩,Z3470⟩,⟨⟨Z488,(R Z4933 u117 117),Z488,Z488⟩,⟨(R u28 Z1400 28),(R (R Z5773 u63 63) u127 127),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2461,Z7723,Z2461,Z2461⟩,Z3763⟩,⟨⟨Z687,(R Z5222 u93 93),Z687,Z687⟩,⟨(R u114 Z1757 114),Z6746,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2697,Z4082⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4464,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5400,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6942 u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3071⟩,⟨⟨(R u7 Z340 7),Z4790,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5605,Z1223,Z1223⟩,⟨(R u36 Z2256 36),Z7283,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3547⟩,⟨⟨(R Z540 u79 79),Z4955,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u62 Z1510 62),(R (R Z5846 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7801,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3831⟩,⟨⟨Z770,Z5263,Z770,Z770⟩,⟨(R u36 Z1822 36),(R Z6788 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u62 Z2787 62),Z4214⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4580,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5438,Z1082,Z1082⟩,⟨(R Z2159 u46 46),Z7041,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4828,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u93 93),Z5635,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2287,Z7503,Z2287,Z2287⟩,Z3611⟩,⟨⟨(R u28 Z560 28),Z4988,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5971 u80 80),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2620,Z7844,Z2620,Z2620⟩,Z3876⟩,⟨⟨(R u65 Z849 65),Z5304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1838 36),Z6854,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4344,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5338 u93 93),Z917,Z917⟩,⟨Z1962,Z6885,Z1962,Z1962⟩,(R u57 Z2938 57)⟩,⟨⟨Z269,Z4704,Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,Z7147,Z2220,Z2220⟩,Z3422⟩,⟨⟨Z476,Z4896,Z476,Z476⟩,⟨Z1384,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2390 126),Z7625,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3715⟩,⟨⟨(R Z625 u45 45),(R Z5204 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1698 65),Z6727,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2661,Z4038⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4416 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1002 84),(R (R Z5372 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z6911,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z316 7),Z4742,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5544 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,Z7229,Z2242,Z2242⟩,Z3495⟩,⟨⟨Z492,Z4937,Z492,Z492⟩,⟨(R u28 Z1407 28),Z5786,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7771,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3803⟩,⟨⟨(R Z703 u94 94),(R Z5233 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1770 36),Z6755,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u114 (R u84 Z2705 84) 114),Z4096⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5410,Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z6971,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4797,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),Z5612,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2260 36),(R Z7301 u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3564⟩,⟨⟨(R Z545 u79 79),Z4963,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1518 62),(R (R Z5852 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u114 Z2589 114),Z7813,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3854⟩,⟨⟨Z779,(R (R Z5267 u63 63) u127 127),Z779,Z779⟩,⟨(R u36 Z1826 36),Z6809,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u126 Z2813 126),Z4236⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4594,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1100,(R (R Z5442 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2173,Z7050,Z2173,Z2173⟩,Z3326⟩,⟨⟨(R u65 Z427 65),(R Z4834 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),(R (R Z5646 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2292 u100 100),Z7518,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3645⟩,⟨⟨(R u28 Z565 28),(R (R Z5011 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1611 28),Z6081,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2640,Z7851,Z2640,Z2640⟩,Z3881⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6858,Z1871,Z1871⟩,Z2884,(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4358,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5343,Z943,Z943⟩,⟨Z1972,Z6889,Z1972,Z1972⟩,(R u57 Z2948 57)⟩,⟨⟨Z291,(R Z4712 u117 117),Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2224,Z7158,Z2224,Z2224⟩,Z3430⟩,⟨⟨Z480,(R (R Z4902 u63 63) u127 127),Z480,Z480⟩,⟨(R Z1388 u92 92),Z5754,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2401,Z7641,Z2401,Z2401⟩,Z3750⟩,⟨⟨Z653,(R Z5208 u93 93),Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z6733 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2666,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4432,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1009 84),Z5379,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z2041 36),Z6923,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z321 71),Z4775,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2246,Z7264,Z2246,Z2246⟩,Z3503⟩,⟨⟨Z515,Z4942,Z515,Z515⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5800,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2491,Z7785,Z2491,Z2491⟩,Z3823⟩,⟨⟨(R u7 Z713 7),Z5238,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z6759,Z1805,Z1805⟩,Z2735,Z4112⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4542,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u93 93),(R (R Z5416 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2119 121),Z6983,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4808,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z5616 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2271,Z7393,Z2271,Z2271⟩,Z3585⟩,⟨⟨Z551,(R Z4969 u93 93),Z551,Z551⟩,⟨Z1554,(R (R Z5867 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R u114 Z2607 114) u122 122),Z7824,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3861⟩,⟨⟨Z784,Z5275,Z784,Z784⟩,⟨(R u36 Z1830 36),Z6820,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2825,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4610,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),Z5461,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u122 122),Z7062,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3353⟩,⟨⟨Z436,Z4850,Z436,Z436⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5650,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2336 109),Z7560,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3656⟩,⟨⟨Z576,Z5040,Z576,Z576⟩,⟨(R u28 Z1623 28),Z6585,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2645,Z3986⟩,⟨⟨(R u84 Z891 84),Z5314,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u109 Z1902 109),Z6864,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z2899 u64 64),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4366 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),Z5349,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),Z6894,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z295,Z4724,Z295,Z295⟩,⟨(R u71 Z1167 71),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2232,(R Z7193 u80 80),Z2232,Z2232⟩,Z3446⟩,⟨⟨Z484,(R Z4923 u93 93),Z484,Z484⟩,⟨(R Z1392 u92 92),Z5769,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u109 Z2428 109),Z7669,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3758⟩,⟨⟨Z664,Z5213,Z664,Z664⟩,⟨(R u114 Z1744 114),Z6741,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u36 Z2683 36),Z4062⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5385,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2070,(R Z6934 u80 80),Z2070,Z2070⟩,(R u121 Z3058 121)⟩,⟨⟨Z334,(R Z4785 u93 93),Z334,Z334⟩,⟨Z1217,Z5598,Z1217,Z1217⟩,⟨(R u36 Z2251 36),Z7273,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3519⟩,⟨⟨Z522,Z4950,Z522,Z522⟩,⟨Z1472,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1472,Z1472⟩,⟨(R (R Z2506 u80 80) u128 128),Z7793,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3827⟩,⟨⟨(R u7 Z720 7),Z5244,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u103 103),Z6772,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u62 Z2774 62),Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4556,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5432,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7012,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u62 Z3188 62)⟩,⟨⟨(R u1 Z389 1),(R Z4813 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5622,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2278,(R Z7457 u80 80),Z2278,Z2278⟩,Z3593⟩,⟨⟨Z555,Z4980,Z555,Z555⟩,⟨(R Z1579 u63 63),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7830,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),Z5295,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1834 36),Z6849,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2850 u63 63),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4619 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),Z5466,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u122 122),(R Z7070 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3382⟩,⟨⟨Z456,Z4866,Z456,Z456⟩,⟨Z1341,(R (R Z5716 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R u109 Z2346 109) u125 125),Z7603,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3672⟩,⟨⟨(R Z594 u80 80),(R (R Z5056 u63 63) u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6685,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2651,Z4000⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z5320,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1928,Z6868,Z1928,Z1928⟩,Z2910,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z908 114),(R (R Z5326 u63 63) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1951,Z6879,Z1951,Z1951⟩,(R Z2926 u128 128)⟩,⟨⟨Z265,(R (R Z4672 u63 63) u127 127),Z265,Z265⟩,⟨(R u7 Z1139 7),Z5474,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z7081 u80 80),Z2210,Z2210⟩,Z3390⟩,⟨⟨Z470,Z4887,Z470,Z470⟩,⟨Z1378,(R (R Z5746 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7615,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3710⟩,⟨⟨Z599,Z5199,Z599,Z599⟩,⟨(R u65 Z1692 65),Z6723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z4024⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4396 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R Z5369 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z6899,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z310 7),Z4735,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2239,Z7220,Z2239,Z2239⟩,Z3471⟩,⟨⟨Z489,Z4934,Z489,Z489⟩,⟨(R u28 Z1401 28),Z5780,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2463,Z7728,Z2463,Z2463⟩,Z3784⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5225 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u114 Z1758 114),Z6748,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u84 Z2699 84),Z4084⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4466 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u103 103),Z6950,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z342 7),Z4792,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5606,Z1224,Z1224⟩,⟨(R u36 Z2257 36),Z7284,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3548⟩,⟨⟨(R Z541 u79 79),Z4956,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1513 62),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7804,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3833⟩,⟨⟨Z771,(R Z5264 u117 117),Z771,Z771⟩,⟨(R u36 Z1823 36),(R Z6789 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u62 Z2792 62),Z4216⟩⟩,⟨⟨⟨Z141,Z4582,Z141,Z141⟩,⟨Z1088,(R Z5439 u117 117),Z1088,Z1088⟩,⟨Z2160,Z7046,Z2160,Z2160⟩,Z3318⟩,⟨⟨(R u65 Z421 65),Z4829,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5636,Z1288,Z1288⟩,⟨(R Z2289 u100 100),Z7508,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3613⟩,⟨⟨(R u28 Z562 28),Z4989,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6041 u80 80),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2623,Z7845,Z2623,Z2623⟩,Z3877⟩,⟨⟨(R u65 Z851 65),(R (R Z5306 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1839 36),Z6855,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R (R Z2876 u103 103) u127 127),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4350,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5339 u63 63) u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,(R Z6886 u80 80),Z1963,Z1963⟩,(R u57 Z2940 57)⟩,⟨⟨Z287,(R (R Z4706 u63 63) u127 127),Z287,Z287⟩,⟨(R u7 Z1146 7),Z5489,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2221,Z7153,Z2221,Z2221⟩,Z3425⟩,⟨⟨Z477,(R (R Z4897 u63 63) u127 127),Z477,Z477⟩,⟨Z1385,Z5750,Z1385,Z1385⟩,⟨(R u126 Z2391 126),Z7626,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716⟩,⟨⟨(R u109 Z632 109),Z5205,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1700 65),Z6729,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2662,Z4042⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1003 84),Z5373,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),Z6912,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z317 7),Z4748,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2243,Z7258,Z2243,Z2243⟩,Z3498⟩,⟨⟨Z493,(R Z4938 u93 93),Z493,Z493⟩,⟨(R u28 Z1410 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7777,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3805⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1771 36),Z6756,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u114 (R u84 Z2707 84) 114),Z4104⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R (R Z5411 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u121 Z2112 121),Z6973,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R Z4798 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,(R Z5613 u117 117),Z1228,Z1228⟩,⟨Z2261,(R Z7302 u80 80),Z2261,Z2261⟩,Z3566⟩,⟨⟨Z546,Z4964,Z546,Z546⟩,⟨(R u62 Z1519 62),(R Z5863 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u114 Z2598 114),Z7821,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3858⟩,⟨⟨Z780,Z5268,Z780,Z780⟩,⟨(R u36 Z1827 36),Z6811,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 (R u114 Z2815 114) 126),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4596,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1101,Z5455,Z1101,Z1101⟩,⟨Z2175,Z7056,Z2175,Z2175⟩,Z3335⟩,⟨⟨(R u65 Z428 65),Z4835,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),(R Z5647 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2293 u100 100),Z7520,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3649⟩,⟨⟨(R u28 Z566 28),Z5019,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1612 28),Z6083,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2642,Z3966⟩,⟨⟨Z859,Z5310,Z859,Z859⟩,⟨(R Z1893 u45 45),Z6859,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2885,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4360,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z945 84),Z5345,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1973,Z6890,Z1973,Z1973⟩,(R u121 Z2955 121)⟩,⟨⟨Z292,(R Z4716 u117 117),Z292,Z292⟩,⟨(R u71 Z1161 71),Z5500,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2225,Z7163,Z2225,Z2225⟩,Z3437⟩,⟨⟨Z481,(R (R Z4903 u63 63) u127 127),Z481,Z481⟩,⟨(R Z1389 u92 92),Z5758,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2406,Z7655,Z2406,Z2406⟩,Z3753⟩,⟨⟨Z654,Z5209,Z654,Z654⟩,⟨Z1712,Z6734,Z1712,Z1712⟩,Z2671,Z4056⟩⟩,⟨⟨⟨Z35,Z4436,Z35,Z35⟩,⟨(R u84 Z1012 84),Z5380,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z2042 36),Z6926,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z325 71),Z4782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1212,Z1212⟩,⟨(R u36 Z2247 36),Z7265,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3505⟩,⟨⟨Z517,Z4945,Z517,Z517⟩,⟨Z1461,(R (R Z5801 u63 63) u127 127),Z1461,Z1461⟩,⟨(R (R Z2503 u80 80) u128 128),Z7787,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3824⟩,⟨⟨(R u7 Z714 7),Z5240,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6760,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2740,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4544,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5417 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6988,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z370 71),Z4810,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),Z5618,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2272,(R Z7399 u80 80),Z2272,Z2272⟩,Z3586⟩,⟨⟨(R u28 Z552 28),(R (R Z4975 u93 93) u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1574,(R (R Z5868 u63 63) u127 127),Z1574,Z1574⟩,⟨(R (R u114 Z2608 114) u122 122),Z7825,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3862⟩,⟨⟨Z811,(R (R Z5276 u63 63) u127 127),Z811,Z811⟩,⟨(R u36 Z1831 36),Z6822,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2826,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4614,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),Z5462,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u122 122),Z7063,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3355⟩,⟨⟨Z440,Z4857,Z440,Z440⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5651 u63 63) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7569,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3658⟩,⟨⟨Z581,Z5048,Z581,Z581⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6597,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,Z2646,Z3988⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5316,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6865,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,(R Z2900 u64 64),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4368 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z5350,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),Z6895,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z296,(R (R Z4726 u63 63) u127 127),Z296,Z296⟩,⟨(R u71 Z1169 71),Z5506,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,(R Z7194 u80 80),Z2233,Z2233⟩,Z3451⟩,⟨⟨Z485,Z4924,Z485,Z485⟩,⟨(R u28 Z1395 28),(R Z5770 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7671,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3759⟩,⟨⟨Z666,Z5219,Z666,Z666⟩,⟨(R u114 Z1746 114),Z6743,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u114 Z2693 114),Z4064⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),Z5387,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2072,(R Z6937 u80 80),Z2072,Z2072⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z336 7),Z4786,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5599,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2252,Z7274,Z2252,Z2252⟩,Z3531⟩,⟨⟨Z523,(R (R Z4951 u63 63) u127 127),Z523,Z523⟩,⟨(R u62 Z1504 62),Z5814,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2507,Z7796,Z2507,Z2507⟩,Z3828⟩,⟨⟨(R u7 Z722 7),Z5245,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1819 36),(R Z6784 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 Z2780 62),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4562,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5433,Z1076,Z1076⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7027,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u1 Z392 1),(R Z4824 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5623,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,(R Z7460 u80 80),Z2280,Z2280⟩,Z3606⟩,⟨⟨(R u28 Z556 28),Z4981,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1584,(R (R Z5872 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2613,Z7832,Z2613,Z2613⟩,Z3873⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1835 36),Z6850,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2858,Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5468,Z1129,Z1129⟩,⟨Z2189,(R Z7073 u80 80),Z2189,Z2189⟩,Z3384⟩,⟨⟨Z459,(R (R Z4867 u63 63) u127 127),Z459,Z459⟩,⟨(R u28 Z1346 28),Z5722,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7604,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3675⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5193,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6695,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2652,Z4010⟩,⟨⟨(R u84 Z904 84),Z5322,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,Z6869,Z1931,Z1931⟩,Z2911,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4334,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z909 114),(R Z5327 u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1957,Z6881,Z1957,Z1957⟩,(R Z2929 u128 128)⟩,⟨⟨Z267,(R Z4696 u117 117),Z267,Z267⟩,⟨(R u7 Z1141 7),Z5476,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z7145,Z2213,Z2213⟩,Z3413⟩,⟨⟨Z472,(R (R Z4888 u63 63) u127 127),Z472,Z472⟩,⟨Z1379,(R Z5747 u117 117),Z1379,Z1379⟩,⟨(R u126 Z2386 126),Z7622,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3712⟩,⟨⟨Z620,Z5201,Z620,Z620⟩,⟨(R u65 Z1694 65),Z6725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,Z4030⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4410 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),Z5370,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z314 7),Z4738,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5519 u93 93),Z1182,Z1182⟩,⟨Z2240,Z7223,Z2240,Z2240⟩,Z3472⟩,⟨⟨Z490,Z4935,Z490,Z490⟩,⟨(R u28 Z1404 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2472,Z7729,Z2472,Z2472⟩,Z3789⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5231 u93 93) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),(R Z6749 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u84 Z2701 84),Z4086⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4468 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z5402 u63 63) u127 127),Z1025,Z1025⟩,⟨(R (R Z2081 u100 100) u103 103),Z6955,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4794,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),Z5608,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2258,(R Z7295 u80 80),Z2258,Z2258⟩,Z3550⟩,⟨⟨Z543,Z4957,Z543,Z543⟩,⟨(R u62 Z1515 62),Z5850,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2547 121),Z7808,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩,⟨⟨Z774,Z5265,Z774,Z774⟩,⟨(R u36 Z1824 36),(R Z6791 u80 80),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 (R u114 Z2809 114) 126),Z4218⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4584,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1090,Z5440,Z1090,Z1090⟩,⟨(R Z2162 u46 46),Z7048,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),Z4831,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),(R (R Z5637 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2290 u100 100),Z7510,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3620⟩,⟨⟨(R u28 Z563 28),(R (R Z4990 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z6043 u80 80),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2632,Z7847,Z2632,Z2632⟩,Z3878⟩,⟨⟨(R u65 Z853 65),(R Z5307 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1841 36),Z6856,(R u36 Z1841 36),(R u36 Z1841 36)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5341,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1966,Z6887,Z1966,Z1966⟩,(R u57 Z2943 57)⟩,⟨⟨Z289,(R (R Z4707 u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1148 7),Z5491,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,Z7154,Z2222,Z2222⟩,Z3427⟩,⟨⟨Z478,(R Z4899 u117 117),Z478,Z478⟩,⟨Z1386,(R (R Z5751 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u126 Z2393 126),Z7634,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3718⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5206,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1701 65),Z6731,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2663,Z4044⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1006 84),Z5375,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2030,Z6913,Z2030,Z2030⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z318 71),Z4749,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2244 36),Z7261,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3500⟩,⟨⟨Z503,Z4939,Z503,Z503⟩,⟨(R u28 Z1413 28),(R (R Z5788 u63 63) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7778,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3806⟩,⟨⟨(R u7 Z707 7),Z5236,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1773 36),Z6757,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u84 Z2710 84),(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4538 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1044,Z1044⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6978,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4800,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,Z5614,Z1232,Z1232⟩,⟨(R u36 Z2262 36),(R Z7303 u80 80),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3570⟩,⟨⟨Z547,(R (R Z4965 u63 63) u127 127),Z547,Z547⟩,⟨(R u62 Z1520 62),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u114 Z2602 114),Z7822,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3859⟩,⟨⟨Z782,Z5270,Z782,Z782⟩,⟨(R u36 Z1828 36),Z6812,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u126 (R u114 Z2816 114) 126),Z4244⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4604,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1102,Z5457,Z1102,Z1102⟩,⟨Z2177,Z7059,Z2177,Z2177⟩,Z3337⟩,⟨⟨(R u65 Z430 65),Z4836,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R Z5648 u117 117),Z1313,Z1313⟩,⟨(R Z2294 u100 100),Z7534,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3651⟩,⟨⟨Z568,(R (R Z5020 u63 63) u127 127),Z568,Z568⟩,⟨Z1614,Z6143,Z1614,Z1614⟩,Z2643,Z3974⟩,⟨⟨Z864,(R (R Z5311 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1895 u45 45),Z6861,(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2888,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),Z5347,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1974,Z6892,Z1974,Z1974⟩,(R u121 Z2956 121)⟩,⟨⟨Z293,(R (R (R Z4720 u63 63) u117 117) u127 127),Z293,Z293⟩,⟨(R u71 Z1163 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,Z7166,Z2226,Z2226⟩,Z3443⟩,⟨⟨Z482,Z4921,Z482,Z482⟩,⟨(R Z1390 u92 92),Z5759,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2423 u45 45),Z7658,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3754⟩,⟨⟨Z657,Z5211,Z657,Z657⟩,⟨(R u36 Z1723 36),Z6736,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u36 Z2672 36),Z4058⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1015 84),(R (R Z5381 u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2044,Z6927,Z2044,Z2044⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4783 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2248,Z7266,Z2248,Z2248⟩,Z3506⟩,⟨⟨Z518,Z4947,Z518,Z518⟩,⟨Z1469,Z5808,Z1469,Z1469⟩,⟨(R (R Z2504 u80 80) u128 128),Z7789,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3825⟩,⟨⟨(R u7 Z716 7),Z5242,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6762,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2741,Z4192⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4552 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5418 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6990,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z386 u80 80),Z4811,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1248 57),Z5620,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,(R Z7440 u80 80),Z2274,Z2274⟩,Z3589⟩,⟨⟨Z553,(R Z4977 u93 93),Z553,Z553⟩,⟨(R Z1576 u63 63),(R Z5869 u117 117),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7826,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3863⟩,⟨⟨(R u1 Z814 1),Z5282,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1832 36),Z6830,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2837,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4616,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2186 u122 122),Z7064,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3357⟩,⟨⟨Z452,(R (R Z4858 u63 63) u127 127),Z452,Z452⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5652 u63 63) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7598,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3663⟩,⟨⟨Z587,(R (R Z5050 u63 63) u127 127),Z587,Z587⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6675,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2647,Z3990⟩,⟨⟨(R u114 Z899 114),Z5317,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1924,Z6866,Z1924,Z1924⟩,(R Z2902 u64 64),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4372 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5351 u63 63) u127 127),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6896,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z297,(R (R Z4728 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1171 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,(R Z7197 u80 80),Z2236,Z2236⟩,Z3456⟩,⟨⟨Z486,Z4928,Z486,Z486⟩,⟨(R u28 Z1397 28),Z5771,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2454,Z7683,Z2454,Z2454⟩,Z3760⟩,⟨⟨(R Z677 u46 46),Z5220,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u114 Z1755 114),Z6744,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u114 Z2694 114),(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4456 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5389 u63 63) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2076,(R Z6940 u80 80),Z2076,Z2076⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z337 7),Z4788,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5603,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u36 Z2253 36),Z7275,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3545⟩,⟨⟨Z529,(R Z4952 u93 93),Z529,Z529⟩,⟨(R u62 Z1507 62),(R (R Z5815 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2518 57),Z7798,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3829⟩,⟨⟨(R u7 Z723 7),(R (R Z5246 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1820 36),(R Z6785 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u62 Z2781 62),Z4201⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4564,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5434,Z1077,Z1077⟩,⟨Z2136,Z7032,Z2136,Z2136⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5624 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,(R Z7479 u80 80),Z2281,Z2281⟩,Z3609⟩,⟨⟨Z557,Z4984,Z557,Z557⟩,⟨(R (R Z1600 u79 79) u93 93),Z5959,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2616,Z7833,Z2616,Z2616⟩,Z3874⟩,⟨⟨(R u65 Z845 65),(R (R Z5297 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1836 36),Z6851,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4666,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5470,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,(R Z7076 u80 80),Z2194,Z2194⟩,Z3385⟩,⟨⟨Z462,Z4869,Z462,Z462⟩,⟨(R u28 Z1347 28),Z5736,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7612,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3677⟩,⟨⟨(R Z596 u92 92),(R Z5194 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2655,Z4014⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z5323 u117 117),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1937,Z6874,Z1937,Z1937⟩,Z2920,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4342,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z910 114),(R Z5337 u93 93),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1961,Z6884,Z1961,Z1961⟩,(R Z2930 u128 128)⟩,⟨⟨Z268,Z4700,Z268,Z268⟩,⟨(R u7 Z1143 7),Z5478,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2219,Z7146,Z2219,Z2219⟩,Z3415⟩,⟨⟨Z473,Z4895,Z473,Z473⟩,⟨Z1381,(R Z5748 u117 117),Z1381,Z1381⟩,⟨(R u126 Z2388 126),Z7624,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3713⟩,⟨⟨(R Z621 u45 45),Z5203,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1695 65),Z6726,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2660,Z4032⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4412 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1000 84),Z5371,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1995 7),Z6909,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018⟩,⟨⟨(R u7 Z315 7),Z4740,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,(R Z5542 u93 93),Z1197,Z1197⟩,⟨Z2241,Z7225,Z2241,Z2241⟩,Z3473⟩,⟨⟨Z491,(R (R Z4936 u63 63) u127 127),Z491,Z491⟩,⟨(R u28 Z1406 28),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7769,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5232 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1765,Z6751,Z1765,Z1765⟩,(R u114 Z2703 114),Z4088⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z5409,Z1032,Z1032⟩,⟨Z2083,Z6957,Z2083,Z2083⟩,Z3105⟩,⟨⟨(R u7 Z344 7),Z4796,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),Z5610,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u36 Z2259 36),(R Z7298 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3563⟩,⟨⟨(R Z544 u79 79),Z4961,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1516 62),(R (R Z5851 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2548 121),Z7810,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3839⟩,⟨⟨Z777,Z5266,Z777,Z777⟩,⟨(R u36 Z1825 36),Z6806,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2812 126),Z4228⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4586 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1098,Z5441,Z1098,Z1098⟩,⟨Z2164,Z7049,Z2164,Z2164⟩,Z3322⟩,⟨⟨(R u65 Z424 65),Z4833,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1299 28),Z5645,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2291,Z7513,Z2291,Z2291⟩,Z3642⟩,⟨⟨Z564,Z5010,Z564,Z564⟩,⟨Z1606,Z6075,Z1606,Z1606⟩,⟨Z2634,Z7848,Z2634,Z2634⟩,Z3879⟩,⟨⟨(R u65 Z854 65),(R Z5308 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1844 36),Z6857,(R u36 Z1844 36),(R u36 Z1844 36)⟩,Z2878,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4356 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5342,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1971,Z6888,Z1971,Z1971⟩,(R u57 Z2947 57)⟩,⟨⟨Z290,(R (R Z4708 u63 63) u127 127),Z290,Z290⟩,⟨(R u7 Z1149 7),Z5492,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2223,Z7156,Z2223,Z2223⟩,Z3428⟩,⟨⟨Z479,Z4901,Z479,Z479⟩,⟨Z1387,(R (R Z5752 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u126 Z2394 126),Z7639,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3719⟩,⟨⟨Z652,(R (R Z5207 u63 63) u127 127),Z652,Z652⟩,⟨(R u65 Z1703 65),Z6732,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2664,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4428,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),Z5377,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2038,Z6920,Z2038,Z2038⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4750 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1208 u20 20),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2245,Z7263,Z2245,Z2245⟩,Z3501⟩,⟨⟨Z514,Z4941,Z514,Z514⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5799,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2485,Z7780,Z2485,Z2485⟩,Z3822⟩,⟨⟨(R u7 Z710 7),Z5237,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,Z6758,Z1791,Z1791⟩,Z2729,Z4110⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4540 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5415,Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6980,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4806,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5615,Z1235,Z1235⟩,⟨Z2269,Z7369,Z2269,Z2269⟩,Z3583⟩,⟨⟨(R u28 Z549 28),(R Z4966 u93 93),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1553,Z5866,Z1553,Z1553⟩,⟨(R u114 Z2605 114),Z7823,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3860⟩,⟨⟨Z783,Z5274,Z783,Z783⟩,⟨(R u36 Z1829 36),Z6817,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u126 Z2818 126),Z4248⟩⟩,⟨⟨⟨Z194,(R Z4608 u117 117),Z194,Z194⟩,⟨Z1118,Z5459,Z1118,Z1118⟩,⟨Z2180,Z7061,Z2180,Z2180⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R (R Z4837 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1322,Z1322⟩,⟨(R u109 Z2334 109),Z7557,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3653⟩,⟨⟨Z574,Z5026,Z574,Z574⟩,⟨(R u28 Z1617 28),Z6151,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2644,Z3976⟩,⟨⟨(R (R Z890 u20 20) u50 50),(R (R Z5312 u63 63) u127 127),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1897 u45 45),Z6863,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2897,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),(R Z5348 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1975,Z6893,Z1975,Z1975⟩,(R u121 Z2957 121)⟩,⟨⟨Z294,Z4722,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5503 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2230,Z7168,Z2230,Z2230⟩,Z3445⟩,⟨⟨Z483,Z4922,Z483,Z483⟩,⟨(R Z1391 u92 92),(R (R Z5760 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2426 u63 63),Z7659,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3756⟩,⟨⟨Z663,Z5212,Z663,Z663⟩,⟨Z1743,Z6740,Z1743,Z1743⟩,(R u36 Z2674 36),Z4060⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5383,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u36 Z2047 36),Z6928,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4784,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u84 Z1215 84),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2250 36),Z7267,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3517⟩,⟨⟨Z519,Z4949,Z519,Z519⟩,⟨Z1470,(R (R Z5810 u63 63) u127 127),Z1470,Z1470⟩,⟨(R (R Z2505 u80 80) u128 128),Z7790,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3826⟩,⟨⟨(R u7 Z719 7),(R Z5243 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6770,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,Z2772,Z4194⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4554,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5429 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z7004,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z3183 62)⟩,⟨⟨Z387,(R (R Z4812 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z5621 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2275,(R Z7456 u80 80),Z2275,Z2275⟩,Z3591⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1578 u63 63),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7828,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R Z5294 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),Z6848,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2848,Z4256⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4618 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),Z5464,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u122 122),Z7067,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3373⟩,⟨⟨Z453,Z4861,Z453,Z453⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5714,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7601,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3670⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6683,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2649,Z3998⟩,⟨⟨(R u84 Z901 84),Z5318,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,Z6867,Z1925,Z1925⟩,(R Z2904 u64 64),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4380 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5364,Z961,Z961⟩,⟨(R u7 Z1987 7),Z6897,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z298,(R (R Z4730 u63 63) u127 127),Z298,Z298⟩,⟨(R u71 Z1172 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2237,(R Z7198 u80 80),Z2237,Z2237⟩,Z3469⟩,⟨⟨Z487,Z4932,Z487,Z487⟩,⟨(R u28 Z1398 28),Z5772,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2459,Z7701,Z2459,Z2459⟩,Z3762⟩,⟨⟨(R Z678 u46 46),(R (R Z5221 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1756,Z6745,Z1756,Z1756⟩,(R u114 (R u84 Z2696 84) 114),Z4072⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5398,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6941 u80 80),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z339 7),Z4789,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R Z5604 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2254,Z7278,Z2254,Z2254⟩,Z3546⟩,⟨⟨Z535,Z4953,Z535,Z535⟩,⟨(R u62 Z1509 62),(R (R Z5816 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7799,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3830⟩,⟨⟨(R u7 Z725 7),Z5258,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1821 36),(R Z6786 u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u62 Z2786 62),Z4204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4578,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5436,Z1079,Z1079⟩,⟨(R Z2157 u46 46),(R Z7038 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z415 65),Z4827,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5634 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2284,(R Z7484 u80 80),Z2284,Z2284⟩,Z3610⟩,⟨⟨(R u28 Z558 28),(R Z4987 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5963,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2619,Z7838,Z2619,Z2619⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R Z5303 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1837 36),Z6852,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z2874 u103 103) u117 117),Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4668,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5471,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R Z7077 u80 80),Z2198,Z2198⟩,Z3386⟩,⟨⟨Z467,Z4873,Z467,Z467⟩,⟨(R u28 Z1349 28),(R Z5743 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7613,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3707⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5195,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),Z6714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,Z4021⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z5324,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1949 u46 46),Z6875,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2923,Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24929 ok24929)
