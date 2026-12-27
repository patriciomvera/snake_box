import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s33364 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 864776896133988380) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1117012562409111628) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 6494001592850987663380) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 109960357789828) (lf 837755301926486044) (lf 109960357789828) (lf 109960357789828)) (node (lf 10994466657705893576714) (lf 981894675969933352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502125765) (lf 5682263782215928414216) (lf 119310502125765) (lf 119310502125765)) (node (lf 135255098540210) (lf 7453223280784909303834) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027071633) (lf 1144008871808172043) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 1144008871808516140) (lf 11879702701) (lf 11879702701)) (node (lf 1712329) (lf 828753600028393480) (lf 1712329) (lf 1712329)) (node (lf 3195149) (lf 101166881767472) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 9328836684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325099) (lf 981886979388653626) (lf 12819325099) (lf 12819325099)) (node (lf 12913288357382309134366) (lf 828744804203675660) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3424565))) (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 6778298403) (lf 981870486714236956) (lf 6778298403) (lf 6778298403)) (node (lf 15369543875) (lf 1144040757645852758) (lf 15369543875) (lf 15369543875)) (node (lf 15973761226) (lf 7674755343157132083220) (lf 15973761226) (lf 15973761226))) (node (node (lf 81000834017446539126980612) (lf 1035913683047514123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1035947767908483112) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 5903633718300100444168) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114783927) (lf 891813892027105312) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 102263910137914) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 9150422830154240180278) (lf 12550824099) (lf 12550824099)) (node (lf 14094467220) (lf 909828288926007304) (lf 14094467220) (lf 14094467220)) (node (lf 3326231) (lf 7674737355146901635140) (lf 3326231) (lf 3326231))) (node (node (lf 10478164980977407000588) (lf 139646433148939) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244535) (lf 8043681241621995257920) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060287901856) (lf 8781388846397831544844) (lf 122060287901856) (lf 122060287901856)) (lf 3244351))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642884) (lf 837764092583575592) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486189767) (lf 738667312957390860) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958095) (lf 7969732112650693017622) (lf 1958095) (lf 1958095))) (node (node (lf 1302673) (lf 9328754728) (lf 1302673) (lf 1302673)) (node (lf 11611185293) (lf 7084387488397454164012) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939107644646129676) (lf 6125012661583527231496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007709) (lf 7969741127546529169444) (lf 1007709) (lf 1007709))) (node (node (lf 819742003734659206) (lf 105558888153099) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 1035927976699068470) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901719) (lf 7969885227341442498568) (lf 8120901719) (lf 8120901719)) (lf 3244321)) (node (node (lf 4228128799) (lf 774704900767809564) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866543) (lf 9150566950839874437184) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 6124994653782087483412) (lf 57731139018789) (lf 57731139018789)) (lf 3211591))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1144014369366392872) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 101166479269930) (lf 48933166964745) (lf 48933166964745)) (node (lf 15973613744) (lf 7674728322658879438870) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 864785690750451723) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 900814489246040108) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 7305631303900850290696) (lf 16040730831) (lf 16040730831)) (node (lf 1148553160883421374) (lf 7969786164642314584102) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1261056276323024904) (lf 109960491614280) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 9076626847213796245654) (lf 8043645209526441345082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 5903624713299868942348) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 14966579351) (lf 8412490002516081475612) (lf 14966579351) (lf 14966579351)) (node (lf 12953575601) (lf 1144024264971305032) (lf 12953575601) (lf 12953575601)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)))) (node (node (node (node (lf 548871) (lf 3244383) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 900805692481929244) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1144039658134208588) (lf 14161600707) (lf 14161600707)) (node (lf 57731273269289) (lf 7674611227969055965204) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 106507) (lf 900805692213133323) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 1144024264971190312) (lf 12550774955) (lf 12550774955)) (node (lf 119310502125705) (lf 6272559592575707807752) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147479) (lf 101165405372442) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 900819990092513334) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 9371927868729675431980) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 747672311913824264) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 107764488405060) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 125353654517836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 1144016568389910586) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587343) (lf 7010456379322219577356) (lf 17114587343) (lf 17114587343)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 6778331173) (lf 1144000075715493916) (lf 6778331173) (lf 6778331173)) (node (lf 15369543813) (lf 9371972930014716657754) (lf 15369543813) (lf 15369543813)) (node (lf 130857051963562) (lf 972858890352525332) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 774704907479523466) (lf 1116978477548142603) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11068262641749675245580) (lf 1117018059967332392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175256455500754599946) (lf 6493929528659879837704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1693419988264484952) (lf 7674728328156437577760) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 237589) (lf 981886982677020730) (lf 237589) (lf 237589)) (node (lf 169328146415636) (lf 8043645207327418089526) (lf 169328146415636) (lf 169328146415636)) (node (lf 48934106488855) (lf 101164197412872) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 8191291225207982391364) (lf 3244315) (lf 3244315))) (node (node (lf 10805813403) (lf 1117012563684425818) (lf 10805813403) (lf 10805813403)) (node (lf 69823350956063) (lf 9371846814931498893376) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806339) (lf 747674510937079820) (lf 6778806339) (lf 6778806339)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 981879282806915112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 855760903269236748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911023) (lf 828753600967917590) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 126452897726504) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8412553061706957799468) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 7305604282303086018568) (lf 5436465223) (lf 5436465223)) (node (lf 69826438225983) (lf 7969786163542802956324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003734659206) (lf 1026926277485690944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 1035927976699150390) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 7969903241739952013320) (lf 16711885001) (lf 16711885001)) (lf 3195173)) (node (node (lf 6375596059) (lf 900805692213231644) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 9150620994035402981440) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134568224772871192612) (lf 7010438369321756573716) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342663))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 1026922976333217832) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 5460866824533992112136) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 7674737329858134196246) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 94567060389932) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 9150485875051465343020) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 720650714149552136) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 891813892429758502) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 981894679258415176) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886417590) (lf 900822185156345914) (lf 12886417590) (lf 12886417590)) (node (lf 120410617757850) (lf 6493920523659648335884) (lf 120410617757850) (lf 120410617757850)) (lf 3375405)) (node (node (lf 35736342749213) (lf 819740899860201500) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 9371927884122838220872) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 693635713455046676) (lf 127008828350631) (lf 127008828350631)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1026940568519524438) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 101165002719252) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155211) (lf 85767678558219) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 126450682921000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972891882211819716) (lf 7231790284410349322248) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523800631) (lf 7969732118148251156512) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 10403094675) (lf 10403094675)) (node (lf 450611) (lf 9150620983040286703660) (lf 450611) (lf 450611)) (node (lf 1728659) (lf 8191120055436793167880) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 1071965575314260038) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521691) (lf 119855827861590) (lf 51129505521691) (lf 51129505521691)) (node (lf 1581243) (lf 8486529196882861523002) (lf 1581243) (lf 1581243)) (node (lf 1144036915530023070) (lf 7010483400919983849484) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 9371927859933582409756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 9150621013826612281444) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 7969687076654419230742) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 94567328481320) (lf 385035) (lf 385035)) (node (lf 11068532859376786243596) (lf 1144050653250650152) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712122584) (lf 7969885240535582031904) (lf 16712122584) (lf 16712122584))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 900819986804178998) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 8191210127429340741640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375389) (lf 8191291226307494019142) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 1117018059967332363) (lf 88521223348365) (lf 88521223348365)) (node (lf 96114251527134608588390430) (lf 1116998268757835840) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 101164465848332) (lf 15369789635) (lf 15369789635)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1144008871808172072) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 101165002874900) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 891813891356016662) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 136347495235595) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 7379562415175108132908) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8191047997842755108872) (lf 6375989323) (lf 6375989323)) (node (lf 14093884496544365527102) (lf 101166076461092) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214780937) (lf 1116998269764829248) (lf 2214780937) (lf 2214780937)) (node (lf 100617327796375) (lf 8486529194683838267446) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 8191291192222633558024) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 10805829787) (lf 1026906483658653724) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588483047582) (lf 1026930672914759752) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 125909249589412) (lf 7969669061156398088212) (lf 125909249589412) (lf 125909249589412)) (lf 3457353))) (node (node (node (lf 4899020805) (lf 126452897726475) (lf 4899020805) (lf 4899020805)) (node (lf 57727649128457) (lf 105558217064488) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333810761) (lf 6051162634893771505672) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 7969930271034297679894) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 981879282806915083) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1026915279751970860) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 7231862342004387381256) (lf 44535523156041) (lf 44535523156041)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 1117002667811340360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 8486403096093294919738) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 7305577262904345001996) (lf 6241755165) (lf 6241755165)) (lf 3522861)) (node (node (lf 10805829789) (lf 7379535384781250838556) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 9150620998433449492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 7010483405318030360596) (lf 135805189808295) (lf 135805189808295)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 981870486714155036) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 1035953265466703958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040878283) (lf 7674737328758622568468) (lf 16040878283) (lf 16040878283))) (node (node (lf 1155085) (lf 1026906483658555399) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 126450683002920) (lf 59926672416811) (lf 59926672416811)) (node (lf 972891882211819656) (lf 7969660047360073564168) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114800375) (lf 828753601639006240) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 900822189115768890) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 837769591349788726) (lf 3959873587) (lf 3959873587)) (node (lf 14564237461) (lf 7969786148149640167432) (lf 14564237461) (lf 14564237461)) (node (lf 3211543) (lf 122058139566174) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521677) (lf 126452897726550) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581213) (lf 9371981919621785370682) (lf 1581213) (lf 1581213)) (node (lf 14564335777) (lf 828752500785184780) (lf 14564335777) (lf 14564335777)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 9150620974244193681436) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821732469624815622) (lf 101164197568520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503584176538181550126) (lf 7969714098252183502870) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647215) (lf 102263909990440) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 819749695953223724) (lf 11611234469) (lf 11611234469)) (node (lf 44535388872717) (lf 8191029983444245594120) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040507) (lf 6494001601647080685604) (lf 1040507) (lf 1040507))) (node (node (lf 5838725143) (lf 1144016569262653498) (lf 5838725143) (lf 5838725143)) (node (lf 11437512784544503578646) (lf 9150485880549023481910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038389123694614) (lf 8191237149027105013768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490077) (lf 999907975907491910) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 1117019160754192486) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117047) (lf 1035933474257289280) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007331) (lf 999876090070286348) (lf 15504007331) (lf 15504007331)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 100060658843688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 855775196920397862) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040730801) (lf 7305766419586253045782) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600842271574581133446) (lf 819749693805658123) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 6493974564656153624584) (lf 7449862223) (lf 7449862223)) (node (lf 140204243271902) (lf 7674737337554715590692) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5972959253) (lf 1144019866924613643) (lf 5972959253) (lf 5972959253)) (node (lf 135801968320663) (lf 9372062982216054931510) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 999873891047030792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375401)) (node (node (lf 10671579287) (lf 7379472334386467536924) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 981894675970048072) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 6125012668180596998164) (lf 61029942616103) (lf 61029942616103)) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 774704907143184412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1035933474257109032) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 7969624018563054534664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2023603) (lf 6125039693076896153626) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 1035922479140667403) (lf 10805715081) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 981879282807259180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1513254010252492816) (lf 8191093033839028895752) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227913) (lf 855775195645329446) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 1144024264971190283) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751532957909034) (lf 981886979388571706) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 8191020978444014092300) (lf 69825364418639) (lf 69825364418639)) (lf 3260721)) (node (node (lf 12953329809) (lf 8412553052910864777244) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 126450683002956) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 6125057704176870785044) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8043645193033766928412) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1144034160575987788) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 828753600833699860) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 109960827576454) (lf 864776894657298443) (lf 109960827576454) (lf 109960827576454)) (node (lf 10994520702000933650442) (lf 1026930672914726952) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514274869385) (lf 5903624711100845686792) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 837769590141796363) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 8412697176895033917484) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 7305658325498614562824) (lf 14027399313) (lf 14027399313)) (node (lf 3244301) (lf 891809490222497840) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 119852807847947) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325083) (lf 1026922976333447226) (lf 12819325083) (lf 12819325083)) (node (lf 105785658223678075989245982) (lf 7969669056758351577100) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3473717))) (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 3020234789) (lf 1026906483659030556) (lf 3020234789) (lf 3020234789)) (node (lf 15369576645) (lf 1144050653250650198) (lf 15369576645) (lf 15369576645)) (node (lf 15973761194) (lf 8191264177221939052564) (lf 15973761194) (lf 15973761194))) (node (node (lf 6346382602072256233604) (lf 1035913685531148316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 1117012562409111592) (lf 59926672416805) (lf 59926672416805)) (node (lf 99739700883462732043010058) (lf 6051207670890045292552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 972878685319921696) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 102260353220619) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 7379562420672666271798) (lf 12550824083) (lf 12550824083)) (node (lf 14497120404) (lf 936849886690279432) (lf 14497120404) (lf 14497120404)) (node (lf 3490073) (lf 7969885260326791331908) (lf 3490073) (lf 3490073))) (node (node (lf 10478164982626875768844) (lf 1026940568519524363) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823350956091) (lf 8412616123096857378880) (lf 69823350956091) (lf 69823350956091)) (node (lf 14497218720) (lf 6494001588452941152268) (lf 14497218720) (lf 14497218720)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 30239321546787) (lf 864785690750451752) (lf 30239321546787) (lf 30239321546787)) (node (lf 127007486173379) (lf 747674512212148236) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958063) (lf 8191093041535610290198) (lf 1958063) (lf 1958063))) (node (node (lf 1433745) (lf 9060401192) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 7379535393577343860780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114897932) (lf 6272586614173472079880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893021) (lf 747687705076613156) (lf 893021) (lf 893021))) (node (node (lf 86871553228934) (lf 105562445103168) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015777091751) (lf 1116992771199696950) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 8191246156226359771144) (lf 8120901705) (lf 8120901705)) (lf 3277089)) (node (node (lf 6375612447) (lf 819740897712603164) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866527) (lf 8486529200181396406336) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134568226422340206660) (lf 6272568606372032331796) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3227975))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 864793387331960872) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 104465953677374) (lf 57729259986953) (lf 57729259986953)) (node (lf 1704112) (lf 7969876227838769135638) (lf 1704112) (lf 1704112))) (node (node (lf 5435957261) (lf 900814492534374444) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 8043681230626878980140) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 7674566185375712411656) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 792724800862027814) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323008520) (lf 981894675969933319) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 9076653869361651826838) (lf 8412580091001303466042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 6051198665889813790732) (lf 122060489244874) (lf 122060489244874)) (lf 3260715)) (node (node (lf 14966841503) (lf 8486276978811053899804) (lf 14966841503) (lf 14966841503)) (node (lf 12953575585) (lf 8412697192288196706376) (lf 12953575585) (lf 12953575585)) (node (lf 108203214782563847118798918) (lf 7674539170375017906196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 900805693153017884) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1117019159478976588) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 8191147083631627206676) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 221195) (lf 900805696709787676) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 5771984936) (lf 11745452195) (lf 11745452195)) (node (lf 114912455598217) (lf 6493920521460625080328) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147447) (lf 7969885237237047148570) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 900819990360948790) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 8486529189186280128556) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 828755799051681800) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 936857586492899398) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 126450682920971) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 8412697184591615311930) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587295) (lf 7969687071156861091852) (lf 17114587295) (lf 17114587295)) (lf 3408183))) (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 8412697168098940895260) (lf 6778363941) (lf 6778363941)) (node (lf 1026930679425286276) (lf 9150621008329054142554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 999880488116797460) (lf 7315693645) (lf 7315693645))) (node (node (lf 774704907278172292) (lf 1116978478823964700) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11068532859376786292772) (lf 1144039658134208552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698537163) (lf 828744803935240200) (lf 14698537163) (lf 14698537163)) (node (lf 206716307161192) (lf 8191237162221244547104) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10537312403) (lf 1026922976333217799) (lf 10537312403) (lf 10537312403)) (node (lf 20669825044) (lf 8412580088802280210486) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 7305766411889671651336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 936856481612562500) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 1144034160575987723) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 105558888251456) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806307) (lf 792710507210866700) (lf 6778806307) (lf 6778806307)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 1026915279751708712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177416278150) (lf 891789700288266252) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718415) (lf 7010510428015306260502) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695883) (lf 126450682626059) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 8486340038001930223660) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 7453178234893030866952) (lf 6376005711) (lf 6376005711)) (node (lf 14093884496544902529118) (lf 792723701350400036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214780949) (lf 1035933476472012864) (lf 2214780949) (lf 2214780949)) (node (lf 135802102669479) (lf 8412697182392592056374) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 8191264170624869285896) (lf 16711885001) (lf 16711885001)) (lf 3227941)) (node (node (lf 4228112407) (lf 85767007567900) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751548590) (lf 9372062987713613070400) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13134568226422339960868) (lf 7305586274501646270484) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3375433))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1116994970222805032) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745221) (lf 5534653800828964536328) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007715) (lf 7969885235038023893014) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 94563771711499) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 9371846803936382615596) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 6125057697579801018376) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 1026930675532202056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136352328261814) (lf 900822185827434554) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 828743704692031500) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391789)) (node (node (lf 4362346527) (lf 8043600157037493141532) (lf 4362346527) (lf 4362346527)) (node (lf 12953526449) (lf 8486529204579442917448) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941383) (lf 6051252713483388846100) (lf 135805726941383) (lf 135805726941383)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 9150485866255372320796) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715075) (lf 1035947767908483158) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282196222757368004680) (lf 7305766418486741418004) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1269899) (lf 85771235803164) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 136347495530536) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 7305577260705321746440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798679) (lf 8191093047033168429088) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1035927976698888203) (lf 12013707411) (lf 12013707411)) (node (lf 483379) (lf 9371981911925203976236) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 765686710423339016) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 111063023288394) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 119856096297046) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532077) (lf 9150611983537613340730) (lf 1532077) (lf 1532077)) (node (lf 14967054545) (lf 7969714092754625363980) (lf 14967054545) (lf 14967054545)) (lf 3391803))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 9371981942711529554020) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648386740300070958) (lf 6125039690877872898070) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 647179) (lf 100059182333963) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 6863008545114027376684) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 7453160220494521352200) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712122552) (lf 8191246169420499304480) (lf 16712122552) (lf 16712122552))) (node (node (lf 3691175955) (lf 1116994970222805003) (lf 3691175955) (lf 3691175955)) (node (lf 65424633159703) (lf 8043681236124437119030) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 7305793433487435923464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3391773) (lf 936857581124190278) (lf 3391773) (lf 3391773))) (node (node (lf 10805813397) (lf 1117018061242564708) (lf 10805813397) (lf 10805813397)) (node (lf 96114251522628260181950494) (lf 1144019866924712000) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 8191210129628363997196) (lf 15369789603) (lf 15369789603)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 837769590141796392) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 101165137092630) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718415) (lf 936849887629803542) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433759) (lf 136348770959400) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 864785691555921964) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 693629116385280008) (lf 7449731147) (lf 7449731147)) (node (lf 140204310388959) (lf 1071957877390688292) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972959255) (lf 1116998268757737483) (lf 5972959255) (lf 5972959255)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 936823496263729160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260711)) (node (node (lf 10805829783) (lf 1035913683047612444) (lf 10805829783) (lf 10805829783)) (node (lf 9371806279240076607646) (lf 1035937872303718472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369535652) (lf 8191029990041315360788) (lf 15369535652) (lf 15369535652)) (lf 3490121))) (node (node (node (lf 2751602697) (lf 85771235426332) (lf 2751602697) (lf 2751602697)) (node (lf 10920940892388331929636) (lf 105558888153128) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48933703852041) (lf 6124949611188743929864) (lf 48933703852041) (lf 48933703852041)) (node (lf 13651140118577370775602) (lf 936831192845123606) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10805715085) (lf 981879286095626284) (lf 10805715085) (lf 10805715085)) (node (lf 26941189365801) (lf 1035922479140929580) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396576851988690042896) (lf 7305649318299359805448) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3547567) (lf 101166210678822) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 1117002668079775816) (lf 120407194837147) (lf 120407194837147)) (node (lf 16644571321) (lf 9150485882748046737466) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 12953329823) (lf 837755297698627612) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 9371981927318366765128) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 7305631310497920057364) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1026906483658948636) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1117018059967332438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040878251) (lf 7969885233938512265236) (lf 16040878251) (lf 16040878251))) (node (node (lf 42334217805837) (lf 1026906483658555403) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 136347495612456) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211803272) (lf 8191020976244990836744) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16712130791) (lf 7969741125347505913888) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 900822184887795723) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 14497235140) (lf 792708308187611144) (lf 14497235140) (lf 14497235140)) (node (lf 3227927) (lf 130854232637544) (lf 3227927) (lf 3227927))) (node (node (lf 10477894764999764770828) (lf 126450683002891) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1417373) (lf 9372062984415078187066) (lf 1417373) (lf 1417373)) (node (lf 14899937488) (lf 7453223273088327909388) (lf 14899937488) (lf 14899937488)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 9371981903129110954012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 74775045931016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503584176538181550126) (lf 720658410730946582) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81605370723245044590002182) (lf 105562176487464) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 675614717875765256) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007707) (lf 828753601907441700) (lf 1007707) (lf 1007707))) (node (node (lf 5838921751) (lf 900825487650652224) (lf 5838921751) (lf 5838921751)) (node (lf 11437512780695877238806) (lf 9371846809433940754486) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 882780300735184904) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 972891875701358672) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 1144040757645852683) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 1116998268757917760) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859779) (lf 5682272796012252938260) (lf 1859779) (lf 1859779)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 100061329932328) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 891803993939427366) (lf 57729796874311) (lf 57729796874311)) (node (lf 1949904) (lf 7969849206241004863510) (lf 1949904) (lf 1949904))) (node (node (lf 1187857) (lf 819749699509993516) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 828750301493461000) (lf 14027448523) (lf 14027448523)) (node (lf 140204243271870) (lf 891802893152731172) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972860937) (lf 109960223096904) (lf 5972860937) (lf 5972860937)) (node (lf 7010591510958326464662) (lf 7379562422871689527354) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 1071931485487693832) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3408169)) (node (node (lf 12819095707) (lf 774704902915325980) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 1026930672914841672) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 6493947549655459119124) (lf 57731273252903) (lf 57731273252903)) (lf 3342667))) (node (node (node (lf 79174032212100) (lf 819740903148535836) (lf 79174032212100) (lf 79174032212100)) (node (lf 25841543503907) (lf 1116998268757737512) (lf 25841543503907) (lf 25841543503907)) (node (lf 99135754527523827993837576) (lf 8190984947447971807240) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1859795) (lf 828750302701420570) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 1116987273641295879) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 1026915279752052780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448521) (lf 738665112659066888) (lf 14027448521) (lf 14027448521)) (node (lf 3293449) (lf 7969876236634862157862) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820755) (lf 1144024265844047944) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751532957909018) (lf 1026922976333365306) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418591) (lf 666609717644263436) (lf 69825364418591) (lf 69825364418591)) (lf 3309873)) (node (node (lf 864779649745649808) (lf 9150422815860589019164) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5570617411) (lf 136347495612492) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720617126) (lf 6493992585651732906004) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 8412580074508629049372) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 1035953265466703948) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 7969741118750436147220) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 109960827576452) (lf 900805692213133319) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745468587) (lf 1035937872303685672) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 6051198663690790535176) (lf 119311039013063) (lf 119311039013063)) (node (lf 8523817079) (lf 891813891624452122) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252833928) (lf 837769595577647158) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 8486484153190006341676) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 7674593206973476683784) (lf 14027399313) (lf 14027399313)) (node (lf 3260685) (lf 891817192172601406) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 119856096297036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550758555) (lf 1035930175722405946) (lf 12550758555) (lf 12550758555)) (node (lf 17114587355) (lf 6125012663782550487052) (lf 17114587355) (lf 17114587355)) (lf 3506485))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 1035913683047989276) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495621) (lf 8486529214475047567450) (lf 13490495621) (lf 13490495621)) (node (lf 15973564586) (lf 909808495569223700) (lf 15973564586) (lf 15973564586))) (node (node (lf 702640716170477700) (lf 1116978477548142599) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926672416781) (lf 1144034160575987752) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175202411205714526218) (lf 6124994647185017716744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1144050661371723958) (lf 101165808025632) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 172051) (lf 102263910219834) (lf 172051) (lf 172051)) (node (lf 20669939748) (lf 864791189114060854) (lf 20669939748) (lf 20669939748)) (node (lf 52232775721031) (lf 972878683709308936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 8191246189211708604484) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 1035947767908483083) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 8486403099391829803072) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 900814488306286632) (lf 56628540153895) (lf 56628540153895)) (node (lf 927851487757353094) (lf 765688910721662988) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 17114718439) (lf 738672809240461334) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695889) (lf 119852807553035) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 837764093791649836) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 828747002958528520) (lf 1695823) (lf 1695823)) (node (lf 208915397443676) (lf 8781397866791225835556) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 100065692762246) (lf 981890277923356683) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015777091735) (lf 1144014369366573110) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777865) (lf 891787499989942280) (lf 1777865) (lf 1777865)) (lf 3293473)) (node (node (lf 2080595991) (lf 837755296490520604) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833775) (lf 9150611986836148224064) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134568226422340206628) (lf 6493929535256949604372) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3260743))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 900822184887795752) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852101) (lf 108864000188486) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007735) (lf 8191237156723686408214) (lf 1007735) (lf 1007735))) (node (node (lf 2214731785) (lf 900814488306286603) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 8412616112101741101100) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7969714090555602108424) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 855785095410728998) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 981894678989979720) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 9150449853951027707962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 6124985642184786214924) (lf 122060489244826) (lf 122060489244826)) (lf 3309867)) (node (node (lf 1318945) (lf 9150359765465805717532) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 8486484168583169130568) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 7969687075554907602964) (lf 131407143526599) (lf 131407143526599)) (lf 3539277)))) (node (node (node (node (lf 286731) (lf 3293535) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 8043681221830785957916) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1144040757645852748) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 972878684514615316) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 352267) (lf 85767007469579) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 119852807847976) (lf 12550791339) (lf 12550791339)) (node (lf 119310502109321) (lf 828743704423596040) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523800679) (lf 972862188887408666) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 100064886882358) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 9150611975841031946284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 7453250292487068925960) (lf 1794259) (lf 1794259)) (node (lf 3211535) (lf 972886383511928902) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 136347495530507) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 9150566947541339553850) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 6125039685380314759180) (lf 140202699612367) (lf 140202699612367)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 55528357404677) (lf 8486484144393913319452) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630279) (lf 9371981937213971415130) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 828747003898052630) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 1144000075715018763) (lf 253969) (lf 253969)) (node (lf 11068532859376786292748) (lf 1117019159478976552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698504387) (lf 7010438362724686807048) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161176) (lf 882793494874718240) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10537312389) (lf 1026922976333217803) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 7453340364479616499720) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 972885278631592004) (lf 3293467) (lf 3293467))) (node (node (lf 10537361557) (lf 1144034161448697946) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705583) (lf 1026926274868248640) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 855785093665898508) (lf 15504023779) (lf 15504023779)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 1035922479140667432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177349128326) (lf 999876091345354764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718383) (lf 7969741119849947774998) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302663) (lf 126453166161960) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 9150422824656682041388) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 7674539163777948139528) (lf 7449747535) (lf 7449747535)) (node (lf 14093884496544902529086) (lf 882806693040783396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675913) (lf 1035933474257109003) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669463) (lf 8486484158687564480566) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 909801898499457032) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 6375596055) (lf 85767678656540) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588751548574) (lf 109956934762568) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369781444) (lf 7453160227091591118868) (lf 15369781444) (lf 15369781444)) (lf 3408201))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 1144016568389681192) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166948361) (lf 5682227753418909384712) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007667) (lf 8191246163922941165590) (lf 1007667) (lf 1007667))) (node (node (lf 5436088337) (lf 94567328825388) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 94563771973676) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 6493992579054663139336) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 1035937874518523976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 8043681238323460374586) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869901) (lf 7010429357724455305228) (lf 6241869901) (lf 6241869901)) (lf 3440941)) (node (node (lf 4362346525) (lf 8412535038512355262492) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 9150611991234194735176) (lf 12953526433) (lf 12953526433)) (node (lf 135805726941351) (lf 6125039689778361270292) (lf 135805726941351) (lf 135805726941351)) (lf 3293521)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 9371846795140289593372) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1117012562409111638) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282128667113555558440) (lf 855765300040679444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1400971) (lf 981870486713761803) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 139646433067048) (lf 26941055131685) (lf 26941055131685)) (node (lf 936859236700815496) (lf 7453151213295266594824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798647) (lf 738678306798600224) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1144014369366392843) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 9372062976718496792620) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 828759097586614280) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 114361558171728) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069845) (lf 125353386082390) (lf 51129237069845) (lf 51129237069845)) (node (lf 1532061) (lf 9371972912422530613306) (lf 1532061) (lf 1532061)) (node (lf 14967054497) (lf 6125057699778824273932) (lf 14967054497) (lf 14967054497)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 9150611967044938924060) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 9372063007504822370404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1648378493358686254) (lf 828750302432985110) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385055) (lf 100064886702120) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 7379517379178834346028) (lf 11879686315) (lf 11879686315)) (node (lf 42336231399437) (lf 7674521149379438624776) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708208312) (lf 891800694129475616) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5838659603) (lf 1116994971498381370) (lf 5838659603) (lf 5838659603)) (node (lf 11437260579116744491030) (lf 8412616117599299239990) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511405016791359471638) (lf 7674728314962298044424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3440925) (lf 8191327255104513048646) (lf 3440925) (lf 3440925))) (node (node (lf 10805813389) (lf 1144039658134208523) (lf 10805813389) (lf 10805813389)) (node (lf 106115691405495) (lf 981890277923536960) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892579) (lf 7969885229540465754124) (lf 1892579) (lf 1892579)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 864791188308672552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 747685507328426016) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 972878684648833046) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695903) (lf 139647037456424) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 864785692227010604) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 6051252706886319079432) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388927) (lf 7305793448880598712356) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972877321) (lf 1116998270033264704) (lf 5972877321) (lf 5972877321)) (node (lf 135802505322663) (lf 9371972910223507357750) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 8191327221019652587528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309863)) (node (node (lf 12819112095) (lf 1116978477548240924) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 1117002666804346952) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 675621314945531924) (lf 1892455) (lf 1892455)) (lf 3162443))) (node (node (node (lf 4899086345) (lf 774704906874748956) (lf 4899086345) (lf 4899086345)) (node (lf 10920940888539839889416) (lf 981890277923356712) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729796874249) (lf 6272523563778688778248) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023651) (lf 972859989864153110) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 1116987273641558060) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396576851988690042896) (lf 7674584199774221926408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 1144024264971190279) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 7674512144379207122956) (lf 52232909938767) (lf 52232909938767)) (lf 3211569)) (node (node (lf 10805813393) (lf 837755298369716252) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 9372062992111659581512) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 7969714097152671875092) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 1116978477548535836) (lf 2751766563) (lf 2751766563)) (node (lf 11953940561512800755716) (lf 1144039658134208598) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040681643) (lf 8191246162823429537812) (lf 16040681643) (lf 16040681643))) (node (node (lf 80999653353768227677749252) (lf 1026906486276390940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 139646433148968) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 666607518621007880) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 747685506053357600) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 900822189384204346) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8412553067204515938358) (lf 12282388643) (lf 12282388643)) (node (lf 14497235092) (lf 882806691161735176) (lf 14497235092) (lf 14497235092)) (node (lf 3277079) (lf 891817186803892286) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875818004) (lf 136348502523990) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565599924380) (lf 900825483691229248) (lf 105565599924380) (lf 105565599924380)) (node (lf 14899937440) (lf 7969732107153134878732) (lf 14899937440) (lf 14899937440)) (lf 3162431))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 9372062967922403770396) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 666609718919331852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958119) (lf 6125057705276382412822) (lf 1958119) (lf 1958119))) (node (node (lf 1187979) (lf 105557411561483) (lf 1187979) (lf 1187979)) (node (lf 11879686309) (lf 8412535047308448284716) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114947140) (lf 8781325793804024987656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007675) (lf 7010510435711887654948) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279781031942) (lf 900825487919087680) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 100061330112566) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882121) (lf 7453376393276635529224) (lf 66526426882121) (lf 66526426882121)) (lf 3178785)) (node (node (lf 2214846491) (lf 1144050653250650123) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 8412697187890150195264) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859747) (lf 5903633724897170210836) (lf 1859747) (lf 1859747)) (lf 3342661))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1026920777309929512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 936839990213214246) (lf 44535120453641) (lf 44535120453641)) (node (lf 1949872) (lf 855766399552307222) (lf 1949872) (lf 1949872))) (node (node (lf 1140957193) (lf 837764092583575563) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 9150449846254446313516) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 7010483398720960593928) (lf 14027448519) (lf 14027448519)) (node (lf 140204243140798) (lf 828755801064947750) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5972959241) (lf 109960491532360) (lf 5972959241) (lf 5972959241)) (node (lf 9076653869361651925158) (lf 864793388137316410) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 5534689831825006821388) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 14966579355) (lf 774704903586414620) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 1035937872303800392) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365639) (lf 828747003763834900) (lf 61029808365639) (lf 61029808365639)) (lf 3391821))) (node (node (node (lf 900799099506311300) (lf 819740903416971292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438747504683) (lf 109956263641128) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485861384) (lf 630578721601978376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1859763) (lf 7010483408616565243930) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 1035922479141011500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448521) (lf 6272640657369000624136) (lf 14027448521) (lf 14027448521)) (node (lf 3326217) (lf 7969885243834116915238) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 9060401228) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751532957843482) (lf 1116994970222952506) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913148743045081579550) (lf 8781316788803793485836) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375413)) (node (node (lf 1335331) (lf 7379562406379015110684) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 139646433149004) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 828752501322055700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 9150449837458353291292) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 1117018059967332428) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 7453250299084138692628) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1138699) (lf 900805696441352220) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1117002666804314152) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614601) (lf 6124985639985762959368) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147495) (lf 972878684917268506) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 864791193073483830) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 9150566939844758159404) (lf 12953460909) (lf 12953460909)) (node (lf 1712273) (lf 7969741112153366380552) (lf 1712273) (lf 1712273)) (node (lf 3293453) (lf 104465953521726) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 125351037075467) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 1116994970223034426) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070879) (lf 828747003226963980) (lf 14967070879) (lf 14967070879)) (lf 3522869))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 2751766533) (lf 1116978477548617756) (lf 2751766533) (lf 2751766533)) (node (lf 125907571875973) (lf 9150612001129799385178) (lf 125907571875973) (lf 125907571875973)) (node (lf 15168258218) (lf 936830093333495828) (lf 15168258218) (lf 15168258218))) (node (node (lf 774698310208405636) (lf 1116978478555529244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403915789) (lf 1035953265466703912) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175256455500821782538) (lf 6272568599774962565128) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2039929) (lf 7305793446681575456800) (lf 2039929) (lf 2039929))) (node (node (lf 1946329107) (lf 981886979388424203) (lf 1946329107) (lf 1946329107)) (node (lf 20669939732) (lf 864791189785149494) (lf 20669939732) (lf 20669939732)) (node (lf 52232775720983) (lf 999900281473581064) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 891820485338775620) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 1117012562409111563) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956079) (lf 9150485886046581620800) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 8191102043237306908684) (lf 6913040483) (lf 6913040483)) (lf 3326271))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 94563100622888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 101164466003980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 6494001593950499291158) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 125351036780555) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8043618180232095678508) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 7010456377123196321800) (lf 5436465227) (lf 5436465227)) (node (lf 2089087) (lf 828759099465662500) (lf 2089087) (lf 2089087))) (node (node (lf 100066162565254) (lf 1026926274868150283) (lf 100066162565254) (lf 100066162565254)) (node (lf 135802505339063) (lf 1026920777310191670) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040025) (lf 7674755336560062316552) (lf 2040025) (lf 2040025)) (lf 3326241)) (node (node (lf 4228112411) (lf 864776894657396764) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833759) (lf 9371972915721065496640) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134550210374361710628) (lf 828744804740546580) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3293511))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 102259682132008) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 122058139721822) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 882787997316579350) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 94563100622859) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8486403088396713525292) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 8191075019440519381000) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 882806693175001126) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 981894675969933323) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 9371810782835944980538) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489179290) (lf 6272559594774731063308) (lf 122060489179290) (lf 122060489179290)) (lf 3326251)) (node (node (lf 2214846493) (lf 7379517370382741323804) (lf 2214846493) (lf 2214846493)) (node (lf 106115691389089) (lf 9150566955237920948296) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 8191048004439824875540) (lf 131407143526567) (lf 131407143526567)) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8412616103305648078876) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1144050653250650188) (lf 15235375299) (lf 15235375299)) (node (lf 57731139051561) (lf 999900282278887444) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 614411) (lf 85771235721244) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 125351037075496) (lf 12550758563) (lf 12550758563)) (node (lf 119311039013001) (lf 7010429355525432049672) (lf 119311039013001) (lf 119311039013001)) (node (lf 8523800663) (lf 6125057710773940551712) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 7969759126551875895304) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 108864000032838) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 136348770959436) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 9371927876426256826426) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202699612319) (lf 828750301761896460) (lf 140202699612319) (lf 140202699612319)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3260783) (lf 1335443) (lf 1335443)) (node (lf 6778298373) (lf 9150566931048665137180) (lf 6778298373) (lf 6778298373)) (node (lf 47833655337027) (lf 9372063002007264231514) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315497005) (lf 7305604289999667413014) (lf 7315497005) (lf 7315497005))) (node (node (lf 647185) (lf 94560953106443) (lf 647185) (lf 647185)) (node (lf 11068532857727317475340) (lf 1144040757645852712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981897982089117834) (lf 7231799291609604079624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307046488) (lf 7674737335355692335136) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 85771907383428) (lf 1035930175722176523) (lf 85771907383428) (lf 85771907383428)) (node (lf 30239992635415) (lf 900819986133090358) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 7674701293364533772296) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326235) (lf 7969930297422576746566) (lf 3326235) (lf 3326235))) (node (node (lf 10537361549) (lf 1035953265466703883) (lf 10537361549) (lf 10537361549)) (node (lf 96111964126363120197550110) (lf 1035933474257207360) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876195) (lf 891813890684928012) (lf 1876195) (lf 1876195)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1116987273641295912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1071933685383413772) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 7969786155846221561878) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433735) (lf 136348502523944) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 9371783753541599313964) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 7969687068957837836296) (lf 5302214727) (lf 5302214727)) (node (lf 14093884496544902398014) (lf 891813892295540772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972877333) (lf 1035933476740448320) (lf 5972877333) (lf 5972877333)) (node (lf 105015642841239) (lf 9150566945342316298294) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 7969930263337716285448) (lf 52233044189211) (lf 52233044189211)) (lf 3211559)) (node (node (lf 6375858207) (lf 981870486713860124) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751483038) (lf 981894675969966152) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369781412) (lf 7674521155976508391444) (lf 15369781412) (lf 15369781412)) (lf 3424585))) (node (node (node (lf 1122313) (lf 9060401163) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 900825483422728232) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 5903588682303826657288) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 891795196571336726) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 981879282806915079) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 981879282807177260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 828752500516749320) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 972878685722574886) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 1035937872303685643) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16644513974) (lf 8412616119798322495546) (lf 16644513974) (lf 16644513974)) (node (lf 6241869853) (lf 7231790286609372577804) (lf 6241869853) (lf 6241869853)) (lf 3457325)) (node (node (lf 10625612834976808796176) (lf 9150404801462079504412) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953460897) (lf 9371972920119112007752) (lf 12953460897) (lf 12953460897)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 85767678951452) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 1144034160575987798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196222757233557544) (lf 7453376399873705295892) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1663115) (lf 981870490002604060) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 125351037157416) (lf 26941055131661) (lf 26941055131661)) (node (lf 972888033719779464) (lf 7674512142180183867400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986667575) (lf 6494001599448057430048) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 864793387331960843) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 7379535399074901999670) (lf 417811) (lf 417811)) (node (lf 14564352197) (lf 7305703361494888349704) (lf 14564352197) (lf 14564352197)) (node (lf 3162391) (lf 118759604682840) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 125351037157387) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581229) (lf 9150620990736868098106) (lf 1581229) (lf 1581229)) (node (lf 14966988961) (lf 6272631652368769122316) (lf 14966988961) (lf 14966988961)) (lf 3473723))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 9371972895929856196636) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217785703672605851654) (lf 9372063008604333998182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1648386740299874350) (lf 7305631311597431685142) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 647199) (lf 102258474024971) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 819749695282135084) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688525) (lf 7969669054559328321544) (lf 51132458688525) (lf 51132458688525)) (node (lf 16711876792) (lf 972865487422292000) (lf 16711876792) (lf 16711876792))) (node (node (lf 3691241495) (lf 1144016568389681163) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578662) (lf 8486403093894271664182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215052822) (lf 7969876220142187741192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3473693) (lf 972886378143219782) (lf 3473693) (lf 3473693))) (node (node (lf 10537312397) (lf 1117019159478976523) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117051) (lf 1026926274868330560) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007363) (lf 8191246158425383026700) (lf 15504007363) (lf 15504007363)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 900819985864507432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 747687706351681572) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452495) (lf 101165136936982) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695919) (lf 139646432772107) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 6125039683181291503624) (lf 7449731143) (lf 7449731143)) (node (lf 140203773386943) (lf 7674728330355460833316) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214764553) (lf 1144019867529101376) (lf 2214764553) (lf 2214764553)) (node (lf 135802505322647) (lf 9150620988537844842550) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 972852293282758664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326247)) (node (node (lf 14966595743) (lf 1144000075715117084) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 1144024264971223112) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 6051225691885624573972) (lf 61029942616135) (lf 61029942616135)) (lf 3195211))) (node (node (node (lf 4899282953) (lf 774704900767711243) (lf 4899282953) (lf 4899282953)) (node (lf 10920940892388331913224) (lf 1026926274868150312) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57730333745161) (lf 6493884492663606050824) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023635) (lf 8781623039076013375510) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 1026915282369413164) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 1144008871808434220) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513254010252525584) (lf 7969732104954111623176) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3178761) (lf 8191210143922015158310) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 1144024265575612488) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 102260353368122) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 7969660049559096819724) (lf 69825364451415) (lf 69825364451415)) (lf 3244337)) (node (node (lf 12953329821) (lf 8043618171436002656284) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 125351037157452) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 720657311219318804) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 1144000075715411996) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495683) (lf 1117019159478976598) (lf 13490495683) (lf 13490495683)) (node (lf 15235375275) (lf 891794097059708948) (lf 15235375275) (lf 15235375275))) (node (node (lf 81000833945388945089052676) (lf 1035913685262712860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 1026940568519524392) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033081294923) (lf 5682272789415183171592) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114783975) (lf 792721502327144480) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 102259682131979) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8486340043499488362550) (lf 12282388627) (lf 12282388627)) (node (lf 118761350267028) (lf 891813890416492552) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293463) (lf 999903577860980798) (lf 3293463) (lf 3293463))) (node (node (lf 10478164982626875817996) (lf 136347495612427) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 900825484362317888) (lf 1564735) (lf 1564735)) (node (lf 14899871904) (lf 738667311682322444) (lf 14899871904) (lf 14899871904)) (lf 3211583))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007083520195) (lf 693631316683603980) (lf 127007083520195) (lf 127007083520195)) (node (lf 2089199) (lf 7231862349700968775702) (lf 2089199) (lf 2089199))) (node (node (lf 1187975) (lf 109960223064104) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9371765739143089799212) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 5903651732698609958920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007725) (lf 7305658340891777351716) (lf 1007725) (lf 1007725))) (node (node (lf 100615985488019) (lf 105558217064459) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 1026920777310109750) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 7674737322161552801800) (lf 5973401673) (lf 5973401673)) (lf 3211553)) (node (node (lf 2214846487) (lf 1144050654123114616) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866551) (lf 8486484164185122619456) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 6051207677487115059220) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 1035927976698888232) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745223) (lf 1071947979034574886) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973613744) (lf 7305793441184017317910) (lf 15973613744) (lf 15973613744))) (node (node (lf 2214731789) (lf 837764098019508268) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 900814488574951468) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 7231844327605877866504) (lf 14966989007) (lf 14966989007)) (node (lf 140203706269886) (lf 828759099599880230) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1261056276323024916) (lf 109960223178824) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 9076653869361651925142) (lf 864793388808405050) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 12819095703) (lf 8043555121041219354652) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 1117002666804428872) (lf 12953575609) (lf 12953575609)) (node (lf 56631493189671) (lf 7010456383720266088468) (lf 56631493189671) (lf 56631493189671)) (lf 3440973))) (node (node (node (lf 900799099506311300) (lf 837755296490422283) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 109956934729768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 5534689829625983565832) (lf 114912455614661) (lf 114912455614661)) (node (lf 1728691) (lf 7969714100451206758426) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 1116987274916986924) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 1116987273641639980) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1712335) (lf 6494001586253917896712) (lf 1712335) (lf 1712335)) (node (lf 3178765) (lf 7969930279830390702118) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 5771984907) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104749883086422042) (lf 1144016568389828666) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382577569822) (lf 6051207673089068548108) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3391797)) (node (node (lf 2617548835) (lf 864776895462899740) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1026940568519524428) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 7969732111551181389844) (lf 66527500755045) (lf 66527500755045)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p33364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6c06c50bb80be02ec38588510dee01e4002909ea1730c2406c4f6d9eda13e285bc06b05ba036285ac46909e542c60e3808b216142ce2768590a1630434857c331203142b62df823aa15700e405050a381ce133c85150a9898e017c1fc845d086d429e07384d50bb6428a387c0bb0e1e1be403c47158e2a02ea852c6c90765428e13884630dd3017c37450a18e1602ea84fc2410491425684a80ba9077216441d8672a13b0ddc1d7509b87ae0bfa84cc6c90c71405e80b824ca12f1b241d850958e221e8e41887a2a017005c05d900b0dc91d964078764a127043c848414580d20512848c06903c2050a846c069021e42323ddc8410f75423e034908d83a6050a3e4c7a90f91422e82e90899f9e41323aac7550175421e1058236a10b1c3405d508387e20dca7b5c0bb09f23dac385508185c2196a83fc093020e061a83ed06707b9404e1049012a0f71a9c1b9427f86ee09fa7f7c06b1fdd41e60ed82df079d41de17b83dca0eb0e8c1ec5073839a072c7e9837b20e3219c3c9c8590f251d8e4188762a0df14ec2ce506d80ce012c7f0506ba0ba41a61898fd09f1f019c0258f8ea05b1fbc3d48708888b01b426e83ff08891c1e3b2880f0e0d0afe04880f5057e40b2833c8470f5d419616e8254a0c71aac830c6c5108a216442b475d906e1d727facff503dd417e034810f02893fbe16e8feea0bb1a14355505b90ce1fee42c87faa0b31a2c355833704ce0f6282bc71b0ec13f06318865c8f233f043c848479092211a389c7130175415628085a2a0a7052c193505186260c9a827c3d91f8b3f143c8504d86260c92825c1db07a541262ff8f56a08f0c641d5837a9fe703cc7f9486390ca218c7e9504589c20362376c0f10dd9410e07e86629fff01a40ef8ffea0730c4c81c504185021d7e05d900b0ebd40fe4208750a07b077c81dc345028d1be642086f8828f01a40a3501980c202ec80c813ca0730c947db837aa06f21943c85035864a407e7e786aa814f02440534701a03e1c02819c75f203f407c17d503190a61c02817cff705f51b3e7f186ce8deb1bd44318fbaa00719cc8018814a05b014c0515025811a018c101902505021d3c815c8530ebd405e80b8750a02b018c81247558e16214437f474d81c20a8417d46ed8122012405146eb8f9202ec37687148dc71d343aa86e30dd61bdc3e390148f871c3c05d46e981761c2c38786e30dd21bdc3e19015a02a01e2814c8410f85409e3aa880f0f8d40961018248a0470fe4296843ca043027417c8701203f214c3ba501d809601ea80dc09709b6036238dc8410e35406638d901790821c3a3bdc6eb0ef5405600384369fe702440d88ff28e2f214438b501385d201ac1a18254a02320c4395500f81220292802d0050e994036428874c8e4f214c39347bf90a21efa805c8530e1940261f483ce9feb02ec7fa873c830b024c0c2500781e201ea38ec71d10621d4a802c8510ded400e4328838a0031bac3aa4fff868a0502120c75501761bac38942398472007c1204ffd891a02020c4c09303113fee10182468313045c0c44ff985f23fde05d87731feb21443854ff380a2028a7f8c06b05d23fbe10482548103019c0404fed8ae6167a7f5c68916013fa603683ff08913f9e0108033046d3d8e0278f629fcb1b347f1c8630dea215642a86c49fc303e403d4fdf812606227eec4e90b213d463428f509fb713a42cd43cd8d0a14ec35643cb879a034c1e5478f8c8a1b6a379c6f30f1d3ede7db87909fb3084c10a86809faf15243584fd582ce06727e9c6851f753e967d287909fa30c9c7e7c8450eff21643bf46ef908e1bbc3d783d89f9b1b8c3f384f486cf1a741b386b29f971a4c21985309f931a741b386b49f8f083c01a4fc58dea1eaa7e1c6910d9d3f0637a87ab07b53efe1ed83391f7b1eac3c4c8650f113eee35c86ce8f031e041ed86ef0f5d3ee64318fb790ca1df27dac3271f031b147c087809f6704ec19c4fb186223ebe1228336907b20f433947f98ff2219439847238d321b6a378c6f10e453eb603b853f196d3eae2198fa980ee347a7d3c8650ff13e9643288429f4703fc1864fa18dde1e3419c4f9f8aaa19cc3fe884910791fc643287f09f3b1cd47cdc8490f013e66185830301b13e5e17282909f2b1a441d283369f27082c15c82909f23019c7c7c0fb00f53e361cb839115893da62038f689a9f3e346a7845b1a813e362388d5308be34fa7c5c12f005e08f23cec8510f3911c623884591a893e26036844480fb019c07c807c9f0f1f147c2c8310e39032e06580d100693e0e36288191f03212442d420f841a083c3404f7f80da138c2224f7d80da1ac434d844c9ef7196c33182e11ef313b406c4f7781f23dd6033807a9ee703e4033848d00f9201642888049ee3152c35b4f6f80ce03ec03f4f6d8f7e3dae42887e69ed3025c27184ae9ec3025c2008f609ecf1374036847f07fe111a7b2c06709ba121c2234f6380ce03f4245807c9ec3136c2574f5f89ba121c2224f5d8d8a0f6442b88590f593d6e36287f910ca21527acc21105213d5e35585c5108a205e42c88169eab1b143b7883710b93d4e2f78f3e9ea31aac3668f4f90863d3643288629e971a242a086ac9e93047c0c14f478d161ab27a2c50f0a2200d27a1c66906493d0635e831907420de279fc21105c6097279ec43308f1) (ReplayFast.packedGroup 6 0x158a8c0c055014d06c6167820306ee0cc40d8517f891e020a8bec52702790d062428145068244ba8bdc1df028543962de90e4a2f317942f58680a2ef14342b451758d421b621a0c341069a45ce20584090d0145c60d981faa2df023416883770ebd40168028248a2db3ddc0e9801d028506c60d88282a2d7401412351698996204a8b3c83722cb00bc0975163865a051a8b0c7ef09f1457e7de83d8a2bb194c36c515b9ffe456600e8f74a2af16bc2e651558c7e189288cc2cf0406023403187c30e2640fc3b29118a1b701a486d515381a607ea8a8c5a70b91453e00c900ea29b078c1e4514b80a2403a8a4c2df03c6433a7bcc1e31ef142861008281214208c28a3c3f50869451632080d8a287050c0188f88a283092400a8436a27f13a4226513d8592176431a4f7985da3de289dc5af0c4d44e60ef9098a26f0ffc2748f88a18b00e406e90c4a26b0c4c1bc51338972027a898c297218944be26e8f88a25b0c943bf87ad07b144ae1ff8f88847f08fc894c0330855449e40987150dee1f2403c9125800e10d2891c2490e9e1ee420d51218a5a04f288fc3ff089944760128236a23715c485a5119848e0a0c196911786ea0f2288ac5d50899444e029900ea2231be403c510f89d60ffc223510d8dce1df2885c04d1ee906c60d88760a213176c883c3f5086d441626e844ca2070f9c1b451018092403a87fc7b50d8943f62808662a1f70bb487cc4eb01b143de36b82ed07a143d67c185c8a1e700bc11f50f183be051a877c0f7201d438e07b80a6a1a3014405550c5813a1c1c1405033858e40ca85ac6c50f6a0f6a201c40508061a02858c1c9102542ae26684f4a14f1e243be50a3858e0a54819c20120660a02850c74b0ec1427e2b68828a137012c7ba502181c20104150902085fb0a5c17e5099821e050a1b1c8391f3641320d8d03f2185029602881b101490d6e1ad867906c541ce1269027a04e10da823c4d9213140860449020a073018c84f501780c6405a367c6b90d9d409604790a2a0470b24853501d838a41ca371c0650dc51cae168872a9f87018c871427f811a09fa7c5c0e921693d4626584f890cb0b2c84d4861811e431242fc2d521612176268902290b31ae47a8485780ae3e2a429c06d21a1214604490aa90930b3c81248418d7a40e241ec6bd208d20de02b8236906b1ae47e1447188e611c203cc05f00f1156e35d855a8aaf1aec2ab45538d76154a0b5c08b02d5091e0318246814302240504281811a0a020b6c08b02d905c604581708873019421c443780ca10da04ec0890139129604784a4886b019421a443d80ca10f221dc065087505be045816e8497018c125424f80c6093a124c06304910936031824c827b018409e44a3811e128a253c08f094d027e044809e8507023414144a9811e12a2365c6b90d950de635e83788ab31aec2ac45558d7615521bfc6bd06fd0df635e837c86f71af41bd46cd8d721b32368c6b90da120ce034901c9063212441e47f590921fd23e7c8490f9d1e36424878c9033212440c482990b2215a3eec8590fb91dae42c876a8e67216439940179082005a3a5c8410e95204e42890a08fab214441447b790a21f523dac7b70f691e6e3db879a8f0f1edc3c347718f6e1dc239dc7b70e75200640988008fef204c3fb47e390261f8a3e9c8130fa51ce64098738904720dc41147e1906e1f823e8c8370fa1206e41b881a8dcf2194373482190ca20823d4c7a91069209e3d4882690231ea440847ef8f521fba3dec7a90f79203e4078832904b203c412480b9062202a3a1c8310e851b9642986e48f73214c3dc474990a61d22362c8610d89216e42f86c490af215c362483f90ba1b1241cc85b0d8919ce41f86728dcf20e433940178dce005a372c6e5002d43b61bb81c705a20eba861c0632185439e0de90e6a0cb01ac83250eb8d363f5a7cbc0951f2d3e4e04a8f929ebf01b47af44af812e12ba055c09101553d4e0358f5284ab01ac12a425d80d6097212cc06b04b1095e035825684b701ac12d4291812a0a427acc0951eb1111e0368446829301a40a4408380ce020a051c091014502a604880a8828701a40a1407f80ce01fa7a4c0931e91060e04981828303024c0c041878126061a224c06d0891112e036844aa1d31a6c3584f7f880e3dfa7b7c04d1edd3dce0278f729e7f01ac79f50e78116042c0c6816aa1cb16ec01a476f906e1dba84ec1d3028d0be616580eb07ae0be27f0c06903a63f82395c08d038e0ddc395816a814b024407980a4a12b1f9c27b45758aee15d484a83b2889b01b42264ffb83ae1642395c72b05051d8e31f86de8e571d8c39547a5901e1e923a8c2d500c6071c84e87511ff5438e16a81c706ee3fec1d987518ea221043d050e18cee1b723edc7a90fb51c964288724a1bf022407082a10082027286ec09303ba433a0a0c06b03a60d240a050db83a6036286cc0c1018a16423afc75f0505435e033804d00fd1c4622784f881771c4405d50078092019c80350d5809a3dda869c04d1f21434608184dd01b1433e08190cd89be036203dc025003e01ea7f0c141003a3f82042c04f0109432e06c80290285432604690189f9b1efc37b470b81763f3438550c78e4e1f02386c0bb0fae1c32862c3f90951405e80b80baa1870b3c7fd50c1820642f285fc7c10faf214c3eb50bd812a)) (q (ReplayFast.packedGroup 6 0x40dc1bd8167132648ce34b8fb2a463031c0148148a45f20fc40d85c2a333133c8cc522b867248a43555225a27626227d0c6bd1051364604b809522a936266c88d889be31a2c9154d91a44a37c40c98d909cfb3e844344d899b1239f2916d229067148ae19c86ad24531bcc427522786263ed27dfd0a70671377e345831907423efa6c4cddf032e3622912c18d031e35b26c9c1931b251bae3758434a4470b8c1088256a4430b7490e42a78efe20a4153832a842f085c10c8680a43f02341638712a43b082412b521ba1c60e6c80750bf899e0fe421e90bf0951486607f83f10619485e26983f90bc210f290ac5e10875484e04784d1102548461388ef2a41f0b540e787c2a41b03fc905c1d501b148262b28f60a40f03fc0eb80d8a40b13ac225520385b6480a856c2932159480e159920184160a42431c863108547fe25984b11add47f66bb81551ab9416e82d8554a3f712bc31446b586d21ad219ec10101e635d219ac3350cd20cf28fcc5510945398e23984691cc547de2f7825ca3eb0b7c1e451f3812a0b9406c51f1821204346af51ef80b600d28f6c5b723d71a8c34051e9858e080414a8280a3cf135c2eb8436a3cb035c0628257003e01fa8f1c1d9022e0522450c4e31141477e0ed838b05ca0f228eec38b1f2d1cde2b8809b09861cdc0d040a781ea029a8eccf9b0f5d46e61d58f471e9e3eea8dbc5a70b8926de34e86b2933704440c043cd933641520fac3cd136e151c0fa49bb8b5e474a4c5c50d0a3523e61738f929197151c4d748a1880e111a0fac1f5237219dc28d41f5811202344c591d903ea15c4450839b11f226ec3b488ca937740dc8db41f588220224047898b23b213043f081f513761ae441f51d9879a26dc31788f90d621adc34e839706d1470e1888787064947060f2859ca3730f3435889b6935f143428e43cd879a21148dc43cd879a26bc8e181f513761ae441491c10f2646da8e6c66f0b8524be2bb855a879b0f344c548718a1a1482398c3a306f90f361e688450f261cc42b891dc8e630f34422879303ea26ec35c887123b220a21e6c731125e0f347bdc4230a450f360fa83cd1375266e87e850101fe166c0eb8f7a92df0c441d28338925f07d44dd868512de1ab429e899a8e631cc449791c1914215c44c5492f824624ba8dccf4b13351cc6091808b01121cc40d088a1125f0e5449789a5a3b625363ca8f9b20a11cc64a689a50246022c04787350e623e9c7cd85590ce20c9a4a6c94d024607d44dd86b910b61ce40fa89bb0d72022c0448855034240dc8ee494d8a1a048c4a685650246022c04481ad238125360fa89bb0d0a022c046857323be219c7dd91e3125e0e8c4a691cd23721cc28f1c08b01120e548e0c8a103421cc481b91c0a3c316bc31051c190e247028efc08b01121ccc3c981a123bb22848dbd1b723b7022c04691aca3b318bc47c51d78e72216a8eac1790ac9474e21185cca3a31a1435688431e9a1b2c318865aa39b022c0448399034222828dac6850d5946be17283cea1731ee43f4491392260c9a837c12d0a413d6e2d985b10069244e33486ac8ffb14342b141f58ffa26942c281f510061e6c045808d23a21d8c31f8565073e1b641be8675125e0e2c3114871811602341c991ae8ffb18fc3fe898a8fff0c0485c47fd8ffa162c0fa86bb10e2021c2b687ff0cea3d6c31788f90c460a1415a91a90cbd1ffe36d839f0b12162c0fa87ff10061e6c3b78871010e022c044808d06fa24bc1e091a901b2197c18482f111f218bc15647fd8c7e07d4401879b0e761ff4423808b01121b6436f86a10d320e7c48989b7236a22842b7819f1e8e079483741f5a39a07d48e8c6770fbd473e326864b01b207c4283859e8fbf18fc36c41f5a39a1f7c36e839f03ea167c2cd81e507c614ec2a3894d133626dc34486ad2393419c1ed41f583ea22848e687df0db2192c32686dd10e2021c28380d91316076c2b88565239226920fad1cd0fbe1b64325864d0dba0e7c438808703e216742a3899b136e473c8da41f183ea07c406c47df8d3226dc3508913133647348e888a123aa18fc36f91d70a02474c4b787df0a7a211c7a351d78b3e197c0ea83e301fe07ea8ead1cd0d8647244d2856513161a8433a862f11f218fc3b18623072e0e4c0ed82850791474e047808909de262c2b884bea3a3473c1cc8395236a25341d0892ea39f1e544238f4aa39b022c04785730b0a26944cd91cb8a16156a3f2c7e50ee20aba8e4c08b011e1564285899aa38f0e7c1ed51c58512188a8e1c62b1315470647c862f131546fe36286650d59232e1578223119546f62d785cea3771af442a91b9862640dc1bf51b7872a24ba8dac08b011a0e541be892ea36718fc32d51b18c7e1b6a8d7c92f235b0c4c1bf51aba0c21ab28d4c4df0a0e0362825c2e50716412a39bc7e10e6d469e03187c7205240043e1800d0491469604784d31025468e04880f301b1468600e8236a33f0ffc2408f88a33b0154807519b86ee0eca8ccc3f908c63f3621b8fcd00f1465e0e881f51e9146560eb810121993e1e030852d10ba3e1c09e5193832e02728c8c2cb07ae0eba8c7c03d01ce09c42378078a31b16d4310518b85960f5c38987a5075d46260ec811703013d262af8f48a30f175c31a41a5822207440d28180a30b038c02184b90141460e0c08185023e) (ReplayFast.packedGroup 6 0x1b40348e6108d2115c7368f311cd216540a88eae9cdb01b403485930b3239b40a88eb29cc339841974e65a4764142730c51900da01a4730845d1e4a397c2ca8ea69cc339947948e610b2a05447544e658b26166473281511d55347669484551a393cbe334832687fb21143bf8fac86670ccc23984751e6d0cce79784771e650cbe0368067065e324c1998e1907f711d470f4333865e019c0368c931c3a387c23b85931c350cbe197845d08c611847148e270b2638aa197c0671936019c0348c7f25be320c0a98c990b264af464b42078ac249d2102c207040a1b9a009c5e105ae1f0c814843d00260ff41fd901906660cbc35486e710854b7e2ca85971932116464b52dd8046006496dc399025d4b663c1875d04e94b5e22a8d34a5ab16b42e75299a5323422969c39906e54b462d385c28bf71dfc19545f78bf619d42fb514f817e453a967c6710cd214c2753c1511d4d38de03680691c6e05346f952cd8d0a1b2a946c69f25191c3638684a2a5970e8c7e952c9819e03341ef83d0a58f2114962c77f06494b0e114904ca0d341a43574cbf98de320c634818f190131be9618c6f032632fa961c197031a31b2960c78120a14afe03680671a3e116c69452bd80da019c95dcc9d08b6324a7e6c015000a3f3295cc06d00d2019c65d845b19614ade73781511d694ad6036806719d2116c67052b388663512951c06900ce4a8a958c1571c754abe22e845b1ab144b6188912ca21b443419252ad84be098468c52aba44a0c92748ce4119ee054474852a99c9a054474d52a79a4a054c65552a39bde4a8c646806900ce4a960a58caaa54701a46f7806719b537be6f7815102ae371a6f7cdef029a38d2950c24f0e3a04f2729c14d1ca5339e03480671972339c0a58c9aa53f0e9441a929d87b24a6e3da886ca533097c68d52978efe0c9a94ac15102ae373a739c4631ce533b61338cec99b3335c1338cd89d2f09a41388e96a52701ac0338df71bda09a4641529180d601a41df831b06c93a86036806900ce394468f81511d414a3e13282611d8d4a36036806b0c8a17ea945c06d00d616b42fc52899eea4a1e00f8254a50b187430f85f2a32307048c85283859240e2371c6e304914a060ec8142a4ff0fd42298434a4fb07fc93dc2d7049149862799111a2221faa024c04924c13ff60278ffca4f30084013802d00663d1428f4e9f89d6111a74ece9f04ca3a7293bc5b50be549d620084aea4e7042c0c9816ca4e31a8436d455f8abe3f7a937c55102e142960e782d9214949b60e2810d027949ae03081cd0e2549a62b08f68a4cf0b3c127526582360522931c1cb02794986078807ea4bf092492ed25d0ead1d9e140876724bb1ea431a4e3d9c7a18d292dc42900ae174292cd1c90d5d495e0d6899aa4ab07c42cf50cb80d2432a929c845102e170a7cfc56f0d760c640b38f9e8ff31fe40cf52518d321ac2882c6450d3e1b6224dc497220a126a927c04b0101493635083b90db9492e28685970b3215940d289aea49307548f948f98b5e44ec47c8620a48f16b42e652318c02169c31585c3097a40163f1881c9b5b16bc14286229b0318bc04d84c3907e1f84261498f8c5a089417b82b092730e941ed493180aa02aa482cd011dce115c77448df848a3bca45cc39710f9228e802807891031ae46c8893890fb21f44c78935120a22e4064802b04aa228c46f9231018e02441cc88811242026c6c08db11b4a181c3088331126224746d6850107a6191432d498f9146236a47fc7f10a6521f645188db073221f445188ff11560244049898f013624944d481671b0d49161cf878f8d3e1e3a920c0970126159a487c6990d6523ce34d86b291b71acc44bc097012a19d4313487d9146236c1cc889710fa249448781670122024c4798d86912f236c1cc8897121624944c286bd247f1b143c388cd8252414244bc925112e490434586bd012e0254447856d10522114355923f0c1a17fc46652438d8a1e1c115904ca483025c04a862d247f44ec44e490b8c5e242a716c6310d99233604b80950c4e16d4466490d8c7a1972479c09b121923b66f78ddd031e35aa46dc8db114648c449288f301260e6443c81671c5a04ec4765239812e025491c523d864e48ee3c3884f0d5948e6315913b11ed26162b8856f130948de2a2851aa46b1714912c81b0f0545de1888129064d3eb618883269c7b203c3894dc99bd6063c6b14dc38efe4132451c8a306dd36ee04b80930b0a159a485c097012a18b491248a3873248c448581290052006c09780c90056095405e8f7510fa21cc2a3889302763eb44458f7b21d6227411e88a30452091471e490b8052006c0979231012a024c485887d11020c64193877d0f12224c18c9236924b025c04991769217242c014801b025e03240158255017a3dd491880910126370c45c89250276370463f8dbb04ca0fc46e24dc3921600a400d812f119648d2485c029003604bc05e8f752462024404a8093120a22d46e18313064e1e143788739121615bc465890e9217372448581510a8e3262485c19d02c6059c03b890f121615244d74dc98a76054c4d7819d02ce243a6e1cdc31b760f9c6e452378d2e04ec6e183389b7736ec6ae818f1b7948d691880c90056095418c809501260c9c3be92351b8604ec198899302ce37626e1cdc306ee36ea91ac3190f12))) (q (q (ReplayFast.packedGroup 6 0x1ac65281090bb613544ca8ca304c607fc4be903919520b5c32c8cbc865f1c0c3a582308353004c0d4806900ce4ae465a41a98212004c034845d1ce5004e160814d002606a416081090296019c19784ef0b32338422a8cde8027004c0d483fb02120b04091806b00ce30ec0a68ce110f631bc66b8ce30bb6164c4cc852d19cd31be03580670b3234142ed8595133214b46a8487b829a113c2a380cd017e01ac033802700460064215928b0d3e1a8c964836d07da0e641c88cd719ba403c0c0833118de21ea670c0671aa616646744c3b82960b024cec6cb1e9e1ab2009c2c10296004a4bec1ff1d5d004e0098109133a042422d845d00ce31f48a781f719c1004e084845d0352004c95a859508b611740338d4d255e12cc296897c933b117495a405d8e02397a009c1090352038c044845b0992117429d80d100d6019c02e80270a8e4ad46848c3b0b2a4abc0e6852d133a004c6ad84af0a9a18742be8d1310160b3c05d41838ac2060a68dc3811f2531d611b85d098db022c044808d019e03340338023004a3ca46368c75070a0a441cd81809a2f0cb48ef44718c720f9423841a9858205340d44c91832e06346c541a98582053c16081a90eeb048c29141a982120b0409183fb00ce052c672877500ce033405f8d171a92165c6aa8d4f0a5a07ec0d48f39199d0fee160806707f632440a6814f1a4932461fd810900d2019c65584611ca90fee16081232546019c084806907f632ac22e85991ca50fee03382c1029a048c9518599257e348a084c3fb058204240a68c909a2f26bc7b04c9180da01a479643fb858204241fd8599029a01b40348c909a070af44ca4ce1819a02fc0da81fa87f70b041fd81231c6e0422648ce6908ea39ba4cac01922390fee0848157058104260368067058201a468f8cb107f604244ca486f832e037c04f44718d8e0f42084c06d00ce11c46a080691962151c084886f03ee0dca437c06b00da019c68180691962033405f859503f6350c1f883e70b32073468b8d2b1a7e0b240778331099621bc80c447180ce01b4034814f19610fee033806d07f634fc64884711a813246033806d058201a46588d1f029633842a383ed06e50fee033806d00d232c416083fb132b052c67048e98d62230e33b851c87f7019c03680691962165c2cc8d430a4e3502197c32f1a7611446a942c191860fec03680670582347468f42c1918634e40368067058223a4649432f88b64b5a160c3fb118634e4197806900ce26541608cba932b019c22a8c9111d33ab475a42c18a5a033c033802511d20b0464e8c7d1d6a3cc475883951a360a4473042c180320094160823691d314b40338c9d19f6174c75888e904562652461ce2708de230c69c8e670b323a9c70f8e509d6b008c00c812e9ca301a403681511ca1387e03680230032387c0978ead8a8e4b4a753c06d1d69399e713846f08d2230c0368f329cbf0a840504e2791860fec0368e271e4211d47934e2780da0fec4618d3900d2397c2cc8ea69187118c22e845707f634e40348f2b1cce16640a88eac87f734e4197806907f61464461845d08c63754713859902a237da461c0670a3201a463f8c9d0a5a151c4ce8611118537ce03480670386073465043fb80da019c6f98fd11c320fec6494fd18a3234e26f9cd390a3201b4033859900d2324c6e581511be53cee1ca81829e73159c2a889909e6f1a243564f2d9cd611dc7374d339fa21aaa235c45f08d634ca6a7c3ed0b3934e603680671a72353c6498f239932117c64e4d4f9a72353c75bc46308c238a26a7c06d1c3611dc70f4d39865e15cc44f859c8eeb01b40338d391a9e1dd422c8d5288db11b479184771e4d11b6236846f1e6d34d622b846308c23cb23bac06d00ce353c6ab4333840640e2197c32f1a6a1dd41998461113e118c0348eb702a239d2758c02300320e6c0974eaba44a172a69cc46108c6117479d43339a6a1dd403683331a6a1dd469c806d00d2165c7558e6b02a23ac279ac2cf20293cc615e88369d571dd423b8d351a72165c0368069256d34e60368f3508ee3ce23bacd35065e1dd469c4e6d90c6417269cc5a3113f008c00c81b3025d1dd669a8d3900d2019c2cb8775195634940a98cda8eeb0cbc69a8d390b2e01b40348067113e1dd422f8cb102a633823bace6d113d1d263a487749cdb165c03480671976054c6744e619a260a5c4744d0f854240ba63ccd4508a634ea44fc06d00ce350444f8d3708aa355a44fc067089e3ca463c8027003210ac6ab859700ce33940358d0700da350406685db1a1e0e5c1c9839b24ae333c0c7889f251643a4351836a9a1f019c2cb8ce5019e02fc6878e6d061a3982687c06b00ce341c0368d410bb6037c0448069196e06fc067802505e20b24133865d1d560a5c6878291070a0e5431e8ccf031e227a755c05d1d5640ba794c0bf0032486a759d03f04913abe12f92829cc301b40338e609cdb01b403383eb1cc3346c68b845f1a31356680f8fac9a73019c0368d431aaa117c6ac4d35865e01b40338e611a6a164c6a18d5908aa146469c4d35865e39847368d351d5e11447594f2590264252759c51900ce34ea757c32f1cc239b469a80671aa53aae21888e89a6b019c22d84550a3234d2736ce61065e01b40338d3f1cda119c28c8d329d531a849484e6d9cc2019c0368d449cc3) (ReplayFast.packedGroup 6 0x173402d8236a74f1ab47a786cca74b046c0a253a38d3e1b6a9d0cfa70aa94e7e3468bdca73b20a443386caa737192c27e865aa7330c4419c53978ae644128f5c5ad23d54e3e8df8787271e0c929cac2f707b14e4e190832300694e463458689164d46fe42791bea71f19b433491aaa71b186c34053838a1219c49c1538b861e0c9294ed29d0d994e2611183249be715dc6f953878bf217d49c2c4eb1f114e0e95f8520a703086c81a52e38a164b8a92bd2570ed94dfe111930aa6fb20a49bdc7ad07b94de62d685d09c7f3b542968e3ea6ef0a84195519ba3361994336923ca58b41747abcf57108a19bc96253758cd24aaa9b9c1230a764dc691d86aea6df04a4972536d8d721a142b891aaa6d714ec4d74e519ca226ba9b4c7350e763e6c362866d064d4d9e91291b6a6c318b49b045538a16154a9b2c22b1609499e09481ed24cd4d8e16e865ca6c308ac63a535f8d4616e4340535d845608a4527535b908e4be29abc68526ad4d661158a48a6af1a2460b53559f362064194934b0b914d4e3068a58a6a3143428d89af08020164215534f82463eb28cdd1ab107219a48cd534d9efe17da9a5c4110246148291ad23506554d26286934780b6015c290534585ee3d729a1cf9b26151bbe37786aaa683206c6ad533f8c5a20a299ec22b0452290a99dc80f0f8d4ce640c87aea66f2afc09d8b00a66b026c0d140a381e6028a999c52d1af14cc6422932f825217ea69ac0fb1a694cb61888c6d06494cae41287c6a65308a452850e182fa0f0c8708564a64f08ac824c5a70d0e4122992c3110d2a1b9a991c22900ee3212990d225065542068408662a63f0c6c98ec6a306c14c6e07f915306194c6611592c7a58e3d1a98bd1d906554c5634c86d8a00b130480285c8a5f31a1c97c531389de18c432f53118c624c3e1788660a61b08ac985c31106494c26115832a881f00cc010840ea60f026c260530582060c328e1c5010cb531d68e186c490b73d5415747e38136216c3f184c0881f103c2008c74a60718c4980c2f10cb94bfe029900f01ee198a933c3a524cd4bf67e786a8a463136c91852fb845246da97cc5ff0d554bde31581a8a5eb0efc35086dca5e712440278498a5e33e0c2e252c786224b1a977c1fb0b3d4bb6828832706222c72975c6110c0a2a9a974c167141d4b9e15a865ea5cb48ec35652e38aee154a970c68f0aee1b3a96fc1ed25a506960d2859ca3ef0e848fb4971802625c296bc01312754b4e1d291f6a593076c1e752bf82460c9a83ed07d0d594af63388324a5731a441d286cca56f1ffc32f52b59f6e44d2958c3a320ba3e9489a52af8d3e17f2948c40f08021732945c2190416173a8dcd1b910d14a067dc86cca4f710442e6526fa58e1aba933c7811f5945f635c917c9e5f20a441c88451f363cbc35552618d3617ca92bcf9b0655494e3be8324a47717ec4225239804208f2918c4e70cbd486e8d68fb72099218e43186aca42b10cc2f1520f87462e4a906c4331c350ff61fe8f46a3ef47247a34235846a17428dcc84720b9466e7cd8326a327074406c518790723e6c7d6517d9052211482e5175874621028b7c013110d453e24285f6a2671a6436e5131a0e21b3288ec6b90d0a46aa880d0610d5d43de34491aaa12b03a49304d818ae2360280ec6912371405607091309fab071c8b741a98bfe06a274ec0f901053a5e74b8e9c91bf181c46f4fd1882a48c27e6c0ef05fd3e4e031920e8e6f18bc39b4f87899616027acc1cd1f0d3d46168919a9e93135c8c34f398d72407272fc0411cbd34d616e928888db34d42364f33839249ba798c1cd22f93cb626b92149e57038c8994f2985be4832497c50b125d09fe168827e9e4f03b47a8486581d62192430c4cf10c12176032885c9aa3084c6a84cdd898e33720c1c1dd030521be01f886e9e43045c9404eb585d647da757c3a510693ab60f190f69d4f03dc90d485181ba21422afc1dd0abd346e1728d1a9cff18bc91c48818d7a2202739c1dd1e9139be1718f589cd317843714e6789d2467a730c6b90d7626aa729c22b055d3946091832a9c6f15142cd4e2784120952156cf55055922be11488ae9c3f20642e24df38d1e1b2a6c9c5451315362e1dc92709ab7180c112862d236d355616e825a9aa7180c112862d04ea46dc40b875a9aa30cfc12c4d4f84120962125cfcd0495353633e85f89a930fc461d4d3f87ea10e269dc0f701511b8e7e686e29a73080c9334c919922364c73f4d2b8d261a243478c369a3b1a8c2244d138d4616b42f9455f823e157a684c0f122013416105823a99cf01dc5584ce38a1a15924cdc1dd133533862b78fd499bf16e401a4cdd87ee12c42514cbd87a60e441e84caf808e119c2e0841898df0f3c8ba83c898db31b4111822913c131b64e0822b13a130ee07f81fb07360c321acc5f70be60d640a4499985ba095a4cac39703f521ee0418081018a0fee0108f88858318ac2e141a98d0e169c92986aa8213178493d401380d206a40098109058211842318e74858301a40338cb708be32ea0d4c01302120b040d483fb08c6166403492b087f706a4034806700263ca46368c6b00d2019c00981a9021216642c98cb91be6328416080cd004600fc06f8cbb08aa32bc1fd829307360e4c8c981810dfe145c64f8725241249cc3a5c55119650fee033801300d2)) (q (ReplayFast.packedGroup 6 0x34940a68e549a57015402c81b88bfb188c73785fc99cf11b469b8d411aad307e1a38680973319dc33c81208b6316c421085cc9713055c0a58ca896cf15042a1896094db1a1460f47cf8bda1a023e5c1e3079d17e635185f8814f0e6c05346d18b6608cc2e7428ba85a2f2a0d6c3a325024132053c0a70a760e647f68925135e262c02c81ad0366493c210837319c6168c2c385af2896500c8d4828b0c86188a341c57308f747041ed40a7814e0e54a29440f9bde336c9528c8c85eb4c0c1ec41f18626513a053c39903e20dcc8ab84110852029c0408ab117ea30dc67386091a51029e7f6850d03e20e542d780a70b9e083410d86810d061ab4422877f209a2e643028b74814f029c1cc8fed03e20e542d7847b0ba250a49a4840f05e911ee210842905eb112417a94190c5e1abc42587d1108a1dfc23d86bd209a20a41118aaf15124ea454e447ba83218bc357884b0fa22e645ba8a6d0d0e088c5b3938f08f62e2217ac37301023eaa113c433184507c62d7927b014e0e647f6850d072a16bc0c581f1237a086ca14840f044e0bd43e586d1174e2f243048a7a8f972e5c5b9860914d50bd6a1488a1081e086c28685af05ea1b445cb8b73170e1a3621983731e1d089ea08822688f712ec79e42f588921ae45d38bc916ca2ec4a28862f209a1e0c3c387d10d8a4ea45dd4227889214345888acd15ba293c574868d07461b4410e8aff086636bc11383d90f5a1ebc3d587930f9e3d3489a847b0d9a0b4c8624227843a089c17a826b202a11ec89a90370f9507c62d785cd07320e5434286ad109e1ed46958fed124a16bc21491bd2852421c25586230c62190c0f8899d0a0e15cc06c817319c54ea679e8433097636be1b98dae9fdb0e542d793a90b9d07c63188643133a07c47f6542184465082a2fc29507b10d8e35e8362a833506454a545d8d761af45c7545b8842143c2905459a48e4b542d68429210e515e31e8622a8970094035944b046e507aa2ad04d28630a5489a46d187464ad48ba904d04f205943be86230aca3d3431885730da14ea6a1892032751514e2d792d50c7a50a43118e6f269951461118a7aa7fb0e8c9ca4d2ba5ae004c9fe8d2aa86f025ca1b4ab3874a0e8c559544f87460deaa26c04d0101512e05f80cf06194b363088605155d05de0bb92cca8930b6c1708622a88f16bc96a863d2406188aa22c2db0521510e0278080a81b16bc2e79439281951068de943fa86250f6843942f8b5e50e2795c0431e554ea6a14943d285d083633e820d275150f6320923123c1468601791a0a877421ca1cc05b0b9950de2008034a86b1004a19d231095d38e671c8df5193205446e847a78c6e1ea43d354318b5e188c3138641285f103c2574e3999ca32dc0ab8e3899cb052c0a68ce49f5f0c4c7d753eb881a12ba8bdc36122f60d72695d3eb28164e5496b47818f020c9260fcd2b183d509e1748256814f0e6c053942700a608dc2d985cc92df1a444b7542d97360e845ac542b87460f6aa10d421272950a62d791e10c4e082ca074d4188aa3502a13c0a70ba5509698590a712dd508e0b98564a843370c3d6541f8026345445f541d8c0e2b9a916c685245a46d2a03c6a3280a1a029ffd3ff280d49be1d18b1696cf1ab4422876b0efe2d9c17b926f056218443178bd696cf41345b3526fa4de0bdca0dc62f05614a3e5f986071511345668a8cef251e3aeaa0cc22324dd09ce1118272a82f088c826541586c2438e08d8680814f01541cd80a721c5504e22d84751a3d438e1cd90e30cc550465748b110c12293aa07c6270c860a42a06c5af0c4e421c2e74fab95d629445898fab1601501618e940ca1c701548714d15a80a3452a06c31f0069502e00988bea8130bac12b53a78d0a4e9a4cec6851339501e5b283ab16595016135825f1a01500e7a2803502561472937cb7f181e0c4c93751318cfe0d721bec3a322620df2a00c3a306f1345676f928f1a294ffe1d283a3164141c61d1837920e21b429fec3a31231044e08981150d014ad682683a325694fee4a893f99176181c4a553f784063f529fac56d25c14fce3448a9ca59b14542b2512d874244b28dcd1b925994fc657c853f15c548d61159234a7df3aac19253ed973e04ec59152f389324bcc7ba52c584564b129f5c01311c54fa68368492983f1a3460f53e784562c429f2c59b0b4616240f853e38a0212629f0c56d23554f7e1d283d8a3ab16148ea44f7a05a13da9eec81b0b954f6e2a59054a57b1e1c95e53d98d3a3f5a9d0d3a110a94f5e9da82b0a7ab4a6c36653d38fae1fa29e8c3c10c9a1b6a8e7d1cf0db11bd62b986f4a79f0e7c6f85375a6ea171266fc5b719bd08fe02d823e8aab19c42aa53cd8c5a4f32431c68510c523fe47f8842a79b08ac41c93b790323e6c1958325024619bc9db8520a79717fc80191b6a79340b427953c781de13d29e2c22b271d4f0e32291050cba452432d53c18f6e1bfa9dfc0ef059a40ba9dec3db20ce3d2a9ddc0bb101615f2886c3112219416e347850b0aee416c7dd532984564ca29acc22926b120c6188869710614ee63e9881c9077169c41d42ab84560bdc15553b7882217227dcceaf1f724c2a92bc22b24ae0aba9dac771103d4ece8ec8326a1f301b487c5225a44a17229d8cad3261a2c929d7c22315054eb656b822514e94eae8b9844ca753) (q (ReplayFast.packedGroup 6 0x7bc39e88050e7e40c439383990072118404f809d1c1a167467185471ec205446e681df1bc2050c083816c9b9b18bc0de8dd31b9a135425b4e0d88c21ef40f28593075b377471c41e787aa037c04c87bd1baa06f40f7873f0e4e0eb40f34c999932323e0a98c7e83cf079c086816d0a9a3d846f085931d6e3c8a0f3c1e718fd0eb603283d501be02643de8dd5037a07bc39f87270e7a113c2228399011237746718f61191e3784510816d02de10c40838813028a0eb49268a309bc337842318c9b1bd3154464a4de19c5615447124ddd8b26078428e8511028512de2a884b7145e44742bf4dd5889e11146f042fd838606fc6e941e788c6375204cc1e70f7a02640c7819707be52920f3c39103ce37743de818b031e02640f285190b3a266c1ef947505fa3312667c2171f2d0bf60c78e0d08c23a1204ccddd03ce1ef40f2809907220bf428c859d0316266c28c844f031e11146678e849bc332046f084631bd136262ce8e730a390bf63de818f032e529404cc3eb03ca38bc2ce87bd03ce377428c844f088a0264790818b032e0f541cb8391191e0bf4644d45d19250bf60e080df011201947098c7f1936322c26a82cb102636243b98e6f05fa3222709c4631bb705446ea4c8f991e384c2318e149b1301940e080bb1016054464d8c870a5a0cc42be90190a9a41fa04cc18f032e037c04c808903ca379c6408d891bc2070c26a805f00ee38c4409877307d621946ed4e3185960fac6ed4e2f9bba113c0f38197031e062c3de85931c5e14742228e731bc232042308de49c5f062c1c8899b0316079c6ee87bd031e01641cb85931c6204bc8d085cf1c5e16b47b34e2f821e38ba718c059089e334e2158031025d333e667846108be334a667cccf08c63a32717ce2f02a2054c6674e2f993e38c42308e2ea9474d442b44de388fe11126eec1e51bba14642ce805903161ef41c8899b031e062c097810f2946378a706c18b1c19528e0ae8153193d378e66781511c6137766ee851d0a7615142a38391072e065ca518de3295a39945b454ad8136399456154aba3a246aaa51cbcd01362b828e8c68b0d122cc26eec1e50f7a065c0c7818b0a2e16747398c8102ba37920f3c7bd03ca168c2a285470a3237740f34de395d21c3604d8bd483cf065c0f285a30b3e399c0c7818b01be02241c883971bc652a40ee8f21030a15342b081e7294a4a541f583df1926325c64a8c8b191e019426483f909660b2c3864e0988ba372a6f1c197031e2dcc57494a520a20fac3be9037235a0a5ca514ddd8f7a07942d185190a2e151c2a2859f1cce47441c883971bba065c0c581e503ba3c840c281811b5e158400e8031023a10ac6f194ab1926325c63f8c951c1212cc8f58bfd08663032a55c197252b4a5422e945d82a2372a6f1caeb01362f5a6eec197031e037c04c808903ca0f546f08de31bba019426483eb07be376c6c482cb038202ec3d1945d0761527e00e949ea95337846f1845d1901529e18c837aa94b3fdc7908ddca3a307942d1853b0b3e15cc8e854a39bb63c84a3854a183c2051aa38d4711712322a99bca91013629327fbc1e5081d1ef60f2804f0f7a03f42d1854501013f361668ff71f99382699b809b168a04ec5fe4e079c1212cc703549f806210aa0d8cd6d1aba357c6b281b11acd52760a58d6a8f7b07943de549b858e0bfa3dec04f1ec601fc24685a28e131ef4384517f81fa45faa4cc04d0b9a08f2a4bc21105c60952a4ac4e3080e1132a49c5d924fa1d5c4138614a923469c21b948f801e005481c44bb89760ac299dd33b0c69522e26c863aa6eb16142b24e8785d6096a706c197031e38344cd8e869eaf3d5c33393749eaf3d5c3554427a91e2bd452386070c1a18445798af115be16b492392d5084e421ca4544f5898e13d2a47c5470d621a6c5798a470c122b7c2a490e91fae2bcc33a860323a62bc29c3c05b270e094411b548d8a0238daa45d45715e5522627284ae900f15f40b68727100d521e2da85f4a90b3d1428d54838af202ea918d2310c821882a40c4ad0ac551fe2b8917ca8fb016ca1b54258d225092a3dc5e10bb23c3a73ec6911cfa20d2804c1d520111c3e02f870e995f12c46574d519aa211349d580330696096293fc4d524fd433607e806703c64332a3cc09505c60362a3bc4cf07f210d2a3ac47f226d51ce08581bd02d9086614882190c41060e08b8182a2430734890547182ae05446e2546f8b5e188aa36c63f0cb9512ea2587aca8d718fc311546982a23902a33c0e700f139963448e64a8cb0e7c1b254638f761062a30c5b523895176196836ea8a70594a165451874250b2a25c793285b0c4c1bd48ff91fe3cdaa14c14b07b54e0e0a6814b19d11b9e3bf86bd06264e0c373541986320e8419b54118c7e4ece183865c86cb01b403580690d4617e433e8364a753108c923537b8bde50227e6c2cd1f993d460e38f509cbf038472f53778d725172823c2d9208d462e0e0918a8837011422f83f50b82106a813c5e1204e0422153d377054b1afc15282a726f54dde41488390f5a3e6c9bb83dca71f15b441c52a5a7861e3a940c101208949ee6708f9d9f3a41428e4c1f9077547068e486aaa18b0c4c80ac1292479192e32580d89fdb193436f4fab8b1245726f7c2e1240d0eee1de83bb01b136be2c2859e9a834ecca154d379c1a) (ReplayFast.packedGroup 6 0x4ac0554b8984523d5a47fc64f1b1522962768dee91170eac34586071f5e48a482e48858d3e193c2fa487990f24a6467d487990f209941308eca90f33b0c1358ee290eb15142154805862a0c9a3f9c6850c5a4b12391d31522921c8a3e8c0590a351de61d5831906f10a862da945684fb1de413e82a08f7b18f48c64779832e0a823a5c197031a36123a3cf050bb63b923a2c2d504991d0e33b91308e83176c16a90728e7f135c73440dd81ba01e239ec4dd089513de7a083a1209d13c62788ed11e02097c77944f189e209b41318ede89e33b1c1338eba8583105416044b7a53624e2250c59b0202167224fc5470d610cbe1978d6488a7008403f43ad9aee37940c78df4865f37640c78dec85fb35bc6b28d7109ae07fc1fa8453204d0a866c7818d1b0d09f60c98e7a842f08a41118abc83df0104150832f1cbd05ae1328da881330e641cb809881bf07bc3a1877881331ef40b58519042e026413e8346816b0bf49534099816a085c0f2816b0a3216742d180990f7a0f5402080df053601641f58391025e00bca2282fd1a15037e06f887510f202748a487050e8607bc0e081bf195a057472d40b5842e05ac28c80990f7a0f541d6849f04fa0d1c05a826b04da32ea13ec27d02d5127e06f87bd02d6146410b805901320f540df81ef0e7e40c486f9167068d0eb61d6815d02a2393a1d6c3ad19510d1e1a3815d28d102d606f90df20421c1405a874303dd0eb60a98d18868f33dc0a98ca285fb05740a88e5484fb01648b3427b84b6095c1a58fd8840f16bc103421783ca05ac28c90930b39081ea2490ce83cf085c148416b8f7a07940b5815903ce168c1d6859c83cf05ac0ac80df0f7a02641cc803f07aa052c0f382fd011209ec2c98e67040e3c84a509091072200bc13e81bd03de1cfc3a2873d0e4e40c43d29473013e02742a682930c5e11f41a38d23096634821a3c56d065a02241a283490942351c697849f068d128604484b31a7a34b42648347a1da0d1c40983b1223a22921a3c2c505aa0a4467e427d99923314666806509920d141a48cc71982070416a8ff4840f037c1ea8cb51962132413e81bd193e081c65984b309ee21ba103c4e5040d09f601f80df03de1cfc3939031013e12cc65984e524ea15342b09273193d09ee28b854502d6037c3de8099073200fc1ea814b03ce0794044859f088a09ec65c8cb1081e070c03284d503de1cfc39e872720622014409809d04fa327c1a384a1194e12dc65682cb07d651c225bc1db0716460a250c2d1052e32b41f29470868f0a4c0e18f6107d615341c88b890afe0b2c14b86c7195a329c8258347199d09f665c816528e648243a5427b8a8a07942cf84450a2e05ac06f87bd013200fc1ea81e701123c84904827b037a07bc39f873d0e4e40c4a3990e7013e027425084b700ca204c13e8d210aa2349a25bcd430aa234f2250c49f1a96135469e427d85260dd4162827d094234442a88d0c89430a440178217069a051213dc0df0f7a3c840b581e7007e026404483d519a2332466581c300ca0fe40f787410e7e1cf48189213013a0b141498125002e07f413d8cc307220a4217ec1e50a8e3f242ce94a102b232da0f3c15702d7079406f87bd01320f540f3859f0b4615142a38e6705fa128401c84b703de1cfc818809f03ca167c2d18e67073200e425b80df07aa07bc39f9031013a01dc0b584f11c3210c44e644b7837a06fca548f211c12373a0b5c29300be07942cf85a31cce037c04483d503de1cfc39e872710260b1494a8f21212252a41c8802f020e05ac148816d04fa381c2a6847c89431ef404c81e503ce168c2a2854705fa167c64b8e6725750bf60f2859f0b46399c29d85730732037c1ea8a0b14260bf464b8c930992128463f81bf03de45843a344a19cce324c26480df1e4242446408107037a07bc39f87470e4e1fbc0b684f30a9a12cc64a847d89ca49d217ec689110a037c04481e50072054417e81ef0e821cfc39e90290df240c403c809f08fa28546d78a0d0a1615b429987f30fee1fec42685530d5212cc24f84a10c0e10dc70c447d8d12218c4ce91b505b2210c40987f109ae14da17ec68903ca07044318a151b5e283428588fe83cf1ef41cc809903ce11f425b87d1037a070c17e8f211bcd1f4606f87bd01320e640f281e708fa00e425b859d0a8a282c222851707aa054402f808903de1d0439f873d0df240c403c809f013a13fc28387d11e42338c9048a0d1116383c71183eb093e382c17988129117222c4438577142a0eec3b147d19ba6372c7fb84d507d6204c1798dc4896f05442c98ddd02ba374223ec1e51932167464d85450a2e11145058c930a5a31fc7908c8119c648246f48a0c83cf13bc0f280df0f7a0e6404c83d50822079c7908d890a76151c2c984b705fa07bc64487410e7a31fc64d9029100a13542968581144e15f4342854d0d5a3d844258c950fa22174302847c991312dc2318f211bb512de790844f088a32220f3c44f088a079406f87bd073202641ea8dd5037a07bc39f873d206220140f38c930072027c04e862f1bc216746718e1d0a76151c7b08e1709a212da6f0c59302ba386a0f3c3d501be02643de8dd5037a07bc39f87d703ce378464cc5931bba32626f0cce319363d8426a8c951b9b0fe42a884a883cf079c1ea80df01321ef40f28dd5037a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfa6dbc1d71af136ce07581c3130136ae26784c91ae635d404b90cc9b4f369c6b38da9a4ba3cd26d3c4e903c6019c17291f3071603e42af8d61037e35748c491e306ae0e6c0f349818bb2099c16488a3001a497a451c2c900c638f23a2c5d90bd6260221fcd750baa0b242f581b900de0bc485d84c9099a132c6b88d7d1af201b41f18d61020a3de46b681511aba078421f8f7e8bd7000400688a287c717540eb84e900da17bc6b28d7b0592099c0dc8649232a03646ba80f918d211d42f28d7307c63dfa2f2c08f098e42ea1f1cd7b1aea03e463484750bde35940eb85eb1ada0f8c21fc43f0372099c2f285d500da369c1968745201a1bdc03c80370286046ca0345eb83ae1b5c86c855d07c645e41a7814687c717bc6b28d7b00da06e44528d6904ce17942f592690c3a06c40eb82ed0dae0f8c1e883cf06361a042ae8fdc9b4f0524932811922f1368e6ae83530291363e6c48d7a9b1b20b431a4d89859a03bc22d84c91e921f543f384f89b0f06ec0a34d859af6353613190d31ac525362f083f509ae10f217cc94d2859037e17c83d70382037a6a5d39523b24e22476c62d0c562bda13ec27d11d9351e9078bc49a632d545e383a117292b3e55f8b2b07562d8a55fc3a507462c72559cab3157e0e845674cdb9d46336c0aa8e3485174ffc1454d2d9e8e2d5267fc15502b605746de4ceb84fe415c9364ce999d2388425a8d7499d312e42588d7299b303a4888898499ab03ac8514c918c7a196a63ec4c908b213e263dc021088d31de258898518e71fa43eb84a4930b12c427a498185ae09a485d495d89d611324adc2d30c6d252631e9486927724ec7688ef304c234a249dc93b04d2098c677493b9d7609bc680416b82d624ec63b826718e524ee13482711b4505ae6d5816b18f924a674b8cd919d1083610682389217242c747826919a9242e137826319ad22e608e818090f321e445c8d2d19d5236e1d2926e917321e4136826f04c633fa458c62f055d227ea2488978c861972013c0270cc6196c84086410a8e1ac444b92070b451d0635c86bd16e91b2e3158bcc8c2f1a3c9cf44bf8c562b7a068c0fb0105009e009889312ee009c331889f0a8e0bc435886b70d3a0fac484929f1275009e06880cd112612fc2c88593131612fc2c986b10d3a004c484889312ee19dc44f8027003210ac28e91bd04363ee496e92d6897f004c4af889312ee1a3c4ad84ef113e033c066806d00d601a40338019004a1a9c75388b1127612fc8b7839b072a0a441e7891905420e8c4b68d311dee236c78f44bf92ee24ec35c806d00d6019c2b886170726238c3178d81013620a441f86cf1b7231ec6db8da710ce1f841d283f504d21b2c25f84d30e81185e4bb893b019e03340358067079e24641d18d311b661b3c77b8f1f0c5609a430b48b192ee033c066836707220e5c1cc890912320f4c47188870756026c6d9489f8ae6224c44f801312ee257c2bb8964913f151c2ce889f1195224e928863f262a22062c9865a90e71a2c88644279e8e3e947a043ad99220eb20dcc8b1129e109c0dc8873124a25a2439c56d12b906e621388b1117200a400d86110372048c492812f072a2d9c439856d125239944c94873924239944c041b98122024c0dc8873124a2612213c8b1003602f404980291102062c0978893012204a41d6854500fe22e40638143081e466c45c86a7084e0e5c1b94893916222e429d905516cd220645c88b11216224c1ca8091012606e4091839b0a76150c4409055084e489c48e48938a82224a485cccd11620244049890b03720e6c0918948929f151482a49499172109c8cd490b917222743068872918315147bd48b1924a079445c80c7017a025466688b103f62304178839b084e0e54440890b129217fc150894e92170f749be87af108e242a460c0c7017a22c40fd81b3199a00b400d88c09313151428e48b19162006c01481f7025e333401688c1a1fa198c21585990a4522c600d802903ee04bc1cb8ccd117202441f888b10c1a22744c48d4711ed22c600d8029025e024443988c11162351e094809b1ad5242e485856d1e962602485cf4b1325109e4858e7f084d12de25b8eae904f19e433e85f28c2f00e430b80dd104e1bf26a0c69702763efa469c3131a8122e645c88d29a8704a46e48dd69a7b07b40948dea917322e4697c69d093d236e2ec85db064e054472c48b991b60da41b388b89a5b09a4138826f1d71234e4698095199a26cc30182a11371349e0c98d8c90fb0324063887d0791348633c8d4c99db358c2e08d6e99d733b46754d19812e02543134d11a05210da686c69b093d22e61c888b890bb21748638f328c8b1a7c322927686534b641944d0b8c1a08a491d905c99fb18fc973946a99a31b0c5c4c60d1711333604a8097227508d62148234999703d4807432787464f54a154127862e049c1934cc98c5a0ac49da85c8998f18ac7ab49d7946e08a44eb4cc58d16407c9854cc38cde0c92660d06125f132263168c889973400c2e14cb58b4e4c92659c20b28f932c634591c0995b229432d4ca98a0a198a653c0ef1f99328e2da862284770a24147823a993f08a484547238cb61c8c32e4c9b9de6395c1988f06993316d43278622992f1af47ae4c9586ba0d840ef94150285324e1cf8378991308ac7ab4c81803e44a263fc051006a) (ReplayFast.packedGroup 6 0x35ac1a18d6d101a35bc6bd8d7508ce011c6b080ed00c203ec041904b091235c426483f51c621f0481487b91cf610646b3928519d120360238d6122fe40ea370c255005e0512309ce0b04de358c6b583491fdd160607f90da8923131c1fb84a4808f184c2c08d7100fa35ec0238d77092235d47b18d6f07ea35ac86a8f7719da007c00e81411aba14a437094091bc235f2370d379152d184e6b5880d1aba16046b8807d20ae35b46bd81b900ce43547bb86131ac633b400f826d1c1a35a46ba82dd1a6a19648bf919504ae0d2c6be8d771af21b8468985290d9230722c0c07d1af603e42c08d6b21aa020c6b1848904da35a469a83f106961ac41b945818b02203603e8de51fc116066bd807d00ce03e42c08d7903ae06e427480d905d642dc04184870cc116066ae8de90b02175403e90571ada35f436481cb01f2011c6bb85271ee620347c38d7520e7121c2298f649ee7203c03e8de91afa136482b8d6d0d920b6431b4de980fa38549bd45819afa01f482b8d6d1aba072c0238d770a4e136403e90571ada1b2416c8639105e202c2c046e58662430c3ab87c90a5234fa309cf731aee013c07c807f1ec6120c6ba84911ae101f66b28d7b01f201f46be86e51ad2434c0418f751ac6113c02782630c251b963728d711af6099c07c808321aa113c2418ceb9ac6184e676949280fb35946bd80f90c2635a43728d7100fa020c86a848319da174c70946e59af6099c0238d77092235d47b18d6f07ea117c2ed82c901f23dd486a80371ac633b40ff9122808f35ec07c917f010643546ba84891ac6011c6b846139af603e4309917f010635d424486e51ae1184e6b2861319d60fc41f48de899d7184c1968d7700ce35ec0dc88a51af20b8407c8fa30cb20a4c6ba86e51ae213ac03e8f291d1a436c6b38d6d03a235741018d5f0a4e33aa309cd7700ce35ec0dc88a51af20b847f08d5d0a4e184c7d18659052635d43728d7109d601f47948e8d1ace35b40e88203066233ac6af4de9a2da0d6a023c047092237a282bcd6b05d20d0c9438f769e63113c237844707fe35ba03ec4eb01f2019c04a924905ce35b406c90db05aa075c0e88d5d1af20cc48f8807d0e3e400482b81ff048e098c6bd407d9e6235dc244807d00424e12830c1b90bb617646b890fb1af9415e86a8d62a09f17548138d7505c6359c16e8d6905d635f403082c5243e203c31c86c91af2165c2c9904b9ac240ee0a98d76a04f0b8c6b3808d05ba35a41758d7d00c20b1407784cd1c7900460e58061066240843e19019207e00441275021801600349505013858a0b7416f8d651ada080c1988ff7849e1c749364ff5837e07047eccd5d06a635b27e6c29505f53ee60a88d5c9f4b0d4c0a48f7b8232438a7b5c0ff1ac203ec7aec15118d13d266b994951ae13c8e1f28eac9e3f054470b4f058a5a385a780c7bf1ba63d4c79f8d710baa10ec2318d7a9def40ec6b54ee389963daa765cd75067a03f42428d6118d23b1e0ae8d769d8713346ba4eb983c61b5c30e8eb78ad21642753cd6b2026358a751c0fd01f6198a74bcf5f1ae93a3e0dc8d7a9d1b019c07d80d88307060c2b0839503113a1622e84611aea164c6bb4e7f83820b2c4094e7b811a0b443e14e73815e02dc26484c7099613346b88d731af235f404b9495114a0f8c6b44e6985920b3c6b490c11acd396e05780b7067a03fc26484c7099613346b48d711ae635e46be83e3292939562038f5e8807100c8f74e4f9ad638d61a48d5c9c6310dc8f385d50bb635f46b2807b281138ae07784511c5538be08b81429c571fac4c24e259aba388e7908d5e9c4311446b7804f089e020270ec5db1af5386607c833d18d237bc135803b1c15385e0a48d5c9c2b08246b18e0f00f5384e6b38d631ad20b0c14a8e129c1f08541088d670436031407d8d6905860a5470784831af617446768e1384da292a707c0331f11379e7c480c500fd36ae26a8dab1af132be0ea8c3a8c270fc46b5404787ea37bc26481b90c261b942e08d6901de37642ed8d6505d6011c21a8de709ce35cc4c290b9195d379e07c806721b603646ae81d72665011e2e0804707ea1f043dc8caf1bce35ca706c26f04da31a43728d689bcf1f2437e87c7104a37bc7058c690c261b942738d691bce1852705c0e900f1379e2eb8d7d0bb63594175806b0f921bf481481b909920194077918f1bce31a407c80d9037607543e182cb1ad937666ec84368dcb35ac2488d771ee635bc8698d63008e184c03381b9114a35e417083f51bde132403283f1187607440e98d5f1aba022c086852d086a1f043dc86e5195e0804704cd731c0f18746b34613892235dc7b98d6f07ea37bc6be8d890bae479c6b487c721a6209467686130d4e420c6b5449181f210b4277853b1c0e12440414e07809e3dda6fac0ef09f137be22e845908a231a46f4cd771ee635ba6f3c08f1ae602346b38d890c3a35f26f2c3491ad537862eb8d6f19da11548f38dd9a65618523b3c2d30ecd375e33f86770baa175c9d58d709bab525c6e9c3431ad5373e7bf8d709b970fe41fb8d711ade120c0424dc980c61c5481c87db002a12a2319c6c70ca618cc6be4333811a0cca6ded1df1abd363607e8d8d089e435a6c6c2d709ae17846e28dbd1b1937161338d7a9b7b178426b9029207e10dc00a81089b7303bc16b826508ba)) (q (ReplayFast.packedGroup 6 0x6ec6bd82691b6e42ea03ec3411aea084c222807b1aca06ec03e81d103aa31a46af8d6d01160b5485d848b84d235ea109c0e901da084a222c5d5087235c42228c690916120c6b784391ae252541a08d751ae633a41fb8c7309e5122e21c8d7101aa112a222c5d5087235c41a08d7500f6359403181bb01aa122c222844711420ffc6b9808f23fe1c2a245c07b1b6e3592222c5d51bae10e46b8807b1aca06ec2408d7b1ade09a401e870f011e1e7221cc3411aea01ec6b28063037610e46ae81df03b207840e98d6d1abe35e46b082d5011603b42228c6908ba3b8a222c445068235d421c8d5d03b2357c04581bb00f6359403181d31ac203b40ef8d6d05aa07846bc844f1dc510e61a08d75099201ec6b28063037610e46bb848b1ac203b469f852d1af2078c0ee8d6d1abe0b5404587c32052054463484451a9b113c2468d7b221235ba69fc3411aea122c6b080ed099201ec6b28063037603040a88c691a7e35b40ed8d5f0116353470a87c3205210ec22780829c2b35341a08d750916358426480ed00f635941648d691c2a113c7b6843a9c2b122c6b0815101a231a26a6c07b1c3a359269fc3411aea122c6b084c901da01ec6b282d51c3a0042245c3411aea132403d8d6500fa07440eb81d518d2357c6bc8d6d01d214b442f4439868235d4264807b1aca14a40a98d6100fa07440ea8c691abe35b4074885e868301ec6b2834118d235ec21c8d691a9a0d0463480471ac234fc6bb848b02a63572245c4391ad20d04634848b1af601ec6b280c103be434c6b68d631eea0b540ff80211eca092269fc4391ad20d04634848f01a1122e21c8d69068231a43ab87c901a235ec1a08c6900f63594227848f090e122c6bb8d711ade176c69f85250a5238546bc44399af60d0463480471ac201ec6b281bb04ce0b240759047089e123c243848b1aee35c46b785db07ea524485c84d50eae35e43e481e1087214a46ae4f658baa176c7b28d70a08f01ec6b28d7b04ce0d0463480c11ec601fc86b8d6f19da00842e98a8308aa3d7c6b84e1583c23572222c0c101050d066bd834101ce35a422286591af90d0670a807b1aca09a40dd83411ae2176c23194911b6f0b546db8d6c868301ec6b282691c2a06ec8238d73011e431c2228dd71afa36dc6b690df1aba4e1401883411ad5437e16a8331202e17549024db783aa077c6db50cda33e35ba863c4851bad1d1613482d70e8943062da861d0be9385670a8d7909aa35c42688d73208f411c6eb50b9817201ec6b285db09aa09346bc81e103c635741988d6c9c2b07840eb8db79aba29060a88d608f3b52546b946e181d6039c109cd61008e31a2098c2cd05fd01ee03d80d30dc235aa03dcdb7042635f403d80c11af604c46b885d7148104c609882131aba01840698e1504ae106435185e91ad235ac6be82cd008e3584075832d00f606ec1a1833f1ada1a041eb88650ee61e748d283b11ae61b246bc855d1ed137666e98d6c9b6f084c6be844518d1084e6ae807b0182034c109825704aa4dec2ea832d1ae2290463481511ac235ac0e881d703aa357c8f88d791ada42e48904a419af635740238f7501063584026804f089e054c6b78ced1aee45fc1fa8d7509923762109c0c1003e3dd46348a411ac2084c6db4a419f7231a2109c2091ac600ec1088d67011a084c03d81bb1ac207440ea8d5f071e35b41bb82d1148219646bd8d7508ea03a4265870e9483359c6b18d6905860a5452050b98e321c8481587c9217207f410482111ac6359c13f8293052a48646b450b984ae4dec2ea8d711af613542319082a0ff0354060848907f70fec03f41318182034c944407b80f6357406080d3026231a47ba801f1bca0952098c07b1aba034c6b5907f0692389a03dc0d302620cb403d8c69088a054403b8d7d1ac241fc0e881d7041248748f88d7926f617546b891210a5a135439087c9087504c606080d304aa007c1048f7520fe31a203dc07b018209440988d7b083235a4136910b1ac501ee06080d300f6095a83fcd6304de35ea6ebcd7723fa05740e98d60888b35ec6eb8d6103a647f42228d6a9baf05746b58d77088b418406984451aca375c6ae86e186921b82830c4d7099a134c6b88d751ae6411e2428f7e888b176413482d70376411c6ae81d31ac203943a2844f08c611bc23a8d711ade11146ba504785ae05446b081d703aa35e46b68331049a1d5c3d490469baf05446b081d51ada075c6bc86c909b235ac09891fd0c62018483f80e900ea35d46bd86df1bae41844169029210601cc54484851ae1420e296843aa0ff07546b682d903ae35e436484d903a2357c04581bb01a602ec38a87a30f5218e42ea825b24460cb47a88d66a0c307546b682d903ae35e436484d90c72375e06a80d30baa375c13d5057801e359c21e85d524453f86a4b808d1acd3e1e19682549ee701b40dc80d923e60b1417482df1ace35946b4820320c209243ab87a922793dae26284dd1aea11d407484f89c6313f485b4e0d9eea31a26eac2111ace00cc015802505a635f46ea8f791af214b46b88de98bde25726eac2c71ed635a269ac1b91a6a35b46f08dd51acd34d616582d91a69378616382d31a6b35a46be810309c242da125c46304d2176c125480d89ca35e220cc0fb05ba095c7ba86a31aba011c6b08ff51af600dc026804f19da) (q (ReplayFast.packedGroup 6 0x35ea405c6d506ae32f21a2c345018a02bc6b685f11aca045c08d8213047635d426f84db0ad6202c6af82131aea136c6b984df1af2154426e8d7d0bee35941098d7509ba35c42f08aa09017122c634915b1ad50d160578d6d101635ac1a28d86901713142f88d6500c6045c6af808b060a1c4c38a880f0fb61b4c6be880b09c63722405c1171abe022c18284c50be2359403187150fb61b4c0578d6d1ae635f4262808b060a018c38a87db0e26203c8f0880b0aa235e42748dc99ae2178431a480b898a00c400e84a907f20fdc6b88d6f0856120c2408e2518d11b4e26284eb09da139c6b88d791b9a35ca057c5f11aca018c08b8d5f01160c140e380af04761b4c26284eb09da139c38a8d711af235cc3ed8dcc8da702bc11d81171abe071c2f88d650116046c08c8305005201ec40585d522f235c46bd882f208e359c369861d1af235cc26a85511b91411e182820306ee3cd4804c74f1d8f40ac141482f80f6099c1348d691d1a31a2369c61b0c3a1a042b486d2901700a4011807b01b202bc11d81171abe17c46b28031069a202c4178d72901700c40578ec712ba35c411d81171abe022c18281c70be235940318119023600a4011807b01b20d3438a87db07f2018c03d84a90a9a1b4c340861b10151b4e36985909d8f02bc11d81171abe022c18281c70be2359403180310052008c03d80d9069a1c543ed8d791d8e35cc2a8857f89520fe42bf4ec79abe20be031861d10174fdc6b3457f92ba35c21a6c95d1ae213242838d748477008c014807b01b6084c06c84e11ae902be08b8d5f038e17c46b28305004600a403d8d7d0476036c10980d91aea137426f8d711af2178436480af105e522a057c2131aea137c6bc84db1ae61544057880b0afd08ee6be8ec7022e357c0458305038e17c46b280631e921c4c407823b1af20d347b6c5d91af50d363648305291508ee7a48031227e35c46b594a10be235942f08063022e357c0458305038e1c4c800811b02320074196834d1a72093c80b86811ace07fc6e28d631ad216bc11d92029e93135c2698f489d8f01ec76386a3028d3b1e08d81191bcb16d434045f19bca3b1a2f4c5e90be21a026f0c07b028d0c16162802f060a378412a4f5d9aea0cf4793c0fd1bd33d746b04de19e4e35f46f48d71060a02e4083802900f60cb418f8f6d0baa193c32884a71af6046c28a8d5d0b2235e48908f590e4235cc3e4861d2106359c22d8de11ae93db618282c51ed700bc12b4f27860a0b14017825505b23dac6b64de9860a3c9c6ec830500620b646f48d7c9ed7374c1824f27860a0b14763c02f04a93ae622e8e2118d139a67ac8d5c8f9f095c253c5e70f9d0c166b282cf1ace0b546b6830507163dac16b8d7d00f6129c6bc86d71d7214542c844a79aca0b3c6b382d71afa18746b982d51ada0c141c58d5f06ea0b246b4807b00520b147b58e8d18d2008c7948d611cd235d405c81070aa23ccc39787db0952129c1fc91ff1ae2467c76343059aca0b246b4807b00520b147b58e8d18d20b546b680231e52358406c82cf1ace0b5c6be802f1f2e0c141e491af063e3c9c08d8fb89ed735941678d67059235a416a8d6d05ae35f4162807b1ed63db41e99009079e0c7c6b083e50c3650541ab949d1ab93db616b8d7d09ce35cc2758d7107f213b46bc82cf1ace0b546b680b9020e0dd41c58d5f0aa23ccc39787db09513dae16b86531af939a616b8d7d00f613847344de19bc20b3c6b24f278daa4e3277bc6d90cea1882712c07b1dee47f2674c1cd03923892639c1431ab9192e26684ef1ae633a432583f718e53b8e0e18ee29c7b176416b826904921d5c3f78f6a805700bc03d8e17099a084c2ea80611e4e00ac6b282111ace02341698e3c80573c9c015802500f63db4046808f1ace35cc16d84e3208b3a3406c903b98d23fde07f8a409edb0b5c03084cd042607f403d87c30e2640fc407824f066235ac6b682df08e13d961e886c70c713c9e0158025039a06fc0e58d791ac235b42748f289c470b5c29685e11fed385623a8d7a9baf35b40e58d5d038e388a6dbc07b028534fe13294668f3b35c43ce85d71af51e766b883f50992113c385c43720521fac79344959ade35c41fa84c900ca025c227821300f613943858d7d0f3a358424a806701f63a3485b90bd05be35946b38d6d0bc207046888e7a892b13bc24a479d89de011c2ca84928e171394277807b05c23a3424a464b842613d62778d7319d213d2222c4eb00f60b847478e8c88730bb4033807b01f60f94747864b07a10fee1709044868305046b541e181fa020a0eac07b058a0b347468d688377400469c407d81a235a203dc07d18d201ec22784391ae2035406083fa80fb01ec1a08d75087235c406a847308d243346bb407b868235d403d84391ae2131c6b98407099a35f431e895c80f70d046ba8213088a01f46b081d518d207846b681df1aba1c2c1a08d75042610e46b8807b1aca06ec06081531aee122486b80d11ac625f46b441e1868235d4109844503aa31a4385807d1ac201ec6b2806303760b543ce8d5d03c23b8c6bc479d887235c483f903a8e170d046ba8213087235c403d8d6501aa023c04580b11ae6357c20381d903b607746ae8d6d1af200442938f89091235da0eac07d1ac207540458d5f03b23ee20eac3411aea084c222807b1aca) (ReplayFast.packedGroup 6 0x11242278481130a35ba38ec11b09d235e40398d5d098a073426e8d7504260c142718d73011e018438a87ef018a0074220807f18d235ec23a84f8823700c408d8f888dab011c0a98d608a0b1b546b742fb84ca34fc00282468237113c0398d5d006201ec3b08d6d0e3a02b405b81bf038a0bec6b08d5f1ad2011c08e811f18d214146b28265089a1e848bc833d023635f23d0c305006211342ea824d22c21d5a282c2e90a091c763b08d6d089e01cc6ae83050062008c01485e9089a31a42ea91fd02a212146b08d751af63ca41098e730e391d8622780731aba0c140188023039611342ea85e918d247f40a884851ac235d46bd8e7304260bec38ec5f11aca17be2f786608be309a42f590168bd3011c244904a85f701cc6ae8061060a00c42f482dd05be0b6c6b28d6d1ace072c04682fb0f86084c6ba8f89090a121c2f846158e3a34e22f4c0731aba008c014807b20891416014802300f603640398d5d005e07340df81c51af235846af9197023a17a412b41b180e63574014807b036235a42828d6505ba185485b8e8d207518ee16e861b805e3e1a30ac1b11ad214146b282dd00e635740e5808d00c20c1401784c509d213ac05d87131af235f43d1880f214a1b24196863b0baa0972282c0731aba072c0468061060a0cc430d84c509d213ac05d8d791afa1e8c85241b180e635740e5808d00c20c1401885051ae606c46b283310c2a0bec3d087c32322131c2688d611aea1d162cb8d788c2b131427484eb243e35e43a28d7c836306c46af811f023a01cc6ae81cb00c200bc2f4861501ae131427484eb04ba487c6bc8d7d065a1d163d290a48c2b06c46af811d023e17a430a45058362357c08f811d0062138c3a285051ac91d16271861b80e63574182803104060cc417d876105050bee81f91151a7106c60398d5d03960e7c13c810702ca0bec0b8854d0e8a186c6b28dc503611d1627484e31af215446b9461b860a01cc6ae81cb00c2186c90f880f00621d146be86150baa18d2412d01910170cb412c461b8062131430d87458bde113230dcd7d09a63da46b942fb80e635740e5808d00c20c1480880bb015e359430d82fa8e7f31a436ad18f1af5186e1758d7d099a35d4830807300623d7c2f8d1fd18d10bee2628031004600a403d80d9089a17bc6be84cd1d963e22057c72d0f4a1d94394903f04060cc413f824705ee43b2039c0af00e635f41758d6505f60b9c6b3801d01860b846b4834521860cb46f0434584ca383217dc0af00e635f41758d65022e357c1768d6d05ce359c1bb8203060a4022039c0af05f635a416d82dd1ace35942f8874f00e6175479a8d85091631a2039c5f10e9e02bc17d8d6905ba359403181171abe0b6c6b38203068a022c1828f49210a186c6b881091b0a01cc634461b815e035c30ac031089917c608b8d5f015e0bec6b482df1ada0b6c6b3837705ba359410183051d8d14162f4844c85f70bec6b28d6b0692378217dcdc50dc20d1405781171abe022c18282fb1af213642828c691eda011c6b080630dc21c4c3bd83331ace0b944328d6c8aff1b842f0897d1ac6363c6c68d7487a71d146bd42fb8dc20c14018801d005e0f4c26684d709a63d246ba8d711ae6175489794751caa113c6b78c691af6463c67586fb0ef6209417d90ad0c290f4e03186e1068a02bc08b8d5f01160c14389877b20020f4c6b6850518d2011c4328d608a0b0d1408b8d5f01160c1405780d7006201ec2828d710bc2458c80b4505889a3e242ea844f21750f4e06b80c305ca359c101810902d235c21a2c0af01ae030c08b8d5f060a008c01480ad016e07240de81c71af235846b68f79008e3ca41748d7d18d235a46b2826502d235c4742873e82d301ec08dcf731af502be011802900f60d1406c81691afa02bc6b081010b024c446b440af815e35c40b48d7d0052008c03d834501b200c408d84cd1aea1414897434d87a635ca08dc1171abe06f40578d71023635cc1a683d38baa52521a6c5f11aca018c08b8d5f01160c14014802300f60d1406c80db0e26203c0b486351af902be0b48d7d1b0e00a4011807b068a036406d80af1ada17c46b281171abe0c142f084d70699046e0b48d7d1b0e00a4011807b068a036406d80af1ada17c46b281171abe0c14269811b1ae217841a6c34d1ac206f46e4434d81b6011c19e8def0e7e31a208dc34d068a046c08c8031089a1a7c6f2434d869a35c40b48d7d09a612746c38029004601ec1a280d901b602bc6b685f11aca045c6af811b060a041c018844d0baa0f4c75b8d78869b05a46be85f11aca17846e641699b0e00a4011807b068a036406d80af1ada17c46b28063022e357c045811b02320c1401886d51c4a35cc799880b069a1a0430d8cbd1ace0cb410190c30e9e40fc81587d70f860a0c0b4857e901701ec057880b1ad93cce03d8119023602bc6b68e251ae617548bc8dcd1ae1389630c880b0d0137366c38029004601ec1a280d901b602bc6b685f11aca045c6af8305099e37240de8d61008e0cf46f786e318d137260459017065a43c21e9c0630116072480b80bb065a40441e983751e651b56014802300f60d1406c80db015e35b42f88d6500c6045c6af808b0236046418280310daa1b5c3408d79039218646b984d10aa21c543ed857f8b6a15fa6c3c029068a17c46b28aa1905e)))) (q (q (ReplayFast.packedGroup 6 0x41c16d82df1ace35b41988615224105d617f8d6900e635740e6811b1ae214b40578d5f060a041c03d82e1047610d480c83df065a0cc46b08d6d07d203fc1e4817503f50f7e17f8d6905c208ec0398d5d039a046c6b8852d060a041c80c8151293a0cb41988c69087235b217fc0731aba073408d8d7100c20c1400e86e105fe31a40238d6107be35f421a871502a61f24238cd771a9a020221ac08d011e38221efc6e100e635740e6811b1ae214b418285e11b8a042217fc6e100e635740e6811b1ae214b41828265040b3874084d1a7291e10f2057c0af021235f40398d5d004600a403d82e1047641140848d7d00e635740e2808b023635c40308305098a139c27684e10e2a35cc6bc8d750f920812057c1091afa01cc6ae81c50116046c6b88061060a35a437084710e2a1f2405784e709da13846b98d791aea08161fc852d1d7210d2057cd690dc201cc6ae81c5060a022c03084710e2a204417f8d65040a35ac1988d6d065a02bc0848d7d00f60f7c6bc8cbd023635c40398d5d0a5a071401886c70b0615342a884af1ae50f7e1ef8eac88e301cc6ae82ff1aca08141988d6d065a35a405781091afa046c6b8807b09aa35e436b8cbc840b35a4057811b1ae201cc6ae8023005201ec2388d6d0a5e13142648dab040a0362297cd690dc201cc6ae81c50116046c6b88305020e406429685291af235dc2c9866288e302bc37081091afa0bfc6b280731aba0714045811b1ae201841828023005201ec23890850e26217c30d87d70f4a14b42948d671af235dc36980d90c3a35cc1fc84a90a9a4364363859507620f5c6b04471823635c40398d5d004600a403d85e8840b0cf46f440af8dc204246be82ff1aca01cc6ae81c5023635c4182810700f6035c17682e71ada359c1988377015e186c0b884d50a9a35e432a859082130bfc6b280731aba0714045811b1ae20c142f084d7021211c46b486e10afe081463483311b9235b2238c109023635c417f8d650bc201cc6ae82db05be359c6b6820320260cc47118529040a35e46bb81218426164c6ba4109823635c417f8d650bc201cc6ae8107004600a403d81210212036c10986e10f4203646ba8d690662137c26d8d6d1ad635e46b983e5222e2172084c11b1ae2135c17f8d650bc201cc6ae81c50116018418287130e2a40043e4820508e235a46e28109002a04ec21e447180e6357417f8d65040a35ac1988d6d023635c426b81c5060a022c0308713101e04842f0807b08e1081608d8d7109ae01cc6ae81c5060a022c03087150f921c4c80082ff1aca178480b824f1b8a00540ff8d69086e358c22780771ede31a2090c11b1ae2135c17f8d650bc201cc0b28d5d038a022c0308305020e008c014807b187a0cb418f81210a121e8438987152032405c80087c90a5a14bc6e2824f1af235a400a81ff040a433c21b87591aea01dc22d82768f43046c6b880731aba041c011802900f6036c10980d91aea137c26d8d791eb235ca17fc02f05fe1e8437089991ad11e8617f87a1005e2e6417182e905ba359c6b68d691016186a5ccc2ff1ed51e8608d8d7100e63574011802900f6131426b84c91afa35d417592810c673c9c06c42ff805e0bfc1748dd304a90bfe17f8d7a8c37046c6b880731aba022c0e28107060a40642948d770a5a35e403083772316122e2ca8d6085ff35b40b2811b1ae201cc6ae8023005201ec17f82eb091617a626284c91eba0362245c0730236059417f82eb0476179c2ea8d5d038a022c6b88061060a041c018801d004600a4017807b0e261c5405d87a50f923e1430d91211af213b406c8f5d08b610dc1fc8d7309161b1c2c88515280e0952245cf511c0d0bfe5cc88270be619ec09041b189ba35d208dc11b00e6357409b81b11aca361c634848b006200a40398d5d02360cc46b683050bd217543d08d8718d23724196807b1ad60bfc6b483e510a635d410983d100c20ccc6b391df1abe022c85d8713089e203c3198f8885ff361c63487a10bd2175418280310dc2099417f84eb1f12113c2f590ba85ff0c1437087a10bd217546c38c6904ca0ccc6b380731aba046c1988d6d065a35f445182ff01160f546de42ff8dc2228c17f800d1d661dda6e4c2df05ca35a46b386e104ca0cca0d8cd8718d21e8408d832d00e63574030802f20ca525c12a8d7b1ad2359c17486e104e235b40e581b1243e0e843bd949a9b0f17a42ea811b065a01cc6ae802f008e35840df8dc91ada0cc46b28d8704aa121c8138d749b93361c0398d5d008e35840df87a10bd2008c014807b0882121c7518d751af6036410982ed05be0ba46be8d69130235926c3c031003a379a675c0c51f111e863d08ceb1ad91e863d08c69016e17a42ea811b065a01cc6ae8031005e0cc46b28255204e3a5a675c7a118d213140188023005201ec75180d905da35f47af8ec28f43131408d832d00e635740118029005e01ec8fe815120c235846be8eb51aca0cc46b682ed1cb603623b0cd6d23e6359a38ec0731aba008c014807b0e3917a601885e908991c768a481031ada42dc1988d648bd3046c19680731aba00c401780d7098a13a426e84eb04ba35e46ba8d7d1aca073410984491aba113c2f483d318d1046e0398d5d00c20c1408380310236131427484e309ba35e46b98d75039a023c109871520321fbc2938d770e3a) (ReplayFast.packedGroup 6 0x35a41388cd8849f01ec85b8d55049b03fc6b082419ad60d247dc423b802201ec2948da283770b24008807b0df240fc17d91fd065a05220bac4ef04ca0b2437085d50bca35cc21f8d7a824335b41ea9096823f31a4084811b802236da084c0e51ac2084c6ba859923f902be23191e6815b01ec03594791ace1bec3bd86f70faa017c0dc80d9216e0bac1748d691afa35b4370827109a6469409883a912b501ce08183fa802300c408d8d71015e357c00884c509aa133c1208d78802301cc6ae8023005201ec0ba8d79002202b46be84ed01b23d7408f81091ac1047e0dd8011015a35f421a81751af208ec090811f1aca046c6b880731aba018418280230052011c4528def18d235a4893824d0f8e1f2480086fd026e0bea126c11b1ae237bc0568d7d02ea35e409084ed015e357c018947704830bfc6b941bb815a35f408f8d6502ea35e401180290212358402388a518d209946b44109802202b46be843502ea35e411d811f1aca046c6b880731aba0184182801d037e05443e18c6902a640a423840ad80e6357400e80ad1ad204246b081511f2231a2084c01102ea35e401180af1abe02b46b490dd1aea048408f8d65060a046c6b885e11bde4cec79640ad823635c408f8d650bc205d46bc8011047604840398d5d060a008c0148dc5021206fc6b08047232a31a46dc8d748023048408f8d65023635c40398d5d060a0904056824d1afa17840088d6d05be0b946b48d671b8a363c79a8d750eae1f2490b894d1ae63d846b740ad81ae048408f8d6502ea35e408d8d7100e6357408380ad04261b846ba8d690e3a0b8416d813d1afa359c38f85e103750936090811f1aca01cc6ae8305020e0bb41738d6d1ace072c19890c88483048408f8d6502ea35e40578d5f00e6357418281070ac235cc0478241049a35f41768d6d039642ba126c0af1abe05d46bc85611ae61534090811f1aca046c6b885e1217d090606b812102ea35e40398d5d020e02b410986e11aea35a438e813d0e321f5c13d412182ea35e408d8d7100e635742948d770242046c6b880731aba14a46bb81751af209040df848a8483047c6b2811b1ae2093c6b6824105be0b941768d691ace35f404682030bc237149414241848210d41268d7c848301cc6ae811f1aca09046b5832d049e35b408d8d7102ea35e4030830500f61c543d48e1d04ba37146b48f2307ca3d946be425d823e35940578d5f00e635740308305005e0ccc81c8d6703fe0e2c8ee91df1ac6480c14983d51ff235a2120c11b1ae2047c6b28175048235e2127c11b1ae201cc6ae811f1aca05d46bc8331048309041278d7d086a13b470e8305023e35940148aa1202d093e120811f1aca05d46bc80af1abe046c6b880731aba018418280230bc209343e19017205240fc6e2824f1ad200540ff90dd086e358c6ba845d21a631a2126c11b1ae2047c6b285e10c6205d46bc80af1abe008c014807b011a023c0fa8d671ae613942b080d921b2187c9574241823e35940ba8d79015e357c08d8d7100f6035c120808d011e359c6b982e70ac235f42c8861f0bc24abc0fa4241848235a4061811f1aca01cc6ae8061060a00743e1903f049a35f41738d67068a430a126c11b1ae20c142f08dc50499090608f8d65023635c40398d5d00c20c1417082db1afa359c2f0808d048234e208fc11f04ba0b746b486e100e635741748d6d0396413a12ec1751af2047c1718d67011a0c1416e8d690dc201cc6ae806105d235b40e587150fb609ec38987a501ae041c017807b04ba35841eb882503961644363813b076109ee0578d5f023635c42a6856110c235ca12ec0731aba05d46bc811b1ae2097429485951aed097608f82dd1ad21b840398d5d05d235b40e582e31ace02341828107005e209208fc1751af202bc6af811f023a01cc6ae8305020e008c014802f00f608ec1ef827b1afa129c21a84ed04ba03641969019037e072c6b08d6d0dae43640bf81f9079d09ee1ef827b023635c40398d5d020e00bc1aa8c6908ba3dac2ea843b0f8a3e1412a832d24c637621efc27b02ea35e408d8d7100e635742948d7707be35f41aa8c6902a2122a1efc0af1abe047c08e802f0f9d0d5608d8d7100e600bc12a8d7b083236246b442ff8ac212ba13dc1751af201cc6ae8023005201ec6ba919509be18ca11dc023005201ec06d821301b2137c6ba4175805e05d46b2823b05d23e1c0ba8d6504760ba40398d5d039a046c6b8852d015e357c08f811d060a041c01791210e421f2413d9019011a023c0078d671ae610f42ea825d0c3e0d54340427b805e0bfa11dc1751aca00bc6b6823b04f61b846b482dd05ff1e842ea825684f735b413d811b1ae2041c0398d5d0476448439087c90e3605d46b281cd0a5a02bc6af811d00c20c1401790191cf6003c6b3843d05c6175421a825d1afa0d7c35086c9134109ee08d8d71020e01cc6ae823b22421c843e4871b02ea35940e6852d00c20c1413d90191cf6415a13dc0af1abe047c3708d6905ba09ec2ea87a0847705d46b2863b1ad21b8419680731aba07340178259209e09520bac0731aba05d419883df1ad905d617f8d69023635c40ba8d7d0bc208ec0398d5d039a14b418281070f42408480c43df85fe35a408d8d7102ea35f42f0823b0ae601ec1968d6b07ca0f4498a83708477046c6b880731aba)) (q (ReplayFast.packedGroup 6 0xcb41a88e68808f003c634801100f63e4c1258d6d065a3c7c1e883e91ac1003e03d80671af606e403e8d7d04c6003c0238d6905c2191c06c4047801e098c2ea807f1ae201f46be8d7b0372019c008807b008e35d42708f6301b235bc17582e705da11546b28d671ada45fc1338d770dca31ca023c00f04c6175403f8d7100fa35f46bd81b900ce01ec264845b03060bac06c84e7068a35cc3f583f91a21003e13185d500fe35c403e8d7d1af606e40338011018603ec07e8d691aea132422d82ff1aca17b4007826d1ac635ac0268e2704120cfc01a84a708060fcc2068d6f086e35cc8148e2a801f098c03e8d7d05fe35942f685e71af603ec6b480fd1aea01fc6b8845b0992011c6b0807b001e35746fa87ed0ef621947d28d6c801f0bfc6b28d7b01f635a407e8d7500fe35c422d84c901b6098c2ea8065008e35840338011037e37d43f587ed0fce40a43bd843706aa10ec432800f07f235bc6b688131ae6013c6ea943685ff01fc6b88d7b01fa35d407d8d69018a030c0dc882f079d098e03f8d711af606e41318d6505fe030c06280fb01fa20bc6b483cf1ae90bfe03f8d711af6098c6b285db00fa35f40dc80471ac2019c03d81831ad201cc17083b11aea03646b984c908b613b41fc870b1af1060e6b2807f00fa35f46bd81b900ce01ec133818301b213841828d74830735ec133807f1ae2176c03e8d7d008e358417382ed1ace35b40c18f3485fb013c7ba426380fa35f40238d6105d63a1c9119409243a3fd46b3801f1ac63dd4046807f1ae201946bd80db01f603f46b48d75058e0a5413684c9205d07561ff84071ade35cc233898480ff3a8c03e8d7d088a35a42758d7b0372011c6b0806700f6036416282eb05ce0bb46b28d671ada099c101807f0baa09240c1d03f0eee219203fc0471ac201f46be82ed1ada07041738d67011a11146b48d7b05d635941338063058a1b840c18d7510ca1dcc40984c71ae6101c4ae407d9af606e4033801100fa17542ec85d71aca35c40c18d75042613340ea8d63009a082490e803501860fcc1ff840700fe35bc6b9844f18ed07566bd807d0bae35c42ec8d650baa07540618e0f04ad07566bd807d0baa175c6b881831aea133410985d91aca488c6b382d3037201ec03f844f090635bc27c864b0fda138c3bd90b71ad209b47e6407f80fe479463d418381fa41ca03ecd7b05fe01f46ba8f6322fe35dc0ea8d650306358c13182fc830701f46ba82ff1ae2135c6bd8f631ade11541fa84370f8e40040c181d51aca03f4033807b1b1a35a41ac8d671b0a3cd21acc4fd217907560ea81f503060bfc6b884d71af601f46ba8f631ade11541fa84370f9203f403281b9008e358403d92231ace0b4c1ac8ff50e2a1b847188d6886b3488c6b38d7b1aaa353c6b482c31ac609b414a8a4c83ab0bfc6b884d71af601f46ba8f631ade11541fa84372052019431881b9008e3584033801100f617dc0ea804d041200d42db85f306b21a8c6ae8fef292e3fc40df8d691ace35b43708e7a83ab18c417f85f7030601f46ba8f6301fa019c03d937903aa13f4a3c41d59af601f46ba8f6319da060c07e81b900f638c4709418380fa07846ba407d85fe35c46bd8d891ad2034403e8d7705fe35c46bd8d891ad2116c10980471ac212346b783550f3a40a46bc87eb092a13d203ec07d03ea0bfc6b88d7b08b6084c26b80650372011c63e87eb0fde40a421b843b07f214942948d731af235740c184e503aa1c5203ec2ff1ae235ec6c48d6901f6116c10984d70c6206e403d85f7216e01f41d78d6f091a35dc63e87eb205210dc21d83f90a4a20346b943af85fe35c431885f700fa35ec0dc807b1b1235a407d90b708b6084c0238d6106aa1e748148d790fd6139427a407d9af6362403e42ff8c620bfc26e865a85ff35ec0dc806700220bfc1d78d6904ce09b46b28d63009a082401a83ff081652621d7c2ff1af606e403d80fb216e36146b242ff9af606e403d82ff1aca0ebc6b480fb216d0ebe98880fd090e020a17fcd7b037207540238d6105fe35e40e183df1ada0fec6b486e1075e21921fdc2ff1af20f7c6b686c91af606e40ea806700f603ec85e8d671e6a1d5c3d4948a87bf13646bd81b9008e358403d8db31ad20b7c74642ff9af606e40ea80471ac20bfc05b81c1037a35b46d38d5e85ff35ec0dc81d505fe35a437083af07be35744c090610daa35da1d7c0631af606e403380110eee1dcc81f91a5049249f46b981fd1ac6101c026803485ff35ec0dc81d500ce01ec07d90bd1d1a359c16f8d6d075e0cc417f43af9e6a1d4c3d1874f0fae03ec008807b075e10647e183fb0765106679a874f2056080c1d18282875f004403d8751075e0fee6af83751fbe15342b08d7309a6372c25443df808e358400888651ada3ffc6b543cf8592132422d85db1bea1fac814903f22810ec627382e11d19060e6b0807b038606f46bc81831abd0d562648451220d0d162648e211be90c166b88d650592084c2628d8f1afa13b46bc8eb919d23874a4842ff8236357216dcd690dc2095c10482111ac6359c13690a284f707340e78fd8805b00b46bc84cb042648846b1803b1af611d4137825d80f2458437e402d89d211340168d7708e6084c1f983ff080e35bc6b984c718ed00b62748e671c2a35bc2269495007a00b46b98d7b049e) (q (ReplayFast.packedGroup 6 0xb240078c6904ca1b8402f807b011a080c199921f0f8617543b2880f0df202b46b783ff016e3a7c2238d7d01ae329c141863707aa0e8c88c8d6c816f003c6348003006e359413280471aea1be40568d6f00e635c42278481037502b601e84691c15011e03f80731ae201b400180371aca0b240078c6904ca1b8402f807b09ba011c6bd81b901b20b9c6b3808d015a1f0c19986f90baa463c7b38d6e815b011c0398d7100da137403d8d7b037203641768dd6808f04240398d71023e35f40398d7109ba01ec0368047015a47cc6b380371aca01fc00182c9001e31a41328da8808f02dc6b9808f00e635c426e807f00da000c01b8d650592003c63482650dc201ec0908333008e1d82090c0731ae2042408fc5d50e79011e03f8003006e3594164800f18d20994370801100f6011c80b40ad9ada073c0e080ac821335f40398d7109ba01fc00180371aca0b240078c6904ca1b8403d844f090a06ec1e98d7b0eee20b42ec8f73026218e41d48d6c816f01cc6b89495006e01ec0398d7100da406c00182f11afa02dc177800f18d20044084914f23fa052435190c0821301cc6e740b780e635c426e807f001e31a400180371aca09940b4407f801e31a408d91fd00e635c4036807b20c235f403f8d79099613446ba8d73090a406c32488a080ff41846be811b1aba02dc0398d7100061b840078e671ade01fc6ba84851bd20f8c902407f801e31a405b80731ae2000c01b8d65098e11a46b98175292901ce008807b00e602dc03f40cb865a004403d81371c2d02be008807b027231ca039c0371aca38740078c690006099416486e100e635ea03fc14300fe35d400180371aca0b240078c6904ca1b846ae80cb0baa35ec03984d5015d032e6ae807f1aea000c01b8d65001e31a46bd85db03ea408c057cd790b2e37a203fc003006e3594164800f18d20994370845d09923874371407d80be1f0c3879127207e001409d8246808f0cc46394037806e0bac001930f006e000c0078c69008e01fc16282e31ace0ba46b6800f18d2004403e80af0ee621946b58d610b3205048fe40af811a1b840078c6900be204c73f81cf015b1d146b0407d85d635f41748d6d001e31a426b84d91ae235e423f8d7b1ade463c37d877b10ca165c6b04047806e0b8c6b380030dc2003c6348d7b04e2011c8518d62808f000c01b82eb1afa35ec0078c6904e20b8c03580110412011ca3e8d6f08de0a844508a850bae35c2023c2090006003c634803705c60bac16280d7019201ac0088d73015a463c6b7805b006a1014314403780d601ec01b8d75203635cc03e80471ae101fe1388d7a80fb00dc6ba806b00f6137403e4047806e35d4035807b008e35e426f807d9d1e0362023c0371aea01ac6bd8003001e31a403d81b901b213846be85d7059a33a4812403780d6000c178807b1af606e406c82db1af6000c27782f1006e17bc6b84037800636243288d7c800735a40018d7a805b1174705402b9e3e3582001c00f18d2004403d81b90006175403f802b1aca093c91082631ac600ec0168d710bae118c6be807909ce13b437b8d731af21efca3b8d6b0a5a38d4782402d801e31a401681b08057000c0dc807b0bb2176c6be8d7105c243e2001c00f18d2000c0358d6504d22324001806d00d601a4690802b0d460d840348d5d019e003c634807b00f900ae6b58003005601b403585f7019e01ec79183e5220a0f42015c00f18d201ac6b2826900da35c40348109002201ec6b6836505aa47f403984c91e3e35d42cc8d608007003c634807b000609a41378d651ac635ac16e8fef048235246b04003800635f40dc800f18d201ec0c1802b1aca17dc16b8047217a03646b3811f05be023479a8d6d207e00dc08d8d5d23fa072c19890610be100de0078c6908de11dc6b78d771cce41847c98d788057060c0018d7d0372003c634801100f642dc262802b1ae2209c01b8d7509b6137c69a8d731af202bc7f78d630496052408440af801e31a41fc80af0f8a1e8c047846305ba01ec196827b0dd203940848d6106a6048461d4037801e31a423181b90022084c1258d631fde082435184031ade0d5401e87c90dfa382a015c4c505ba06e4008807b10a6110c6ba825d006e032c128802a84bb003c63482dd037201ec4298d7508ea084c12e41838372003c634807b0306359412782dd2442358c131824b1ae2214c0168d7484c7003c634801101ca04241a08d608497003c634846300761314008807b233201e46b986f709ca1efc6bc843b2106393c7824183800635f40078c6900f60b5c02390bd1ace047c79a900d0dee060c6b884d700e5060e0078c691e62003c6348079007a046c6b791fd07fe1204223404785ae06e40078c6900f6035c262804700e635c442984e909c635d46bc8d7308ea179471e81c9039e080c6af8d6d1ace0e2c90181ff1ac501ce23186e2808f003c08f40038372003c634807b00e60b846ba80d90426131427584e709da35c46b98d792152023c3e390292002000c03f91990076358c9108d650ca6011a03fc00f18d209a41378d652442358a001c07b037201cc6ba800f18d2139c6b984eb1ae242a43e486fd0f8e4004814808f09da35e4262847504260b8432b80471aca17b400186131aba35ac03ecd491481000e0078c690022000c01e803b1ade358c7f782090806) (ReplayFast.packedGroup 6 0xd321b2c6951f5d0d666f185f686ab0c2c65443539ab64ce483b434d863248ca1a5c68f074641d494d8fba868b151c28e43438ade059c9d0413983da50aa09ac139026a402a003c4e1000d0d0630085a70c563e0c160433f83da3d2c19ed06728550cce2d386010bc50cc62c29314860b06a420892f9108a1b9c42142ff8b1a457217dc09b0ae23d5415842ef8c9e4632175ccad0cc50ba6046904085c74c848db42dd9d3239240a88d0085b715cc67142d78a8e1ada164cfbd066d0b16345906284eb1d6c13a4283845209b213dc043082e1c2404f426d907e1b1440d878704d909c6316822b102e09be3bf826d99861712134c5a50cce38b4311416180c2017c0b04263a11246d212ed0e50c4d09562a0895e849f169c3498672849b0c4c9f741dd8bfe1a1c81a41879fa6219c3c987fb0aaa0dea0c0c181030e07742b1424ba2e63e22123c0c322a5090607980a8847716bca1d85ce842718fc6c5421187420eac5d4420589b612ba101c4d123f107fe41c866b0b8507568eb8ce0837f014487741bb951218345f741b18c5e18ac581418389ce49d20bad3d70b8905b61148313206905a6a1791bc82931ef41508f692509050631e946082630c1c33141218c86451208fd3570d121a1c4c88c1313264a9208dc1ed223504260f69258820b08a455240cb8d5e057c378884c817300c4010812e816f34dc05b8dc702b632aa05bc155029e323205ac0b519b502be1889014815b18bc3f1407f8c5e026c2b8885a80fb19d48e9407b8c6251ba039d4971ed217da023c3390a4e20d201bc3ab063200ae09d8541245900461d29394801f19f433a835c8017132c0e78812800f0bb490540058996038c259855102da1cbc80887db0e0a128c003809e800703b48b44001823635740078c691482000400180ff1ad20b2c6b682c71ace0b346be82c91aca02e408d8d5d001e31a40028d7100161bdc780823b0a5a04c46bb400b800603fc6b480051ae200041658d6d0592359470c8ea6800b00041658d6d058e359c1668d7d059235946e98f528003046c6ae8003001e31a47fb8001016e13bc00180bf001e39cc0824001800a3594000811b1aba003c63481511ad635841a19102800b046c6ae80051ac607fc015800b0dee40341238d6b0002000c06d800f18d2017c0a880cb1ac2204c1f38046801700146b1800f18d200ec015811b1aba000c06291fd02a2358419e80ad005a002c6b740058056046c6ae8003017e003c634801102a2358419e80730dee02b46b780050eae40fc80087c9006e02340478d67196635ca01bc00f18d2000c08d8d5d02a2358419e80ad1ade47f406d805f0f8649ac0578d791cce35c422e9125005900160158003023635740078c6902a2358419e80730dee02b46b7805b000a1f9c07f8d6923fa036c12482470baa032c09d80371af635c44c081d509023a7c6be4005801e31a40568d6f000602fc05e801103fa001401a802d07fe35c2039c001001e31a408d8d5d1ad605446b083e70056000c06d805f201a011c40980cb2186346c6b34047811a022c0068d671abe345c123402b8006031406180bd1541002e8cf8d708003046c6ae8003001e31a408f8001001e31a4005826b04ca011c6b182091ac9002e00180db001e31a402f811b1aba35b40e5800b0f8640fc40986f7000203140158d6f00e63594198901705f602dc2ea8071005a447c6b840738002003c63480730076358c104800301860952039c001023635746b681cb001e31a402f800301b6002c40986f70186004403d8f1f1ac20cf471381211ac5002e0008d6d0236357400180c3017e0044046808f001a359c6b9800b1ac6082ca3e8d6f008e00ac37b900d00e6389c6b240738662091a023c0030186003c634826504aa3592015c003001e31a4008807b015a0cf4015400b8002046c6ae8d6d001e31a4135800b1aca0cc4459400b9fc2000608d8d5d1ada000c0078c69008e359403e81091ade01fc008808d1ace08440478d73000602fca3e8d6300160004196811b1aba03140078c6909de01cc6b4810523fa048437b8717233e35c489081318b2a35e2090c00f18d209ac00180db1c2a01e2084c11b1aba000c0078c690212047e7fb8d688213046c6ae8003001e31a403f800f18d211a408486fd0fde37d2084c00f0e7d01f608d8d5d0396000c06d800f18d2017c40986f7016e01cc03e85051ad102de08d8d5d1eba000a03fc33d148101f608d8d5d0396003c634800301b602fc05e801100e635a46b5833f069601f46b1803b04d63854387407d8412100a039c003001e09346344047865a046c6ae8d6d0396000c06d80c5001e31a48fe81511ac20cf407f8d6904ca011c6b7919f1ae2117403e8001001a45ac69f4047807a02b4234870f0dee00348068246806f000c06d82048007000c0078c69023635740e681bf1af235842ca91fc8007011c6ba807f00e635c400180371aca0b240078c6904ca1b8405b8d6f007a11a438785eb011e0d3205bc1091ace025403f80731ae201b400180371aca0b240078c6904ca1b8402f807b07fe02dc3e1808f1ae6138c06c82e71afa047c2ea85eb089e3dfa08fc0371aca3db40fa40b780e635c405b8f89016e01fc0398d71000600dc6b286e109d6138c6be8d73011e11242ea88a28213011c6ba807f00e635c400180371aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c11b425580da14040988254816b01ac03380b507a2321c12f8c8a87a309841358e0084ab01b403580670032009411b90fd07d624ea067c39700d902fe35d9062816b01ac0338df9190a09946fd406d804a006405a806d00d6019c05f80cf061a08dc43c40cd893e151c46140b5816a033c12a806d019a30ec035806900ce3ac46819293121613d205ac0cf04aa033461d80b5093207b41cd916f27b60dca12ac06d00261264035806721fa095449481ed0736221a12ac0cd017e0e6c0fd406d802622fc3ab806d0a96233a036c3d1002601b4946877680db0f443bd88d507a2004c34d897112da0954035806d0bee18c400984990cae4e9ca3289088ef7004c87487778d3625b21e8c77724a2235406780cd0eee4944358869d07a2004c24c806d00d601a434d890912be0e9409d8e4b1cb2176c72e47778eae233a3b0c3a128be3d023abd07b01691d1e35d938e8c370c4430d469b80da019c9f140b58d36151406680bf00d2019c05a9171016d1a6e3a3869b12e24a8c091801300d601a403380b505ba3a8429d895f0d12399491e8919062224241ad931f1d520e7c4b689770bc24e9a3a3c69b12e2004c24c81e50eae242412a8f47109e1ed496383dd04360bc43a3475780d201ac1ad839f00264ef44af469b936e1a6a3a8c7611d9d1d1e0358067283d1a6e7b880cf019a243c1e88499121e01b40358013121225dc1d287570d661a6c3a3896c89334b5c24c894b0ea2006401293a904791d463a8806b00ce24ec45d47618bc23b4a3acc5010cbd12662ea84990d4e4fec3a8875900da01ac328475980d21d440358761073e0d6c483875909311d8631887610c7e126442c89568ec317549fc84988eb3237c45d475780d601a464d4499a5ae12644a8475384d6341a3a8c37325ae126628080670a961262173c2e70ea230c43078bf08ea318243018bec85cf2a1c55486011559079e310862705ce079a3a7c13b28491d16853833a8e7f16cc10485ce8e5f0e847d792290bd51c861df91b08e3f024c8c941979b62065c752471d87fe120c675471993fa059c5d047178d0215762ae84e527d51c4e0b3905a8e1f131c25984f3205a0282385c5450a451c267a285208a2b071c7a883770f3e1c9c0b745138a2a144c01a4705899a13e237dc5a303ae166a374d0550a024fa2003c6dd0b3a001c2cd46e58a8241a2371c5070cbd1b8663786de8daf1ae435e8b9a8dab18ac8dd46d382aa3a6a34acf3b071d19ce04590b08713076c1c488b88cd3422435446579e8e3d3c95c46538d7231d2328cf1b28f63bca314c5bb095a18a2324d405183d18ee04682c70f8518e6144946e82eb18b417b822502e9157e2af899b0a3916462c88c070c5e2c322c8c62d0c562bd2269c2292586180c9b343cd87360e4c4fd83130d7a229c4558a27143a134c1e68a130c761484284867b0a1a143c2c88a390d2618e451a85d1046a08cc7a2463b87360e4c4fd8123072e41443bf87ad0f06206c45588a7079a284c50e8a070c9218ec17882b520ea51ac51e463b873628741c989fb02460e5c8288783103622ac45383cd1426192405c8a2724623e244868a39086627541b9924f1f5118e632385a72005164615087bd056a50ca269c39b114e22ac26983cd8a8a0f32269c39b072e28741c989fb0d7a284c31c8a2f0ca215b426982b50f7a44ec51c83411469134e1cb839b072627ec31c865113aa16443de85af0b7610ac027805b00aa134a31cca07144e194c3be863b0c71194e50989d50626289c9618325146a086c21092d5089228e4219837328863ea22c8c39b072627ec1898397140e289c51786510b22189c3108a3d04f218c42bb90708ca311f47b092750b3e192e06280d503f518ee1d0863b13dd19262d785b5146a28e4323c6010b4e0b0231dc39f074628f435085850db918e681b8f4d0a1a50b40b2937519c628f42b9868f1f750cce30084330d26205440e88210fa60ccc9898f3c85930b241ed46339f5a3edca28461f87421e44a28461b8d1634ca30ad2fd20a1184e44e862b111d17c6595862b164917be1ee907d0f5a19a494b45ed91b62dd22f5c6870c0e1aaa2f4c3a30aa9179e508860713911796a2583da8bc704a44f845918c7e33f47b086208aff166c2d185730afd163627384ae8b07054c1ed457f83ca12da26ec4dd1fb515561ed906720b914c631582828a5f09e4150449980da126496b418782ce15bc0c345299f3a0672250c4a103f61672292cb8d20a21e14378816300ee2a8a282c3db0f5a1ebc3bf8847122513ae09484ea89fb37dc27ad3831c7513ae0f688d289c71ef494282a089a70b0c9118878867b0cf48da42d585aa0b4476e44d1831a50aa262cacf1a6106060c085688953142c2bb8530894f0eac41a4495a77211e2003c101000d12363068c9e891713349e34435886a1e3a238c265242111be2588490879f0f841e744458b6a221206ec03901b9110e292927e887f1b1c536418983b2062207bc0f7233910f626693be887718ac80244398c5a394a21bc62d24ad10d694693c28833053c67244178b1e4382205c31d26bd102630592ea88070ffc204852087f7015c7e343e7825e01644c543e589a212c466e93d31f150f8e1ca839b28890f7e02a840108550f4e0708d0e879f0e0c83c43b18d5e211440b884723364d2c0ff43af8742) (ReplayFast.packedGroup 6 0x2f3a3eac56d14111f4e5f68a0f17b61a24862454f8a1a4dd2299c50b0a9e14ca3e7c9f10ade2db21ddcb73174e0e8459c43b9877221f41dd47c98b161b723e3cb730eee21023e2cbed0a822f6a3dfc04f17da2f6c5f18bd10d124f823d1c54117991e865f3854117b11e7e28691d4849f093c65c878708221dd4828479d845629123c8cb1726322b0a3bdd3510ff91dde1158ae887030e040c247098c064bea009c0130e111c7e009871e8a27004c28940078026001a1fdc01307f51926009864885d7004c175475f8026337a090c01302411d5e009901a8e83004ca3e47278026501a391c0131eb51c1e0098722840f004c10346e3802631fa360c01329090eee00983ba8d7f004c8e4469b8026229234ac0132805195600994048c8b004c85e463780263ca2314c0130ffd17f600991a28acf004c8d4455d8026452227ac0131f31036600980d8806b004c01a44bf80263d1224cc63f05121262250c435174912660c286d8882f161497a43eb83da0f721f4c01327c90f469e28ae087830b948d843b58c5a12fa1d8c0130d421b741e391ce840318fc2c2820103d21d8c33b86a128d6477c9ba438d83da04a49604385a306159a1c1c5a706224c94929436d8b4a09e4a354343a72e0d0a190c5b50bf90a367bf85fc84bb004c7d591a9256d0956172821900a6333a0c2d155030a51aa05ac63f28da02d432d41cf84f245520bfc60d0bfe2a120bcc0130c7e196ca368d911dee18848a48675236102d600986a124e2452436c40ab8c8a3da417740538cee4fac2ae915c809f004c35c86bb0d7a02d4027897512f625e45f480ab0b5e2f5c286828d04aa05e40bf817d142a097425584ad0ac200d40fe828f1f1251bc09080db06420e4c5758053013631346228c491896073c16884d50ebd0c8605a838304a909761c2913a84ab004c35c804f016a02ac35d8be912f60e442d7850d051a2f5c6718569072612b4575939304ba0e3ca378ead072a192450a805304a9097600986b90d76013c5f480b512f602ac2868569095612b42d7828d1f120e4c5758bd70d7a0a3c30e8381072a00d450a8053020e026c61f8c4f1892312c26b82d90c6e071c415872702e102ae35c804f0d762fa42868bef01564d4429d838d05422fcc19086c10d7e17fc1d840ab80260db402786b9016a1aec5f48179142a05fc5eb850d17de25ec1c98aeb01360e1412e822b269202ac620436d8d72013c35d8be90a1a15a41b69350871b1ae402780b50d762fa41c88ba90a1a2fbc33686bf0cd609e41448aeb04564d543b682ab15110db629d86b9009e02d45f786c10d7e0e4c57593c50643151c5fa429b8cfa0c6c7568622851b10a492d8520815724c4028852080a702ac49880530ba509fe0098513290200d20f4c5850cf619d42b18619040104de2c2863f0dbe0e04a35404f912602d40f4827f026e14341468521009e16149ba92f51e420db46288c53029a30e213fc01303d214341468521124a04dc05a86bb06420a6c2d7945b27261a047f486a10d3216149ba87fd082e3c841c2838309560db4a378c6118ca318c6298c670caa02341688065039e09fc26a80d901b64eea14dc1e90a1a0a34290842b08020a6a191c22b141d0c86009869f0b6a193c340832106464e4ca1b8629071a15a2198c5730ec50bfe2d7946a851b07a417f86990a8e0a3217fc12303d2143409b80b50d821afc17f8f7f0b0a47549ba841725ea3c84250853b06da31946338c530a5a466c5ef42ff83d20a6e2c287fc851b004c2c28dbb000e080213fcc670ffa14b47bf8c6484bf193ca3042018b0a1b620f4c63f040219d433c80b503d2034c06b83c1051a47ec018869483d3004c12f86bb12d209fc36f858b01b2036c100869f089602d433a91c515c62f943508b33026e2e844b38963072a51ac8d486e3141a3cfc90380f51502091462f8c5b18aa31646218c5d09ae07a416c809b1e4909fe009825f0d7602d44b483c301b2141c32d425f816a080433a91c5026e0314186923084ab026c6234201816a4f447d580130d7604dc5d08969016a19b4332863f23624a94540839f077e0f0c5f28b3301b20914371833705e2457a0c2c5bb291104de1c880b480f709e403d40b580261d0435e80b516b61aec5b6891d0c7e061433a8621095604dc3b183bb06161b8a09bc0130d761af45b687410c7e061433a8621095602d45ad891d0b1e04da0c2c0130d7a1d0405a8b5b0d762db448e91b105fe0ef409bcf9928d902d600986bd016a2dcc35d8b6d0e82161448e86c10cda199435f850d0ffa2dac24e84ab0a823d2c5b491bf247a21143da81230bc61f742908411097a13bc92a859f0caa07948e386de816b004c35d86bd16da1d042c2891d0d320cc42a3800680db0e541cd8ac280d70e2c0c2404180820a6c100809d0e0e09fa011c3e9195d00667bd81428027004c035806d0d6219dc011801925b61472035c547002501a62a08e648027004c2a2869a80cf048c69940258c561d1a009d40b04aa25c4009806b00ce0dbc012893a8027004c12a806d12be3d2c422877f00d23aa448c9417072e238a034c255002625dc4af8f4b108a1e4c2a0806d00d601a409b835b073200940368023003245bc097812907d602d209bc06d00260e7c1da8863123215cc2bb896528a6338a067c137039e37c2012c019004a)) (q (ReplayFast.packedGroup 6 0x272201bd1b5108a210c3c9803704220eaca5383bb02ce153c127421196de0e5c3c8403793e200dc5054191864604cc1f440cf82660cf41f4833d0d16069410880cf0a7614cc0c88ba313fa0b242b981871f762e84433936b0efe4d3a164c04f0b3a166c5ce924b0c560a345d04191863214ec345804f094212dc16481e50b3a15cc7368fbb0bfe183443388690f261e343bc94a7066e064499f8848896f0c6429d84b703ca16742b981531cf912de25b8ddf0a4e282a250ca0f094207942ce85730abe061c5f1850d2945128630f84a1049d14ce0278b6f16b627c429981e50b3a15cc5b48fbb0c5615c47f1453396de12dc29985730ef61f3a067d1b5108a210c3c985ed0776529c127871925a607b406743e9834a2fbc50a868b009e2f5c315857107d2418a19ec1a504222cec59a8b1713ce2c8c19e853b0d0a195ca1581e50b3a2cbc2b9862b0ae21b3a32bc7ad165e18ac2b88fa0867b07b419e432789b240ba164c3190d160f6c2aa84b7064e377c30f82c90f5a17fc30684d90a4e3ce40b387930afa1de4404903f1e6914ce0278533216917b65ad92df13e104ce1cc81328a9f4c641cb8ae287d318345444323834a2cec59a8323162d04ce1f4870d034a08442f68133006e2e7a099c18b0f02033c1cd8319006e2b84115854e819f0c647a3901d0cae37c44228847019e136401b81330f26513c5e68025100d1e0601b8bda8e1b069410883e90bda2d6c3df8f4710861e245b5813b12dd17b60d28ba916ea17b42a08be08bdb0c643458df123ee052c91e454fa84a054c3c045338c562da21f4cb3507360fa2294c13b06320eac294923287770eac7a69037077620d2294c78b1cfa1e4c1ddc5730776529a250c4b70c3e15cc1ddc16519c50a360b3856f05190db6a4b934c84d309e41344323891a295a146c855206e20f2127d2e917c508461278b23049e08445ad424f8bda0e8446d8b3a834b224c0d24013a93e004a0d2c069072206945b98bed12e601a41918bdf16721284509854f049e0a345f383318b0a1d8a146c78f17e2169c34b850b06623e7a127c397073e1f1a0d2c069072214a40d2853307690696294806909421c3412781a5249a1ffc19141a586da06941cb828d063208ac0ee83bb17c90a3631f869f0b6a0a343de43bb8a1a16149ba876302ca0e7c42041a5a3a22ccc1158585034a441429d8b370bfe19a21b6d1d1072e27645718585034a441429d8ae70bfe0d0e0948614849f01a4109824e8647362c326924d0b161a847d584f50ace198a127c70d0a5212840348397049e0d0c18c832302ce0db4285822b03ba0eec420436d82ce013c115887306da486a191c63f009e282c191850b10e607742d287fd14210d0e8e8804f13ce2cc4189822b0a160d0c59b85a72795093e8e8804f13b22b8455a850b06862b9c2d385ff049e4c9429d87d390861aa2386c069072e14a4561822b0e1a2db42c29105249a2dc458b87c586220772386cb6b00d20e5c294850b158608ac027863f04262c5c188887303ba16943fe8b708a675044034452996de12845078bdb0d120c4c3e2901489430e64034424f8d120c4c2d385ff049d0c162d3868706090f464128ae4877749145ee43b18c0e2faa12ac6a10e4101a612a83b10ade01a41008be680d301a41c98255076215bc1008be315c6047c3d0822b26dd01a612a83b10ae22f5412a83b10ae201a21d8c25507620eec1c983d1174e2ba43bb81ed02520cac3c287390e1a068a1e8c3d1173e2b442a08689045604a41958787109e1aa43068a6e87a30ed41e843bb84aa0eec5d38b7303da04a42a7852887770ec412a84a1127a2e7c5ad85410d1204a41dd861489430f44315806996d22f34094806887c71fe42ac43d1809e07b441490b5108a0e7c7a592f90f1e2f721ddc5ff09410ec612a818b009e2e8c5f687c517b607b43448f4b235641f4422877f0fa604a45b7832b07260a8c572425587a20954509880b141d09561ca87dd065a0ec41cd825515d20eec5ef930d0622350212ac2550a760f8a12ac7dd0d160cb41d8839b1e8e1e4442288430f261fc418c832d0c7e080412a86750c4609e47a0837f173e4fb42998ba08fbb0ec41cd839507d21a8412a47bf8a822daa3cfc39f22690fa655a8b170fba08ac84443b192d61f143618ba317da2f6c7a587bf10860e542c2878916de0ec41d78b3487a3013c1e8832d0f3e284c5078a0b23a20fa23cfc39b101a1e7c1da88148f3f0e6c0278311104215045d38ae9261a1df43c483af24662dcc1cf879f0f1e1e843f18bf09043013c9b08ae087c706941cd863f04aa19dc33a851b28d6188464083e3286920561cd832d072a2054415804f29562f7a1e8c04f07a2284c5078a0b0d120fa62a091ab0c5628221e8c39b101a0e541da83d116722cc42a0882087a320341cd86a107d21b7436d858b0c9a0f421f4c3c5078e0f461e8853b07d22d9c4b943e98762159c1f443d1902a20ac1e88bde9057013c921804f21ee2ba212ac63f040206168d886d904aa0612406c39b0f8a2b9440688258c5e2f42410c04f29562ce240ac04f16e643dc5b5480d809e2fb487b8bda901733444e447ff8b0a25a22a7c16502ce153c5f347fd85de1a7c14647ed82523cba3f1c50b19691f7659c8f4b1661001e00386d8834b14344d793750b0a06923edc56f0ae2) (ReplayFast.packedGroup 6 0x14ce9a8853290bf30243178b0e90bb06c45ff48498c5618b456942ad8ae2026c156474d9142443c310446b88d6212464e47498e921d3242dd2050e7a196a3edc62f14350866450821900661f6a281c5030b45137626e844a8a27490428985648fb716ec3ed44478d724e721e8cfc11fc90ed61da83d08433111c74f88a101ae08623edd40f0c41060601884ad0301124e226849288af115c76c44fd9c521f6c6ab446d8136506a197c32f197d09867488261255111ae27e81571bb505ae673846d08d605aa429ce711cc632da424d38319750db631e87bd06da0a8241ac63d06410cbe6a18261065d20be24e8fd090573dfc90291e08ea71d4c68048279dde055472445d78bae17642ed8f108baf3ba42eb8ef4904b3bf477d84511dfd1d4e774845d1dd909963a992ad19ee099476447539dc21d4c760475b99e633d42288cf082d711b463c4099925202640b54421884234a478a845d1e1d09de3ad82768dd3148c280948d0dd21bec7ee48218a82307240ac8150ae215b44ef481593b615bc577480d901a15c42b689f6901b2de42b789f290171a2408f856f0ada285a3afcb7b0ae227e2158c6c320ee0bdc1584727a3da1d7c39348098d0e1a245dc44d183e2134482848079316048c20891cd1a6507fe3558845108e205c0ff4195a8a206547d047ff8a164c923fec3a128a20634658438987121a023fcc77f0e4708a498542b18332088c15843b982520ee419545fd8d5e213c3da884b0eba0bdc83b822304ee055c9b843b984d6058a095c12d02561c8a1dbc21b1989091e12385fc806f1a9c01b42e7876e0ee209bc1e9026d05fe0bf82e68e0b03bc382472f8d0e1cba254c68f09510e2633c838880d7076c03547f7834a2fba09ac0610269011e347804683ab1af40ea416d8c1a05b2056c57101591f760e48806815f1a2c05746e381d639fa001c1c30005037e07580de800b072400245a981221b8a155c62d0555081e66682068827104c2d485c2871319fc1c4937487a702241e947db829a39d23eacc090ae228da1e2c14520be144428e435b878a15c41ad47d182ca067a3e7c7cf139615b44e747cf8ae21efe2b78a8c8e9715045a3473f8d121a2c5a34719884a015c29146dda09a4c2c58e432f865e1d2c6938e788bcf1a1c2f3461f8c3e17fc3068a788da32eb42b88a048c9b27b42b88b3e8be71c644e845e78d121a2c5a445b18436173a299c5f3135d0e262c2838888ff43642cf438987121b72210d4131a46118c78543c5945615b450d435b8ade2ffa1acc3a515110c361ac865a801f1e04007401981a60062184c3c50c9a49c209fc421027d06ee3fb886b1f7504fe2d6842908fd003e0dd89bb001d04c62808c90801f06ec35381b9014e16c42998655061a1b4425f813f0262198c32d830906e6174c8f59409001d04fe0dd830d0a661a9c28385e70b6213fc1cb81b90da212fc12b803507260dcc007865d237a455c09080d3027e0d6c47c92c90f964822007c1b90c520af400785ce8bcf14cc0dc86d1097e16c432a91ea8ba7035427692ee861b06ec2e9865b0c62420433181b90b6214cc32a85e7061a3e8c2cf85a30ae614ec86c850d133a47ac3df45e78cb6198c2f384ed07de167a2f3c663061642042d881b901b250340f984af0b0e167a299c01d085214cc39f45d38d4e06ec05384ef06be1efc35c85e70822174c8d085328bcf1f3c2f387d11b02507452247d194fa181c5e945338b6206e42e6867b0cea14ca1afc5b10d46491c96a85ad270d003e00781df06bd1f3e3088605149a274c6c08a90851b3c84146425784ae50249b147c984ae50246d647c78186403a1afc67d06bd1cfe0dc85d30b9e10a43914361a89a510c2e9435f8cea0d8439f835e8f7f4b34947473f8e7e509a1e3c6a1078e1f223d0c54117051e468da884f0f6a21143c983a304c650c483a4781837202d23bdc41f0d2906ee0dd817f0eef14040dc874f9c6e0bac4a747198ae22a3a389c2f121f91c3654f86071849187e5e1860714ed1026204861e8caf505c54f461f9556181c61944098bfe183455743b1895e00cc148417f881205fc20483b11505086610c86248be714342f6c181022215a22dbca37161e026c604455f8a7a2a5a2aec63d27650d7635185b50a1d094e351835d06be094c09f90ca8a1f143434041bb8c7a06ec32d447f897e1c9a0ddc6a324ee06ec351848508fe262c0a4424b8aba196a0ddc63d0a1e22042db850f0a7644140dd91b5108a1dfc125830f104e157c95f84028b6f13fc32d424b8d46092c93b450f8b6e18f435185f30abe143c1ff851a8b6f19ec2db854f0856146a2afd12f0cb506ee0dd86110c162aaa2a7c7d10a3914ce1fd8520896f150c5f044a183c603621f4c57725950f9e33f8655075b109483742fb8c5e0bea19ec56f0e25044e2a289af07ce16d40894323a09a476483a425184a217e2164c5b50e4d0a3608783ac849f4ae498893de842327642b88ade83231f6c3ea8a0c830f0c449c04133806e2ce40678b73063206945fa83ab0d222fb41cb8ae917be04ec7df930c819f00dc5d381a517ea2ce406792671425033e01b81a517ea2fb459c8ba707361ddc3a78bde806f084409980cf0646064401b87bf0f0214ec0c383bb135e1df49a741878f420eac02781870aee1b2c14642118266064450789f1091a))) (q (q (ReplayFast.packedGroup 6 0x48c4388c8922fa2354326406982521b92033c62b032a2e2403380690ae215b435089cf03d314340f4838880d3019c3158195001e09048de86a703fe0ef4208841502461c2c0344181877a048c0ff841120c6440466086890a76147c33f82ef1709019e0ca800f0c5616dc7ab8b890cca15c42b687fd060a019c0c08a31145a4ac41d1827910b218c465141818c562e243fe83050ae2065400789250a1a060413485451312153c091906b059228ea134c62b17121ff42b88195001e46f4299853b0d5e211442188171e9a170c4eb8191a5620e8c13440678ae2104420a8313110e064440580670e15221e286898b10e248dc29d81231cca282a3fec571138919963158b89001e45f40ff83bd0822048c438937712151936644917d1fd6418a2dbc5b70482065453186bd001e22ec31583c983fe4404208853b0eea0ef2184c63f04bb0c2412e86d8832b065466883c9032a183433288b9048218341148b890c9a0e4c4438b1905de0c4c0ee8b408ccb0f240ca860d0cca22e45a24665832a0f24306905d22fa2114326877f0e4606542468820879316dc0ca425f84be0f220cac665032a17fc3058a91026229f20cac66514b21a2c1208a7113961aac42287930ffa32246ac8a470726065453347fd8cca2964345824114e21aac4228793139646f419b8d5907261ff45334665a37a090431586650c1624f42ff891d92521a9c489891d0ccd24f630f813114dd24a62b88918923b247435c83d0923b10240988a8887a31a2c41487ad074a0f449ef491993a604c44e4466794ae04c452f46658c5646f43338f570cca15c44e18c6d072627141d089cd0276228a332c62b22fa07fc1de8411082a048c33282c50e16013a332c123048246f4353870b0cc9199e1208a550482271c2b8862b19120b1452186bd0726298a332c069167507fe0ff86670cca48ba410c3931631201e6448815017e2bba3edd01513f119b664489da870f41744228817070e201c4d74343946e20841a18b948ba71f6c4f045bb8a8202ba1f1c3110d723ed21decf2f0cca19b46994387a0ba45f4422827110290c7e28e854f19a6146a0c0c50d030101f603e8fd684a70c7c129430b818a174a183c56f07c50b7e0768ee2854b1b0c152429b870e0a6a011c2df004509fe920827e84830904181c17928da18fc18383030616196c3ab83bd0ec6163c1c885ba922706e431f8435121f470c0bf48b984523312326c8b90c9a1d9a485d3f320c524265c48a94920f3f0442c4241872e09023e2c55d0811090e18390fc848346f412182410f8a217c0078c89171229423f6cc8915ed1f161208243001e0e643f987c5148e12347c647c58fe618ac2db947f138116de3158b8884830e648de82430f8a1f542db8a37161e2aac111885f001e02a462087ec815324c469d824121a202a4438847e91f33dfc41a47c5873246f412187c5001e4174422877f0d0a1ae447c90630be6505c1c8875e91f30cdc3178a1b044623de094832a8f8b1f1447b84ed8a8a14044a783ef09d91f161cc8ae50d0a27841c88afb159214f4862424384861dde1b6863d054232440399497061a453c4c5410d89b20432326c68b203d14be29782ae848746f435382430eee05fa121d1bd048619345558aaf14c24ca43e2464da37a090c353836f073219341148ed08c9b2c3c51b85b70252088c6fe90d11b31090e12191bd07320cdc82e88450efe193413889c122ee28fa121d05d108a1dfc8de8399048622e45c446e993161ba2121c3910485193682e88450efe45f432688eda2ee4cb2471cabd11162b2245cc7230ecd0cde19b88b891bf08ac526470f81c61c3a25bc541096d060e2d7818291b72774576936d1601235635d8b088307189c0c1946e80a7014c310412b8cf604ac29047a38a861e8a467cb2516324ac45a248c9a6fe3f3c2f548c38b323a92276c65f0b461bec0fc812089c31384276859a859f0b3c85044c18ae2130245fc571260d22ee2b889c68ecf18ac3168ab6866f18ac3168a468487417442186850d720cdc83188bb04862af43178b3e84870eac121433786b61d7c1dd864c848741744218789108a1e4c42c8e6d09b21a1444583190ef20cdc13c824305421d9c3178c0491772dec3178ac887a30bc41e848b9949618bc54748ab92763e4427848a7813635fa039c63d054201cc3de48a58c7a16d432e889f260a3242281c503249d12be1208d3b0b4512664ea8a930136293a144c289095e1262451c68b063248aa44ec89d145e15b450e489d8ae215bc600488f844a4bc2443c67d0cf221cc142946a910b2bfc04d8bfa91033a54722815119f51c5e2a08afa8a0741b42818f74842b0964a4b821528d5193e31f91550c4219d41e043c98c9e328c88293a3050a0f22177c69f0b6a441438b82ee844f089c5fa41d58ade07521e0c3c110e521f651c857118150b9633a867705ca1f2a439c63f10fa46c2312c6bb0d7a2d822ddc179030a21cc257c67528d50f262c583c8884b109443844938c4618942dd84ae837f452c0df80c5092521f68a686d8805b00ec01643418ae20d0242fc8ed10bd1f2e96487cb0ac90bb631689da85cb0bb417286228e4b1c940b848738c7e51b432d9445006608120c2c63f0309033e353860b019d21ae18c83a11be121860f6819c819f470c06747dd8c561b12086c10d0fb9) (ReplayFast.packedGroup 6 0x23e43de43438ef61b0213fc36d02fd093e33b867b049d05de0bb827e867f00cc91c4337a8220b1217ac39900cd0bbe2df82c584720902127c3c128d508c6316888e83d33c742f08ef8839f3264a4b8444830f1aec3f14181845619a2033c5bf00cd04de2a286e8819f1a2c0c3803a80d30e5c11c406780ce00ec034813704364d4c985877d0efe3d343d6823926a6182c2ff86a71226060431e8141019d06065d78bd3181a1404127413780d2019c01d860b0bfe08e49d982430c7a2f4a034c06700d200ec10d8cc50076086c7ab8767026e2d04150825f028209e446741378076086c0ee8313104101a601d821b1eae00ec10d8cc5072e1d9a033c03b0436019c3158f570c1641245c4891c80cf019c306860b00d224f209ac63f238501a6181806900ce183430585ff0ae218ac01d821b0472199c32987c48197148402b80bfa1e604ba034c0670c1a182c315803b0436412448c40678076017610d8cc6807701748de803b06b6019c05f8067007646f402e824100562eb450d800f20ba0b243af884f0f6a21143b5839315e20ac42f9403ba37a01740158a1b00ce003c09a802b237a017401d8c090d42003c50d81e901962fdc1c9806916f5019e01591bd00ba286c59f85bb17ed00ee12091bd00ba00ac5d68a1b24ce2cfc007917d20ba2114164877f16f60e4c57881290656088c19b402b805601748de803b06b6019c05fc7d50d4207a2033c05d237a00ec2b880670056003c51186890d5606041c989e10a8217f42f9403ba37a0174015803b017e003c09ac129077902fe007917d144628dc34490630d761af4515841713f100ae0158241237a017405f81350ae200ec2dd873f0d4e2d541008b4b0d76244c83141358ae246f402e873f048200ec60e8b47040218fc60880530d7646ac8c3853b0213048c28e40bf805615c48de805d00ce00ec88e86b907a21d2a015d1bd0482017403389ed144602fc1ad802b04021f52015c311074a00aa05fc05d237a27b41888a230e7e00ec05f8a37026a27e409b8109146d04de02e91bd058a1aec09b8a2a826b0c4435e83a11052461c85a878b02960ce205fc6b9223a0e94073885480cf019c0078241237a01745db8689140a1b4401d947f178e1a840f480bf17790426353891280a719ec0294067a37a090402e8bb7140a16ec595403b80ce46f40e7839306ba019c00781cf0c5e04d402e91bd0726174c82e884d0de221143bf87330d0a1b0c38b81ed0252042483e8163100a0cac0d183a7077200ec3a48230839f019c0e7800f00ba09048de839d04ba30743448342839f1a14033800f0d5618bc09a805d237a060416491bd00ba1a143558181108a1ccc5c182ef05ea073c73642f5a37a01743d042ef8d8615cc2bb8b8b19c605940948860839f0e9c1d486850d56213437888430fe221143bf8733237201748de892b0d861f6c0f68129259e41f40d1832b09ae0ee41e9418190863d344228793144627e40f883e92596059416d8a2a826b003c02e8241237a28145db8ad9072601a45b140e79e9a1e240234067a37a0174073862f00ce04d41c98abd0b762bea09ac067026a06048de824100ba1a9c48984c5071a2e520c0c135237a017403381cf03010b26422884f0efe1e4c3da84d0839f2afc39f81cf1e8e14ec2bf8501006e18442af41cf9086213c7a687b5032b0bd43664181968e0cfc58e4135a37a090402e873f00ce1b0c35588450f261fec09a8181237a017439f86ab108a1e4c3bf80af0f420e84a288cb1031a4bb20c0cb4716aa2c7410083131696142c0b3855906fe12740e74135a37a2afc0f6855480cf46f402e89ed0ba6019c1c9861b13f20e84451814b1961039e12091bd00ba28145db85bb0be1032e363835d0309019e02e91bd13a218443038a0f026228ca02ec05d00ce065400780cb026a0e4c073413580ce01740658195001e2e244e581350d4207a40c086bd0f7e0f220c0c80d03021aec5bc413580ce0174065890881cf32243f686a103d22bb43448806819706548de80cb07260d72065d1bd032a18b4177800f04820e7407386ab108a1dfc06540e78d1209745fe40cb84ba23345bf405d832a003c82e884d0de2210c3f88845102e1a143638067048201741648389072614cc6448f57070e239c11782210a76151446d8adf0252104c0f68109202a17bc0b180cb074e039c09a857908624b3a299cc8915a50e261208195001e019c02e82c922fa14cc82e884f0f6a21143c9877f19a2134453342c9832a003c120866d19120e4c164405d80ce065400782410d8618b41c4805d0726212482e884f0f6a21143bf8733025207b4685832b034615541ee822f01c202841d3870080bb019c1c4862d0d86065400782410a6607b402e85e90a822dda02ed05d109a1bc4422877f0e661a140f6810920fa0e9c09483b90656058c0d1822f01ce0172299cb5d025241aa1c4c62d032a003c12082c9072619b21aec25510bd097635083c70c7e364412e4309834a2f5a177c613143e276c35083c706110b2682e884f0f6a21143bf89ff13e641d4a1592b1091a4134075903284d30894157406784d2065412a806684d30654033862b001e09a42b8856d19120b240d4831b0726277c1ae89e2859306540078c890ada15c420884150726277c6c9821084d3019c0ca800f0c560e4c0ff8411077a)) (q (ReplayFast.packedGroup 6 0x1bdc23880788013340401c805f1dbe02240808eed0996119406d80c309661c3c279909505260a5c3f38d151dba19cc00592011d060e2c7724003811204047768ef10996079423387b70006002427a8eeb0966129227ac05f1a0204047bf84890b41119e23281011dda036c06287e709e612e42598ee71dd6467c7bf8eef09060574680446582023bb4062844f08ce3bbc23284591dce44ac774446782023bb406284f51de6119c8cf8ee689eb04047768ee908b63bca26fc29709a3187476e410181fa340408084a19d3211b6060832088d70b740ab90931c050c8616e815706410f1e16e8321a132380a180ce831e42392216dd3391ab50aae13c82aa8547003c644429d8d8a1e1c47b41e38602078a14ccf9b0f660cac15183dc83c72ab458881e3147211ac5e482f707d62c44111846b17920bdc0f18a390f5a1dac2368c0a847708ec17f41e383c60e545cb41e386022ab414c8c37053a30c49f3904d0f061dbc40d8b110c5a0dd42358bc9055609e431f946b0b4a19d42e291b10db21e040f191f528d90a765888299186e0c4c2358bc9155a4e243be863f05fe40dc13c91351e820e7c9388b56853311ac5e483a3053a0b6c82692b510821df47cd81651e9a0a6460542db853a0bc436383c706024f9c61890fd014d0a762358bc907460f643da886d08d62f241d186bd07b20c8c3d68793226a50b40b282db0d8a0a74588839b078d0b6e2358bc90746302c2b682da85330a643a382db98560b6c19043c788d62f241d184a085330a64588830187260c041e3846b17922e5c1d1863f186d0f1e1c983c7172d0c06180865c89430e3451c430187262e5c2358bc9060230dc1d183c788d62f241c683cc86030c041c98b9708d62f244dc839b1472128431483c70b162d5c36f86d903b619dc2b28c2b02ce04a431944a181aa1624370447d858e0b7a23dc62f107111ae1cc8391172e302c1cb8b110c5e21f435e8f81072e2c441c88b9706264e2455644018afe0a821acc35914ad0fde1fb84b504064f0404f43e989be12821c7c44f08a63fa4224873d006205144294365803e4592193c2d909b2429436487a6851f4d74139caa904462c32107d4310ddd05de09d92331cfa1e342b987af08f505d618882450e8a4dfa08ec175173e05dc08e82131661082631f8706823b05d45cf839702ee04745ee8ae114fe09149bf87830eba51b417882730c0e224c5ef417794fe05dc5708be102ea2e7c08e8bdd044608245b5904d0efa1e1c3c4884f041a2cc41b385eb17bd08361d58364841305d41c88b9e8333086c8de417782ea0e5c5cf417582ee2f8431f817482fb211410d8dc282eb05d45ed946f04f205dc5f0811d17ba25843838bdf02fa2dac1898a7f0bd61cbc4228b310f26324c938417d82ea2f6c4b0870717be51bc08e8bdd0c720a3c57083e91662232453f417783322dac1048a7f02fa0e540bb417d85ee05f2104c21b02ea46f45ed4199823a185c18983a3033206b4366886710da1e4c3da8097280241d4505829507362b820ccc17517b618c42d7946f04f216c495a416d874605b42ff85e92562322442c8e6d0dde03ac0e182d3064d05d60ba822914fd05d60ba8b6b023a2f742d3904d0f06206c53f86030d9617120baca7f07222e7c0ba817d87262b820bac11d17ba180c2d3804f0c5a0d4c0ba828303320e54505417b801e1fca0bbca0b02524c5c1f5411d8c7a1ef41508f7f023a4d346899496823b04740b9c5b50f7a3dfc930411d94fe2f7c5ed81a517c20474570848d07262daa08ec60d1911026623e8f610b35025e3da87870f36134202dc3690d3a0dca013c05b0cb6186410384e70b9a49d430e865b09ce42043318097004e03fc175871f19c5009e33185cf012e0f4432d82bd09ce167c2c38561004e13d4053839d041a0e3a02dc207012e13bc26d85af22ae46f42b3841124ea100402d8507113e05dc2868ce30eae05940b981d102fa04740ec817b0b3a163c01a917f0a32151c150946f041208cc3528659073a0264235800f13aa2a4c1078a4e8b1f1874901865c82ef016c8c09113046605da107c1290e6d0476340820f023a1d022b3c0970b5e163c44f85668b1f136c8ab858724e9143e53d8a6b07462ac211bc2b9251608da103c7630c7e13948ab865b0cba49d42c78206895b019404784cf0f85103684d8f8f20850f9e114879c83cf0e543bb86a30c7a1ef41f3840d095a0e6c0f343e78d4616d468c85b307ce143c0a445b387361a8c1ad414982921a8c039457fa87a08e2105c39504160a4490188968abf08ac8a8454f898e4f4c66e40e181c218ea263c4c709623e2a299c145028e00740608f74883338e467f853308320564650453399fe323c64144fd89fa053c0ad8cba8587525c6aa82c28a4312fc28f445388961124062845289af0ef422443898cee0e2226acee909aa3bc2222c00f10b110fe219809b1b69109617b82fa882f105c20192368257108c09585cc882f16cc11985d0880719ec11a84be87d31a848d882ff077e3e5a1aec6a306b90f46280874e878305fc35182a107821ef21e4c6a3054239bc4a443c19efe4a121dec0b908050c8621f8fba83cf16d40f38f69064104b60968424871319ec33f8c94870f3b5476b845d0eb50c2e27f830b0cbd089e1138c3686ff1a84390818486bb4c74087917a86b7) (q (ReplayFast.packedGroup 6 0x51c0018ef3001e0104775803d0bae17dc4db8bf08073002474c81d30286007401c404d889e00140048e99211a380c6d28f211d06064c01681d3028600a4005803f028e000c779800f00823bac01e85d70bee3dc40f140418966006a002c0091d3242347018da51e423a0c0c981d30286041c00a8ee7000a120424180411ddd001689b8f7f1de20014775404182b6340201ec2e109ce436a016cef30006005477382fd1a023b7c6d284ef00123a6423a80dd0dfa19843f7802d0b2a3bc42658df4805b06e441381d30241008e777882702b64234701401b81c64f2404f40158006005422784690106340200acda50972002474c8015005a031c0648023003630ea016c0091d32002c25c80e3005a0a4c9e49184805b002474c800b0972038c01e818b005900f60048e9907de4c6a00dcee5012602541c88e831dba0ddc4904015802a340476f8da5003612e438187d90fd6214424582971dea3b7430e84911dd5006e76f80bd1a0100566d284b9008600e400d804d1d763bcc2e0803d1dbe13c472f81ef0e060054a31403d8972010c0048e99001600f43dd841c807b12e407187eb09e5002e26684cb1dea1a6c778400980060024680800b1c92052c84d8e028073000c7ba400b9e42002468080030016380c0ac8eef22b23ff47738e831c0606348488019089e123c2448eed09aa03b403090071b4900660018082801700246808003106500260f2806f02ae057416e8e031dde043c0048ef1001600640a281431e420d7406a8e83223e52542258ee71dd612142a883e51dd9006603781e502ba3bbc0048ef102ae380c16e810f01ca3ba400c8e830072010428c8ce31dce241401e83f5025e02e40288da5031e0fdc13d84b91dd60814776404183be0e54087806f0a323b9c4828145065a1d0ca118ee9007a062c0ef8ee501aa034c74184d51de2070c072805f036e369406d83f70736037c1d88eea807301bc0f28320803301bc0f28f2105b9002e03781e502ba3bbc0048ef102ae380c16e80e50cfe19e433e800b1b4a00e4070832d069e0c6c18e8ee50a323b9c07880411dd2135400c807900723bc40e180e5031e0fdc77581651dca00e4778805f00d6027406fcedd05aa037a04ec089052218741498ef5013a0b643aa4041821e050c79080c71d06063c1fb8eeb080e52541fd85f51d7618740208edc81e31464773803900de113c48284691efe3bb48978f211dd602e4741818b07ed038603781e502ae380c82f82dc80d701ac06dce831dca00e40448ef100be0fdc8a38eeb205239ec3e18edd05b2187477a400b80de07940ae8eef0012055c70182dd01ca017c005905f03b23a0c04581df1dca034c02880911de2070c087832d06360c7432a812f07e6062c289851901b63b7416a837701be2e042a88eeb080e3ba426a89050dd5037e1bb808b0aea0ddc045816f0a2a4044a4140db9dca0a4414982b705763b7c68a80de818304648474061897200b69e48f2a80170b7408c81428007002c68080031dde209c0ad8e0301824262001c003001703ec08086628007000c00585951d31002e0f280099d3211ac680400382023bb477884cb08ca000c774800b1b4a018474c80f901fe340476f8039005a3bac25980090e1e0bcc84a402d81f2340407f8edf005a040477684cb08ca036c07084f30fd240c426f885081c303fc76f80f91a02022403281011dda132c23280db018212e430e8ee71dba0b1c070902b0eca421493581c91c9238bc74140e1852e0b1c032828123d207f475d8741017a03840e481cd1d06045c72440bd8df20372030c08900ca0404776846505be00b40808eed0996119405e8d0101f63b7c16582c71dca3b7403087eb0fd240a43eb861d1dd60fe425994770406128c2968e830a9a39241c5818880c3119408080611dd902f603781e508d901ae28c8ee6805b3bd40168edf01f6340407f84a0805b022403281011dda132c23280db059a1c143f388130ce60734180400b80063ba4778800b1dd603c468081011dda3bc4035802d1dcd01ae26387e90fae11ba016ceeb011e03cc74c80f51dbe01940808eed08ca00b423e8edc805b015407a80f102023bb4035802d05765034682402d9a0234540168eba80d71bf43f7806a8017040477684cb08ca036c00584f880d711940808eed0996018606d84f8801703cc078806502023bb426580db0fce018407a80bc80073bc4001800b1dd601ac68080fb017b02f476f406b80163bac05e8edf01fe3a6403581571c0502f616682c709a23bd2035c06f018202f2005c1011dda132c060800b0fd61fa437c87d7206201ac76f80f501fe03ec6d28e99096621bc1e340bda1320b72035c46502023bb416582c71dca3b7405e8da500d63b9c06e871d1a0101ae66e8f2b0a9a15440c5806b1d05037623880dc817b03c40798d011d32055c16e91391c05002e23281011dda036c27984b31b4a03d46fa8ede800704047768ef10996000c6d280f101ea03cc76f800b1a02017c0808eed0996036c3f380618ce601e416e400b88ca04046fa8eec800704047768ef10996119406d80c50112000c7248061039a204c38a87e7102213cc25c84b31dce3bac7b4854d0afa149c8cf8eee800704047768ef10996036c06280c3017a000c74c80f90b02340476f805f001619cc03ccf211d05002e01c846501b6) (ReplayFast.packedGroup 6 0xfc443c40318326126c01881450831064e05c81be82b3007c3e3412f9bd637fc0a98dbe818711247f4927880b3047402c860907323f2403b812f02d609140c994430106114c29981e1018603e412d882502b2053c719419382463f240c98259005e051427e41939a0e05640a78cd7213a32920b5c12913d104be02c8fc9025e0e5c55c8223065602443c19341168d04be02c8397062204743048077048a0ca4048818880b3064c08e839909ae23a41cc807702d60164097839717f228948688afd2342088c04d8c708327510c9278522831308a40c4418f827610cc29f838f1cd6417c70d418d877a3e2207fc0ff048106261118afa830710443ba41738a7a30720b7c94f291a26242a284e10a1a3fea014c0291c6505a636290f502b71e1c6614147a85a063482840bd817a069c3254143801e1aaa099c2db272904ae2a3812181220c7c33b849e822f4c8408841158d164e6205ec1d101790446316855e821f353c16141078846105a080c62f117d03ee2dc8250809701bc13040438096140a00ac0430029037606e80f51511037607d8a65023a0374013868f020207940fb8a6f0746234ca1581230f563d344658fbb0aee2a02080c027020215cc2a3859c820303ec53280dd073229bc1d1839b023a1a3c7dd886701221dfc016879d209903ee1ca80dd81ea2a2407d8a6f13920374697802681f703ec0138fc914ae27248bb877d0f06206c027809121d200b454285a7264a14240808397148a157c208851a82030244016862b14f903fe048823881f7151c01340dda4ce295a013c027043646f4016879d150e009c10d839b007501ee81b80dc804f2a1c53e8027198e02440164027950e003c52b930b258e1df43bf87890f5a09fc543800f00f629bc07d839f06b2009c0bc40fb950e295c345807b14de160c9cc407b950e090410d80fb005a0e44532904d0efa3d3481b80ff001e295c34580dd15120eac3bc807b0d9903fe8268787109e422c66286ab1512295c34388ff150903ee5438241043616fc17a81a5001e2a24845839114c903d604881a481e73d2c08e40f1801e4172016c0f5174603cc57280f116de2a0c5e883b5005a0e54507402d85ee013c2b8802c81eb03c41c88b6e81e703c41c98b6e81e303cc07a8b3501e20d9c5d140f1950603ec3fb83a3284203c207ac1010efa413407f80f5174504063fb83ab0f120d3408e40ff81fe1fdc757811d0aee14a45f140ff865a03ec1ba886710da1dfc3c987b50dba1d8407840fb8fee283c07d84eb174503ee07980f5209a1df43c483670fee2cd4541820d06da2faa07ac39701e903ce1ba87f717da04cc007908b043600ec3fb8bed06ea04cc007908b043603cc1208ba281eb4ebc57240f38fee2fb434283750266003c35588450f26422c1d1820f01e30e6c57240e9876e46f203cc14100f1039634986092429038e8de820b05fd038609580a681bf26ec05340dd8c7e0bfc8f082790f3e081a06dc98b26e621c206cc21b0075035611482f704e209da069c4150c56183c1148eab0e4503261b58002818f057463540c1910a289a051c0a3040102f60d38246814736ec2c280a3017a07cc35f81f91fda036205ecdaf0a0e028c1cb82e7066102965c3813b1641028e2c2839101aa028c6d784db07320e12051c0d50b0a0e440fb84ab0709027e1158362813b18f40b940579fae016c7b84005884623042a28057000902462d78093012102562b8847a812316bc8de8091046e189a048c0910cba33343318507024216bc44f85cd004e50d41f481db19c5024666683d1012a02441f08026812b05a404885af289233348de85cd004e4a447b78d1b28d651bc0c183cf0c8219642868ce30c6e1f2c14d8ead0b461a0432483570a32103a049d439237902468de85af0c4e0acca064079a88e2432035cacd162a0e8c56e40618bae194202fc217147e08ac52e4051a6522aac1118b0e809b0e44737404180a204440d5812e807f289c2198a12807b15dc5de403987461112016d0ff07d500a63698cd680470e9494e401b90ca1b8c3b94019822e423a00ac4c90972114400d400b89023dfa004cbb90c062eda001c0091d32002c680802300063bb400485991d31002e0018eed22fe000c77680091d32165c7788eef1ec63b9c00c84871de63ba422187c10f7241b486a8e0308363aea002c12f022a146a001c003002a002474c8005005207ea002c005200e002c77480091d32074c72481d71de214b42778d010ea6209c2a2811c8053005400280091d3207cc6848d0100523fcc0518e03003a05340a18e488053000c0048e99002a07cc4ca4015800a00240da8e9880170014803800500123a6400580a51c05002e680800b1dce11a407480091d320534724908f1e4200c47418015227e52544ae8ef11dd63bd42a884b119ba4f4c855401580123a64680814d1c92074c0a3800b1dce030484780150712001404884ef0006110412991790c6e198200acf211d063dfc8a18eeb09d23bc42a8854e801700140048e9907fe0294701814d02b6392477781d30902399c0a38f2107123dfc68e8ef11d0615ac77585511de6003c23a86b317cd001600580051c9200547738d01104e053428c8e0280170054773800305f900160168039009a0014277875300123a648468e031b4a3c84741819303a6050c014800b007e))))) (q (q (q (ReplayFast.packedGroup 6 0x5540f680bd02aa05ac04580890082067c0cd856f0246232c46240418e6a3e6c05e8041116645dc0aa40bd84460bdc0aa8089011a0aa40f6876f0f6241da020c041043646f4020822b0446231a025cfc520e9010600380f7012222940038239011e022404681f50082365c6cd92231b2a18746d085d91b3d0106003823902d61a740aa80f70116023c0ac804b1d02010405e8d3c8097001c09786ed02aa34ec02541599fae05aa025c089011a0f7c450804b005a04a421b415582d6151c003812f10ee05ac0438089011a02440ac90e9113622240fa862d087208ac30085a71c3e1db2003c08702d6063c34c815d0a8e001c2b98155025e061c1c9887f0ade249a0c3c16b025e022c04791db134a1e640918801068a14242ad8129112905760b5818f0d32055409780870116023c2a38393000e15cc0ae88030aae22540d5892682bb0e4c09780f70e761e6c0ae91db011602240c3887e831f063c09788ad01ee25640aa89ab0116023c04489a10a1606da0c7c09102aa03dc045808d031e25144d18393124e1cc43ca8f9b258623120c7c1a702aa39840c981b5035e265c2b7808b0112063c3ee41b783da0c1a0dac08b011e24bc401879b0a1603dc0448393060e07b40ae419381ee24fc2b7808b0112064c045808f125e25fa0d7c0f71281069e0aa812f112a06bc40081a6835f022c047892f1121069e3cc8393034d05560518155035e0e4c49b41af825e05540d580a3115906ae09489a482ab05ac09780f7011602240aa88830726245c8ed87990e72232c091893f0ae206820aac3930d7205ac097815510fe021c0488159125a246c04e891f068207d20aac08b011a0e8c3988795103205ac0978087071a02440ac889b013a22240aa888c834f04bc07b808b011a21fc398888282d705ac4d380a3137a1ae404889b1025e22a404681a711fa08ac03f898c834f02444d8812f1152022c0468393126626342b886d482d703dc4a9812f1152022c044856f02d6064e401818f8e76061e0f6819e825f04bc0c38769206e476c1ca8932830f04bc0c388fd01ee254c04480911362263c46841898a8a0d0a0c3c12f03160f320b5c08b011e267c28585590ada26320aed1db122d04be1cd812f010e05662a590550a020bac2cd412f8a8e04ba0aac64703e9054e048892c825f0e540aa812f02a6248c29f891a82ab021c045808f11d623748ed89a50f32048c40088cb0a3a23c433b91cb125e15cc003890082a704bc87483951236248c045808903ea13742198db5035e3a2a097c08b011a486c11582230257024446340f781ee04862a38000821f0224046826881ef0e5c47e8089011a0e4449991db0f2e1dbc21c80911361035e1cd8066818f0e5403340c38a8204ec43540b983ce2b2a03ec2a300cd01be11e80330b7a0a1c0214059a68e08f2025c3870eb611a422b40438c46163431340318b4e180c118402983c2198a000c39902424154048800103f2140497940018d6e0fc487580011f9200c40148021067e3ddc43c4029a1d600a422684fb0b3500c612d80d71aa100a62748f7c80033f2401480310a7e0374875807d0732012c02c83c5000200a4018853f04860372000c23911da12bc3e7877d000227444e98187139d00063c287390efa04ec09480010086026c548806f151d010e525806f1499000600081a30086031a037c5a700d24d6452488a7151901a635d87fe80b300a4018853f01ba2494276404b805200c429f80dd1f9222d42764031872e01bc1cc80291f92012c02c8069025200c4874807d14be0374061920c80d33f24014839900de012c02c813b0252374202cd3a5028a427414689310a3d012e037839900523f24091905f06ca02e441b80f7021e04ec720804b01ba43a402c404b86ca20dc82f813b1c8202e407b90eb0096417c09d836521d6096472680b9024601a42ed85d91cd6257473b410f9f9200a4037905f07320d9405c80f7024628fc52e805f06561e0c40d810f21d6297c088841109360d5484d410f9f920e64014806f20be0d9405c883701ee017c51f924f1d223fcc6ce809b14b103de09190e900fa037422485a901ee296451f843f14bd03de09d818f266e360a037c0291f920e644e1813b019a417c03788571c820e5c636406f80fa04aa034ce7520be38a202cc18f0097237c5534031847237446ff813b00bd00a61cc80291f92296c4e6812901222a5c358869915162a742b8862b07c500a687480f700d203dc018805907321adc7e48159021e048c0148a2516922fe460c8fad0ae208a43c28739072e0d5457e909b01360d1c0d14029821e048c07b8fc900522cf45a3862b0452180c1714029821e103412286b71f920e64087836504b200c407b81590096064c014404b868e012c68381531949012e037826b025e09941f8804a825f05540ae8e3307e2391a087c6b707da3f2435b8399006203dc0ac810f144a30640948229025d043e7e486b7073200c407b8159083201bc087816b025209145118d53072e2772087c12f031208a40878b47048a37b470281531b81056681e91e320be051484e94a10a6600bc899825907220cbc4fa89e9144a288c514824504520eac75e40f780fa0162018c3991f9200c412c815904b500c61cc8031057e4bfa018c399006203dc02a8ccb0cc500c635b900700b20e647e480310327) (ReplayFast.packedGroup 6 0x3cc422877f0b5a46f410d8ccd0d4608cc201938b0d0103de5c48a9881e702d4048800f02861a2482e8c1d153a2e243158bfc816b364405a401b847200ea003c007003503c6003816c81cb001c80540e3800e10f2068c00712f90326003926a817b001c38a40bb800e02ea059c0071025005e00380168163001c817406d80da08a406e406d801e3224036884501e501b63bf85fb198e4134094806d141100f601e8bc6813b18b4136408f91260122043c0010d69010678180d11a8900ce0248041010e06946c891b302f251b47b082051ed200cc01085450a423e3c24b408d90361c245514087811a4e6c0438178811b25a41048be68083023409a81a516da46f410d8041209902361448091011708e40b54087a4ea455a024c087185e0124000805b893e016c16b4049810e30bc024854917d1021e0438b090116023403e8c28811b01244dd8be88117022c61486a7135a0382045c087161232240248be90bfe04c46164087810e2a9430381491859021e0438c2900922fa44d68106810f04140454049954a021c6178611009230a4114808b998e300a024d1bd154a021c617861100921abc422877f043641345c78391154a021c617861100ee113ca2683731a51021e043844f0139022612286090ff208a413a4087810e30a45528229010e30a461680890f06206c3238c02811341345c7832b072a04a45184087954a01dc2278361154a30b4304844f182e20ac95940498a7e305a00ac87b010603e407e8f15009236c4787924f288638447848197002901ee0518c34809b13bc7e8404180f61df2008c6b9084900365b993fd174d001e003808f108a00340a1868901e22684003808f108a00340a186870099003600888b30022023c4338845000e01041ea86a70d161aac04383a5257218c400685d50bb20224a378f3f0191003604788450082001c7a387ad0f16003405980b10c6a20b481f82490b060cd2044c007011e211497c88c6810f001c04788450022021c0fa92f90255021e0088087086a235a008c08f108a001c045808d0d161aac3068611002226d44dd89788023001c020808f108a023434586ab0c2218342f581f50b6a022443387ad2572004431891c511ca26ec47a408d8116001c04788450bd607d448a813102a9022e003808f108a17ac026c04d03e9022604788450f5a1e2c0038041017a022449b8903062222dc2f59059248a07d2044c08f108a1e2c0038041011a0224345941909ee1aac13382f128da235a044d1db0f2e1dbc046808b2436086c0038089237a244401d84390736236205ec0bd0116023402080070d0a0df4318808f0f5a4c0483a40bd811e219c0208903257218c4422800720ba039407180bd1259038e2d791e128de024c948928b01c50396003806702a5038e0478845000e3d1c29d80870d2902f630688b6811f038c1c9808f017a086c0718793000e46f406b80f6811f023c3c9800702861a248ed8922817b023c00380bd01ca1e4c3bf91db021d03960728142821f4c2c48140e58efe3d0a071c08f01c6001c02083d501220e74072810f03ea04c401689970a7a3cda087c09102b2001a072c00700ce03c40a182550d122682071c08f0f26001c071839501ee4be40f381f481c7001c06dc6a701c6037a047c0bd0f26476c020800710861fc442588230ff61dfc1ea80870116023c48f810f11ba04bc19583252616048c3378671061e240c0078cc7124603dc2d791bd046a08cc45b84bf0d0247ac35081f50f9224dc497892701b626bc17284230e9a14ec48d8fcb01ca0c9c0f4412f8f26476c05e821b237a03dc11488b6821f1e4c3b58089011a10e4087819901ed02f63fd877f0ed6022c0478089011a0e4c0ae818704360cac19281230ce221c405e810f055e04bc4c140bd8116023c47380bd11e1061e0b5800682bb0e4c003815d02d70e5401d415d88221dac10d816b012205720b5c0070efe0c94337930b0ed6205c044808d0872171c00788d882bb23d40878986825f1b0c2ac410f8112023445840bd8ada1562026c087086901060978041017a001c045808d009a0bd41c880f10426043a026c091009a02f4003815d00e607d40acc5eb118d04be04880070082056417a812f008202440268159000e0bd405e905d00e607d430388c682b305640aec007017a03c40488041042626d20acc229000e02f407880410426235a0aac00701e20552026c0bd0082001c045808d009a03c40ae88d701220564114921b072224da026c0910099055600385eb06da07d2026c00700820bd402680bd005a244434581550c22231a0aec2130081056600380bd001e05543448996809b02f4003804d02b203c405188d682b30134020800705ea26ec46341558d56001a097c3031369043e90d8936809b001c02080bd048217ac0fa855d054218f42da8239009a0c342e640bd808202444228793072202f407bd1db125902f63c9876b011202341cb84390722476c46e40418082066405e894680830104441808b011a486c1ca8916817b08a445e4041800e062c048894700ce003c49f862b0ae200ec10d808b011a486c8be891704aa2562003c16b008203dc2a388bd000e238404880bd21d2251c0fa810f276a356a05ec04101ee001c470862f127d01060208007012223d40aa808b011207b4094819b0e6a3e6c457832a8083)) (q (ReplayFast.packedGroup 6 0x1d602b806701e621143bf807182520364195405780560034038808d00ad01c60748c01113a00ac019808d178228bc09481ed11a62e3435c87dd0e7601c41c98b068057023406780e7025200ac5e081ed00ea305429f83930a4901d6067802b0122309c073808d178207b40948b0704560cac3c2873900e3227499a8c008057039c094811f0a86028407a81ed25ca141483e86ad015e431480a821b05962114421884d062a0c5c01587330efe1fc437883b902c2058c0af81ef00e201d40e5819b02e21ca439690110e36005c3d280bb027a10bc1d98579259d03d60468091177902862a1811f01ce04a404680670c1603cc30a8845109a205c399877f04e217ec3788127100a086c117802b014207b45b0839315ad02860b0816302be01d407a801708261b0c0d1819d0142071439286fe81eb1c0c3948851033607140b840e7939e03d40678a2f023e023450185430d5a21143bf86110bfa039c4ef80f914564b0c1c989f681eb033c517844f011a28b430284d70d1a2882073c0e700e5033e02d808d872e03d404680cf025e01240488391023a03cc422877f02f6195c5c5411d9606043e563848d1491040e0488b8a81eb0d9c067408d872e0e445c6808d01d30244613408d81d2078c583862d04564134046878281d3033c1c883c881cf03a44f540dd8c1e2a8a067c09101ba01ce0338b4b019e01cc38640dd812204846138121169e26a455180dd09da003206ec0d3180103260488b4a818f0244608404787560c643ca879b108e1e3443691b5008e304205ec2ed1435018e42e81b10c5a2bba016c03b00c600b411c4063865a019c01d80630436008c9858f9b175a28145e38cc50d72025456c81410c3d018e19680670076086c011930b0efa2d8c11c8063005a2f1a031c3190756098c0738bb68047008c01d801b005b18fc05182bd05720c2c2494023805a008c01d821b0baa1024662402d8046033c016803b00c60a8431e82b30cb9018e01d821b065a019c0118063146e3024067802d161e217c05e93430ed902f604d852e80c7033c1968023039e00b60dc832d00ce30cc0bc863f021e51b48d9867505e2040c26d946b0c8a09e427b8b910786162c36f4023805a008c178865d005a008c17886a70c7a43f40bf40238d16008c31886a7121e0cb48e1836c805b00b41d2868b0d5621647368843109e1e243da83d9059a13641d28939038603ac31a87a9101e02f40648063066900b61d280c705e200b448340c7874a1a2c377802d8baa1a9c0bf91c30c62181400683a50d161c4c94e40278d1e0eac7d9400d801a04840168027174a031c00680270a8e037434e811d166e0c441d28176818f009c01680c681bb127c00640c781ea2fca036c323260606b2027ccf91d260544721402d9a1a0032013c091005a01b4184862b004e013c41f881b0e120372036c0dd012200b430180c700da009c02783970a622e72063c0dd012200b4301806d004e013c141862b073628240f681290726234c5b4406d8122009c016804f01ba180c1da8282806f1b143c388290f163eb41d2896f029642d2013c0270d8600dc048802d00da031c06e87090452207c3c3832b0736178a063c091005a0c4c06e80a78d861c2411492aa80db024401686c315860c4c06e83e725561c2201bc02707260e541084027812200b406e8d5b103e1e1c11294170656009c01b8b5b0732178a01bc603006d009e048802d1ab6207c3c3822506561dc43da860307220e5401389fd006f03540ab8352804f0e442b882b117390036048800d006e0034048806d005900360068be7009e024401680c715d218b41158027142615bc14e4027872a02440538bd5034a2e9c5fa802d16e6009c574800d17ce013c2b687dd0736025c50940a7804e0e5c574402796e602440068be7005a18b411583630ada2f52006c187072a031c57480a7005a08ac5b9904d0efe1eb40d28bf5030e0e640068026814f029c0c3c0911426031c574802d009e14349e6857117a9031e1cd809107262f54509857116e6013c0d2802d17ea1f7404b8397174d00de01680c7006d05b607780b082d70364826415d81b21b720acd4190ec20b3c21340698fe21e24188806902760cec2ef853482ab03ac0724153882a125432341438d764e82097c39704760cda021d087008504ae00a8420814f0414053410f8cba1b6c12586d8820b0e6c11d40f782562ee407b81051832043c0f191bd04362a640978b491a9e0dac662800304ce0e4c8968b84825f041460c810f03c646f410d80f701e621143bf904d07262e12087c12b00b5041608281e31532043c5c441059a5e2fe4082812f1842028c6098b490e8e3e6c3918a98825f2d245fc812b17720e94097886710d221b43bf878d0f6a3eb4a14896e825f04140958bb90d7203dc06886c50ae20e6c51240d1a5723abc26c83a506221ed43c386f307b20f6c9858f9501d6070c06840f78122306457e822b02562ee407b8a99047204bc06a814300ee04720a1c12b1da204d69ec8368825f03dc0488c1915fa04ac5dc82f70c1e047409787ad07ba07949ed412f81ee024460c877f0e464f645a440f78122306457e81e30c5a03da095c1210122306409581e30122306417a80f3108a1dfc8268391170904ae1148a98821f18ac5fc41058c56024460c40fd8456027207cd3a906be) (q (ReplayFast.packedGroup 6 0xf546a39421161a0e6c1c68a348087012c0f8400981220024686804280af08ac08b40439776015c0218bb680af015c4a186a7020a0382021c6a700862eec02b81e707360e5407b880915aa2d7c2ff81808087150c006894300ae14ec02181e7001300245394043820e108c8de85af13163f9c38c804280132edc11480f700122eec0ee8311164e03cc422881700c61c22004c00902460332004cbb7001208a402e40638c562eaa02ec0f7175618ac17140579402015c00680470a86003c09480d926e1015e500803b00ae019c4dd8bb680af086c03a405186262e6a024c129144d011e048803d807a00cc006860b00ce01440248047073618ac82e805d1089011e00680330c160144024905d108a00f402b804700bb01741d2905d10861e24422877f12de3eb40a5855480bb09c455b4057801a00cc305805100924174422881710863d34427803d00ce105497b82c1072a03445c4819114a50146019803d00ce0e6c02880670c5a18ac3b38395158a030c57640518066028c00080670736003430580510f461abc0f38395108a210c2f380570b4e06a420882710dce2b1202bcc8915e5014630584150ada07fa024c0050066019c1ca83cb0d4e0dc401e800d0c1612dc35788451e0e019c138839b156500f6019800d0c1600140238543272200f2023c0d7006500f63548849108a205c3bf93b1082a4cf42e54033800a00cc5958311001a00f40518001176e150c09d804717864f3c3c740478a161a2c30280690fa500f65958047098a2d8c5db8bc70a7a3cdc4318843077600f2019c00d006601245a3853d1e6e21143bf805107360e4c0ae4051968e14f479b884700a20e5429e8f37108a1dfc02f86dc80a32af405180010d760142024c68b000a0034019802d0736150c35688430f12028c000831100922bec285923300d20e7c3c78b0a809300342a192c70d161ab442787b5108a1e4c3bf937f0ec229a40028047872a00b2019c005001a0124019802d00ae2c3c0b9868b008e4b1c1fe88451086213c02282230f261e243da8159072a2e5202bc033001a150c7a38311074a2114421884f0efe1e243da811520a60f6a019c049001a2d5455e86b900662d1c29e8f37108e0e54028c9ed012a2cfa019cb1d00661e42024c005001a0e6c01689ed16aa0e4c58e82c9006646d2023d1b51a590106286803b047e032a019c53d168d00a65aa8051198900161cb82c4800702440bf4001812200140198bbd0066001453a8033000a0004006807700522ca40018369011223cc5df400587320012014c00306ce011c0198a750002003403b8bbf0c122ed421980490082351417880288093000442d40479a1a000a000c0030a961adc001854b000204d201bc6b9006d00ce02380330192011c024800306220e942a38177018d011e0018047045618b4024854700ae34bc001854721d2021c5a686770b4e0d1428d812308224894195405780ae4c32023c05d15f2012402e804715760e9418880030a8e05da023c09100ba012436380030d3a2c0c7eb8239001a292403b935900064fc4023854719ed01260478002808f07840418e9d08fd00ce019800501220e6c581403381222a7c11182f7000a00cc0248323072a040a019c00301222a7c34e82552362040c1cf9420800700140238049020a0e6c001803306fe2d2a019c063008e00cc03986870c0a1aac42288170c8e00141cd8c8915dd018e002804700e60e6c01980630c16079c6448b0480c7000c0028047009201cc1cd8105019e2ef45a58b03184a03cc3c78845109e0e7c1df877f0f261ed41ec94551715000e0028047009204146c8800300c610d46124063800600140238073073600cc30581e726ca3312001c005008e012403980cf065a0e5431f839b0066113c08285d50c0a08640368063030a19d41b8946b04f23cfc2bf80030ea202843ca80e703523d0420a8b7881cf00141cd80cf275902860398047006618149ad806d800a011c0248073019e0e543458105177a2e2c18983a1114634cc0a591c0808f01cc073806d01d20a4ca208b4b01422e2c0238c2511162a7a023c07300da033c07380e9052651040508b4b17160c645de83a5054209e4023837881d300141cd806d28822c0a036c073000a0e6c1ca810f01d201cc2df80cf000a0e6c0318685191208ac993860b00da00340988bbe81d301cc06780e7000a0e5458d8b6126324c3429d805681cf0284073805d019e01cc074817b15ad03a6039800501ce079c02e868501d223bc56380f1160903a6039817b01cf1b1c074805d00e603cc05080e681d3037c00240e7908a1dfc0678b03177a2e2ca0b904d062600aa01cd05d109e1ed44218f4d108a1e4c0f892b10bd24b2c83a803903920b4c07584d905d103761d68188819f033c8de8397287d033e039805d058902ee31586b921ea056c3ee40af8822105409b800c80e701cc050c39500090236307824c80e701745c6831300e6309c0028b070456023401983250efe1eb455193fd07322f02013c6910756129c013883d0d9a043419c408d80e6309c583822b171a3004315841501ba0932039d44100bb0e6c0024057874a1df43bf8f4d0f5a1a0c757402b909e1ed44228793285641d466a9400800b00ac006805700ba00ec10d800500e628ac03ad33101e5017602b8067001e01d401d805d1431) (ReplayFast.packedGroup 6 0x2d414480a1012a02f42858075062220c40b383a10f2a0dea026c63f001e028c00088930122001405a837f0172142c05e822b020a028c00086bb11261a7c1c180f0801f18fc05180010ada224c04880051b22003c1cb839109da0614055800d0cea03c432d862109de20ba007c0a3000215b404880050c7e018412e825f001e014c07886750a8a1884006849d009a33f2030c63f01460184082c7df0db60e040c2406181460dfc31f86750d3e51ac31080f11e7e3da41b8806080a7028c31f8053001e19d4a3586210a360ad4a1a400f81460a2412e88731f56003a081c2a101e103fe11580b881f30d8c301804681ef02f43bc807481eb08a404540f384560cac0c180ba80230244002c0050021014600280508093001402440c1800a0302052c005014901ae002806a807f001401f40f1800a078a074c005051d039e002850e81c3001411340df800a126206dc00526b90366002889c81af001436b40d1800a1642067c00507990336002828a8197001447d40c9800a2552063c005137d030e0028b86817f00145b240bd800a2d0a05cc00515e902d60028bfa814300145d84099800a275204ac0051439024e00289e4811f0014596408b800a2ac2044c00515b9021e0028b14810700145e54081800a303a03ec005173501ee0028c2280f300145ac4075800a2df2039c005159901c60028b2080df001449a4069800a281a02fc00513f5011e0028a6a8083001451e403d800a2a4a01dc00515fd00e60028a9a80670014527402d800a29ea015c005144d00a600289ee80471804006401f8a1a000200dc31b0d01003e14286430925001600d839b003e003c0168023007a00142048028800b00cc00f802b0046001401e803900762e4418983ab1a960b145e1403b807200cc46480048073007c007802b0046001401e8b1d00be2d44303908a8067007c007802d0056008c002803d161e238c585401f81b6006a007c01b0d4e00b406f8239073200e400f800f00460014019825706e6005449d403980360e6400780330d4e00340028373010201dc6944033803601b4016c0b5008e04bc034802b872a006e048802b003600f4051802d0066151401d871900dd00b600d825d005700ac1cb801a805700ac07988450efe00f40168041007205ac5b1403981e621143bf807101e621143bf800f00360a4c002803d113227e4826821d0071010601e816b172900b61c9801a805700f4016801b165627b45aa802b05920e4c58e402b8046001401e85eb16a1006e048801a8047008c01e804100660014353802b048200ec1b582a10292525c09688aa805700ac200404180561a8c011813101160d6a015c2a107360ae401d40238b6a4b54150809300f2421a002c091000a00f401180f3108a1dfc01d821b047241341c98a68800b008c01e8091000a29dc01e80f3108a1dfc1cd839514d24134189802b00f62aaa002c0910009008e0208023012200f41218032808303fc011c091007a29dc52e8023072a29a40618a96807b010401e80d680cf04ac006403d807a01cc01d403d807a18ac00780f3108a205c10d826e807b01041c980410736019c0208075007a0e5c01d821b001e2ecc8458b5c807b00f403ac04107360974033403d80ea00f4020839316fd01d60398067007605f407940738736010201ec03d00e6417424683130056422a039c073007a41744228041073600ec4f9821b265d01ce1c98040807b16fc0dc800f07a200f2020c2ef0081018e2b1800080bb338c0004041808201f4006807301e6003c03a881700ba01ec138806301062b1432380b881071dfc2df8313209a4b0c015885f060a079c589407d80e60174036807b81461a840c2406380ea018c569407380ba16fc039407580ba16fc42280f300e700f4034806d8a0204dc2a2894f291a1bec0d989af0a3a026433d90b30c4101a6051864f049e52342729275246d018e02e80630146079c000862500122024285805d00d22b0456d8313107501a63bf827104564c3400785ff209a2c7a031c84900ba16fc031803d00d200049bb909e80d314344a781b31311018e02e800f19122b040f3830515b501761ca804180ba14342df803b2692010405f898880bb000435d807d00ce03cc422877f001e16fc01d8815043620a41958cc7025202f2025c411082a1d1c0068d93000100460258011178a0e5c5868063172628d409490511f36017461a86b9012a301a031c01100e5012e0258011802201760318a35025201d45e281ed0146017400081d50d7615bc0368b9280c7018c1ca8b9280c7062c1e6859100c6000403a8bc5180e0dfc2b68b53074201a203ac21316a6504458689b3155209cc11c8c1b06224e243be87890c7e1a5c21a81e3042a09147d8817518ae3b141cf91b10cea1884a4a8ebf0a561774992407387222f12008c011186901b69b481a3054e0e4c586406380c601ea034c3130d7a325c1b18855206e0de414a839b1619018e03180111789018e1ea804a802700bc009405d946a04a4361805d00c62e4c1c88bc503da0e4c58682a503461cd439c829880c7000409486c320a2059c93d877d0f0a07b481b8739178a46b40d0829f072e2c3202eca35025201ec02e8b9320a21dfc3d68139178a0e5c2c8405d87261642025c39917890046554804b07262c341398c0700220e5451a404b9726)))) (q (q (ReplayFast.packedGroup 6 0x6c002801700d2028405f862b247d005e00080cf0036005c007800509d6020431580f506c5005e000800f0726035c00d842d000a01f403a862b107e00dc40d8071008e1c2402480f0800f1b143cd88391f36051c85a400180b2034400180050002001c04483a70752000c00d86b90d8a1ed404980b90112005401f83eb045202e400d8065002e130c00e84cf07a5005e03284c902d9005635c801b007e05a2003c0010d720164068801b000a001c0158095107e20e442a876f1f363e9c1158057064a00549718577062e0c5425a80230e5610e200ac22b0175001e00086b901a20014003801701fe005200bc001001e006c002801703ca253c057811c802f034435c80030d8a1ed401480a0800f001401f80010d720164068801b00ca001400b81c1107e00c46c0881b099203b400382ad04f20b4405987e7009e4b44081404f89921c44087401780021ae402c80d10036001404d806500061b140188d81015a1ed439d84c907f2067c0d181c70216013c116821f002e019c1ee802c80cf0b2c07784ac809f360403f82fb21ea03bc2d58fd48003016406880030036003c00280830102010404380630136019c02780f10b4e10ec87a85c91992127435d881d07ae007c0004067801e020401f800480b30344007800500120204020808700c600fc02c4063801e021c115800480b3003c0018083000a013c07881330115000639c87d10001013e04d87bd0542127413c87e50201002602c86b901a2000c00d8005107e1f84031800900d2028434792e101361b3c2b9803f009e127426040638d72006c068934500721ae400d800525c2007c9e640598d72034400180890172046c04940498d46138a001c00f072201241cb83c9072e000c024809102620a84074827f04f201641958091000a1e0c3be881b206e172c01f80f7010101661cb804928b2034202bc01f276d015600f80210a3610442118057000901260488048809f007c031404981e20e6400d8391072e03a400285a701a203e41cb80d10732006c007839101ae4bc400240318062045c056403d824a039201ac053007900ce115809d0cd648d2017c03d00ea00441b140238d761b1495e814280070e64091800300461c2c2a2894f131252340fc851121220bf405b40238242000c1cb800f01520244002803301d208e401f8d991d9a037ca21807719dd000e0908091072e0344002802309de13fc280804900660634046803f000603c40bf806d25a24ee4006400382420e5c048812307da18f42fb802f0b260dbc8bf80e904720d240278881000638fa011c123004604841cb8091009203a411c8c9102fe03c426b806d1db500ce0948094805f148c2d1859d1ec6377420c4023929e01641f88660801704a40204003801634340014021803e042200ec01b107e00543f084bd01fd002e280800a802b006c0b4401184520012005c01506e600440054019805a003c04586b90726011c1cd80cf0036025c3ee40158122001405e84ef08220e5c007808b0d720e6401e80331b020262001c5010005004e0b2877d0dea0172001c0030242016a008c2d70a3216647b1840f002203c4009801d00420514351801480270b5c0dc85990a323d8c207801101e2378c04885170856004c20281450e4e0d442fc401185ae008c00840158b3214647b182d7081e3c846f18517002a006421480551a56001413e80bd013100660dc803502321a042d68874802b00bc07d814480173d8c00580151a4a03646f18f0c802b3d8c00580a301a6378c68f400b80163d8c69480151e2e04146f18f0e802b3d8c694811f1185002e78a80851e1e043478b800b0b2644dc033400b802a34a400c811f00163a947878599020e3c52042d12b1efe44dc06280ab010a34a400cc0191d4a047e28c81571c21006678c8f130a2e14640318e110aa2053474480191cad02ae78a8f1701560054694411d8172020435c80fc822f12743de80f0801b11e40064115885e0032089c4310019043e22d800c821b1164006410788ba0032082c46100190366231800c81a7117c006407780ee003205ec60f001902be22a800c815711cc00640a388ee0032046c53f001901b6219800c800315a40004061801e01b202cc00f02dd01360078136807f003c0574029a0ee00f200dc03f01b2143402686a3003600a42b880ab00c2016427580a080b30364286803f009a102c0148571124a023443889af131204fc7fe800d025200f400280592645023601f804d0d46036428685ed02263dfc1cb8834809b00a42b880ab01b202f4026806107761df48bb404d805215c405e80ab24ce0e44050402981b20254286803f0132013404680290d46006e2da801a811b024400280d302620032026c0cf012602440028225012a00fc36180610262003420a808c807f024400280d90146143402680f1007e04dc4c48411024604142b8805701710416002804d01e2015c049403f81e2001406c804d0d86003430081050ae210543238093005600fc40f822b0ee21e1c728853b02a60ccc17884ba820b03c400285a7009a1b0c05c80950456171440f878702524c22026c393009a03c2055c0d9014601042b8808080c301d42b8805e809b1b0c04880cf000a15c40264053882a0032026c07509a600f2007c89301220014026839704ba097c07885a70736003c05180010d76) (ReplayFast.packedGroup 5 0x26004800d07360342006c00f001a00ac004818b0026033c04394210115003601580090316004c00680cf0076508401c400d805600240c580010d1e023400680170aee06ec2544017800a008c06780fe801b00ac0048013003a02343478001000a014c9fa839b004608ac11480cb002e05942f281f103d61e6c3c9886d001a038c36640178d1e017400b857310ce21a4436877f0fea1ed482894290a6d008e0118840805700240058013001e001403e80c300ea1a3c315839b27ea01cc00f822b276e1ebc43481948013002c00780d700260014004805f00ea18ac08d40098016001e00d800f01ae004c00280090082020431580068013004c27580cf0011009e00780d7000a14c403a400b800a009c1158393072a006c068800b017a00ac35c803502d100ae007808a80170e5400d800f0726034400280fd00661ae40054027801e0e4c1ca80d1000a021c05c80db0029008e02b816510d2005a006c68f011a0e8c3d687cd10ce50ac00686cd1f7603ac0f580bd059a15e405840138006003c0098393017e008c034801b000a028431580830d7248fa011c061000600b400180a1000a014c0098393017e18ac0114013804e0e5400180a1000a00ac029801280570184013c00301120014050800f01061ae400d8069005a00fc018402580f60e8c0614013800602fc044822b0c5a00aa000c0010736004a011c011017a0932009c001072a003c06b842d000a004c115802300fa030c012806d01e2009c3518834804f000c05f8071014a5092012c07500de000c05f822b0a8a00942b6801f00aa008406e80f10656102c3be8071014a1e244b740258fba1e1c079402380260014115904d0f06206c0118027006e0444078800f010201ec063800301061df43c48f9b0002009400f80dd08160ebc03c4037801e0204002822b209a3e6c316804a804f003c01180e10006020c0028013045641343c1876f05420aac0454023800a004c115904d0efa3d3418980230026009c002822b0c5a00ac0298003014100ae001824d017a00b2013c005045641343be90370f123d347cd8313000600040c5802901920284012801f01ba15140138055011e102c0784029a09a1df47a6831300470e8c8ba8d4b02ca00e400bc68f1f7615cc2bb805c8027000c0008395001e0014035808900e600ec043868f002e151405c80d127ea0084828801305f1005e00e868f00ca044c08a80171f761b342b985770af60b3402e816522ea179417c8221045e03ac01e401d8696010c2b9857702ca017200bc86710da1dfc3c987b5209a414489a942d285608840228125058e06f40aa40018002000c007839301ae)) (q (ReplayFast.packedGroup 4 0x1ae442a87f10d1e000400bc53909521b143c3814f26110046009800d000e001400586b900361b143b8803b0182263c01c400787260e6c00d800b0012003400892e1000e030a008c0050006003c1c9839b0016003435c8013003620fc40d88551f4e3d3400480250aee37cc2a98631093a4634078870901cd002e004800d000a18ac06880b50726002c03a833d019d002600480d107360024002862b01a20e4c03a800b000d002600f800d0d7200240028003002e0e4c00e801b0d8a1e1c4c48123005e0064008832a803b0e6c00bc00900c2007c009800d0d720024002801b0d8a1ed44a781e507ba0bc49e68009291a15cc006801b00761a3c22386310eb10036004894f03ca003c0068013000a0204315801b009a005c06b88290f5a1c4c1ee4017801e003402080810726021c04d80630036001431580090002104420f8931291a04c489f8c4b02d100360068395001e01f400280810c5615b41b1839b00c500361ca800f001201442a2801300fa035c00280810c5601ec063801f004203747da90510efa1e241d78079081603c4053808a8017004c0078081074601d2004c00d0016000c0078009019a004c002839b0036039c1e08011004e0e8c82680810f0618ac02993dc801b000c0058009001e01ac0668013000a039c1e0807701a9) (q (ReplayFast.packedGroup 2 0x14009800d0012001c0088395000215b407f80b9005201d2000c00d001200542bb850b0d1e000c0038011072a002c35c8001001e001442a92e10fe2005c0354015800e00441ca800b0012001405a803b018615b404f4011801a001c002800b002202e4074801480230024002801b0016003400885770a16) (ReplayFast.packedGroup 0 0x1805b0001000e09080018122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33364 : (runProg 6 (evenMask 217) (s33364,get4 s33364 0) p33364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h48 h64 h76 h84 h90 h102 h106 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u106 Z2386 106) 112) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u94 := (R (R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s33364 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4982 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5730 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z7096,Z2669,Z2669⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4068,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1046 u53 53),(R Z5130 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1846,Z6732,Z1846,Z1846⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7314,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4251,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1212 120),(R Z5284 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6808 u28 28),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z3373,(R (R Z7695 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R Z4520 u102 102) u107 107),Z646,Z646⟩,⟨(R u94 Z1475 94),(R Z5551 u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2426 u48 48),(R Z6907 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z873 26),(R Z5021 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u106 Z1746 106),(R Z5810 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7158,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z270,Z4103,Z270,Z270⟩,⟨Z1088,(R Z5167 u84 84),Z1088,Z1088⟩,⟨Z1876,Z6749,Z1876,Z1876⟩,⟨(R u121 Z3057 121),(R Z7446 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,(R Z4380 u102 102),Z436,Z436⟩,⟨(R u121 Z1279 121),Z5429,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6842 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3430,Z7798,Z3430,Z3430⟩⟩,⟨⟨(R Z677 u30 30),(R Z4619 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1554,Z5590,Z1554,Z1554⟩,⟨(R (R u112 Z2505 112) u128 128),Z6958,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5059 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1797,Z6047,Z1797,Z1797⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7211,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4148 u84 84) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1119 94),Z5222,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1949,Z6766,Z1949,Z1949⟩,⟨(R u62 Z3182 62),Z7497,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4435 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1370,(R Z5459 u102 102),Z1370,Z1370⟩,⟨(R u12 Z2252 12),Z6865,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R Z4904 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1594,Z5630,Z1594,Z1594⟩,⟨Z2576,Z7040,Z2576,Z2576⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5101 u84 84),Z973,Z973⟩,⟨Z1827,(R Z6455 u28 28),Z1827,Z1827⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7267,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4203,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5249 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z6786,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3263 u125 125),Z7584,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4480 u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1391,Z5513,Z1391,Z1391⟩,⟨Z2336,Z6886,Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u71 Z749 71),Z4931,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u94 Z1634 94),(R Z5679 u107 107),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3753,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z4991 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5742 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2676,Z7113,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4075,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5137 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1853,Z6736,Z1853,Z1853⟩,⟨(R u57 Z3021 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4322,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),Z5291,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,(R Z6816 u116 116),Z2083,Z2083⟩,⟨Z3380,(R (R Z7746 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z651,(R Z4532 u102 102),Z651,Z651⟩,⟨Z1485,(R Z5558 u107 107),Z1485,Z1485⟩,⟨(R u112 Z2435 112),Z6923,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z879 26),(R Z5028 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u106 Z1758 106),Z5827,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7168 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4115,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1097 u30 30),(R Z5181 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1897 u53 53),Z6753,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7463,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4392,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5435,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2198,(R (R Z6846 u28 28) u116 116),Z2198,Z2198⟩,⟨Z3445,Z7809,Z3445,Z3445⟩⟩,⟨⟨(R u94 Z681 94),Z4644,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1563,Z5597,Z1563,Z1563⟩,⟨(R u57 Z2515 57),(R Z6969 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R Z5065 u84 84),Z940,Z940⟩,⟨(R Z1815 u107 107),Z6067,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2858 120),(R Z7217 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4170 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5229,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6772,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3231,Z7518,Z3231,Z3231⟩⟩,⟨⟨(R Z545 u107 107),Z4448,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1375,(R Z5476 u107 107),Z1375,Z1375⟩,⟨(R u106 Z2282 106),Z6870,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3489⟩,⟨⟨(R u7 Z720 7),(R Z4909 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z5645,Z1600,Z1600⟩,⟨(R Z2585 u58 58),Z7044,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z5109 u84 84),Z980,Z980⟩,⟨Z1831,Z6713,Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z7273,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4218 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5256,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z6791 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7590 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z615,Z4484,Z615,Z615⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5521 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6890,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3527⟩,⟨⟨Z761,(R Z4957 u107 107),Z761,Z761⟩,⟨Z1640,Z5686,Z1640,Z1640⟩,⟨Z2655,(R Z7066 u116 116),Z2655,Z2655⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5790 u107 107),Z1712,Z1712⟩,⟨Z2686,(R (R Z7135 u28 28) u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z5143 u84 84) u102 102),Z1070,Z1070⟩,⟨(R Z1865 u116 116),Z6740,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z3031 57),Z7407,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5305,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6826,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3386,(R Z7753 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z656,(R Z4590 u107 107),Z656,Z656⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5572,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2453 u107 107),Z6937,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z5035,Z887,Z887⟩,⟨Z1770,Z5855,Z1770,Z1770⟩,⟨Z2825,Z7184,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R Z4124 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1102 u30 30),(R Z5192 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7470,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z493,Z4404,Z493,Z493⟩,⟨Z1358,(R Z5445 u107 107),Z1358,Z1358⟩,⟨Z2210,Z6853,Z2210,Z2210⟩,⟨Z3451,Z7824,Z3451,Z3451⟩⟩,⟨⟨Z689,Z4687,Z689,Z689⟩,⟨Z1578,(R Z5606 u102 102),Z1578,Z1578⟩,⟨(R u121 Z2541 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R Z5072 u84 84),Z958,Z958⟩,⟨Z1819,(R Z6131 u28 28),Z1819,Z1819⟩,⟨(R u117 Z2863 117),(R Z7250 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4183 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5235,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6776,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3235 u64 64),(R (R Z7529 u28 28) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4462,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨Z2310,Z6875,Z2310,Z2310⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R Z4915 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1604,(R Z5657 u102 102),Z1604,Z1604⟩,⟨(R (R Z2611 u118 118) u122 122),Z7049,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3656⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3955,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z989,(R (R Z5116 u84 84) u102 102),Z989,Z989⟩,⟨Z1835,Z6717,Z1835,Z1835⟩,⟨(R u57 Z2947 57),Z7283,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4223,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5262 u102 102),Z1182,Z1182⟩,⟨Z2031,Z6798,Z2031,Z2031⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z625,Z4506,Z625,Z625⟩,⟨(R (R Z1445 u76 76) u84 84),Z5527,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2368 62),Z6894,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3534⟩,⟨⟨(R u112 Z788 112),Z4967,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1649,Z5700,Z1649,Z1649⟩,⟨Z2659,Z7073,Z2659,Z2659⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5004 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R Z5802 u107 107),Z1735,Z1735⟩,⟨(R u117 Z2757 117),Z7153,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z247,Z4097,Z247,Z247⟩,⟨Z1080,(R (R Z5160 u84 84) u107 107),Z1080,Z1080⟩,⟨(R Z1869 u116 116),Z6744,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z3045 121),(R Z7413 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5420 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2177 106),Z6835,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3424,(R (R Z7766 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z667,(R Z4602 u107 107),Z667,Z667⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5580,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u112 Z2498 112),(R Z6949 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5049,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1789,(R Z5991 u28 28),Z1789,Z1789⟩,⟨(R Z2850 u56 56),Z7198,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4136 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1107 94),(R Z5213 u107 107),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1937,Z6761,Z1937,Z1937⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7490,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),Z4420,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1364 u28 28),Z5452,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2215,Z6860,Z2215,Z2215⟩,⟨Z3456,(R Z7830 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z700 u110 110),Z4704,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1586,(R Z5620 u107 107),Z1586,Z1586⟩,⟨(R u121 Z2548 121),(R Z7034 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5091 u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,Z6415,Z1823,Z1823⟩,⟨(R u120 Z2914 120),Z7258,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4195,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z6782,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7547,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z4467,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1387,Z5508,Z1387,Z1387⟩,⟨Z2320,(R Z6881 u116 116),Z2320,Z2320⟩,Z3508⟩,⟨⟨(R u71 Z742 71),Z4925,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5672 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7055,Z2620,Z2620⟩,Z3665⟩⟩,⟨⟨⟨Z164,Z4056,Z164,Z164⟩,⟨Z1023,(R Z5122 u84 84),Z1023,Z1023⟩,⟨Z1839,Z6727,Z1839,Z1839⟩,⟨(R u121 Z2957 121),Z7294,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4235,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1203,(R Z5277 u107 107),Z1203,Z1203⟩,⟨(R (R Z2055 u48 48) u56 56),Z6803,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3353,(R Z7603 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z635,Z4511,Z635,Z635⟩,⟨(R Z1469 u30 30),(R Z5534 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z6898,Z2418,Z2418⟩,Z3548⟩,⟨⟨(R u112 Z804 112),Z4973,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u1 Z1672 1),(R (R Z5720 u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z7082,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4983,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5731 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,(R Z7097 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4071,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1049 u53 53),(R Z5132 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1848,Z6733,Z1848,Z1848⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),Z4315,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1217 120),Z5286,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u112 Z2074 112),Z6811,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3375,(R Z7716 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z647,(R Z4523 u102 102),Z647,Z647⟩,⟨(R u94 Z1476 94),(R Z5553 u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2427,Z6913,Z2427,Z2427⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z875 26),(R Z5023 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u106 Z1752 106),(R Z5816 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7160,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4104,Z294,Z294⟩,⟨Z1089,(R Z5170 u84 84),Z1089,Z1089⟩,⟨Z1893,Z6750,Z1893,Z1893⟩,⟨(R u121 Z3059 121),(R Z7449 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R Z4387 u107 107),Z440,Z440⟩,⟨(R u121 Z1280 121),Z5431,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6843 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3437,Z7799,Z3437,Z3437⟩⟩,⟨⟨(R Z678 u30 30),Z4627,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1557,Z5592,Z1557,Z1557⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6960,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z919,(R Z5060 u84 84),Z919,Z919⟩,⟨Z1803,Z6051,Z1803,Z1803⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7212,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4154 u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),Z5223,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1950,Z6767,Z1950,Z1950⟩,⟨(R u62 Z3191 62),(R Z7499 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4436 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1372,(R Z5462 u102 102),Z1372,Z1372⟩,⟨(R u12 Z2262 12),Z6866,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R Z4906 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1595,Z5638,Z1595,Z1595⟩,⟨(R Z2581 u58 58),Z7041,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R Z5102 u84 84),Z974,Z974⟩,⟨Z1828,(R Z6535 u28 28),Z1828,Z1828⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7268,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4206,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5250,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6788,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7586 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4481,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1392,Z5515,Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),Z6887,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3522⟩,⟨⟨(R u71 Z751 71),Z4932,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u94 Z1635 94),Z5681,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2634,Z7063,Z2634,Z2634⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4993 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5745 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z7125,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4076,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1857,Z6737,Z1857,Z1857⟩,⟨(R u57 Z3022 57),Z7379,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4324,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),Z5298,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2095 57),(R Z6819 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R Z7749 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z4535 u102 102),Z652,Z652⟩,⟨Z1487,Z5560,Z1487,Z1487⟩,⟨(R u112 Z2437 112),Z6928,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z882 26),Z5030,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1761 u102 102),Z5830,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2789 62),(R Z7170 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4116,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1098 u30 30),(R Z5182 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1911 117),(R Z6754 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7465,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4397,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5437,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6849,Z2204,Z2204⟩,⟨Z3446,(R Z7810 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z683,Z4647,Z683,Z683⟩,⟨Z1566,(R (R Z5599 u102 102) u107 107),Z1566,Z1566⟩,⟨(R u57 Z2516 57),(R Z6990 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R Z5067 u84 84),Z941,Z941⟩,⟨(R Z1816 u107 107),Z6075,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2859 120),Z7218,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4171 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5230,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6773,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3232 u64 64),(R Z7520 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4450,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1376,Z5482,Z1376,Z1376⟩,⟨(R u112 Z2285 112),Z6871,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3491⟩,⟨⟨(R u7 Z722 7),(R (R Z4910 u84 84) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1601,Z5652,Z1601,Z1601⟩,⟨(R Z2586 u58 58),Z7046,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z5113 u84 84),Z982,Z982⟩,⟨Z1832,Z6714,Z1832,Z1832⟩,⟨(R u57 Z2942 57),Z7274,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4219 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5257,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6793,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z620,Z4492,Z620,Z620⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5523 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z6891 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3528⟩,⟨⟨(R u12 Z764 12),Z4958,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u94 Z1643 94),Z5693,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2656,Z7068,Z2656,Z2656⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1715,(R Z5791 u107 107),Z1715,Z1715⟩,⟨(R Z2687 u56 56),Z7138,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5146 u84 84) u102 102),Z1076,Z1076⟩,⟨Z1866,Z6741,Z1866,Z1866⟩,⟨(R u57 Z3032 57),Z7408,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4351,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5306,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2126 121),(R Z6827 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,(R (R Z7757 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4592 u107 107),Z657,Z657⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5575,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u112 Z2485 112),Z6942,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5042,Z897,Z897⟩,⟨Z1773,Z5856,Z1773,Z1773⟩,⟨(R (R Z2847 u53 53) u56 56),Z7189,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4131 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,Z5208,Z1103,Z1103⟩,⟨Z1928,Z6758,Z1928,Z1928⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7471,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z496 12),Z4415,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1361,Z5446,Z1361,Z1361⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨Z3452,(R Z7825 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z690 94),Z4688,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1579,(R Z5607 u102 102),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z7006,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R Z5088 u84 84),Z961,Z961⟩,⟨Z1820,(R Z6195 u28 28),Z1820,Z1820⟩,⟨(R u117 Z2865 117),(R Z7252 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5236 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z6777 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3254,(R Z7530 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z553 12),Z4463,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨Z2316,(R Z6876 u116 116),Z2316,Z2316⟩,Z3503⟩,⟨⟨(R u71 Z736 71),(R Z4916 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1605,(R Z5658 u102 102),Z1605,Z1605⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7050,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3658⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4052 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z992 u28 28),(R (R Z5118 u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1836,Z6718,Z1836,Z1836⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7285 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z4224,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1183,(R Z5263 u102 102),Z1183,Z1183⟩,⟨(R Z2052 u48 48),Z6799,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3339,(R (R Z7595 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z629,Z4508,Z629,Z629⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5530,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u112 Z794 112),(R Z4968 u102 102),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨(R Z2660 u116 116),Z7075,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5006 u102 102),Z864,Z864⟩,⟨(R Z1736 u42 42),(R Z5805 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2758 117),Z7154,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z267,Z4099,Z267,Z267⟩,⟨Z1082,(R (R Z5163 u84 84) u107 107),Z1082,Z1082⟩,⟨(R Z1870 u116 116),Z6745,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z3046 121),Z7419,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4375,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6837 u116 116),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3425,(R (R Z7768 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z673 u30 30),(R Z4603 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5586,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6953,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),Z5050,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1790,(R Z6023 u116 116),Z1790,Z1790⟩,⟨(R Z2851 u53 53),(R Z7200 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4138 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨Z1939,(R Z6762 u116 116),Z1939,Z1939⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),Z4422,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1365 u28 28),Z5453,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,(R Z6861 u116 116),Z2242,Z2242⟩,⟨Z3458,(R Z7844 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z705,Z4707,Z705,Z705⟩,⟨Z1588,(R Z5623 u107 107),Z1588,Z1588⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7037,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R (R Z5093 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1824,Z6423,Z1824,Z1824⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7261,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z6783 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7550 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4470 u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1388,Z5509,Z1388,Z1388⟩,⟨Z2321,(R Z6883 u116 116),Z2321,Z2321⟩,Z3509⟩,⟨⟨(R u71 Z745 71),(R Z4926 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5674 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7057,Z2623,Z2623⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4062,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1024,(R Z5125 u84 84),Z1024,Z1024⟩,⟨Z1842,Z6728,Z1842,Z1842⟩,⟨(R u121 Z2961 121),(R Z7297 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4245,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u56 56),(R Z5279 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2061 112),(R Z6804 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩,⟨⟨Z638,Z4512,Z638,Z638⟩,⟨(R Z1470 u30 30),(R Z5536 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2420,(R Z6899 u116 116),Z2420,Z2420⟩,Z3550⟩,⟨⟨(R Z805 u76 76),Z4977,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1674 1),(R (R Z5723 u102 102) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2664 u116 116),Z7084,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),Z4985,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z5738 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z7103,Z2674,Z2674⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4073,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u117 Z1053 117),(R Z5133 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1849,Z6734,Z1849,Z1849⟩,⟨(R u57 Z3019 57),(R Z7355 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z386,Z4316,Z386,Z386⟩,⟨Z1222,Z5287,Z1222,Z1222⟩,⟨(R u120 Z2075 120),Z6813,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3376,(R Z7734 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z649,(R Z4524 u102 102),Z649,Z649⟩,⟨(R u94 Z1481 94),(R Z5554 u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u112 Z2430 112),Z6919,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R Z5024 u107 107),Z877,Z877⟩,⟨(R u106 Z1753 106),Z5823,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7161 u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),Z4113,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1092,(R Z5171 u84 84),Z1092,Z1092⟩,⟨(R Z1894 u53 53),Z6751,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z3069 u107 107),(R (R Z7451 u28 28) u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4388 u107 107),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5432 u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2194,(R Z6844 u28 28),Z2194,Z2194⟩,⟨Z3441,Z7800,Z3441,Z3441⟩⟩,⟨⟨Z679,Z4631,Z679,Z679⟩,⟨Z1560,Z5593,Z1560,Z1560⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5061 u84 84),Z926,Z926⟩,⟨(R Z1813 u107 107),Z6055,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2856 120),(R Z7213 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4159 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5224 u102 102),Z1129,Z1129⟩,⟨Z1977,(R Z6769 u28 28),Z1977,Z1977⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7500,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4439,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1373,(R Z5463 u102 102),Z1373,Z1373⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6867 u116 116),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3473⟩,⟨⟨(R u7 Z716 7),(R Z4907 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1597,Z5641,Z1597,Z1597⟩,⟨(R Z2582 u58 58),Z7042,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z5103 u84 84),Z976,Z976⟩,⟨Z1829,(R Z6543 u28 28),Z1829,Z1829⟩,⟨(R u57 Z2938 57),Z7269,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4207,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5252,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6789,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7588 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4482,Z599,Z599⟩,⟨Z1393,Z5519,Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z6888,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3524⟩,⟨⟨Z758,Z4935,Z758,Z758⟩,⟨Z1637,Z5682,Z1637,Z1637⟩,⟨Z2651,Z7064,Z2651,Z2651⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3755,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5746 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,(R Z7133 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4079 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z5140 u84 84) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1859,(R Z6738 u28 28),Z1859,Z1859⟩,⟨(R u57 Z3029 57),(R Z7393 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4328 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z5301,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6823,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3384,(R Z7750 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z4547 u102 102),Z653,Z653⟩,⟨Z1490,Z5564,Z1490,Z1490⟩,⟨Z2441,Z6933,Z2441,Z2441⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z5031,Z883,Z883⟩,⟨Z1765,Z5831,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z7178 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4119,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1100 u30 30),(R Z5185 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1914 117),Z6755,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7466 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4399,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2207,Z6850,Z2207,Z2207⟩,⟨Z3447,(R Z7813 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u94 Z684 94),Z4648,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1568,(R Z5602 u102 102),Z1568,Z1568⟩,⟨(R u121 Z2535 121),(R Z6992 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z942,(R Z5068 u84 84),Z942,Z942⟩,⟨(R Z1817 u107 107),Z6091,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2860 120),Z7223,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4172 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5233,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6774,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3233 u64 64),(R Z7523 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4451,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1377,Z5483,Z1377,Z1377⟩,⟨Z2295,(R Z6872 u116 116),Z2295,Z2295⟩,Z3498⟩,⟨⟨(R u7 Z723 7),(R (R Z4912 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1602,(R (R Z5654 u102 102) u107 107),Z1602,Z1602⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7047,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z5114 u84 84),Z983,Z983⟩,⟨Z1833,Z6715,Z1833,Z1833⟩,⟨(R u57 Z2944 57),Z7275,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4220 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R (R Z5259 u102 102) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6795,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z621,Z4494,Z621,Z621⟩,⟨(R (R Z1443 u76 76) u90 90),Z5524,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2356 62),Z6892,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3530⟩,⟨⟨(R u12 Z770 12),Z4960,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u94 Z1644 94),Z5696,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2657,Z7069,Z2657,Z2657⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5001,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5794 u107 107),Z1724,Z1724⟩,⟨(R Z2689 u56 56),(R Z7143 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4091,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5147 u84 84) u102 102),Z1077,Z1077⟩,⟨(R Z1867 u116 116),Z6742,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3033 57),(R Z7409 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4367,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5312,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2128 121),(R Z6829 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,(R (R Z7761 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z659,(R Z4598 u107 107),Z659,Z659⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5576,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u112 Z2487 112),Z6946,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,Z5045,Z909,Z909⟩,⟨Z1787,Z5862,Z1787,Z1787⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7192 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4132 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1104 94),Z5210,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1931,Z6759,Z1931,Z1931⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7472 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z497 12),Z4416,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1362 u28 28),Z5448,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2213,Z6858,Z2213,Z2213⟩,⟨Z3454,Z7827,Z3454,Z3454⟩⟩,⟨⟨(R u94 Z692 94),Z4691,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1580,(R Z5617 u107 107),Z1580,Z1580⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7018,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z5089 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,Z6299,Z1821,Z1821⟩,⟨(R u117 Z2866 117),(R Z7253 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4186 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5238 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6779,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3255,Z7539,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z555 12),Z4464,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1385,Z5498,Z1385,Z1385⟩,⟨Z2318,Z6878,Z2318,Z2318⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R Z4919 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R Z5661 u102 102),Z1606,Z1606⟩,⟨Z2613,(R Z7051 u116 116),Z2613,Z2613⟩,Z3661⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4054,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z994 u28 28),(R Z5119 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1837,Z6719,Z1837,Z1837⟩,⟨(R u121 Z2955 121),(R Z7288 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4231,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R Z5266 u102 102),Z1187,Z1187⟩,⟨(R Z2053 u56 56),Z6801,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z631,Z4509,Z631,Z631⟩,⟨Z1447,Z5531,Z1447,Z1447⟩,⟨Z2412,Z6896,Z2412,Z2412⟩,Z3546⟩,⟨⟨(R u112 Z799 112),(R Z4970 u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),Z7078,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z866 26),(R Z5010 u102 102),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1738 u42 42),(R Z5806 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2761 117),Z7155,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z268,Z4100,Z268,Z268⟩,⟨Z1083,(R (R Z5164 u84 84) u107 107),Z1083,Z1083⟩,⟨Z1871,(R Z6746 u116 116),Z1871,Z1871⟩,⟨(R u121 Z3048 121),(R Z7421 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4376,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5425,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6840 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3427,(R Z7780 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z675 u30 30),(R Z4614 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5587 u102 102),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6955,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5056,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1791,Z6031,Z1791,Z1791⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7202,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4139 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1113 94),Z5216,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1945,Z6763,Z1945,Z1945⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7492,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z519,Z4424,Z519,Z519⟩,⟨(R Z1366 u28 28),(R (R Z5455 u102 102) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,Z3469⟩,⟨⟨(R u7 Z707 7),Z4731,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,Z5626,Z1589,Z1589⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7038,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨Z969,(R Z5096 u84 84),Z969,Z969⟩,⟨Z1825,Z6431,Z1825,Z1825⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7263 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4199,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5245,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z6784,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7568 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4472 u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1389,(R Z5510 u102 102),Z1389,Z1389⟩,⟨Z2332,Z6884,Z2332,Z2332⟩,Z3512⟩,⟨⟨(R u71 Z746 71),(R Z4928 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5675 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R Z7058 u28 28),Z2625,Z2625⟩,Z3672⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4064,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1025,(R (R Z5127 u84 84) u102 102),Z1025,Z1025⟩,⟨Z1844,(R Z6729 u116 116),Z1844,Z1844⟩,⟨(R u121 Z2962 121),Z7298,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4247,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u56 56),(R Z5280 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2062 120),Z6806,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨Z641,(R (R Z4518 u102 102) u107 107),Z641,Z641⟩,⟨(R Z1471 u30 30),(R Z5540 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2423 u48 48),Z6900,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3563⟩,⟨⟨Z811,Z4979,Z811,Z811⟩,⟨(R u1 Z1675 1),(R (R Z5724 u102 102) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,(R Z7085 u28 28),Z2665,Z2665⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z4989,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z5741 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z7112,Z2675,Z2675⟩⟩,⟨⟨Z194,Z4074,Z194,Z194⟩,⟨(R u117 Z1056 117),(R Z5136 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1851,Z6735,Z1851,Z1851⟩,⟨(R u57 Z3020 57),(R Z7358 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,Z4318,Z387,Z387⟩,⟨(R u120 Z1223 120),Z5290,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6814,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3378,(R (R Z7739 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z650,(R Z4531 u102 102),Z650,Z650⟩,⟨Z1484,(R Z5557 u107 107),Z1484,Z1484⟩,⟨(R u112 Z2431 112),(R Z6922 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z878 26),(R Z5027 u107 107),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1754,Z5826,Z1754,Z1754⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7165 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4114,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1095,(R Z5178 u84 84),Z1095,Z1095⟩,⟨(R Z1895 u53 53),Z6752,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3071,Z7461,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z446 26),Z4391,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5434 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z6845 u28 28),Z2196,Z2196⟩,⟨Z3443,(R Z7801 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z680,Z4643,Z680,Z680⟩,⟨Z1562,Z5596,Z1562,Z1562⟩,⟨(R u57 Z2509 57),Z6968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R (R Z5062 u84 84) u102 102),Z938,Z938⟩,⟨Z1814,(R Z6063 u28 28),Z1814,Z1814⟩,⟨(R u120 Z2857 120),Z7216,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4167 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5227,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6770,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3211,(R Z7512 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4447,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1374,(R Z5475 u107 107),Z1374,Z1374⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6869,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3475⟩,⟨⟨(R u7 Z719 7),(R Z4908 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1598,Z5642,Z1598,Z1598⟩,⟨(R Z2584 u58 58),(R Z7043 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,(R (R Z5104 u84 84) u102 102),Z977,Z977⟩,⟨Z1830,(R Z6559 u28 28),Z1830,Z1830⟩,⟨(R u57 Z2939 57),(R Z7270 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4211 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5253,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6790,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7589 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z609,Z4483,Z609,Z609⟩,⟨Z1427,Z5520,Z1427,Z1427⟩,⟨(R (R Z2345 u110 110) u125 125),Z6889,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3525⟩,⟨⟨(R u12 Z759 12),Z4954,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1638,Z5685,Z1638,Z1638⟩,⟨Z2652,Z7065,Z2652,Z2652⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4996,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5752 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2682,(R Z7134 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4080 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5142 u84 84) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1862,Z6739,Z1862,Z1862⟩,⟨(R u57 Z3030 57),Z7398,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6825,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3385,(R (R Z7752 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4548 u102 102),Z654,Z654⟩,⟨(R Z1499 u125 125),Z5565,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2443,(R Z6936 u28 28),Z2443,Z2443⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3822,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z884 26),Z5034,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1767,Z5837,Z1767,Z1767⟩,⟨(R u62 Z2792 62),Z7181,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4123 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1101 u30 30),(R Z5186 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1919 u102 102),Z6756,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7469,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4403,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1355,(R Z5443 u102 102),Z1355,Z1355⟩,⟨Z2209,Z6851,Z2209,Z2209⟩,⟨Z3449,Z7823,Z3449,Z3449⟩⟩,⟨⟨(R u94 Z686 94),Z4675,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1574,(R Z5603 u102 102),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6994 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z5071 u84 84),Z943,Z943⟩,⟨Z1818,Z6099,Z1818,Z1818⟩,⟨(R u117 Z2862 117),Z7244,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z5234,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6775,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3234 u64 64),(R Z7524 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4452,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1379,Z5486,Z1379,Z1379⟩,⟨Z2299,Z6874,Z2299,Z2299⟩,Z3500⟩,⟨⟨(R u7 Z725 7),(R Z4913 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1603,(R Z5655 u102 102),Z1603,Z1603⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7048,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R Z3939 u107 107),Z141,Z141⟩,⟨Z986,(R Z5115 u84 84),Z986,Z986⟩,⟨Z1834,Z6716,Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R Z7276 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4221,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R Z5260 u102 102),Z1177,Z1177⟩,⟨Z2030,(R Z6796 u28 28),Z2030,Z2030⟩,⟨Z3333,(R Z7593 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z623,Z4495,Z623,Z623⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5526,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z6893,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3531⟩,⟨⟨(R Z782 u48 48),Z4964,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u94 Z1646 94),Z5697,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5003 u102 102) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),(R Z5795 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2692 u56 56),Z7152,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z5159 u84 84) u107 107),Z1079,Z1079⟩,⟨(R Z1868 u116 116),Z6743,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3034 57),Z7412,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4371,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5419,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u106 Z2164 106),Z6832,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3422,(R (R Z7764 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z4599 u107 107),Z663,Z663⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5579,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u112 Z2489 112),Z6947,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),Z5046,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1788,Z5868,Z1788,Z1788⟩,⟨(R (R Z2849 u53 53) u56 56),Z7195,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4135 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R Z5211 u102 102),Z1105,Z1105⟩,⟨Z1933,Z6760,Z1933,Z1933⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7484 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z499 12),Z4419,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1363 u28 28),Z5449,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2214,Z6859,Z2214,Z2214⟩,⟨Z3455,(R Z7828 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z695 94),Z4703,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1583,(R Z5619 u107 107),Z1583,Z1583⟩,⟨(R u121 Z2547 121),Z7019,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z5090 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,Z6351,Z1822,Z1822⟩,⟨Z2868,(R (R Z7255 u28 28) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z332 71),(R Z4187 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z6780,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3257,Z7541,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z557 12),Z4466,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1386,Z5501,Z1386,Z1386⟩,⟨Z2319,(R Z6879 u116 116),Z2319,Z2319⟩,Z3506⟩,⟨⟨(R u71 Z740 71),(R Z4920 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R Z5662 u102 102),Z1614,Z1614⟩,⟨Z2619,Z7054,Z2619,Z2619⟩,Z3663⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4055,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z996 u28 28),(R Z5121 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1838,Z6720,Z1838,Z1838⟩,⟨(R u121 Z2956 121),Z7289,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,(R Z5267 u102 102),Z1193,Z1193⟩,⟨(R (R Z2054 u48 48) u56 56),Z6802,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3351,Z7602,Z3351,Z3351⟩⟩,⟨⟨Z632,Z4510,Z632,Z632⟩,⟨Z1461,(R (R Z5533 u102 102) u107 107),Z1461,Z1461⟩,⟨Z2413,Z6897,Z2413,Z2413⟩,Z3547⟩,⟨⟨(R u112 Z800 112),Z4971,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u1 Z1666 1),(R (R Z5719 u102 102) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),(R Z7080 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,(R Z5011 u102 102),Z871,Z871⟩,⟨(R u106 Z1740 106),(R Z5809 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2764 117),(R Z7156 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z269,Z4102,Z269,Z269⟩,⟨Z1086,(R Z5166 u84 84),Z1086,Z1086⟩,⟨Z1873,Z6748,Z1873,Z1873⟩,⟨(R u121 Z3055 121),(R Z7442 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4379 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5426,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6841 u28 28),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3428,(R Z7794 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z676 u30 30),(R Z4615 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1553,(R Z5589 u107 107),Z1553,Z1553⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),(R Z6957 u116 116),(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R Z5058 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1794,Z6039,Z1794,Z1794⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7207,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4142 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5221,Z1114,Z1114⟩,⟨Z1948,Z6764,Z1948,Z1948⟩,⟨(R u62 Z3181 62),Z7494,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z531,(R Z4427 u102 102),Z531,Z531⟩,⟨Z1369,(R Z5458 u102 102),Z1369,Z1369⟩,⟨(R u12 Z2251 12),Z6864,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),Z4732,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1592,Z5627,Z1592,Z1592⟩,⟨Z2560,Z7039,Z2560,Z2560⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z5097 u84 84),Z971,Z971⟩,⟨Z1826,Z6447,Z1826,Z1826⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7265,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4200,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5247 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z6785,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7578 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4478 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1390,(R Z5512 u107 107),Z1390,Z1390⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u71 Z748 71),Z4929,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u94 Z1633 94),(R Z5678 u107 107),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2629,Z7059,Z2629,Z2629⟩,Z3674⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4067,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1044,(R (R Z5129 u84 84) u107 107),Z1044,Z1044⟩,⟨Z1845,Z6731,Z1845,Z1845⟩,⟨(R u121 Z2963 121),Z7303,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4248,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u56 56),(R Z5283 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6807,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3372,Z7623,Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R Z4519 u102 102) u107 107),Z644,Z644⟩,⟨(R Z1472 u30 30),(R Z5541 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2425 u48 48),Z6903,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R Z4980 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5726 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z7091,Z2668,Z2668⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33364 ok33364)
