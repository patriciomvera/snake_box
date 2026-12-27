import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s15656 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 104463000387596) (lf 155653) (lf 155653)) (lf 34088820228122) (lf 69826572574823) (lf 123156845871148)) (node (lf 12013756563) (lf 15235375299) (lf 140203773386943) (lf 123157516714038)) (node (lf 2080595991) (lf 62127843418185) (lf 3342663) (lf 105558217130048)) (node (lf 26391299260428) (lf 1745053) (lf 136348770959432) (lf 125359358771276))) (node (node (node (lf 581639) (lf 10335076378) (lf 581639) (lf 581639)) (lf 69823216705591) (lf 1144046262788145326) (lf 9371765743541136310324)) (node (lf 954862087519248530) (lf 1630279) (lf 3293453) (lf 1008926175512969270)) (node (lf 35736342732817) (lf 1744981) (lf 3187075) (lf 9150666030031676768320)) (node (lf 16040452267) (lf 17114587295) (lf 1117021359777448042) (lf 8634103163766457532500))) (node (node (node (lf 94568470126730) (lf 13153894438) (lf 94568470126730) (lf 94568470126730)) (lf 105015911309471) (lf 64877763379250) (lf 8634031088580233429044)) (node (lf 118757994446996) (lf 129207314768067) (lf 3227927) (lf 9150666024534118629430)) (node (lf 12013887651) (lf 1108007568620961942) (lf 1116987274916986924) (lf 1144030862041055304)) (node (lf 12550840499) (lf 15369789603) (lf 1116978477548535836) (lf 1144034160576086106))) (node (node (node (lf 2214731789) (lf 7674728344649111994430) (lf 2214731789) (lf 2214731789)) (lf 4362469408) (lf 16712130743) (lf 9150666023434607001652)) (node (lf 18143888236557) (lf 6375989323) (lf 3244331) (lf 123157785182266)) (node (lf 129204227498147) (lf 51683154083866) (lf 864793392365174842) (lf 1144039658134208584)) (node (lf 12148162708) (lf 2040049) (lf 9150395803058917769260) (lf 1117024657037197414)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8781505939988143390732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015911211163) (lf 69826438291535) (lf 9150611975841031946284)) (node (lf 46731190509587) (lf 55530505150531) (lf 1148553160883421374) (lf 954863182198439990)) (node (lf 6375596055) (lf 12396716465226540187664) (lf 3244369) (lf 1053947873035092032)) (node (lf 1417356) (lf 1576312102422429726) (lf 1117009263874179079) (lf 136347495743564))) (node (node (node (lf 352267) (lf 10737729568) (lf 352267) (lf 352267)) (lf 96111964126363120197550110) (lf 7584202832) (lf 1026919677798449204)) (node (lf 1252030384766599174) (lf 13826056386) (lf 3244303) (lf 123157516959798)) (node (lf 12953329823) (lf 46734747664404) (lf 819740903416971292) (lf 15033008200)) (node (lf 62126769446929) (lf 123710025179345) (lf 9150359765465805717532) (lf 1117009263874326612))) (node (node (node (lf 385041) (lf 14496235558) (lf 385041) (lf 385041)) (lf 140200551833775) (lf 1859795) (lf 9150566944242804670516)) (node (lf 85231410240267290920763402) (lf 44535388921925) (lf 3195163) (lf 8412580091001303466042)) (node (lf 55528894275619) (lf 189121973354568) (lf 1116991671687872519) (lf 1053962166686400584)) (node (lf 12282388643) (lf 55531981545509) (lf 1026943870812586012) (lf 125359358787684))) (node (node (lf 5436088337) (lf 12953567392) (lf 2039929) (lf 8412553067204515938358)) (node (lf 17594132414476) (lf 7449862223) (lf 3211569) (lf 9150539925943575281722)) (node (lf 6862972516324592599178) (lf 14698569883) (lf 1116994971498381370) (lf 139646433280072)) (node (lf 531458844581576742) (lf 60480320979018) (lf 1008906383632285740) (lf 9372063014101892137072)))) (node (node (node (node (lf 1409392645) (lf 7674755343157132083220) (lf 1409392645) (lf 1409392645)) (lf 102816283967642) (lf 132507192090799) (lf 9372062976718496792620)) (node (lf 10182836931262867980292) (lf 55531042054213) (lf 3260675) (lf 1116992771199696950)) (node (lf 14966595743) (lf 131956429430990) (lf 3227993) (lf 1116998268757835840)) (node (lf 4228259887) (lf 15101321423) (lf 1117012562409111559) (lf 8412697198885266473044))) (node (node (node (lf 1400971) (lf 13556596772) (lf 1400971) (lf 1400971)) (lf 106115691405471) (lf 16175194321) (lf 123157382529076)) (node (lf 1237141) (lf 48933703852101) (lf 3178773) (lf 1026920777444524086)) (node (lf 123708011454621) (lf 972894631594852500) (lf 1053928084040663068) (lf 131948912148552)) (node (lf 3691421747) (lf 1013431976446263456) (lf 9371765730346996776988) (lf 9372062998708729348180))) (node (node (node (lf 81605370723245044590002182) (lf 1071950177184907306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 9371810785588751548574) (lf 8523817079) (lf 1080987067951743028)) (node (lf 102814874558611) (lf 43985633099788) (lf 3211553) (lf 954865381221662778)) (node (lf 10847144907794593103878) (lf 16711950553) (lf 864791193341919286) (lf 128657893703752)) (node (lf 6863008549520194945170) (lf 6778552356) (lf 9371972895929856196636) (lf 139653010145382))) (node (node (lf 1812111379) (lf 5033730115) (lf 991320) (lf 864791189114060854)) (node (lf 10805813389) (lf 16040730831) (lf 3350935) (lf 1117015865373425722)) (node (lf 8633913991695749628042) (lf 122610245001371) (lf 1116998270033264704) (lf 1144050653250650184)) (node (lf 1107989974220161174) (lf 131407411765419) (lf 123156845625388) (lf 5682272791614206427148)))) (node (node (node (node (lf 4630683653) (lf 909809593067372566) (lf 4630683653) (lf 4630683653)) (lf 69823350956091) (lf 140203773485231) (lf 8043600170231632674868)) (node (lf 14295408787) (lf 125908377182403) (lf 3350935) (lf 954863183406465078)) (node (lf 12819095703) (lf 1745107) (lf 3318163) (lf 1117015865776078912)) (node (lf 7449468971) (lf 140202833862815) (lf 136354475212811) (lf 1053965472334954580))) (node (node (node (lf 80999653353768227677749252) (lf 11408850982) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 140200686117047) (lf 974899) (lf 1116991671688069172)) (node (lf 1777815) (lf 58829979607107) (lf 3293461) (lf 1144014369366786102)) (node (lf 2617548835) (lf 14966907031) (lf 819749699509993516) (lf 1026937269984591944)) (node (lf 3959873587) (lf 7181492323) (lf 85768752660508) (lf 1144037465285181530))) (node (node (node (lf 1433759) (lf 8781505956480817807402) (lf 1433759) (lf 1433759)) (lf 1581121) (lf 8523800631) (lf 9371972909123995729972)) (node (lf 8043618171440365453450) (lf 5436465223) (lf 3227943) (lf 1053944574500208698)) (node (lf 90067113590792198824411146) (lf 1794139) (lf 981884783653765174) (lf 125351171489864)) (node (lf 29140413874196) (lf 531485236082262086) (lf 9150638988642703196188) (lf 1144050659827368056))) (node (node (lf 10403094675) (lf 13624729795) (lf 69826908110910) (lf 864791190858891318)) (node (lf 2214846491) (lf 14966972615) (lf 3162439) (lf 1144016568390041658)) (node (lf 24741897609229) (lf 1794261) (lf 15032975367) (lf 1117009263874179148)) (node (lf 34638576050203) (lf 129207784521898) (lf 1008922876306948140) (lf 7453178237092054122508))))) (node (node (node (node (node (lf 155659) (lf 111060070252556) (lf 155659) (lf 155659)) (lf 32438948806682) (lf 62129856897071) (lf 1053965469650599980)) (node (lf 14161240211) (lf 1613893) (lf 140204243271902) (lf 1026920777310076982)) (node (lf 4228112411) (lf 12396576851988690042896) (lf 3195211) (lf 981890277923422272)) (node (lf 1417386) (lf 123159933780124) (lf 136347495530503) (lf 136354475212876))) (node (node (node (lf 1138699) (lf 909811792090628122) (lf 1138699) (lf 1138699)) (lf 69823216705583) (lf 1144045712696787118) (lf 9150422829054728552500)) (node (lf 1237015) (lf 12027628456416746422278) (lf 3326221) (lf 981884781170737206)) (node (lf 10625612834976808796176) (lf 48933972254741) (lf 3219847) (lf 9372062987713613070400)) (node (lf 16040583343) (lf 9371954918371161129118) (lf 1117024658312331376) (lf 9150611997831264501844))) (node (node (node (lf 10470137994) (lf 13288128550) (lf 10470137994) (lf 10470137994)) (lf 140200551866551) (lf 2023651) (lf 9150539922645040398388)) (node (lf 1269787) (lf 981897982089117834) (lf 3277079) (lf 9372026953419035902006)) (node (lf 15235113123) (lf 1108007568218308758) (lf 1144008872681259052) (lf 123159932780616)) (node (lf 12148170915) (lf 15772442819) (lf 8412670146501176623132) (lf 9150639022727563657306))) (node (node (node (lf 3288473613) (lf 7969876249829001691198) (lf 3288473613) (lf 3288473613)) (lf 12953567392) (lf 2089207) (lf 9372026952319524274228)) (node (lf 15944730714125) (lf 7449731147) (lf 3260715) (lf 1116994970222952506)) (node (lf 129205167038635) (lf 50033282596890) (lf 123157785698362) (lf 128649974825032)) (node (lf 1482900) (lf 16644964580) (lf 819749695013699628) (lf 1144050653250650214)))) (node (node (node (node (lf 1597587) (lf 9932423188) (lf 1597587) (lf 1597587)) (lf 104466155454634) (lf 69826438291503) (lf 1116987273641771052)) (node (lf 46731190509573) (lf 55531042021443) (lf 3195139) (lf 123157516746806)) (node (lf 6375858207) (lf 15034097870) (lf 3260753) (lf 1116998268757803072)) (node (lf 1433647) (lf 1576329145188204574) (lf 1117009263874179083) (lf 1117021358502264908))) (node (node (node (lf 614411) (lf 104464342564896) (lf 614411) (lf 614411)) (lf 96114251527134608856825886) (lf 7584202800) (lf 98962892193844)) (node (lf 10256632915856606773254) (lf 44535120453701) (lf 3260687) (lf 1053965470321688630)) (node (lf 15100813471) (lf 48384216432660) (lf 837755301926486044) (lf 125351037075528)) (node (lf 11215908654132681342992) (lf 123710025179297) (lf 810733699934355484) (lf 1144030862041202772))) (node (node (node (lf 647185) (lf 14898937894) (lf 647185) (lf 647185)) (lf 140200551833759) (lf 1859763) (lf 1026943872423198772)) (node (lf 85232590831888008332066826) (lf 44535388921869) (lf 3244315) (lf 864793389882146874)) (node (lf 55528894341157) (lf 189124053770312) (lf 1116991671687872523) (lf 1117012562409111624)) (node (lf 12282388627) (lf 6778798148) (lf 1117015863360159772) (lf 1117018066946818148))) (node (node (lf 5436219409) (lf 1581216) (lf 8121139288) (lf 837769593094619190)) (node (lf 15944663597068) (lf 14027448523) (lf 3260721) (lf 9150566947541339553850)) (node (lf 8633859947400709554314) (lf 14698504347) (lf 1144016569262653498) (lf 1117021358502264904)) (node (lf 531458844581576726) (lf 60480320978986) (lf 9150404810258172526636) (lf 81373255860236)))) (node (node (node (node (lf 2483134469) (lf 7453178242589612261398) (lf 2483134469) (lf 2483134469)) (lf 855786745484361882) (lf 140203907735759) (lf 819754093060210740)) (node (lf 10182981046450943836164) (lf 55531042086981) (lf 3293443) (lf 1144014369366573110)) (node (lf 10671579287) (lf 16107962577) (lf 3342681) (lf 1008922877649125440)) (node (lf 7449485359) (lf 17114603743) (lf 1117012562409111563) (lf 9150566961834990714964))) (node (node (node (lf 1663115) (lf 882809985133166628) (lf 1663115) (lf 1663115)) (lf 140200686117051) (lf 16175186128) (lf 1026919677798481972)) (node (lf 14563860629) (lf 1663051) (lf 3195157) (lf 9150611981338590085174)) (node (lf 15101075617) (lf 14967054535) (lf 1116978477548142603) (lf 136347495530568)) (node (lf 3959857203) (lf 1859683) (lf 9150422815860589019164) (lf 123159932878938))) (node (node (node (lf 1302667) (lf 111062083518506) (lf 1302667) (lf 1302667)) (lf 9371810785588751483038) (lf 8121147495) (lf 1117015864970772532)) (node (lf 6862900449933387776138) (lf 42336164282380) (lf 3244321) (lf 981886979388538938)) (node (lf 1400875) (lf 1843417) (lf 100064886849590) (lf 131956428636232)) (node (lf 1482805) (lf 15369781444) (lf 1080949679992913948) (lf 1117021365481701482))) (node (node (lf 5570207763) (lf 5033746499) (lf 16712122584) (lf 7822284278442500816950)) (node (lf 10537312397) (lf 13893198023) (lf 3178821) (lf 9150611983537613340730)) (node (lf 1417261) (lf 120410684874907) (lf 1144019867797536832) (lf 1026937269984591948)) (node (lf 135252212596886) (lf 130857656139978) (lf 1026915279751938092) (lf 693631310845132812)))) (node (node (node (node (lf 4630814725) (lf 111060741341206) (lf 4630814725) (lf 4630814725)) (lf 69823350956087) (lf 1144046262788374734) (lf 1008906384169156660)) (node (lf 117110136283283) (lf 14228693186) (lf 3178765) (lf 8634031089679745056822)) (node (lf 14966841503) (lf 1794259) (lf 3342687) (lf 9371972915721065496640)) (node (lf 4228243495) (lf 17114587355) (lf 136354475368568) (lf 1080987070099226708))) (node (node (node (lf 81000833945388945089052676) (lf 393254) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 140200686117039) (lf 811091) (lf 1008922876843819060)) (node (lf 1319061) (lf 99739700883462732043010058) (lf 3326229) (lf 8855491097756464660534)) (node (lf 2885984291) (lf 999917878626533526) (lf 981879286095626284) (lf 116555078336584)) (node (lf 3959840803) (lf 7181459523) (lf 1116978477548503068) (lf 9150612001129799385178))) (node (node (node (lf 1695903) (lf 8781587021274110623786) (lf 1695903) (lf 1695903)) (lf 35738356162593) (lf 7986798647) (lf 1116991671688282164)) (node (lf 8043618172539877081226) (lf 6376005711) (lf 3309863) (lf 1116994970222919738)) (node (lf 90068884478223274941366282) (lf 52232909840411) (lf 123157517262902) (lf 1053967664244621384)) (node (lf 3557064724) (lf 531485236082262054) (lf 9150666010240467468316) (lf 9150639028225121796196))) (node (node (lf 12013707411) (lf 14161600707) (lf 69826907979838) (lf 8633941017687197483062)) (node (lf 2214846487) (lf 16040714439) (lf 3211591) (lf 9150639005135377612858)) (node (lf 26941055082509) (lf 1794205) (lf 15032975371) (lf 1144030862041055308)) (node (lf 32439015923739) (lf 1957999) (lf 9150539918246993887276) (lf 9395535884))))) (node (node (node (node (node (lf 548875) (lf 7231979437793722482700) (lf 548875) (lf 548875)) (lf 105015911276715) (lf 69826438324327) (lf 1117015864433901612)) (node (lf 1220629) (lf 46734143692867) (lf 140204243271870) (lf 1116992771199664182)) (node (lf 6375596059) (lf 101553901283135817486237712) (lf 3244363) (lf 123158187802688)) (node (lf 11611226252) (lf 1826911) (lf 136348770959436) (lf 139653010145356))) (node (node (node (lf 106507) (lf 104463939911706) (lf 106507) (lf 106507)) (lf 69823216705567) (lf 1974385) (lf 9150449850652492824628)) (node (lf 10256632915856606773254) (lf 12027736546106405347334) (lf 3162383) (lf 9150566945342316298294)) (node (lf 1297054836638056464) (lf 48384216547396) (lf 100064886702087) (lf 116553870311496)) (node (lf 62126769446959) (lf 15101321425) (lf 1144050653250650119) (lf 9371972926716181774420))) (node (node (node (lf 11543879818) (lf 13556596774) (lf 11543879818) (lf 11543879818)) (lf 140200551866543) (lf 2023635) (lf 1008926175378751540)) (node (lf 50031738724379) (lf 1053955576127045770) (lf 3293463) (lf 9372062982216054931510)) (node (lf 124256760709283) (lf 1777753) (lf 819754097556504628) (lf 1026940568519524424)) (node (lf 12148170899) (lf 15772442787) (lf 9150539909450900865052) (lf 9150666044325327929434))) (node (node (node (lf 5435957261) (lf 7969930293024530235454) (lf 5435957261) (lf 5435957261)) (lf 1581246) (lf 17114783927) (lf 9372062981116543303732)) (node (lf 18143888187405) (lf 6375989319) (lf 3309867) (lf 1008922877246472250)) (node (lf 129205167055019) (lf 423388398255423514) (lf 1053944576715079738) (lf 131948912361544)) (node (lf 1499191) (lf 1925227) (lf 819749695282135084) (lf 9150666053121420951658)))) (node (node (node (node (lf 1597603) (lf 104463537258516) (lf 1597603) (lf 1597603)) (lf 104466155454618) (lf 140203907735787) (lf 9150638997438796218412)) (node (lf 46732801187861) (lf 46734412161093) (lf 3227907) (lf 1026920777310109750)) (node (lf 10805829787) (lf 16107839694) (lf 3342673) (lf 1144019866924679232)) (node (lf 3288719403) (lf 15101321435) (lf 119853613269003) (lf 1117024657037197388))) (node (node (node (lf 1155211) (lf 111061412429856) (lf 1155211) (lf 1155211)) (lf 106115691405495) (lf 62129789599792) (lf 1053941275965325364)) (node (lf 1499287) (lf 48933166964805) (lf 3293455) (lf 1080987068085960758)) (node (lf 123708011454623) (lf 117112149942421) (lf 981870490002604060) (lf 6845726792)) (node (lf 11216124826914795126800) (lf 123710025113761) (lf 9150395794262824747036) (lf 9150639019429028773972))) (node (node (node (lf 385055) (lf 15972810790) (lf 385055) (lf 385055)) (lf 7084410014100092207262) (lf 1728691) (lf 123157382742068)) (node (lf 85232590957989897410068490) (lf 42336231399437) (lf 3277083) (lf 9150449853951027707962)) (node (lf 55528894275589) (lf 16711885013) (lf 1116991672963498036) (lf 125359358771272)) (node (lf 12550824099) (lf 6778798116) (lf 8634103132980131954716) (lf 1144039664711090276))) (node (node (lf 1204243) (lf 1597507) (lf 991350) (lf 9150422830154240180278)) (node (lf 88521223397517) (lf 14027448519) (lf 3309873) (lf 1026943872825851962)) (node (lf 8633913991695816810634) (lf 122610245066955) (lf 105562444988480) (lf 1117024657037197384)) (node (lf 104465887019158) (lf 60480320782378) (lf 9150422824656682041388) (lf 7453151215494289850380)))) (node (node (node (node (lf 4630618117) (lf 10066640918) (lf 4630618117) (lf 4630618117)) (lf 1564735) (lf 140203907735727) (lf 819754093328646196)) (node (lf 10182981059645083369476) (lf 97926090784102505085681668) (lf 3318163) (lf 1008922876978036790)) (node (lf 12819095707) (lf 6107603027) (lf 3162463) (lf 9150539929242110165056)) (node (lf 3154468903) (lf 15101321375) (lf 1117012563684425818) (lf 1026943874570682452))) (node (node (node (lf 1155085) (lf 936853181466918948) (lf 1155085) (lf 1155085)) (lf 106115691372719) (lf 974947) (lf 98962892226612)) (node (lf 1319063) (lf 50032947060803) (lf 3227925) (lf 9371972910223507357750)) (node (lf 1008911880453079196) (lf 14967054487) (lf 1116978478823964700) (lf 981901273039798344)) (node (lf 3557187619) (lf 6913040483) (lf 9150449837458353291292) (lf 1080987070501879898))) (node (node (node (lf 1433739) (lf 7231979454286396899370) (lf 1433739) (lf 1433739)) (lf 9371810785588483047582) (lf 8121147447) (lf 1144037462735044660)) (node (lf 8043492070650799079562) (lf 43985633050636) (lf 3277089) (lf 123157785149498)) (node (lf 32438613270563) (lf 2040025) (lf 100064886882358) (lf 136354475212872)) (node (lf 3557179428) (lf 61029808365607) (lf 1116978477548748828) (lf 1144042963245973610))) (node (node (lf 1812127763) (lf 13356277955) (lf 2089087) (lf 8043645207327418089526)) (node (lf 720662262378037388) (lf 14966972619) (lf 3293509) (lf 9371972912422530613306)) (node (lf 26941055131685) (lf 999919527894007962) (lf 5100863495) (lf 116555078336588)) (node (lf 135252682399894) (lf 130857656139946) (lf 1116987273641525292) (lf 6272586616372495335436)))) (node (node (node (node (lf 188423) (lf 7453205266386399789082) (lf 188423) (lf 188423)) (lf 69823350956079) (lf 1144046262788374702) (lf 819754095073476660)) (node (lf 12147990677) (lf 15302435010) (lf 3195149) (lf 9150539923744552026166)) (node (lf 1318945) (lf 1728707) (lf 3285391) (lf 1144019866924924992)) (node (lf 7449600047) (lf 140202699612367) (lf 1117018061242564708) (lf 1117015867118256212))) (node (node (node (lf 81000834017446539126980612) (lf 111055640854566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 140200686117023) (lf 811059) (lf 8412670159695316156468)) (node (lf 1777813) (lf 99740291179273090748661770) (lf 3162391) (lf 9150639002936354357302)) (node (lf 3422855203) (lf 1108007568621060246) (lf 123156846174252) (lf 1080980466318344264)) (node (lf 3959840787) (lf 15772459235) (lf 954848888547278876) (lf 1080983764853375066))) (node (node (node (lf 1695919) (lf 13556596784) (lf 1695919) (lf 1695919)) (lf 4362584112) (lf 17114800375) (lf 1144013269855158324)) (node (lf 1286173) (lf 7449747535) (lf 3162411) (lf 1144016568389795898)) (node (lf 90068884532267569981440010) (lf 50033349713947) (lf 1116992772475125814) (lf 1080989262411497544)) (node (lf 1482930) (lf 1974501) (lf 9372062967922403770396) (lf 9372063007504822370404))) (node (node (lf 14161191059) (lf 15235342531) (lf 69826371108926) (lf 9150449851752004452406)) (node (lf 4228128799) (lf 16040845519) (lf 3227975) (lf 9150666026733141884986)) (node (lf 26391299309580) (lf 1843413) (lf 136347495497735) (lf 119853613269068)) (node (lf 34088820293674) (lf 62129856929895) (lf 1008926174841880620) (lf 9395552268))))) (node (node (node (node (node (lf 548883) (lf 7674701295563557027852) (lf 548883) (lf 548883)) (lf 105015911276699) (lf 61030076833839) (lf 1144037462198173740)) (node (lf 29139004465171) (lf 46734412128323) (lf 140204243140798) (lf 1144014369366540342)) (node (lf 4228112407) (lf 12396716465226540220432) (lf 3211601) (lf 1026926274868215872)) (node (lf 11611226252) (lf 69825364451407) (lf 116555078336523) (lf 1117018059967332428))) (node (node (node (lf 221195) (lf 111061009776666) (lf 221195) (lf 221195)) (lf 69823216672815) (lf 62129856716849) (lf 123157382496308)) (node (lf 1252017190627065862) (lf 12027736546106338197510) (lf 3211535) (lf 1026943872557416502)) (node (lf 1297071879269629968) (lf 48384216547348) (lf 774704907143184412) (lf 119852807848008)) (node (lf 62126769446957) (lf 15101321377) (lf 1144050654123114616) (lf 1053958868151615572))) (node (node (node (lf 253969) (lf 13959299110) (lf 253969) (lf 253969)) (lf 140200551866527) (lf 2023603) (lf 8634058110177997701172)) (node (lf 50031738707987) (lf 1053962173398212746) (lf 3326231) (lf 864793387868880954)) (node (lf 29140078338083) (lf 66526426865737) (lf 123157383045172) (lf 119853613269064)) (node (lf 12550856883) (lf 1876069) (lf 9150566931048665137180) (lf 9372063002007264231514))) (node (node (lf 3288604689) (lf 12953567392) (lf 2023607) (lf 837769591081353270)) (node (lf 17594132414484) (lf 7449731143) (lf 3178801) (lf 8412670162993851039802)) (node (lf 129205167022243) (lf 14967070875) (lf 1116994970222804999) (lf 136347495743560)) (node (lf 34638307581975) (lf 61030076604459) (lf 7822239236948668891180) (lf 9372063010803357253738)))) (node (node (node (node (lf 106663500726410) (lf 111060607123476) (lf 106663500726410) (lf 106663500726410)) (lf 104466155389082) (lf 132507192090831) (lf 9150666019036560490540)) (node (lf 46732801122309) (lf 55530505183301) (lf 3252619) (lf 100062403854390)) (node (lf 12819112095) (lf 131956429430990) (lf 3178841) (lf 954868679756578880)) (node (lf 3288719399) (lf 140202833862875) (lf 119856096395354) (lf 1144050653250650188))) (node (node (node (lf 1269899) (lf 311332) (lf 1269899) (lf 1269899)) (lf 106115691405487) (lf 7583957040) (lf 1116991671688036404)) (node (lf 10805764245) (lf 48933703852103) (lf 3326223) (lf 1117015865104990262)) (node (lf 12953329821) (lf 14295802005) (lf 1026906486276390940) (lf 128649974612040)) (node (lf 1466419) (lf 15101272273) (lf 9150404801462079504412) (lf 9150666041026793046100))) (node (node (node (lf 647199) (lf 909820588183650346) (lf 647199) (lf 647199)) (lf 9371810785588751548590) (lf 135255098540210) (lf 1053965470187470900)) (node (lf 102815008792731) (lf 44535388872717) (lf 3178785) (lf 102259682246714)) (node (lf 10846928735012479320070) (lf 1777877) (lf 837769595577647158) (lf 15033221192)) (node (lf 12550824083) (lf 55531914428452) (lf 9150611967044938924060) (lf 136354475212902))) (node (node (lf 1543675923) (lf 4765294659) (lf 8121139288) (lf 864791188845625398)) (node (lf 88521223348365) (lf 14966989007) (lf 3309887) (lf 123157785395258)) (node (lf 8633913990596238000266) (lf 122610245066907) (lf 123158188351552) (lf 1144046255204073544)) (node (lf 135252682399922) (lf 58830449360938) (lf 9150449846254446313516) (lf 7674512144379207122956)))) (node (node (node (node (lf 2483200005) (lf 8781415873493153955862) (lf 2483200005) (lf 2483200005)) (lf 35738356244535) (lf 140203773485263) (lf 7822239241346715402292)) (node (lf 12147925139) (lf 97926681115943859833552900) (lf 3326211) (lf 8412670160794827784246)) (node (lf 14966579355) (lf 6107586579) (lf 3211615) (lf 9150566950839874437184)) (node (lf 4228243499) (lf 140202833862863) (lf 15033221131) (lf 123159530225748))) (node (node (node (lf 42334217805837) (lf 1071961172301299748) (lf 42334217805837) (lf 42334217805837)) (lf 106115691372703) (lf 974931) (lf 1053941275965358132)) (node (lf 14563942551) (lf 58829979623499) (lf 3277077) (lf 1080963973644075062)) (node (lf 1335331) (lf 14564253847) (lf 1144000076588236828) (lf 123159530078280)) (node (lf 3557187603) (lf 7181475939) (lf 1026906483658915868) (lf 1117015867520909402))) (node (node (node (lf 1695883) (lf 7674701312056231444522) (lf 1695883) (lf 1695883)) (lf 9371806279240076607646) (lf 8523800679) (lf 9150611980239078457396)) (node (lf 8043618172539944263818) (lf 5436465227) (lf 3211559) (lf 1026922976333332538)) (node (lf 58827831877675) (lf 16711950553) (lf 954863185889493046) (lf 139653010145352)) (node (lf 3557179412) (lf 65428391780423) (lf 1144000075715624988) (lf 1117024664016584816))) (node (node (lf 10134659219) (lf 13624713411) (lf 69826908110942) (lf 8412580088802280210486)) (node (lf 1302559) (lf 16040714443) (lf 3342661) (lf 1080966172667330618)) (node (lf 26941055131661) (lf 1843419) (lf 5100863499) (lf 1080980466318344268)) (node (lf 1531963) (lf 130857655943338) (lf 1116987273641558060) (lf 84671790792716)))) (node (node (node (node (lf 319495) (lf 909811792090529818) (lf 319495) (lf 319495)) (lf 69823350956063) (lf 1080995317913600174) (lf 9150404814656219037748)) (node (lf 14295670933) (lf 15302557893) (lf 3244301) (lf 9371900852629469298742)) (node (lf 35736342749213) (lf 1728659) (lf 3252619) (lf 9150639008433912496192)) (node (lf 12819226795) (lf 17114587343) (lf 1117021358502264839) (lf 1144037464882528340))) (node (node (node (lf 81000834017453136196747268) (lf 12751192102) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 105015911309487) (lf 679987) (lf 954862083894837300)) (node (lf 1777825) (lf 129207314800843) (lf 3211543) (lf 9371999931821271629878)) (node (lf 2886000675) (lf 1108004269683425430) (lf 1116987273641295879) (lf 1117009263874179144)) (node (lf 12282405043) (lf 15369789635) (lf 1026906483658948636) (lf 1117012562409209946))) (node (node (node (lf 113261375897738) (lf 111063425695806) (lf 113261375897738) (lf 113261375897738)) (lf 4362584096) (lf 2040055) (lf 9150639001836842729524)) (node (lf 18143888236565) (lf 5302214727) (lf 3195179) (lf 954865381221695546)) (node (lf 129204361732267) (lf 51683154083914) (lf 1144014370239397942) (lf 1117018059967332424)) (node (lf 12148162708) (lf 2040037) (lf 1008905284120641580) (lf 1117021358502264934))) (node (node (lf 10403111059) (lf 14161633475) (lf 140204310257855) (lf 100060658991158)) (node (lf 6375612447) (lf 1712209) (lf 3260743) (lf 9372062984415078187066)) (node (lf 24741830492172) (lf 1843357) (lf 136347495497739) (lf 1117012562409111628)) (node (lf 34088820293658) (lf 69826572574827) (lf 9150566939844758159404) (lf 7453250294686092181516))))))
set_option maxRecDepth 524288 in
private def p15656 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfca471c467015a0d3c19e48e188a211aa46fc43708d5237621a83ca91b70f041df800e91b3105402f48d7834e05f22cbc1a3083d161e2c3859691ab023407548d388c6121a2c3c02700560ddc1be858691a3058c1fa458d82c6082a2c3c58711961632101c1b30405233e0158029119b0edc1f748cb862a0d8a45fc19f041222fa457c02d00bd126e25e849a915b044c03f80d289b30dbc26c44e388c6121201cc03909c6049228dc1750276146a055c3c5015509ee13e827b089d229e07880429147104c241489b862a0d7a446c1bf03b921f62318393090d21b620b848290bf10341fb485d80ba0c2a0fcc3ad0269040e0fc81030191214e0e38210846308c402f4827823605da40dc26f0545203e207805e8003000442e41e78232079a271c49d09a10006000885282bb0bf40ae4177834621f2079c3bd07f100064138845027e063c079817702b6138c24b8063000203e4401c0e1024903ce41380f310050576240880e81e7057440d815d108a000442f817301e6010240dc0b11035217e07c818f027e228c0ad484f859e00ea41ec4c3092120c6176830a905b06cc0fe482381e6010a40fc275053520760dc81fe90331294453480f834610820aec001108a057440748138646024a407c06701f204fc0c6815b09c6125c40780df0249011e023824c8ff30bec43945238902094a290c24f049a118c023c1a309050006000804700c6200a023c001105a02ec023817301e20102023c0471089147e2318482808f04fc0c6815b09c213b402380b5101e206c03880a68a3b040403a80a68a370634456815a84ab12040d18254800300040aec175106100060008845027e00a40ae8519842a097a289c4ed014d1446126824f0346143623183930905004e031801302f614320fac315051a0c920f6c1ed088e07d20aec18d02b9143601288ae807b009401e4151803e0542052c0fb0149032601380c8829f007c0a7403f804a00fa0adc02902b5032e01380ca819b009c0664039804a00e215ec02b05790a8e01082a2854f008415342a580420a92053c01d014d02a600e80a8857700ac15d403b804a00ea246c51f0919140e28f8510896b147c25a44a58a421292278c4f10a3513de278851289d313c428644d589e213da24bc51d09a9122e291848a8013125c004449389260022248c4910011123624680088917122c004422983f2040c0cb822889cb007c28144df88be0d3226ec03111190b0e01982c2808b00b402242c580660b120b8c03102e105a6018816882d700c40b5416d806205b20b7c03102dd010e016804289b300bc43640d5805e0352069c02f01a5036601780d883cf068c45c40018002217a0aec4dd02b502ae1e1800e80032174055884510a60644014813f016a136400087f9103a05dc0ad84df0a4613a42664001827e0644401882d00c605dc070802903f2057427285190942079c0008038899b064426644d9904e04fc014819103f2057426c81e700e202c440744d981ba01040b984df0a4613a40c8882d099b019c12d81aa83cf00a408181f9099a0322055c85f09b2208c41e884f1032009c08181f900ea007c0cd813f03ce02aa26cc84510a60644465881303ce04fc014801f1136136428f84e102b605d440f48cb827e00a40c881f902ba138428f84d9003e0644465889a914701d400e88a28157057405584e0899b13340ae48c386360dd2266c8c3099913be28c84ee919721140f3881a91830094031817b002600e226dc0091182136a052c06f01492326058833e91670d74220403d916600f225bc51d096d048e12d81228a07065444d44af8a46140a163c033058d01462578050913b07ec22044a5894a01420a8c89d02a1228e45184e0894f002402884a70915231e28c84e48a0313c428048b3916601420acc02902b1231610c825c91871474271449989321432460c519092512b62568050910f06cc0eb44dd89ba221c0d548bf822a095a45ec1b9044207fa45dc315088122e6178805e916f0bf41d144c183660752247c52109b902ae24784c1015522b626f88ad03591276291849c916b135c29184de91671294290849a9163018c0bd81ac808300b4020449980a2126425744a98952014227ec51f09f912ae03a84aa915f00e40d5849d115b148c27448ab80660bac02f44ab89560142276c51f098112ae25584c30149125624a84ec897b148425e48a98a3a1332264c523099113e629084f8894f148c25348a7899e049206bc02f01ad229602884a91147123c26080a691431344259c5230965227e1db83e8913b136c02884950959036e01780da913704fc0a740db80fe036a273c1ab00a2139c29084a49133115c23c4897805e036a128c45108d9093e1288059049d0d361a68472912b02b40f94893837e077a448c31506c1223e22c847a911b067c0b4488b88b2086c0f4488980160a6a1a0c2790681221e29084e69103220419f488589fe130e28e84c2910707040ee48818222118c1d1487f80ae003a43ec2fd00bd21ee2218449067921e616b83068a2b148428a487788ba11ca188c3ad05de0c421a0c03305e60b0a19dc341088a0cea438c03304ee21c243ac2ed10e709d4154487185d60b0a1b2c2b706bd0b8e1c3836505c611da437c2b706c521b604180d488df1154237486b834e10ba434c1b9042e07f2433c3010f05) (q (ReplayFast.packedGroup 6 0x25d624183fb07d125ce2b9863492e3052c2b7496f829623d248ec14b0b4e11c4191891c86df0a4c46682d302f20dba4b6c3b9080a0fa24b5c1c7045a08320bfc03702fd25a61db853892cf14b435749658526258e046893692c3030c46a494585d625123d3c7ad0ae61e9a4afc24312bb11942434937926e0ca24adc27905e60b124acc27707a50096013802511a9255e231844e84a7067c08a825292ab0c74007495388b2086c23c4951818a080a499c08d110d0fbe49983ee8ea30d1c3a84753868e1d4a4a7c11300fe03524a6c59b08d9252e18a83289293003c0e78947863e113a4a2c2f708650c9e0468326928702342964941887a075a49fc5db011a1eba49ec401113124ee04681da92730c9c49bc43f03ad00e603080388d6f115c35b484f851e14920bbc02d02ed033608280cc8a270194427407580ea144a20ec117083920f608b883c84ab046c12a41f9822207e249ac1c10415020e08b808289b3045c26c493388760d8a014c0270052080a498c2fd0342017a497c3b907dd24b611c8556853b002c14e41f3889a07ca284c5090613109c184492b85fa046c24083a286df0a4c48e408381060dba0a7c1390336053a20ec2f506e20e8a20dc41b00ba1072491c1630305223e0d8844090ff03b402144d789ae053a41ec37101a9200607d8800904b056446389229003019c45247f781f61fc603780a68f7b042405344f190e20de414d4261834e0982265c4b509950ebe1d7830a860f1264183405180a213c41c446f782ae21a235bc40107b1174e200821b11310e2e26384f10715169e0a581da8b3710e40eb457388a611b2001c4ff09fa130c2548003014d110e2248443067d054609c81508ae309cc15d43d182960f422b1c1b101d5158622b840108ed063e10d888e82a3063c0a8455f838e0832137c26f055a0a8a2aec87f0551156e17d82a88ab309dc161455788ca12121b7c36f112d03361ad80cc8aab0dc41a0455188a6115443e85510dee090c35b455188a615441bf85d28aa321f422983770f7a085421c85608a9f0c642a3c467089d15161db83ca8a8710dc193453d88ca08e4243452b851e0f2a294c3cd086a11b2293c10f122114961da83ca86a300dc16a41b9838a026c0f0415587fa0ee41f440f58436097a045c839108a0f9c42640018002022c2b480a30a9d022e00080230ac50006045802301160dfc00085410a6a00b40178585006e0ddc2ca80c50fed03ae22d83b9088102960dc8221124d022e000845f0b3502261da844080470d4447c40018002149c07a80a30a52156c1be852b0aae14940168023006200bc06288cb0aaa00dc15a87f50fe203ac07481550116022441e80a48a7704cc135453985260f2a07ac37f0ab606e4016802f025e03d4042809d03ae151a29bc11d0181149e29c85430a4e14f429b80c50a75150e1bf853c8a6f06e445e81ff0a8614c610a887c8a5b06c40eb452b86ee15621aec14b0981095e15b83e8816f02340eb40b3856e0fba000c257000202cc05b835d08be14d40dc81ff018a1654019802f063620ac1ba85a7070a223a1aec45f0ab9095e00080b703d6117c2ae82170ae1093617f842883d7085413240018002085413280b7000208540f5887d0a5507ae0f5855f043215420f5c217044215ca051c45508d9000605980b7014614a422a81b9005a00c40f58001030a149a000c5290372015c02a8033006200bc493853107f20fdc0ff83b308421104000882b06ba14b20f5c033006202bc29389270a620fdc41283fb08f214da057c02d00620612051c24d014602bc13540a380a6015405b824d1002095c2a2882b014607fc06281eb0ab120ae019802f06360e6c1ba453b8a760ddc29e4825806600c442f4801900202bc1334801805a00bc400456f876e0f32126c0b300aa014c126856f0a521544016802f04be047441588248adf02dc05181b903d515160d781b90366077c2a241eb88aa07aa2b5c1b90ac303140ff40b3816e028c059856100a602dc02a802d005e0934097837f01ea021404e855b0a8e06e40eb45618ac204bc133456186fe15bc2ad84550372085c0f5452b8ade085c2ad40b3816602dc295811d025e23e42ae8571042e097a295c0b3005a00bc07a8085013a23e4443854c816f1584295837f0ac502ce016802f016602dc07a45618ac215ac135480d862a0c922b5c5610266158a22fc45f06aa11ca2b0c5610a9e014c02a824d125603742b0854f00a60154126802d005e02bc09a887d0ad6086c400c8251002038c406492b805a24b4495882b90020384415492d805e2094495c2170436158c43e856a9253101444c492782ae07f20a0c1410286113a492c44f02860842491c029031a12b2490c10f00bd247e200876c923b0edc1e7491b9222017c01782109233069c12e491785f6120a48ac17502b1146e1f3851a92270c541b248138032204a488c031033e017a25bc4b70125229600e88a48a27040428984cb0191243e09d817902b123ee17988fa921b082426e490b87d6242610a81530415241e1168905838e082a481c3b50799240604e81de91ff01e406948fd87fe11e247dc279055123e622f847291ef09dc14d48f583620752479c44b07a523c605688ef88ce0d0a0f8c46703e123b618c833091d706c410d81ea91d3119c05681f091cf058c10848e5877a) (ReplayFast.packedGroup 6 0x84233cc71d0d96088433c441f8836107c17e848693d706840b849e98b3a15040a5854c89d7125c27549e7828205a24f2c35901a913760a084dc93c7016c18644d18992134226ac4d5094508ee099839304760ec24f0c09f03c50c1616b830493bf0bd416149dd889a111c19e49458712032c2648516881f251420783f289cf04a411b826283d707ac49e42db80d60b6c27349db84e2006c24849d982121fc24ebc2e504dd236616c826e91730b7c13982a2907b01c407c80ca828705b40b4814307e51aee03f883c87530ea44924645877a0fd228cc40d07e912ae16b84aa89b7052c4814473836607fa11ec9c1029f054c0c141398272136c0a74177823605da001c01d000508ee43e850d047a08ec45c445d88ba11cc218850c88e71aec22e82ff0c8a10a222ec5190a190d5e22e835708e5146643e851909020d4c1d8467b890a06841b7820f01020352209c41311b11466099811d0cf6146443e49d5847a08ec02f47518ea21e624a3c1cb128d274e22681f086170bac18546958d2a1aba4cac9950e451e16233878492db0adc4b649d182ea09724e5c0331395273e08d820c939b08640ff4513802a144a4e5c277001d272636a83470dc9271e0cf8170931b26342f0427f84fe0b0a4d5c21503e1108e0d18422933b0be4154497b92f61842475c45911d5265637f82170d89264e1a2833a923b086412f4547837e151a336c66d1239199e10c86668abb09d42ae498d8c46055c32f497b8fce055c37f494788ce251a4acc3f9082205a20e2c1c3038a003a0e5c1c90396003a492c2ef0615247636682210cf906e60dc81e10386003a18fc467063e072c22748bb8fb222ec3cf4901815a25ec19d831d055107b605681ec813b02740f147058e321c4c1a3870491770d1c3ab466d8436086433641fd843207f203dc07b00fa113a44ac21912791f56180842e891f123c267423186f6058c1de83f907ea0bdc4ac82c2845f08bc1184529829614a23e6c37f01911b0e22884550d850c1e21383068d4f26d4235469b848621f2322c3fb0a19181e14986068c3708cc43e460785221cca301c2930c05105612284150909180e148872686df09144d5820a85a7028c35340c987020b4c064845f0f960dbc12887cc8bfb0ee41f542d38bfa0704169864f0c06071c4ca42d38702181c16983b70bfa071c0e081af0c3618ec22a837b1176191232ac12f04d517f61c085fd05a60dbc12887d48bfb17f4303c2d306de09443cf891d0c0d17f62fe825107020dbc48086548bfb0e04169c0c908be1f2c22f8924806b00d416945e988ce22522efc9710f590dbe1b780c90bbe028c0f786a68bbf0dbc064845f0f950dbe34d836f06f6237c4c686030bbe17f41db831503de17a422a888e931b237c34d836f06f6118c4e389930c9e25bc4c64993876e24743228315132626724e3c8df0486271c4ca864e938f0dbc34d88df048624744cec0a30c35264e4ce899b0186054c1b089c707d524963ce837b08be24921b7c69b11be0dec22f836f0bc218342ff83b7062a07bc2f5888f08b6182a1b7c45f0d36237c4c989c906de25c431c49c98cbe25bc0f786bc9327117c1bd88df03de264c32449c5873e120a4c5c56f085605d44e0469b8192271446f81ef1316028c34d498b8146262c30b49c7870a0fec2444825831a20924e2c45f0bf61eb446f89710c8524963e987b70c0a0dbc3c1473185260a44398436f856e0dba2cdc59b08f505ae492816a9387052c1e6c1d5087a0f324e0c3b707d526fe15b889e9373052c0ea43a3867a0cfc17c83a29323085449a40c991be03224c6c1ef0d5525d618e895691bf07044804785863a113a30cc2eb058d184e0d3842c8af30ffc4a940c987be0dec0644563870a25d2237c13b091a13840ac40c981920e044db846f0c7218bc32181f50c9111be06483810f0a26dc2b1857908de18622bcc57903ea11bc309457988de18522b1c0c907021e144db846f0c2d03263c281f701ba0e04064898c87770a3446f83248193158c4c883470ea21a5439487430be215e42bd82b70362115418a88cb03ae07541b2844100e2023c0a38105077603224c6c381131a1e72064c0c9115212424c8c46f0d161a040fa86a08f0b1e141c08991133a030c3c189b90f6e21bc3e949918f061edc3e982b7132126ee18a886e801b003414d47858f0a07be1218465038e07ba1f7c2b707dd1e163c2838113751e1612887570f721e141a3880c8f0b1e141468756937b115422986988ac71abc3e789b90ac61f4a4ddc2510f3d26e63db83150f3926de3298627068e18ea34ac695068e1a024dac45108aa114c35c49b387820f4a4d8c3b907fa0faa4d7c31912ad26b60e681cf001d26ae0d084849143024c4508124935308cc24349a7839a0f0422744ab803a12aa485c3b9080a242c44c49a5880210a24d1c1750855268621e81d4933f0ffc1f4843508f126760e382430419266e0e38243041526662008997834e10aa35fc45108aa1afa4cac14b11ea1aaa4c9c5ff12de1a920b5c211041a067c0b549918fb225b43e7498f843609724c6c0a30d29262e34b89710bcd19ce05186729313071c1094987839e082a4c2c1af0415260e149832893031a742b986988c3b114c30e437386e6113a4bfc14b127525f618d897b88ce02b419e4979811a25324bbc1a10415))) (q (q (ReplayFast.packedGroup 6 0x15cc3a745198a320f840de4519837a022428c8581082514661bf85190aa625e42b9862a8aa715cc2dc45198a3206f2209c87d0a1a091c2094519811210560e08463100621f420a8247123506f60de845f0dad06f622f81bc848b0f0c4ba41bd837a1d34044875508e2146405189b70d2a090c3be41bd8a1a0fec044887d048e09141bb81bd0e0e15b43808703137e1c2429cc41700bd06f61a981bd0a721d7c30385250ecd14e643e821501120e4c4af85b70a7215cc3b245398a1a0fec1c9895f10fa028c21489970cfe154c2f182ff0a7208f41d883b308ba065440845b78eba16dc34189190be6250c4118628837b0dfc3aa837f0e9a022423888df0379135605588d08113117c36780890eaa028c238834509aa1a52367c3770111180e0b889eb033e12122bbc14b03b115d619181d68a330f64222c8dd08d90f664a6832308e107ee1c28640837b26dc4a6846d064623720a1c19f0286111426e408981120f8450a41bb90be252428c4089942a180c39287270d9e1ccc18a872b0aee15d439683b508a61b44397856f0a8a02244e881fb00360a2c0de81bb07f600241b183d90a0222e2368c40d13a1180e50a86d10e8a1cd43018749081a1d0a368c6d10da61b5c14989690ec51b4e36986d78e7e15cc39d46d38da2285420682930a4a14343a746d18da2285439c875f062a1b4c3ad82b710de1d6422983b9113a24ba369c40d0a1a1d32368ca150dae1b6c36986d1052621b436c82b7101a286c44f486d8da61b44206886d10191d8e292876283f70edc4e8844107f607ec4e047498a8a1d2250dc3fb10d91d0e28687429433031401b87f290db14344e44445888a09fc1b6886c942f04640234a1588be0f8a4e8c50d0e51269e1a2880c84ab112c0e3825507e9181e39f86070ebd25261e189de928f054c0be493186aa21da19ec39b067921a6099826685470b6415146c9842e2744434416782ce08421fcc9d504c906861f983f90342279a230c19f0d910d36230834c8fd7269c4a4404f809e2754271412b86a604aa3a9c7530f351e1601b87ea86db0db417a827e8a130b7428443318f0a251a04cc09906610c2616e8308832b228c17b88d0827f04fc0ca815a82c30f140b083f4830b058c0c24207806224c2040c115040e020243dc2c907d106ae0d5887a8be30d1c2f847e386360cf23f0c7e10fc50e3e232838f090d282e03188a4940b0a442924a01822e035a21dc471068a10ea36ec6670db922f606288bc87ef0acc1fb44438e8e11b20d5c99d0885049e03381ab09d6049a4ffc4391399207610b881c8cef037c48e46698cd219da4f7c40d1415265610c84728d93111c22686c8922f0e7c48b40998132003a32fc0f90cbd000e03480028ae30b7c2b846f585b21bd24bec34f13dd20f606f883c81df03bc021480388c627fa06dc11301b5142603385088cf7091433d465f80c2200a327c1151221191e1a08377106107ce22281f2887711b421a84390796075c14180850661100e23584350a5506960d2840308550c96192843b079507d632781f50046197a320c0c506c118de17888108c5b0d4c19d41f58c5a0df41bb86410c6e191c1a381f481cf023407347e192fa1f8420287e492fb0ffc20087de8fc71f8c3f483fd0fcd208e0f18823031110861fc83f3034210820a2c167028925561da8538924308b43bbc1c711d11cf610a881c89ab0e6c4be429591ba11ea00ac015052a135401d47318e621cf41478776874303ec092404f93aa0e84209404b8692143c28184f909a60a8c027804b024923ce17282a311af28141a44047808e121a386c21704421c321c4c2e10711203e0ab89b080fb01f44aa47b5846a07b20dcc1b911e60782041c20901051ece206848488231044407477d837e23a23a3c58f08a61eca2c7c7470a1a163c3a3c45108a61f02126c24d0761163e1fd84530f66163c3da874708520c043be458f88a61154351887d0496163c50047b58aa21ed20dcc299065e06e2451c16307f120460d18920800b019c002401381ca004a3ffc41b08420bdc1fc4005832612a2001c2d901f60abc00180050ffd000e15780fb00051fbe1de83d284fb21cc2ad83e304fa0f4a38dc4fd11711be616b83028007000c15146f58556206a364c14102e11ae613d82a8854b0b9c15246798cf21be410b86b88cef1ad438d82170de919a6334867704421b22334c21b043219a2335c67904360864335466d8cda26523f6c7150b6a023431245078a0e204416687ee8a0f0b3c16487ec87cf0e5c451430585920c141f38507095e0af2182c2c9060900f6166803c8fff22940018367800e0a8a095c12b0761034e08b836701ad020604080d28ccf086c33342578772095a3fac03702ae235a2b2c157006600b4018802f006e1ffc3fa82b7018a1592509c23910f9284621083f690a700c40178852941f00cc01883f8941b00c401980f294170e6c28f4a09836e021c0eb4a078c860a4c31c40a980de02a2502c4f90a1d280e08387f09403104c28649ff873e228a4fec5cb011a1e724fdc459044211e24fcc23304c927de0a7882c93eb053c43449f3847209924a3c947001d0e8623183a1090d273e08b89ce93e306d40eb401384b6064400949ef863227b623380ad067d228603780fb1141238e1bb837f01a91c7618c88e28d970ffc1f5437386e6) (ReplayFast.packedGroup 6 0x70c044852b0f05026e1df83c10136224a0dcc379065a01f42f381b902f305e40e141b9865a115404f81b880fb278403e893107c501f623187ef00fa078a095c5e7072604ac2068597048b19e42bf412b825606fc122867107260aa42bf412b90fa179c28889e3025505be141832b0f5a1ea40b789b10f5d0fbe30b878c83871e1c3ed86f30b9e1eec0e180c507dd070e0e187da88ab168429a85690a8216142b2859482f302240bc852b109e0edc3ef440d8b2e21f41c9805b0a410cb604e867b0659100e20b83f2865b2234441840d0bce014c1de87ef141a014423181e300fa16dc196895680fb0ef4506800d111201f4201442187260d4c480440d911a103220ac2fd08411036182837d02320f9e22a846c8233028c236843508a626f41e582930d1d011e1cd8463023218740234143881a118c4f7814309050b06206850c853f054c1f5424f806e05f20eec8fb0ff20fca0e1c6f302ae18220bcc6e30e221a442fb86f70f1505be3d684150dd1014604e888300a104862b987d080a319ec02840a587ce11743d1405182de0f841ee80a50bce04841be837700a2179423583470d4d04862f380a500820df40908051053e093c2d883e70a4a20143c4860b006e17520b7c5e7049e010416083df03c6077404b844d088e112c0e1840300a605bc336841b0fc2202442c883712f605e444c860a88d71b9c2e187a50f2222f434b42c1814a008c1f14121890a19a433385f2814b117c34181dd0386112c22381af089a078c2f389e1049e02941ee8051024219b4160816f0cfe0a7c020845d10662014431868910a9117614682910f0d0b0633a82c1068223221f3c28f05221de2090c9b50cd611aa052c68303ba070c2258447089a078c04b808513c2179c12783e70cda117420180a502de1a34342877102421b6a22ec5e70cda093c028845d014a05bc346c3130082219c41a8865100e215c344c1790be111762f380510cda093c160829f062601042f2845d106a219440388610be205ec217873087cf179c029840300a219ac1f342c1834200cc16081c48cff19fc2fd4683817a078a2a1c8670ea9100e3f789cb03410f9e1f3846b11c2150c3d243e788060f9c470877a8cff1eb449386e88ccf0ed41e5884f0522199c34482170e1d19de42787828ceb25641f9467188c6105c4e243f582d20fd2310ca0f0661185e14987ae8bcb17943ee40a58c1e1f9437e86c1014a1fa230ac29907a509ee13d833e8bcf078c05d826a8bcb173c3dd86f3117a1aca2f1c2c90e5116e645f88c28b1f23ec2ad88e48aa7156421044e38fde272c079445d90ce1f5a1fac7ff07e910560ab85fa88270c04146835087cf0a44192433d88ce0d4c05685528397072c2a740ef932a19dc443405381de014c051845d09c503be05186ab00a7028c0298305067a03bc23685e3082616e2077c0a300a60f9c1828353067a11b42dc80ef0bc5104e21a850d06ee0fec2c783e9056e104c20a43e781460cf418285e507ce11b4286843508a60ddc1fd83e90d1e0adc35145e586fe0c122f1c47104a21a7c1a386868b6326d4236405387ba014a20ac671056e19d2209c9970bc9014e2d8833d060a028c23684350bc6014c28683770b720fec2c784150a1a0fec209889f13160adc2f245e384a2178c34f45b181460c1419e85b087cf0944236843907cd16c62d885e708da10d42f1850d06ee0fec2c783e9056e1a3430a89710bc9178e12886170d6a0a4c34945b186fe0944236843508720f9c286837707f6163c209841587d20adc34644138a1a0fec11e43e78b62188405b869e867b0df4182c0a303c311b422986a882330c6c231833c80a70784029811883c3118c1c98415008d046623183e710fa0e4c1a984130a42046435c85e281df14341c9887d07f610a417f818903060ec418280ef03c111be467889f119a0664237467b8086062230bc2510a8a1ad22f3c6170d2e14a42f3439581121d02184c06b061104ae1ca812a8cf3118c48b446181121d82182c20508c104e616b8304803f007c09c427d85f609f202cc0590cf504160828944871303fc1c4466f8056276a11dc353047517c630285f10bf104661a9887d0726144408c89dc8cd7028c34a466785220a3c36f462d81461ab2315c1a71189138e35f846c873f138c1cf89d48b2f21f42cb850c8c3b0464243445588aa114c35845f38cd619e20efc4550c390456040811511fe077a0e2c1c503b9178e08d811906750eee1a383ba8b73154436145b78532070c04d45818c8a03cc20b82c28aff02b43164399838e242a187c05d061d092e1de831e83570efc0d5424988ca092c1cc42418492017a11fc23f0482017a2b6c11b00bd026e04d800e8a3308b41334237846e017a110c37f0ea904863b580a50be9014628c80510ea903d605b873e80a3146404487710e161b6c342857d0afe0dfc2dd822108b222f407a825d13f611ec08f812103260ba40284553871a1f8a28cc2510112028c3434485890a19bc242870d0d8d121636e82170cce1a1a0a1c40d02861eca21dc37d0ea9050e0a181ba883f107c24241bd863210ea044c51910ee06f43aa85530a3206f40448319087611b421a83cb050623b404f86268aa706f43a64519869e02221ccc399090d06f61be8088809f200c0274089811227e40de83e10dae06f41f085190eaa)) (q (ReplayFast.packedGroup 6 0xa058c1690ea9000e042800311f2212402389b703ae14b40d785e90d29000e1988847069e2124001884301622054112801d017620a403480fb0af60a84420822704f2178c42242a18662211c1a788490006210c0588815044a02ec414857b01f601a400e8275044f156c41d884d06120b740c98498844b0ac41978840800702c418c834f10920cc442382af0542205419f846708c602ec414809f0006189c3ab8681044e06c41124331865e2104185884504e220c4492834f1096210c1908849065b0ab447942cf81e220a200ac2cf0029028602380a086570ce440a431f89fa1bd2189c42510f10c1e104883885cb0cd440a4299927e198212dc25b0f9d0a0615b899e84b7096c3b3837f0baa011c32d808d06ee1efc3c4828d1295096e1be87a8814b054c052836284ab25041f5424d8b5e023434e424b808e07d2124c37113bd0916177856c82db09141ee816c848b0ef449083dd0f6a27cc0bc83f4820b01c41ad81048483077c2f0423b831208e61c08042845b08b43b7808908be00a43b6422d88be09443b6422588b207a2111c91f0ecd0816236825108a61da20f9c02100560b7c25441ed87fa08f20f1c14b008e187a0eec3df011105c625e84f905ca0d9c3de416d88ce27cc0c180ad02f21ed4490805d02e20ef412587ef03ba0a6c4e5831d02da0d0a0f0c5d9011a1eb20efc5fb011a16a2055c0d10155072e06286488393031423941c5938e07b20dfc1c70b1906f62a187d68357071c121858c82f307242f44145838e05120b6c41507e5048605781c280a7014c01481690f02011c014816900a618cc2df894d011a0df43b94053808e05a4014805308da114c3e4405386fa014c0b480290379014e0bc812100a605a401481bf04a211b421a81c512f206ac0b687a0838b10d4090805302d200a42e6816d0ba106fe31e83bb0c5105e6014816902f206f60de864b129a02343ca41bd805205a42e44179805205a41a983e704a205e40d5850d0726105c48041798a5e05e42e841ab84a21e944bc865882f3092423281410906155c1cb824082d3011c0b481ab02f206f431841ab86fa05e60238169088a05e44b9894d011a15cc3ba41798b560f642de4169808e05a20b6c43708ca0ddc3a382b70ac60d920b4c16d088a2534141808502d205e42384169888a09440b4416d82da11b41be84530c9905e61a288ec82db1114236845302d904660d5811902f106ae051844505260a0c0d5894d010a15cc0a186988357011c0d5411986fa0462090c12113e600a41f3867b037d070e33883f8837f14ec0df85290ae618020dfc53b008e06e62b9864c8243094429d81208357077c2364169878e05a209cc27102710686102825482df054c1fb416d8c6a0a4c31f416985260a3c1ca405183260c1a014c029070201442388345015a06ac1e9831f001a07cc0b4415788ca071c121855712ee107a014c02900a201761a7805c81330c641a78098805319ec0b681570052011c02883dd02de11a40568471068a26dc3a987050be2253413080850a6d05be2cb8393048905b6023846d08a2114c2eb865d12f21eaa0abc1570fde0ef402881dd07ba119c05685e9089a071c47784dd02ba19120abc1ed00a101f61de8a0d066100a602889f30051017638e897d015a26740d58614805300a402884e706fa05ba014c029030601f4028805d04c900a603e847100a20794023846912420f7420d853b0ea226dc45d85f113921d4c18980ad0f6a06cc0ab83ff02da249c101885b102e0fb442880290446089403584aa80f701ec050416f86f205ba0cfc2fd086505be18c834f08ce02b41d1405d846a08b402e41698aba27b203ec07d077a1fbc02881dd08e20d1405689ed13260c6c4e9836d1256239203ec07d077a1fbc50680510532072a03ec37f0cf601f2096c92d0492050203ec3bd0fde01441ee8889025a01f411c838f02d101f6006837700f904b64b58519025a238a028c0a303c20dfc028405d82e200344d940518cf60144234847102de19aa000c61b000208ea028c3dd00a20df4316405180a20df41bc805d02f3028c345405d80ba05e415b815501461aa20bcc0a30d41017605186aa80a311a40b7805d0cd6011c0bc83bd0fde0174006888902de0e0c3538463073601444d481d080bb0de43f782990b620c641de8a0d08c626bc3f5805c82df14ec0bc4129825205ba093c19104b6049a0bcc67b07ba16c40bc85b100a6067c3f78a0d053226b41bc805d889a111c1de81a10b020b0c02e89e6833f16c40cf817988e211a43358053141a05e42a8846c82f30d14286887d072619c41fd8811049905a63f7800d111205e420c816909c5067e02983bd135d05e632288e502d201742ac416f941a050209fc4e5116a04fa0a1c34f11d9050620c853882570504301411582a6029615980f2813b067c0c1409b8f3a0a4c3c140518636255a023c09d1106011c4468050812f0294303407d87ea01742a940478cf6118c2f380471006050c03e839b0636121c08a88c312b60b1414083430a8e285a03ec88d0bce0cb402383e102860f740bc404792620f8c446809b0bce01f40f18097105604ac023409783c60cb403e809b08aa025c46d812b038a0f4c18e846304ea2322095c09711b60214196834502de0f4a04dc32d00fa0de422a812b037206fc2a783b30136) (ReplayFast.packedGroup 6 0x12400980ff001e2114001880b008a210c00a81f309da012a022c0390092003c42280031016004c170802b066e205403780928073003c42280391082004c001880b10920c8c0388821005e01e41ac80450226253c1c080a7055a210c176805f10ba212401c8841001e2114001880b002601c4410804502260132053c37f0e6d01e642480a70a1e000c405800f108a004c01c884105c20c8c13883890692145c15684af10860aec1668078814f003c42280130a2a0e2203cc2dd106101c603880df06b6204c265883c80db02e442440499076003c4228191031a064c41f883900f2213201cc06d102a000c40587f709da134c01c80a700920e82053c01300da2054001880b00de003c42282e10056024e400883a80ff00bc0c5805f05e221340ce8199060e20fa036c039001e211400982e10006202c0368105104101b6017806d10ea210a036c0130072003c42282e101fe00ac010882f1076019c0368819107e064c0f3884c809702e418440398006202c06e80e50179004e4258013001e211401c82df0096210a022c0030a6d00e601c883f002a01fc0228191107501fe4258021108600741954045807220fc07e800f108a00ac25684a5092a133c03f87fd008a03740208173099a20ea022c0fd001e211401584a5099e011203fc0fd0006202c07280448097047400180c0808b02ec41d4039909600e408d82ef122220e4417883b008a2134218815c808b019c00788450a3610941864039823a004c00387fd1096211c0348039008a210c0168827109a003c422883b0e361422022c02d104e213408d800f108a0be448888391076109c09c8873108100e64248003055e030442140139096003c422802b0006202c199884305be00e400387fd002602e441d882f102a01bc036883f02ee21340c9880080730ea442540078006202c0728006802703ec172400f801e1ff402288290006202c072804b000d003e0258847008a20a40098841001e000c405803906660cd4421881505b20aac40d88850fed00e602288290096211c034884b01fe00e4032c065024900e601c84ce80970a840074045817e003a01cc0131082003c27c84bd0dea210c199833f1095004e198800f8026210401c87fd00860374167800310162124007882100e2204c25a8092802700e419787fc801f00e43fe8065008a211c424800f10960bd41b885591082000c4058013102a01bc40984b109f223641a08842802700e43fe8849008a211c007884b0d7603b4414837105ea156442082b10006202c19189df0aaa09b40258842801f011442380390ffa212415980031016036c07180ed105203fc0538069024a134c26784ed0a06276440a811300fe0d0c009803300be003c16240e3807202f206dc0390ffa019606e8042808b0dac032400f87ca062c022800f02e6057c09b81611072056c2478126814f000c405826d04ee09e4420884306460ab4025406580721ff4032884b05d62124001880b0ab20d041618841108609b4191832c80cb00cc1b881170492186400583c3112e011446883a5028222da01cc8490006202c0088065105201840728039000e212c053882106e2045c43888ab10820c8c06d88a11029036e1b882eb0d76036c163816506fe10740dd830e814f01944148003101603940038093096a089a049c4d30449019647d88491086024c4208123108e0abc03240939086212405a88150006202c1568093014e0194425826f06220b9c218884c814f0c8c46b409393b222144eb406590862124001880b108e001c06e80e3104202d440a8093014e019442540a786e20bd426c88808127000c4058065074e212a032c2d9021205c4053850f04a20d2a026c07f11c500e6001880b1092018407f80e5000e049409184d3108213f44eb864710850056033883a802713e442282f305ee210c42682a507ae11b41a54007905e000c405800700e22084017806f102a211c0328011107602d40bd88c11052128401c8013092a013407f883f035a212c4138338800f211c00a8849063e0d0c001880b0022001c04984bb09ee0d22003c31f000e0c8447b4343855e23ec421431f802a2124003884700ca000c4058011108a0b2c01d84a309d20c7c157884310f21fe441d8339884e213218fc0031016004442388450596019401d84a309d21be200ac007108e000c40580bf105202e440a834300ca00441a74007908e210400382ab0562210c1a28848800f211c42080031016001c4248015068a210a00ac513063e127a003c513093e12d403283231026001c00a40c1867203021a7c2cb0fee126c01d43458006202c0088333066e212c40a833f00de12fc24e84b30a26024c4208321103d0d0e1988844867f000c405833700ed0cc61a788f6865f010c1c088f686131fdc40a42dd8ffa0dfc02142a185d60eba113c0031016037c03888491026048c4204225907603e40338124824f068c41d80bb107d048e13b84f08177019c09140a780de0e2c3de40a1816a205203cc031104e212c001880b0c6e0bc4414864f00ce03fc41080df06b60494268883c80ef276440a406d8006202c00981270ffa05cc02240038006089403680bc80070894001837d014101b603b881500f22084080806d014e13b4269865f017620a2112c37f000505a62128431107621340c988b0817b010c3fe4003817a)))) (q (q (ReplayFast.packedGroup 6 0x1c5206dc67308be1c52029c05301c6036c28683930afe0bec21040db8052011c2368453087210d4238864d0f92036c00840e388da114c23882510f560d1c3b440db8aea0f2a05dc01110fa085405d8715008e190c48c87af07ba0b042ef87a2817705cc000801080b702ec26b4025804a016a002c0250009007e012801e81ab009425340cb804a0b6a060c02502a102fe0128800817b00942484009804a002205dc025091502e60128492816b009424640b184ba1c2a052c0c5014a080a054c1531362096a053c37f0f6d022604a81dd0e9600a404440a1816e1e4a04cc14b1206096a04ac0950ae61f0204ac7c700461ee202bc283129500ae365890911f9009e31c85ad006e1782012c02508da114c2c3402588be00942c98599004e00ac46580568127239c0b181cf041e091c01d4071832a08ba02bc37d0b150096012837b0a65009601280470a95009601283790b15015611a8236806701c40264031806200cc02a80571421017e02f862e8123259c026408b8a5a1922041c38106fa022c04180538702014a045c0b100a1020e12d86770f9501fe111877080f3002c14e809880ef072c3114075808e004a038c887007d01be260803e80db063409d891480b7086c4c7825f0352016a035c3c50289004e009866080d30c7413d400194260002031c3d503d1017e02f805100c60f7c03481c700521dc43b5890b04b501a603183df12420f74491822d00521dc438585f50446265a031c3df00c6081436d806506fe16ea032c1b306fa03d2031c75504a21d5a02fc0510d0e0f7c128868480a301443a6405b8362254c0c788f511160ba407f815080a30144011875e80a30944230404d8372117c329404b87020042022c14b034e06040ed80e504c100fe02286f107be00fa024c05b05510116014803e80872814008403f8dda1bbc370884f0da900ee0a084d4802b00542f540398bc217ec12089368043011c317401d83ea10143324019849a187a00ac1e30d65004e328825108da154433140118032004c38983e1002221dc05f826a80271e5c00c80470c76096400e879b0026005200ec3e100331e7423684530f2d00561ef879480271c4c1e6814b0bf215cc3ce80130dca248c0f6879880272254498879e80231e7c3cd81eb0f2d003e1bf8052800f0e7c28f4003802200540038829016a2054001880b00de003c4228013108e0b5c01587f9109a20bc41d819300d6109c452851b0212041c41c884b107e0be429340158006202c420800f108a004c42382c9002a212419182b10e4a005400188ec802b001c05f88288027001c41480bf002221d40038829014221244208007105220bc00988a70ff9004e001880b00de0074007884504e20064003882900560054249848b092a12fc0094015801e211413882cd0006202c191801900420a5c03780071052052404a84b1002a12e2010c0031016001c41484f509e6005624a84bd002727644258169062100460038829016a004c001880b102a003c4228843000e20a401c88b9002a12fc257849d0ae20d64010884b06b6208401d80dd002100ee0038829021a0424001880b00de003c42282df0056035c05f8849055e211c021807f1076282c3fe40219086003c422827305be20540098039054e005425f84af057a0ee41f2857106b21314277849d099222e400388290222008410388390076011401f883f0092208406a89871401012612c83fb0452116c1ed403f85fa1204211403b800e20a408882071072000c405806f01ba00ec4108103007e20fc098892a8077037400388290006202c008c0ed0ffa20ec0088063007500fe00388290222081c41c8003101601bc03a810303ee20fc0d185228043210c007884504e60b7c40a801300720a9c00a84bf095e0af41dc8571098a13bc45c8003101601bc010802b109a022c20383d7080a20bc00b848b027a00fc4598820808b001c4148111009500fe010800f108a00ac001880b00de09cc00b848b026e001c414811105be12bc15e83e50ae20d64022883f020e012401f804b826a07e41d58847055e212201fc0031016005c259849d000e20a406e80ed01221ff40a3803e8093096411581f7025e035a022c209138d0056007884510862054009827305be000c405806f0042001c414802b0fe202a43de851d140603dc0f2884b104220fc4178017002a0af4282848d026e04ec41c8527117e0824486839d01ae03c40c44015805e209c00783e5002900e6001880b00de003c422827305be13ec27f84af09860af405487bd0a3a280c1f281e51096208441f802f104e00560458083117e082423f812a802720540098847000e20a405f833b075a2492009c00f108a001c41482cb0ffa010c43f80dd1042004c035883a80270404001880b00de210c0038829001e211400984bf09da13240f980cb03160d6c4258111115e0bf402440138202000c3f8880a800f000c405801301fe0054423800700d21ff402180dd024a134c2768039008a01da01cc015000e1ff401c8841008609d41c0829a809321340c9883a808b00544238843008a0abc0364045801e211413984fd002a0a8c4234039802a001c3fe8013108e01a4007884505c203fc01582c900720ac41558849108602e440a883b003a0144426833f06aa131c274831304f900e603483030a16125c03240158072) (q (ReplayFast.packedGroup 6 0x8c19e810680cb0264002c10704960424095811303aa1e9c18a800500c6073406a821900ca059206ac11303aa068c48c81cf01830f744e180b080c7086c22c8062800b1e9c18a8109022607540958005039a086c22c804703ea018e44780c10362018c23c40619286092a01ec93d04b5001602381f5051e05940b9837f0f4e044c0ea8109038e0c5409581cb03d6045c0f080b712c610e400d8005042a087c10e820d0186232c46a80e705c6018401e4005816e10e44f88a0912c60c54193825d04be166c23c80670326047c1c3800501aa140c1428236851f0a3c1bf81ea851f0424095811303aa086406284730495003e00789fc8163003c05840cf801e033a014c00f0051038e00780e28177003c05d4027801e009a00cc00f00310246007809080ef003c03b4015801e005200ec00f003900e600780388483003c120424d801e0932146c00f0531096e007825a84ff003c4c641df801e077a0f0c00f03c109f6007893e84f7003c503409b801e026a0dec00f037909e600783ee812f003c04b4277801e1f8213ac00f0fd909ce00789e884df003c2c2426d801e153212cc00f0a91094e007853484a3003c29f4249801e168a123c00f0b4908de007834a846b003c366422f801e1c62116c00f0e4108ae00787788453003c3484227801e17da112c00f0c71088e00787108443003c3c6420b801e1e0a104c00f0b05081e00785c0840b003c2e541f9801e176a0f9c00f0b5107ae00785d883d3003c31241e7801e188a0f1c00f0c3d0776007864283ab003c38f41cf801e1f920e6c00f0d79072e007859e838b003c33e41c3801e17ea0ddc00f0c1d06e600786048353003c2f741a3801e18320cec00f0c2106660078540832b003c3eb4191801e1aba0c5c00f0e45060600787e882f7003c3c74177801e1bfa0b8c00f0fb105a600786c482cf003c3d84165801e1bea0b0c00f0dc5057e00785ec82bb003c37e4157801e1ba20a8c00f0ad1051e0078566828b003c3324141801e17aa09ec00f0d8104e600785b4826f003c2d94135801e1772098c00f0bc104ae00787e68253003c2d64127801e16ba091c00f0b89046e00787ae8233003c2c44117801e1eb449d85d88227003c29d87d2821b116423c821510d1042600787d302121a6c086405984860ddc2328059083d0426007804703ea04242ec86bd0222250c3d64111801e0df43e9410d801e1bec3e9837d001e011c0fa81090bb224cc3d6410986fe041e00787d2820b003c307860d07fe1842081c3d10be1022e00786650116004a080c20904a503fe1cd802281fb112447840fb889e0654451827f1146058c1b940f79186008a07ac179038903c621984e7082103b61bc8022817b12dc05e40bf851a0082058c0b101da1e8c05f80cf0b9d03b61be87ca81a3085447440bf86fe1f2a058c0470cad02a61bb8022814f23140ba81fc81330dec011408b87fe07d2011c45f001e008a044c9a1079d01fe147802080a7053c2fe4023814e008a014c40104b5008e02984430046171c04580290d4a06c405b807e805302a422180230f8a16442e3808b0052022423a877f01de282404c8793011a258c05b893b12ca27c4141801b050e10f421c87bb01721fbc46387c30fc21b2c43d88fd032e184c0ac409586020082044c0530886008c2e3808b01121bac499807e811302a4221802301121f143bf8301012a00a40ab81ab10d617fa011c02300a5022e0238443011502a6221804707c2192402983dd08860f843dd85c706fa1e4c04680a1126d01fe1be8792805300a4221807e81471f5401040a18522008204cc37d00a5017e02f80c08117117c324405388be014c35080a30f6d014e029845f0f6d01fe22f87168053117c014808b008e19242e3807f0dd606cc11d80a080ff248403f408b80fe248404587c50dd602641ee87ba813317fc023835d0c91022e045809500fe284c3db408b8bfe011c324807f01321eec0b687c304b6203c1cc86ea80ff00a422f877f0052117c3db845f0052171c03f808b0bfe0df43c984130041022e22f8029008e19242e3808b011a08ec3c9408b88be00a43528047011501fe014807f08be1eec22f877f08be096c427802080ff117c01483dd0f8901ce10c89f680cb08543bb405f88ae0ed444789530a5a086c475825f131e01cc2058409017d008622f802080a306fc0e3823f11ce02ac0ca4021801e014401040258ba60092028c051044216ea028c75500ca034411686db01e21a1407a85f500a206ac4cd80a90ed50146068807f0db603d42fa805112461daa028c0d101da1c2c36d805f00a21dc407a80f10d0a071c116857d1382227c0a9820b042a02c423e847904be06a41708439023e20940a481d480bf03c40e983c700bd03d6076870b01a208b4022875501e21a140e9869b00bd03c60d880b708761cfa076c5e70c5e08842dd843b0e7e023407688870db503b62f3862f124214b434240d18eaa0dfc3aa837d0e7e0f74023862f0b76033e04b8962812707340b3403b82c6061c016809301a2033c01d400f80a6003c18240e5809a20b401f400788be001c0148047038604842a6859d13d20f32071c6f30296188a003ca0d0252001a014c02900a6046429d82d280df01bc02640c192a6063c174821b0362097412f88f51116019c07f80c081b7036c008802300a6) (ReplayFast.packedGroup 6 0x11c1be83bd08c601ec0258487042a246400181f30386057c4a1895f0281012e001804101520df41c283a506be0acc47283fb132e089c0f981c303be141c4b1403d8152011c1be8003000e004c0f480e9006204c40138385034e05f408a835e8067011c1be80a9000600cc003812903d203a401881fa80670df40018033007a04e4260804b03e624644cb86c9042a0fec2ab8126809714c44fb403d81520df40628203014a054c0c18030806707e4499811a803f034c08784870102113a001c37f07020044031809906fe00ec025804700e200f401088911136031c15a822f009a0144019806f042e023c00f800280c70dfc01d803e807b0dfc01d803f01320dfc1c08071007a0dfc0258063043208ba038c37f0415018e088847a8097011c1bf8063009600ec01f822f04320134072825d13ee13040ba81b880c70e142318487042a011c010805186fe00ec117803f009a065448c89f70371012e1bf8170807b059c45d80bf101900ee049803b06fe012a01dc03b06fe08ba01dc0990702014401d8093007a0c54038813d00c601d2038c0bd00e100ee049803b00e2062c0c081a7014605ea049c3dd019100f601d81c701e6083410a80710192005c4b5803d12320604233809308920ef40b54093838e03cc106821504b624a400280930c4100f60c5803d045903ce06180990702014401d80c9025e248446582b301e604043bb412f802e1f32064c381008e0324028412d9206096a064c37f016201c4096804c817b266412d40ab808e07a2038c37f002e06e2028c37f0021012e01d8171032a04bc1338215007900ee04c89f9002e0dfc064803b0566008402583fb00a1012e12d804711ca012a029c1a909b607a2028c1950372265c117404b816206e426d804c80770dfc1c0801700620d7c1c284631352120c1fd81b9045e00844cb819480630c5405d81c2802f0dfc0188017070202c404d8544806300c401d800480630dfc04c8043032a05c400b80b1006200141ff89bf041500c600b80b1084a012c0b188e70062083c22581c1038e01c409f8076809700bc06180510416012c00280ab030a01c443f826280a3014c10580170162030c09f804b00a20012025c9bb0095014e0238076802f08c41ee8017013202f41c08171000a096c13b83b912da0a7c02940bd8132005c1ee8231000a096c13b82570179014e0bd845700a502f61dc817b08ae0fac0a9837d00a708ac0298315042a26142204053913205ea00bc09900a6257c118804707ba001403b809901ba096c1dc814f05720adc110820904520ff40d888f501d614b41f5813b062a0c5c00b80bc829f096c0a7892e80a70e0412d83dd070a08c40028053056e0554489811a80a708c400283dd04420ff4029825a827f05c4117805f032104ce0af803702c104b605083d0825705140468134823f004c04a8224823b0d440dc40fd81d207a407e8007023a047c009803d0289047e17f813102520f74058822500fe0d4208ec0e903d20df411281dd017e04cc08f40fd8a7a078c054812911a608cc2b581e681d3001c09880e900262464003813101d2004c0d3802702fa054c10a88d3028a086410d81e7120a078a074c007004e04a40108145023a03a412f80c3042a086410d80fd03cd0476003804d07ba02c40138225023a0df403f81dd05aa0bfc08fc3b1134e02a2073c52504b5001e094817300ee00740f3800703d2039c08f804d07ca02a4062825b103a078c232895d090608541fd81ff040204fc21e843907b5047e00e80f587260132073c129044a07d407a807703ce03144dd80e6800f03d4112807703ce04a4062811f06fa07744dd81f504da007409681e300ee079c003873d04d1047e11d811786b20e0a06bc35901ad03661ac80d880470dd40114113857e008a087c3690045042e1c6802281e30c6c011405983560162065c021083d01464298050815700bc055407784b60894026801d0042004c491800507fa0ddc12b8022803b032c0098043009a00740658013009e07a40a281e7043203c41fd837f02520df41bb81dd004601dc18a820102de0d8a00ec0f1003a096a078c0cb0026013c0f4814501e20134089837f03ce0864094847900ee27fa065c10f016210940658005011608f2065c145021e02c40b9825904b6115c1da8401134a0f6c2b08899019610aa073c23b03b9032e0cd810b01ce032a087c10f02270514491800504b60894078896d0045043e1ee810e8223115c12d410f8026051402681e70a7607a444a825a821309fc00283e5011617f412d41078ac2096a07ec55f03c503d601180f186ee0132073c2150432254c0f381bf03c50356048800f009902be0238144813b01cc09b4061844e25bc114402187c20f74010825b01620184427820a812f14b40a0406185820d5c00283dd016215bc002804706ee143401183fb00c226fc032c2250296089a030c50d07f60182021c23b008601561ee80b08087008402a804304b501561ee80b106fa060c0b180970a8a0012027c53b07ba02c4057826504d6043c02780650865013e04e805504ca195411d80af0616060c1c1804f0b71027613280af104e10cc04e824480ab0994057805501aa0bbc0cf40d5815e099402a8921030603d4078840f106203f2032c3fb0822018611e800582221e9c03281eb000a01840e64005800a))) (q (q (ReplayFast.packedGroup 6 0x118c0ab8315007e0dfc02b8051130602c2006c04700760ef43f78923005621cc00580f101fe2224006895711e2074201dc0b11246058412d80ed12aa055a015c1130805009e29681c48047010c00ac9230046005400280b103da096a011c0150162005c02380770016018a00ac0150033011c00e4015802a0c840118026802b005c4918005002a006401d813480330f744918005002a006402081c703ca023405b893b12c628244f8843d0872006c015818b048e096c13b815507b60694138805a808300ec0c04019802a248c002803b02cd0056491800503a60f7400a801880470f740e98923000a008c01dc1c71216096a013c16706fa05c2011c0151246001400580198236036c0b385791301005600b8007002a023429681d7027a01744918004802b01040fc4009807600241ee80b10042004401181d30016009c03080490032260400a829303b210f41e7404983a606c4024805f033a01ec2bb404983a606a413a8576804f14ec013402d8322003c2964027802206440048023001606c401381df13720152013c52d004500260048011027a002c011827d0a590046004802303a6002c00881df01820a32008c00b0046002400881c303e606ec1ee80ce802300440048023005a009c0058249023607e40c0897f0162071c23380ad06a607c412d8069047e08541c889290afe163c002402d832a009e1ee802680230024010869b0329002600881ef005a002400881c70046074c02480790046076c0048011038e008c0a5806b00fa02c203cc02d001200440e384250046074c002804904ee076c4d182548093002c13a80ad13562462016c9210021002600880090d3606e2004c00b0046077c0e1825103a60674024803903ae076c49c8283003610f40da81b70fde02c4145800904b614042b089d70d6d00460118011005a01e40a0819d004a06a203cc02d0046074c005807900f6024203cc023002201e405e81c480f3074c005802504ea14b2020c135024e009409c402d802200b40c880230016010401181b1002200b4102800b016e02ea016c425001621f410a801f028224640e240118106008c008861b0a5a0642008c0830046002c047802d012e01e400281db029602c43f782831296096c2008011021a260203cc08300f1025e0b38169062a252c0d8828303b2052c05887ef04b603ac002402d8046020c01680918a5a05a2016c0a9084a06f4016408f8106008c0058141033a06c422c8049011e02a40dc4049884a0414024408f83860c54220894b03b20a0c1e480878fde02c2042c22b011a081a041c0230016020629d800e80f704ac0b34079804601e402ec43d035e10e402e407983ae008a02ec1b1005605a2024c0050046002c0e181df04b6025c0f9825103ee02dc49b81db0bfa06d40db801b02a605544838271035202d4270815900da065c12e404183be14b2011c047004600be29d804c805b269412d402383d203a407a800b03d203a41c281dd025204c40a2818f03c6071c0118013034e2464130804d042a042c44880c301c2251c4c44023801603a41c281dd0252008c02683dd021602c44488315044a037c4c1402381a2097a005c4df0106002c0a1802d04720a0c26f837d07ba06f40c48022805b137c1c0837d0409002e26f800b06fa021404f8090804f169c058400b80ba011c1a68179070203b4013800b038e1c7401689cf13c900b60168078801703b41c0831901a6036445680d711de002c024402784760e04020838101620df403d80270252081c0a5802e804f0df403d80b1004e052c026407b847606e2013c23b070202c4076837d004e04c4113802f80fe0222013c027005e071c108815302fe082a017c1330ff5009e06287f30982009a016c0ed070208ec017802d10a60d340cc815104de09cc50c825280df06e4058804d06ba00fa025c35d016100a601489fa806b00d41bf80fc808b0a540584035842a00d443481e8806b0dfc074401f808e000c054801f025208940f4800701d204c40188385034e0d843208365049e030c0f3800502a6083c0d08210803f02a401a801f016100d60d88003006a011405b8206808b00d447a814b007a25a40024035836202a402380030246036c08c822b008a23d40eb803d04820534043800513ea0edc15b80b308de054c1448035030d007e025801f000a01bc1158071856e055412d406f83620c54075825a8097118c023800302360a340238013000607e41108963110e0a4c0ae80b1003e075c29681af027a0dbc12180ca807b00f400f80b10006012c031c27d023609e449b404b8006012c103822b044e24cc49181608097000c029804b0259014e0f989650385012e0a4814d00060f9412d852512aa0694144809b024604640548a09016a13840ad89511246055a01ec047003e02c401e805304b500f611180030272007c058823b12ca036a00fc0030066007c10287ef050606f4011c11d0415007e4918003006608ec08b8463077a007c07880ff0906008c1f8818280670df40548463006600f4037804b00c600c2037c047077a000c231807b027209d41118235124601043c281a8809700f4019837d08c602a40258063800601444918057826e02340ab4051877a075c0d780fb0fde015c0ab404b807a00cc02383bd00060df4231807b0082012c11081f904fa1e140dd404b8006) (ReplayFast.packedGroup 5 0x4dc02381e7016e015c49d8963141210fc0da802104aa006c14380b5085a1384036402b800e007a010c32903ae10f443d401f802a002200ec0070006005c00e8139126602aa00ec00507fe086447e899f050211f421c82b3070a273406180f6802f00140c58135002e05dc3fa819d1266006200bc18b002a06740d38037049e054c00b8169128624644c88144802f071c48c8215126a084c4b081448027011c0f34007808e004c02680470026001c00b81f707ba01ba003c013000e024c01f4007802e0024003801f02ad005e00980170039007e4b18136803b0084011803e802f005c009802100e605c2009c017008e008400981dd003a070c011801f02ad0076009804703ba0f74058800707a1004e00b8007008e00840098145003a079c10c8021028a0f7401a838500890076010801d0011004e00380210026258c1bf81348027005c01581f7000e10940188033011a004c0174033929602a2018c3dd0162109406e84c1029600be0d9891d118a26540fe806701f206340d684eb024900ae1ee80b10006001c023802112c6022409b814b004600e200bc02b002e08d402381e901b624cc1bf81388057036c00383dd01621c1419240178042008c0044007800e036c00b8222801f036c09c8933001208d2003c047000e024c007815703ba007c0e183dd0095007e010807302cd005e14980548027008409a8137001a06cc0534007801e001c023802102ce048c0ee80ef0012055a003c0470042008c003800f02ce055c0778122801f0f7405080b0801b130402b81da80030084000819510fa08540548047002600341bf81c903f10006000800f001a011c1bf8017044a221c0058084802f007c002400f80020014010825b07fa005a000c0470002003c0264017837a10a2000c00106fe011c003800f8002003c0b980210055003e0908001801e005c00081b9001a002c05d89330caa081200bc047005d003e0078047004207a409881a7023e10ba007c003001a011c007801701621304032814b06fa014a00bc0210065003e10581b9040a221c01b800f006203b2006c00d001200fc1be8016806302541a882d1050601fc15b80b10fde001200bc00d06fe005c0b0804703ce055c02b8031017e0ca200bc0a9007d0036006801702c2001401f802102ba007e03880a8802f27e40058017008e0014010801f0076266c0a9803d051a26c412d403d9336054c121804700ee118c12a83fb01fe122201dc017003e02a401d401f803e005c08b403b808e035200fc021002e0164002801f0a1a0fec12b825a803f0084110801f04510036491800c8057002c01e400d8016058402381e7001a)) (q (ReplayFast.packedGroup 4 0x26da006c0050006013c02380b103ba270c0e14007800a0f7400980b0800b000c29d81948007001c0028075001a000c003800504fa221c0ae8001002900360038003000a01d413e888700120572002c00d000a005c001800e800b005c0e98003001a09d40028007110e08d400a81ab004d003600180170002007400880230019004600e80010036005c0018011127604d2008c003003a005c260801b004a24ec0ed824d002204da00ec0010036000c00b8005003a00240e9801f1266258c0af82830fde038a00fc135026e18ac0f9401d8002005c0018023003a027409a401d802e000401180050036023405b8933126e10fc0b082831306021a00dc0010036001c0b38015017a070a00dc01703a6055c00e800102cd005e0558047000603a41c28001020e0512002c0010009004e0508324800b000c002804703d209d40158887046900160038003002e007c01580050026011c0454013815e004c001821908fa0e1402380e8800b0014103802107fe006a010c93302ed006e04681db0042086410e8147016e258c50489f104aa10f400d83e904e219bc05c88a9118e243c21c88d5019a11da010c479087202da00fc167000e007a00bc007002e059c00fc01f02ae011c00ec0db0006048c07781dc802f001c0028003002e0ffc00e802b028e) (ReplayFast.packedGroup 2 0x117c0058001008e001c0068009000602c413d80e680070034023800703ce00142128109028a000c0b6802903c5003600380010031001e00680110006248400780070059004601f800f8a76000a006c1b303ae001c0408002800f19540014005800a000c1ee800d000e14ec05880a1008e000c002804f0206)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15656 : (runProg 6 (evenMask 217) (s15656,get4 s15656 0) p15656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h68 h76 h84 h94 h102 h107 h110 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u68 Z1006 68) 84) 116)
  have u82 := (R u116 (R u84 (R u68 Z1012 68) 84) 116)
  have u88 := (R u116 (R u84 (R u68 Z1015 68) 84) 116)
  have u92 := (R u116 (R u84 (R u68 Z1016 68) 84) 116)
  have u43 := (R u107 Z2189 107)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s15656 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6992 u28 28) u92 92),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),Z2830,(R (R Z5293 u48 48) u115 115)⟩,⟨(R u65 Z430 65),(R u65 Z1704 65),Z3257,(R (R Z5447 u48 48) u100 100)⟩,⟨(R u7 Z716 7),Z2042,Z3651,(R (R Z5587 u100 100) u102 102)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u126 (R u110 Z2393 110) 126),(R Z4508 u100 100),(R (R Z5732 u48 48) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z7322 u28 28) u83 83) u92 92),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1566,(R Z2876 u115 115),Z5326⟩,⟨(R Z491 u66 66),Z1765,Z3378,(R Z5481 u48 48)⟩,⟨Z772,Z2136,Z3866,Z5650⟩,⟨(R u71 Z1171 71),(R u107 Z2446 107),Z4716,Z5775⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R (R Z7589 u28 28) u83 83) u92 92),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1591,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5378⟩,⟨(R (R u76 Z595 76) u92 92),Z1914,Z3425,Z5506⟩,⟨(R u65 Z854 65),(R u107 Z2240 107),Z4248,(R Z5671 u100 100)⟩,⟨(R u121 Z1268 121),(R u121 Z2542 121),(R Z5010 u102 102),(R Z5831 u115 115)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7771,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z3048 121),Z5415⟩,⟨Z654,(R u7 Z1992 7),Z3521,(R (R Z5535 u48 48) u102 102)⟩,⟨Z1056,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4372,(R Z5697 u100 100)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R u116 (R u84 Z2710 84) 116),Z5206,(R Z5866 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7008,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1487,Z2842,Z5301⟩,⟨Z447,Z1718,(R Z3263 u125 125),(R Z5454 u102 102)⟩,⟨(R u7 Z723 7),(R Z2055 u48 48),Z3691,(R Z5594 u100 100)⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R Z2423 u43 43) u48 48),Z4581,(R (R Z5745 u102 102) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z7413 u28 28) u83 83) u92 92),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1574,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z5357 u100 100)⟩,⟨(R (R Z517 u12 12) u43 43),(R (R (R Z1814 u67 67) u100 100) u115 115),Z3385,(R (R Z5489 u48 48) u115 115)⟩,⟨(R u76 Z790 76),(R (R (R Z2161 u46 46) u58 58) u170 170),Z4064,(R (R (R Z5656 u48 48) u100 100) u102 102)⟩,⟨Z1202,Z2485,Z4935,(R Z5781 u115 115)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z7593 u28 28) u83 83) u92 92),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1597,(R u121 Z2961 121),Z5395⟩,⟨Z620,Z1925,Z3443,Z5515⟩,⟨Z873,(R (R (R Z2264 u12 12) u43 43) u48 48),Z4305,(R Z5683 u100 100)⟩,⟨(R u121 Z1276 121),Z2570,(R Z5036 u48 48),(R (R Z5838 u48 48) u115 115)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1656 u88 88) u94 94) u128 128),Z3071,Z5425⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R u7 Z1997 7),Z3546,Z5549⟩,⟨Z1070,(R u110 Z2328 110),Z4416,(R (R Z5701 u100 100) u115 115)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5215 u48 48),Z5872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7158,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1498 u94 94) u125 125),Z2855,Z5312⟩,⟨(R Z461 u12 12),Z1726,Z3323,(R Z5462 u102 102)⟩,⟨(R u71 Z740 71),(R (R Z2081 u72 72) u100 100),Z3727,(R Z5606 u102 102)⟩,⟨(R u7 Z1137 7),(R u107 Z2432 107),Z4641,Z5762⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z7525 u28 28) u82 82) u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1582,(R u116 Z2910 116),(R (R Z5366 u48 48) u102 102)⟩,⟨(R u76 (R u68 Z574 68) 76),Z1829,Z3412,(R Z5494 u115 115)⟩,⟨Z800,(R Z2186 u122 122),Z4108,(R (R Z5660 u100 100) u102 102)⟩,⟨(R u57 Z1239 57),(R Z2505 u128 128),Z4965,Z5788⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7642 u88 88),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1602,(R u57 Z3019 57),(R Z5400 u48 48)⟩,⟨Z631,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3470,(R Z5522 u100 100)⟩,⟨(R Z940 u20 20),(R u107 Z2274 107),Z4320,(R (R Z5689 u48 48) u100 100)⟩,⟨Z1282,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z5046,(R (R Z5846 u48 48) u115 115)⟩⟩,⟨⟨(R u1 Z392 1),(R u1 Z1666 1),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5432 u102 102)⟩,⟨(R u110 Z693 110),(R u71 Z2013 71),Z3613,(R Z5570 u48 48)⟩,⟨Z1075,Z2336,Z4464,(R Z5707 u100 100)⟩,⟨(R Z1390 u92 92),Z2761,(R (R Z5251 u48 48) u100 100),Z6901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7242 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1557,Z2866,Z5319⟩,⟨(R u76 Z470 76),Z1746,Z3328,(R Z5468 u115 115)⟩,⟨(R u71 Z748 71),(R u121 (R u107 Z2112 107) 121),Z3756,(R Z5636 u48 48)⟩,⟨(R u7 Z1145 7),Z2437,(R Z4667 u48 48),(R Z5770 u48 48)⟩⟩,⟨⟨⟨Z268,(R (R (R Z7568 u28 28) u83 83) u92 92),Z268,Z268⟩,Z1586,(R u57 Z2941 57),(R Z5371 u102 102)⟩,⟨(R u76 (R u68 Z581 68) 76),Z1888,Z3418,(R Z5502 u115 115)⟩,⟨(R u1 Z814 1),(R u107 Z2233 107),Z4196,(R Z5666 u100 100)⟩,⟨(R u57 Z1248 57),(R u57 Z2518 57),(R (R Z4997 u100 100) u115 115),(R Z5822 u48 48)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7659,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1606,(R u57 Z3031 57),Z5407⟩,⟨Z650,(R u7 Z1984 7),Z3501,(R Z5528 u100 100)⟩,⟨Z1044,Z2295,Z4340,(R (R Z5693 u100 100) u115 115)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2634 u52 52) u179 179),Z5052,(R Z5852 u48 48)⟩⟩,⟨⟨(R u65 Z418 65),(R u65 Z1698 65),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5438 u115 115)⟩,⟨(R u7 Z707 7),(R u71 Z2021 71),Z3642,(R Z5580 u115 115)⟩,⟨Z1082,(R u126 (R u110 Z2380 110) 126),(R (R Z4485 u48 48) u100 100),(R Z5715 u102 102)⟩,⟨Z1461,(R (R Z2770 u118 118) u125 125),(R Z5270 u48 48),Z6926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6995 u28 28) u92 92),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2832,(R Z5294 u48 48)⟩,⟨(R u65 Z431 65),Z1712,(R (R Z3258 u125 125) u128 128),(R Z5448 u100 100)⟩,⟨(R u7 Z719 7),(R Z2052 u48 48),Z3663,(R Z5590 u100 100)⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R u110 (R Z2396 u102 102) 110),(R Z4545 u102 102),(R (R Z5736 u48 48) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z7347 u88 88),Z194,Z194⟩,Z1568,(R Z2877 u115 115),Z5338⟩,⟨Z493,(R Z1787 u43 43),Z3380,(R Z5483 u115 115)⟩,⟨(R Z779 u12 12),Z2151,Z3868,Z5652⟩,⟨(R u71 Z1175 71),Z2451,Z4724,Z5777⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z7590 u28 28) u83 83) u92 92),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,Z1592,(R u121 Z2955 121),Z5380⟩,⟨Z599,(R Z1919 u102 102),Z3427,Z5507⟩,⟨(R u65 Z856 65),(R u107 Z2241 107),Z4252,(R (R Z5680 u48 48) u100 100)⟩,⟨(R u121 Z1270 121),(R u121 Z2550 121),Z5015,Z5833⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7772,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1653 u88 88) u92 92) u94 94),(R u121 (R u107 Z3056 107) 121),Z5416⟩,⟨Z657,(R u7 Z1993 7),Z3522,(R Z5540 u102 102)⟩,⟨Z1058,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4396 u48 48),(R (R Z5698 u100 100) u115 115)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R u116 (R (R Z2713 u100 100) u115 115) 116),(R Z5210 u100 100),(R Z5868 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7097 u28 28) u83 83) u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1495 u94 94) u125 125),Z2843,(R Z5305 u115 115)⟩,⟨Z458,Z1720,Z3319,(R (R Z5457 u48 48) u102 102)⟩,⟨(R u7 Z725 7),(R (R (R Z2078 u72 72) u100 100) u102 102),Z3692,(R Z5596 u100 100)⟩,⟨Z1129,(R (R Z2426 u43 43) u48 48),Z4583,(R Z5748 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7444 u28 28) u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1577,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z5358 u100 100) u115 115)⟩,⟨(R Z519 u43 43),Z1819,Z3386,(R Z5490 u48 48)⟩,⟨(R u76 Z791 76),(R (R (R Z2162 u46 46) u58 58) u170 170),Z4068,(R (R Z5657 u100 100) u102 102)⟩,⟨(R Z1203 u20 20),Z2487,(R Z4941 u102 102),(R Z5782 u115 115)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R Z7594 u28 28) u83 83) u92 92),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1598,(R u121 Z2962 121),(R Z5397 u48 48)⟩,⟨Z621,Z1928,Z3445,(R Z5516 u115 115)⟩,⟨Z882,(R (R (R Z2267 u12 12) u43 43) u48 48),Z4307,(R Z5685 u100 100)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z5040 u48 48),(R Z5841 u48 48)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z5426 u115 115)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u71 Z2007 71),Z3548,Z5564⟩,⟨Z1072,(R u110 Z2330 110),Z4420,(R Z5703 u100 100)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z2741 u54 54) u61 61) u181 181),Z5220,(R (R Z6891 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7182,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1499 u125 125),Z2859,(R Z5315 u100 100)⟩,⟨(R Z462 u12 12),Z1729,Z3325,(R Z5463 u102 102)⟩,⟨(R u71 Z742 71),(R (R (R Z2082 u72 72) u100 100) u102 102),Z3732,(R Z5610 u48 48)⟩,⟨(R u7 Z1139 7),(R u107 Z2433 107),Z4643,Z5766⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7531 u82 82),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1583,(R (R (R Z2928 u88 88) u118 118) u128 128),(R Z5367 u102 102)⟩,⟨(R u76 Z576 76),Z1871,Z3413,Z5497⟩,⟨(R u76 Z803 76),(R u107 Z2220 107),Z4115,(R (R Z5661 u100 100) u102 102)⟩,⟨(R u57 Z1242 57),Z2507,Z4977,(R (R Z5818 u48 48) u115 115)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z7646 u28 28) u92 92),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1603,(R u57 Z3020 57),(R Z5401 u48 48)⟩,⟨Z646,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3471,(R Z5524 u100 100)⟩,⟨Z1023,(R u107 (R u76 Z2275 76) 107),(R Z4324 u100 100),(R (R Z5690 u48 48) u100 100)⟩,⟨Z1288,(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z5048 u115 115),(R Z5848 u48 48)⟩⟩,⟨⟨(R u1 Z396 1),(R u1 Z1672 1),(R (R (R Z3120 u92 92) u122 122) u128 128),Z5433⟩,⟨(R u110 Z696 110),(R u71 Z2016 71),Z3632,Z5575⟩,⟨Z1076,Z2339,Z4468,(R Z5711 u102 102)⟩,⟨(R (R Z1391 u83 83) u92 92),(R (R Z2766 u118 118) u125 125),(R Z5252 u100 100),(R Z6918 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7251 u28 28) u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1560,(R Z2872 u115 115),(R Z5320 u48 48)⟩,⟨Z476,(R (R (R Z1760 u66 66) u100 100) u102 102),Z3372,Z5469⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2121 107) 121),Z3757,Z5642⟩,⟨(R u7 Z1146 7),(R u107 Z2439 107),(R Z4668 u48 48),(R Z5771 u48 48)⟩⟩,⟨⟨⟨Z269,(R (R (R (R Z7578 u28 28) u83 83) u88 88) u92 92),Z269,Z269⟩,Z1588,(R u57 Z2945 57),(R Z5375 u48 48)⟩,⟨(R u76 (R u68 Z583 68) 76),Z1893,Z3420,Z5503⟩,⟨(R u1 Z817 1),(R u107 Z2237 107),Z4224,(R (R Z5667 u100 100) u115 115)⟩,⟨(R u57 Z1253 57),(R u57 Z2524 57),(R Z5000 u100 100),Z5826⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7681,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1614,(R u57 Z3033 57),(R Z5410 u115 115)⟩,⟨Z651,(R u7 Z1986 7),Z3505,(R Z5530 u100 100)⟩,⟨Z1046,Z2310,(R Z4344 u48 48),(R Z5694 u100 100)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2635 u52 52) u179 179),Z5054,Z5858⟩⟩,⟨⟨(R u65 Z421 65),(R u65 Z1700 65),(R (R (R Z3234 u61 61) u64 64) u191 191),Z5439⟩,⟨(R u7 Z710 7),(R u71 Z2022 71),Z3644,Z5582⟩,⟨Z1088,(R u126 (R u110 Z2384 110) 126),(R (R Z4487 u48 48) u100 100),(R Z5716 u102 102)⟩,⟨Z1464,Z2825,Z5275,(R (R (R Z6949 u28 28) u82 82) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7001,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1484,Z2836,(R Z5296 u48 48)⟩,⟨Z440,Z1714,(R (R Z3259 u125 125) u128 128),(R Z5452 u100 100)⟩,⟨(R u7 Z720 7),Z2053,Z3665,(R (R Z5591 u48 48) u100 100)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z2401,(R Z4548 u102 102),(R (R Z5737 u48 48) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7353 u28 28) u92 92),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1569,Z2878,Z5350⟩,⟨(R Z514 u12 12),(R Z1790 u43 43),Z3382,Z5486⟩,⟨(R (R Z780 u12 12) u48 48),(R (R (R Z2157 u46 46) u58 58) u170 170),Z3914,(R (R Z5653 u100 100) u102 102)⟩,⟨Z1191,(R u110 Z2482 110),Z4729,Z5778⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z7591 u28 28) u83 83) u92 92),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,Z1594,(R u121 Z2956 121),(R Z5390 u48 48)⟩,⟨Z609,(R Z1920 u102 102),Z3428,Z5508⟩,⟨(R (R Z859 u82 82) u83 83),Z2242,Z4256,(R Z5681 u100 100)⟩,⟨(R u121 Z1271 121),(R u121 Z2551 121),Z5019,Z5835⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7787,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R u121 Z3057 121),Z5417⟩,⟨Z663,(R u7 Z1995 7),Z3524,(R Z5544 u48 48)⟩,⟨Z1064,(R (R Z2321 u61 61) u173 173),Z4408,(R (R Z5699 u100 100) u115 115)⟩,⟨Z1341,Z2719,(R Z5211 u102 102),Z5869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7128 u28 28) u92 92),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1496 u94 94) u125 125),Z2853,Z5308⟩,⟨Z459,Z1723,Z3321,(R Z5458 u102 102)⟩,⟨(R u71 Z733 71),(R (R (R Z2079 u72 72) u100 100) u102 102),Z3696,(R Z5597 u100 100)⟩,⟨(R u7 Z1132 7),(R u107 Z2428 107),(R Z4631 u115 115),(R Z5750 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7447 u28 28) u92 92),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1580,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5359 u100 100)⟩,⟨(R u107 (R u76 Z529 76) 107),Z1820,Z3388,(R Z5491 u48 48)⟩,⟨Z794,Z2171,Z4092,(R (R (R Z5658 u100 100) u102 102) u115 115)⟩,⟨(R Z1205 u20 20),Z2489,Z4950,Z5784⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R (R Z7596 u28 28) u83 83) u92 92),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1600,(R u121 Z2963 121),(R (R Z5398 u48 48) u115 115)⟩,⟨Z625,Z1931,Z3446,Z5519⟩,⟨Z884,(R u107 Z2271 107),Z4308,(R (R Z5687 u48 48) u100 100)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z5043,(R Z5842 u48 48)⟩⟩,⟨⟨Z387,Z1659,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z5429⟩,⟨Z680,(R u71 Z2010 71),Z3550,(R Z5566 u48 48)⟩,⟨Z1073,Z2332,(R Z4424 u100 100),(R Z5705 u100 100)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z2743 u54 54) u61 61) u181 181),Z5233,Z6895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7217 u28 28) u83 83) u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1553,Z2860,(R Z5316 u102 102)⟩,⟨(R Z464 u12 12),Z1734,Z3326,(R Z5466 u48 48)⟩,⟨(R u71 Z745 71),(R u57 Z2089 57),Z3750,Z5615⟩,⟨(R u7 Z1141 7),(R u107 Z2434 107),Z4644,(R Z5768 u48 48)⟩⟩,⟨⟨⟨Z247,(R Z7534 u82 82),Z247,Z247⟩,Z1584,(R u57 Z2939 57),(R (R Z5368 u102 102) u115 115)⟩,⟨(R u76 (R u68 Z577 68) 76),Z1876,Z3415,Z5498⟩,⟨(R Z808 u72 72),(R u107 Z2222 107),Z4116,(R Z5664 u100 100)⟩,⟨(R u57 Z1244 57),(R u57 Z2509 57),Z4989,(R Z5820 u48 48)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z7652,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1604,(R u57 Z3022 57),(R Z5402 u48 48)⟩,⟨Z647,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3472,(R (R Z5525 u48 48) u100 100)⟩,⟨Z1028,(R u107 (R u76 Z2278 76) 107),(R Z4328 u102 102),(R (R Z5691 u48 48) u100 100)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2626,(R Z5049 u115 115),(R Z5849 u48 48)⟩⟩,⟨⟨(R u1 Z398 1),(R u65 Z1689 65),Z3211,Z5435⟩,⟨(R Z699 u94 94),(R u71 Z2018 71),Z3639,Z5576⟩,⟨Z1077,(R Z2347 u125 125),(R (R Z4469 u100 100) u102 102),(R (R Z5712 u102 102) u115 115)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z2767 u118 118) u125 125),(R Z5256 u100 100),Z6920⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7301,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1562,(R Z2873 u115 115),(R Z5322 u115 115)⟩,⟨(R u76 Z478 76),(R (R (R Z1761 u66 66) u100 100) u102 102),Z3373,Z5471⟩,⟨Z758,(R u121 (R u107 Z2123 107) 121),Z3823,(R Z5646 u115 115)⟩,⟨(R u7 Z1149 7),Z2441,Z4688,(R Z5772 u48 48)⟩⟩,⟨⟨⟨Z270,(R (R Z7582 u83 83) u88 88),Z270,Z270⟩,Z1589,(R u57 Z2946 57),Z5376⟩,⟨(R u76 (R u68 Z587 68) 76),Z1894,Z3422,Z5504⟩,⟨(R u1 Z819 1),(R u107 Z2238 107),(R Z4228 u48 48),(R Z5669 u100 100)⟩,⟨(R u57 Z1254 57),(R u121 Z2538 121),(R Z5002 u102 102),(R Z5829 u115 115)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z7691 u28 28) u88 88) u92 92),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z3045 121),(R Z5411 u115 115)⟩,⟨Z652,(R u7 Z1987 7),Z3517,(R Z5531 u100 100)⟩,⟨Z1049,Z2313,Z4364,(R Z5695 u100 100)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R u116 (R u84 Z2705 84) 116),Z5056,Z5862⟩⟩,⟨⟨(R u65 Z422 65),(R u65 Z1701 65),(R (R (R Z3235 u61 61) u64 64) u191 191),Z5441⟩,⟨(R u7 Z713 7),(R u71 Z2023 71),Z3645,Z5584⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R u126 (R u110 Z2386 110) 126),(R Z4505 u100 100),(R (R Z5727 u102 102) u115 115)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z2826,(R Z5285 u48 48),(R (R (R Z6961 u28 28) u83 83) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7004,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1485,Z2838,(R Z5297 u48 48)⟩,⟨Z446,Z1717,(R (R Z3260 u125 125) u128 128),(R Z5453 u100 100)⟩,⟨(R u7 Z722 7),(R Z2054 u48 48),Z3690,(R Z5592 u100 100)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z2415,(R Z4571 u115 115),(R Z5741 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7356 u28 28) u92 92),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1571,Z2888,(R (R Z5356 u48 48) u100 100)⟩,⟨(R (R Z515 u12 12) u43 43),(R Z1791 u43 43),Z3384,(R Z5488 u48 48)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R (R Z2159 u46 46) u58 58) u170 170),Z4056,(R (R Z5655 u100 100) u102 102)⟩,⟨Z1197,(R u110 Z2484 110),Z4732,(R Z5779 u115 115)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z7592 u28 28) u83 83) u92 92),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1595,(R u121 Z2957 121),Z5393⟩,⟨Z618,(R Z1921 u102 102),Z3430,(R Z5509 u100 100)⟩,⟨Z869,Z2256,(R Z4288 u48 48),(R (R Z5682 u100 100) u115 115)⟩,⟨(R u121 Z1274 121),Z2560,Z5034,Z5837⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 (R u107 Z3060 107) 121),(R Z5419 u100 100)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u7 Z1996 7),Z3545,Z5545⟩,⟨Z1067,(R u110 Z2325 110),Z4413,(R (R Z5700 u100 100) u115 115)⟩,⟨Z1358,Z2735,Z5212,Z5871⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z7131 u28 28) u92 92),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R (R Z1497 u94 94) u125 125),Z2854,Z5310⟩,⟨Z460,Z1724,Z3322,(R (R Z5459 u102 102) u115 115)⟩,⟨(R u71 Z739 71),(R (R Z2080 u72 72) u102 102),Z3725,(R Z5598 u102 102)⟩,⟨(R u7 Z1135 7),Z2430,(R Z4632 u115 115),(R Z5752 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1581,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z5361 u100 100)⟩,⟨(R u76 Z573 76),Z1823,Z3390,(R Z5492 u48 48)⟩,⟨(R u76 Z796 76),(R u110 Z2180 110),Z4100,(R (R Z5659 u100 100) u102 102)⟩,⟨Z1235,(R u110 Z2491 110),Z4964,Z5786⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7637 u88 88),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1601,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5399 u48 48)⟩,⟨Z628,Z1937,Z3469,(R (R Z5521 u100 100) u102 102)⟩,⟨(R Z938 u20 20),(R u107 (R u76 Z2272 76) 107),Z4316,(R (R (R Z5688 u48 48) u100 100) u115 115)⟩,⟨(R u121 Z1280 121),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5045,(R (R Z5845 u48 48) u115 115)⟩⟩,⟨⟨(R u1 Z389 1),(R u1 Z1663 1),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5431 u100 100)⟩,⟨Z689,(R u71 Z2012 71),Z3611,(R (R Z5567 u48 48) u115 115)⟩,⟨Z1074,Z2334,(R Z4444 u48 48),(R Z5706 u100 100)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z2744 u54 54) u61 61) u181 181),Z5245,Z6896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7237,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1554,Z2865,Z5317⟩,⟨(R u76 Z469 76),Z1737,Z3327,Z5467⟩,⟨(R u71 Z746 71),(R u57 Z2102 57),Z3752,Z5630⟩,⟨(R u7 Z1143 7),Z2435,(R (R Z4655 u48 48) u115 115),(R (R Z5769 u48 48) u115 115)⟩⟩,⟨⟨⟨Z267,(R Z7538 u82 82),Z267,Z267⟩,Z1585,(R u57 Z2940 57),(R Z5369 u102 102)⟩,⟨(R u76 Z579 76),Z1879,Z3417,(R Z5500 u115 115)⟩,⟨Z811,(R u107 Z2224 107),Z4120,(R (R Z5665 u48 48) u100 100)⟩,⟨(R u57 Z1245 57),(R u57 Z2512 57),(R Z4996 u100 100),(R Z5821 u48 48)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z7655,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1605,(R u57 Z3029 57),Z5406⟩,⟨Z649,(R u7 Z1981 7),Z3500,(R Z5526 u100 100)⟩,⟨Z1032,(R u76 Z2287 76),Z4332,(R (R Z5692 u48 48) u100 100)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2630,(R Z5050 u115 115),(R Z5850 u48 48)⟩⟩,⟨⟨(R u65 Z415 65),(R u65 Z1692 65),(R (R (R Z3232 u61 61) u64 64) u191 191),Z5437⟩,⟨Z705,(R u71 Z2019 71),Z3641,(R Z5578 u115 115)⟩,⟨Z1079,(R u126 (R u110 Z2377 110) 126),(R (R Z4471 u100 100) u102 102),(R Z5714 u102 102)⟩,⟨Z1447,(R (R Z2769 u118 118) u125 125),(R Z5266 u102 102),(R (R Z6922 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7314 u82 82),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1563,(R Z2874 u115 115),Z5325⟩,⟨(R u76 Z482 76),(R (R (R Z1764 u66 66) u100 100) u102 102),Z3375,Z5472⟩,⟨Z761,(R u121 (R u107 Z2125 107) 121),Z3854,Z5648⟩,⟨(R u71 Z1169 71),(R u107 Z2444 107),Z4713,(R Z5773 u48 48)⟩⟩,⟨⟨⟨Z272,(R (R (R Z7588 u28 28) u83 83) u92 92),Z272,Z272⟩,Z1590,(R u57 Z2947 57),(R Z5377 u115 115)⟩,⟨(R u76 (R u68 Z590 68) 76),Z1911,Z3424,Z5505⟩,⟨(R u1 Z823 1),(R u107 Z2239 107),Z4245,(R Z5670 u100 100)⟩,⟨(R u121 Z1265 121),(R u121 Z2541 121),(R Z5006 u102 102),(R Z5830 u115 115)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R Z7735 u28 28) u92 92),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 (R u107 Z3047 107) 121),Z5413⟩,⟨Z653,(R u7 Z1990 7),Z3519,(R Z5532 u102 102)⟩,⟨Z1053,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4368,(R Z5696 u100 100)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u116 (R u84 Z2707 84) 116),(R Z5201 u48 48),(R Z5864 u115 115)⟩⟩,⟨⟨(R u65 Z424 65),(R u65 Z1703 65),Z3256,(R (R Z5443 u100 100) u102 102)⟩,⟨(R u7 Z714 7),Z2030,Z3647,Z5586⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u126 (R u110 Z2390 110) 126),(R Z4507 u100 100),(R Z5730 u102 102)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z2827,Z5290,Z6976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15656 ok15656)
