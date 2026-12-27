import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 7674584212968361459744) (lf 57349)) (node (lf 6644097059) (lf 9150404801462079504412) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 123151745499194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 138003609010270) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 94567328989228) (lf 114361960628294) (lf 1155085)) (node (lf 1044931881714614408) (lf 7084369473998944649260) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040714443) (lf 1026930672914874440) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 7231844327605877866504) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 126450682773515) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 8486322028001467220020) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107586587) (lf 9150621013826612281444) (lf 6107586587) (lf 6107586587)) (node (lf 3195163) (lf 666609716570521612) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 123154362876000) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 7896071254737473241142) (lf 12953559197) (lf 12953559197)) (node (lf 1062977070777794724) (lf 1130500273828397082) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3195211) (lf 909831588266197012) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 810733704162213916) (lf 127554086961184) (lf 1204363)) (node (lf 55528894275589) (lf 864776897476165660) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101460473106039095364) (lf 1080990361923141690) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317723713616) (lf 138004280197194) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 385055) (lf 98965375369268) (lf 999906875724578884) (lf 385055)) (node (lf 26941055131685) (lf 1116987273641410604) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 1080973869248757832) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105533) (lf 6494019600652427411464) (lf 2105533) (lf 2105533))) (node (node (lf 3691175955) (lf 1026926277485690944) (lf 3691175955) (lf 3691175955)) (node (lf 3959873587) (lf 8412580087702768582708) (lf 3959873587) (lf 3959873587)) (node (lf 123710025162911) (lf 1130500272620437512) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244331) (lf 720652912099065868) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228684) (lf 1117018059967332363) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575601) (lf 963870381855916086) (lf 12953575601) (lf 12953575601)) (node (lf 1108013067185963174) (lf 1130517866417356832) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490139) (lf 720658408449245206) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 1035913683047514123) (lf 882796792335859750) (lf 9463472261)) (node (lf 125906229502117) (lf 9150548916650155622428) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 8486466149786613104704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818464106941382832) (lf 7231754255613330292744) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1695919) (lf 1116991671687872523) (lf 127558247759942) (lf 1695919)) (node (lf 8707655931444491223180) (lf 963864884297777196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14094467220) (lf 8855464093750886432854) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 127556100620296) (lf 3195139) (lf 3195139))) (node (node (lf 5972959255) (lf 1035937872303685643) (lf 5972959255) (lf 5972959255)) (node (lf 12148170901) (lf 963869283418030132) (lf 12148170901) (lf 12148170901)) (node (lf 141302345490641) (lf 1130500272888872972) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 6051207677487115059220) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 136904835899593) (lf 1130500274633703462) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408231) (lf 104463671689238) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 900814492534374444) (lf 93464394514474) (lf 1368199)) (node (lf 15503646887) (lf 8855473069064303984668) (lf 15503646887) (lf 15503646887)) (node (lf 129756332327052) (lf 8855464081656258527296) (lf 129756332327052) (lf 129756332327052)) (node (lf 1728691) (lf 1044916486537379848) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1116992771199516683) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 135254830145686) (lf 1117018059967332442) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293449) (lf 8191291192222633558024) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 123151745499143) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953510069) (lf 8855464075059188760628) (lf 12953510069) (lf 12953510069)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 738671708655091732) (lf 3473729) (lf 3473729))) (node (node (lf 123705863954589) (lf 810733700873879580) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646789) (lf 105560230330426) (lf 1646789) (lf 1646789)) (node (lf 1974509) (lf 138000118513706) (lf 1974509) (lf 1974509)) (node (lf 3482023) (lf 127553415872534) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 765699903489130528) (lf 548871)) (node (lf 11476983971) (lf 1008892084880883740) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 131948912263226) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 1130517868833275972) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605194) (lf 1116987273641295883) (lf 130854635290694) (lf 9887652997286160605194)) (node (lf 58827831894059) (lf 8412535047308448284716) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 1117002666804461640) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 8191075019440519381000) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 136347495383051) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 864790088797077556) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 1080990361923174502) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 6493929530858903093260) (lf 3440925) (lf 3440925))) (node (node (lf 10477894764999764770828) (lf 1080987063388209163) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864795044384964764) (lf 8486367065097252634678) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 65428391780391) (lf 1130514567479771162) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 882786896731209748) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 882795692824231972) (lf 1597587)) (node (lf 11611185315) (lf 900805693421453340) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035269) (lf 1117024657037197370) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192074417) (lf 138004280246352) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187975) (lf 1008905281906409524) (lf 1044949475913236548) (lf 1187975)) (node (lf 1351106279510458404) (lf 8412580083304722071596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839151171) (lf 1026938369496268886) (lf 5839151171) (lf 5839151171)) (node (lf 25636552814) (lf 8781415865796572561416) (lf 25636552814) (lf 25636552814))) (node (node (lf 5838921751) (lf 1080969472745799744) (lf 5838921751) (lf 5838921751)) (node (lf 12148170915) (lf 7896107282434980642868) (lf 12148170915) (lf 12148170915)) (node (lf 123160269275294) (lf 1130514566271811592) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440941) (lf 765688907164893196) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 1080990361923141643) (lf 2214846491) (lf 2214846491)) (node (lf 12953559217) (lf 963870382929657910) (lf 12953559217) (lf 12953559217)) (node (lf 136904835916005) (lf 1130534359092019232) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293533) (lf 1044923084546768918) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11074117765) (lf 1080949679992307723) (lf 936839987864404006) (lf 11074117765)) (node (lf 1368103) (lf 85769021243420) (lf 1368103) (lf 1368103)) (node (lf 14027415693) (lf 1008911876090445888) (lf 14027415693) (lf 14027415693)) (node (lf 811059) (lf 630578720528236552) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 864791188308672523) (lf 127557308186704) (lf 2214731789)) (node (lf 1433647) (lf 963864885371519020) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 9150621006130030886998) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 882780299661443080) (lf 3285391) (lf 3285391))) (node (node (lf 5972860937) (lf 1117002668079775816) (lf 5972860937) (lf 5972860937)) (node (lf 1499191) (lf 1026919677798596660) (lf 1499191) (lf 1499191)) (node (lf 140752589668560) (lf 1130514566540247052) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424567) (lf 675621312663830548) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 7895981168451274506268) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 16712081641) (lf 1130514568285077542) (lf 16712081641) (lf 16712081641)) (node (lf 3391851) (lf 882787996242837526) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 94564040146951) (lf 882802288686039088) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 9150666010240467468316) (lf 15637733541) (lf 15637733541)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 6493929528659879837704) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 109960223064122) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 6510288983) (lf 131948912394330) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 127552476348424) (lf 3244301) (lf 3244301))) (node (node (lf 87421711769747) (lf 126453166162010) (lf 87421711769747) (lf 87421711769747)) (node (lf 2039991) (lf 9150620987438333214772) (lf 2039991) (lf 2039991)) (node (lf 1035953273856082082) (lf 1130511268676403222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 747678906701889556) (lf 3195205) (lf 3195205))) (node (node (lf 864779649745649808) (lf 8855247889082935050268) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907571875973) (lf 109957203165242) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941677) (lf 138001461411888) (lf 1941677) (lf 1941677)) (node (lf 3424627) (lf 6051252716781923729434) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 94567060045835) (lf 999903581619077152) (lf 1106053)) (node (lf 15235113123) (lf 1080949679992553500) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 123152416636986) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436235982) (lf 138002668585030) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10537246853) (lf 98965375107124) (lf 127557309022288) (lf 10537246853)) (node (lf 90068884532267570048622602) (lf 864785690750566444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206735) (lf 8855446071655795523656) (lf 15101206735) (lf 15101206735)) (node (lf 25233924184) (lf 7231862342004387381256) (lf 25233924184) (lf 25233924184))) (node (node (lf 3556941829) (lf 963875882702389312) (lf 3556941829) (lf 3556941829)) (node (lf 132504104607917) (lf 1026919677798334516) (lf 132504104607917) (lf 132504104607917)) (node (lf 191321466421276) (lf 1130480481410842632) (lf 191321466421276) (lf 191321466421276)) (node (lf 3309861) (lf 6051225687487578062860) (lf 3309861) (lf 3309861))) (node (node (lf 86322065875085) (lf 1117015862219309152) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935485086) (lf 7896107283534492270646) (lf 105565935485086) (lf 105565935485086)) (node (lf 13208400242012121219110) (lf 1130493677161185312) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 127553281507348) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 963856091493089308) (lf 1044949473765752868) (lf 1409359877)) (node (lf 125906229436579) (lf 900805694495195164) (lf 125906229436579) (lf 125906229436579)) (node (lf 114362699776136) (lf 8412616123096857378880) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507057660081) (lf 1130534363252768862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302667) (lf 1035926877187244043) (lf 127556905418822) (lf 1302667)) (node (lf 97318390292645) (lf 7896107278036934131756) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1117010363385856086) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 792708307113869320) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 1116998270033264704) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 819754100241744018) (lf 8486403092794760036404) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510338137) (lf 138004279656456) (lf 6510338137) (lf 6510338137)) (node (lf 3211569) (lf 104463000600588) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 131948912394247) (lf 6375596059) (lf 6375596059)) (node (lf 17248559281) (lf 1035927976699183158) (lf 17248559281) (lf 17248559281)) (node (lf 132506789404873) (lf 138001461313572) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490145) (lf 738672808166719510) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 855780697632538666) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8486511165991677591580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513093) (lf 1080969471202115648) (lf 15906513093) (lf 15906513093)) (node (lf 2023651) (lf 6124985639985762959368) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1035922479141044268) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 1026943867054456922) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 936823494653034504) (lf 3449251) (lf 3449251))) (node (node (lf 1261056276323024904) (lf 1035945568885194759) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1396180759362289686) (lf 1116991671688183860) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 140752589553824) (lf 1130534357749841932) (lf 140752589553824) (lf 140752589553824)) (node (lf 3440955) (lf 6051225691885624573972) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293663) (lf 8486276978811053899804) (lf 53330676293663) (lf 53330676293663)) (node (lf 55530236715075) (lf 1080963973644107830) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076801067) (lf 138004279902246) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539307) (lf 999881586957139990) (lf 3539307) (lf 3539307)))) (node (node (node (lf 106507) (lf 1008900883591462956) (lf 999895880608301104) (lf 106507)) (node (lf 1450149) (lf 7379508371979579588652) (lf 1450149) (lf 1450149)) (node (lf 7449731147) (lf 963880277460566088) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 7674521149379438624776) (lf 974935) (lf 974935))) (node (node (lf 1812111379) (lf 6040272907) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 1080958476085968940) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769417) (lf 1026943867457142880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 86871821664394) (lf 136348502523994) (lf 86871821664394) (lf 86871821664394)) (node (lf 136352328237236) (lf 864791188308705334) (lf 136352328237236) (lf 136352328237236)) (node (lf 1603336999258325028) (lf 137998776336406) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 855777397621211156) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453079184) (lf 7379517370382741323804) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369543813) (lf 109958276907066) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929871) (lf 138000521166896) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 6272631660065350516762) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 774704906874748956) (lf 87966836375584) (lf 1597573)) (node (lf 55528894275619) (lf 864776896402423836) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 125351439925306) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080995317645164718) (lf 138004682096710) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 139271) (lf 900818886352863243) (lf 130854635290712) (lf 139271)) (node (lf 95669055742090) (lf 1026915279751823404) (lf 95669055742090) (lf 95669055742090)) (node (lf 16175079633) (lf 8855464086054305038408) (lf 16175079633) (lf 16175079633)) (node (lf 2105595) (lf 6272640657369000624136) (lf 2105595) (lf 2105595))) (node (node (lf 12147990677) (lf 1008911878707740736) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 7379562419573154644020) (lf 3691421747) (lf 3691421747)) (node (lf 6510338135) (lf 1130491476527284232) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638229) (lf 1080989263955099748) (lf 103914654638229) (lf 103914654638229)) (node (lf 21475369008) (lf 8486403093894271664182) (lf 21475369008) (lf 21475369008)) (node (lf 131407277777063) (lf 138001461280800) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424599) (lf 127553281654804) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 1008892087498440732) (lf 104464745431078) (lf 2483134469)) (node (lf 12148056197) (lf 8265105201110486532124) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 9150485886046581620800) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014928) (lf 5903588682303826657288) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1433735) (lf 98965375500340) (lf 1071971067906097222) (lf 1433735)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161584277) (lf 8855446079352376918102) (lf 14161584277) (lf 14161584277)) (node (lf 17248821441) (lf 104462732017672) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214780949) (lf 1008916276754251848) (lf 2214780949) (lf 2214780949)) (node (lf 169328347856916) (lf 963869282344288308) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690018337) (lf 1130491476795719692) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326257) (lf 999876089399148556) (lf 3326257) (lf 3326257))) (node (node (lf 12819112095) (lf 136348770959466) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 15638257865) (lf 1130517866685792292) (lf 15638257865) (lf 15638257865)) (node (lf 3424613) (lf 6494019608349008805910) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 819749699509993516) (lf 999903582290165802) (lf 319495)) (node (lf 12282290339) (lf 1026906484061798428) (lf 12282290339) (lf 12282290339)) (node (lf 129756332376260) (lf 1008911876761583680) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056403) (lf 666607516339306504) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 100064887128118) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 8412724198492798189612) (lf 12819243183) (lf 12819243183)) (node (lf 135254830145746) (lf 1117015860944044122) (lf 135254830145746) (lf 135254830145746)) (node (lf 3383707) (lf 1071931485487415304) (lf 3383707) (lf 3383707))) (node (node (lf 50029859676187) (lf 117654858416139) (lf 50029859676187) (lf 50029859676187)) (node (lf 16577388711) (lf 8855446060660679245876) (lf 16577388711) (lf 16577388711)) (node (lf 6778806339) (lf 1130534358286712852) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 6493974571253223391252) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 6715425576528734748700) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 963875879145439290) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545428901930) (lf 1130511270018580522) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375473) (lf 8191264178321450680342) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155211) (lf 1026915282369413164) (lf 127555160703024) (lf 1155211)) (node (lf 15637717129) (lf 8412526040109193527340) (lf 15637717129) (lf 15637717129)) (node (lf 14027448523) (lf 963880278534307912) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 693629115311538184) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 123151745237003) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 7379517383576880857140) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376087635) (lf 1117015860944126048) (lf 6376087635) (lf 6376087635)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))) (node (node (lf 2214830107) (lf 1026943869403299936) (lf 2214830107) (lf 2214830107)) (node (lf 172627285327898) (lf 1026920777309962294) (lf 172627285327898) (lf 172627285327898)) (node (lf 130307766132933) (lf 1130491477735243802) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408201) (lf 7231916391796985692180) (lf 3408201) (lf 3408201))) (node (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 1008923970718318650) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211023) (lf 16845881414) (lf 7584211023) (lf 7584211023)) (node (lf 3506553) (lf 909831588668850202) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 738678305724858400) (lf 286725)) (node (lf 11476967587) (lf 900805692213379100) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 125351037190202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960527) (lf 16846225598) (lf 7449960527) (lf 7449960527))) (node (node (lf 80999653353768227677749252) (lf 1080958477629521964) (lf 12751405126) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 7379517379178834346028) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1035937872303833160) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 720650711867850760) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 7114014731) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 819754095341912116) (lf 11879702701) (lf 11879702701)) (node (lf 6107521051) (lf 1080989262411546724) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 5682272791614206427148) (lf 3244315) (lf 3244315))) (node (node (lf 2214830101) (lf 123152416636939) (lf 2214830101) (lf 2214830101)) (node (lf 12685058221) (lf 864791190053584950) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 138001461231642) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 104463537471508) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 855777398694952996) (lf 1335435)) (node (lf 10773132750418740527108) (lf 8855301932278463594524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101424440460528091144) (lf 1117019159478976570) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 202317723713584) (lf 1130534361910591562) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647215) (lf 1008905279020367879) (lf 127556502732868) (lf 647215)) (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906933904) (lf 1117002666804592712) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1941693) (lf 855777396815904776) (lf 1941693) (lf 1941693))) (node (node (lf 5838659603) (lf 1035933476472012864) (lf 5838659603) (lf 5838659603)) (node (lf 3691405347) (lf 864790091615698996) (lf 3691405347) (lf 3691405347)) (node (lf 123160269340878) (lf 138001461084168) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260715) (lf 6272640659568023879692) (lf 3260715) (lf 3260715))) (node (node (lf 846763051944411276) (lf 126452897759334) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575585) (lf 8265105215404137693238) (lf 12953575585) (lf 12953575585)) (node (lf 1108016365787996326) (lf 137999447425056) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539291) (lf 7674566193072293806102) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 85769020735495) (lf 936839987327451174) (lf 10000343173)) (node (lf 125905692565637) (lf 1008892084881145884) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 963875880487796800) (lf 113263322349706) (lf 113263322349706)) (node (lf 9445818463007429755056) (lf 630578719320277000) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7600842271574581133446) (lf 1116991672963498036) (lf 130857453862982) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 8265105209906579554348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1605780) (lf 9150611998930776129622) (lf 1605780) (lf 1605780)) (node (lf 3219847) (lf 1071961174046523400) (lf 3219847) (lf 3219847))) (node (node (lf 5972877321) (lf 109960223342664) (lf 5972877321) (lf 5972877321)) (node (lf 12685058197) (lf 8855401024664405458996) (lf 12685058197) (lf 12685058197)) (node (lf 123710025113761) (lf 138001461116940) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 6124994653782087483412) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 774704901707366428) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 8486529194683838267446) (lf 5570617411) (lf 5570617411)) (node (lf 16712016101) (lf 138001461329958) (lf 16712016101) (lf 16712016101)) (node (lf 3424615) (lf 999903580947988502) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 963864887317676076) (lf 909831590145245232) (lf 1122313)) (node (lf 127005875298467) (lf 9150620974244193681436) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 9150611986836148224064) (lf 1695823) (lf 1695823)) (node (lf 1126035161941164210) (lf 5903633718300100444168) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805715081) (lf 1116992772475125814) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 8486529189186280128556) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 126450951569498) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 1044949471886704648) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 123151745499147) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499317) (lf 9150611980239078457396) (lf 1499317) (lf 1499317)) (node (lf 15369789603) (lf 1130496975025029142) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 6272640663966070390804) (lf 3522881) (lf 3522881))) (node (node (lf 106113677893777) (lf 8264952078723155656732) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369576645) (lf 1080969471201902650) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 1130525563669954602) (lf 16175177901) (lf 16175177901)) (node (lf 3539313) (lf 1071939182068957206) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 792721501253402656) (lf 548883)) (node (lf 12013854883) (lf 1026906483658801180) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 136347495645242) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 138001863344196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 111063425810506) (lf 95118293082253)) (node (lf 58827831861283) (lf 8486322023603420708908) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396644407632502259728) (lf 8412724213885960978504) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161176) (lf 1044923083607244808) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3556941843) (lf 136348770959418) (lf 3556941843) (lf 3556941843)) (node (lf 11879686289) (lf 900818886352912436) (lf 11879686289) (lf 11879686289)) (node (lf 794715) (lf 1117019159479009382) (lf 794715) (lf 794715)) (node (lf 3277089) (lf 675616915825278988) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 1117015860944044039) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144030826654) (lf 864791191127326774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 1130517866014703642) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 8781532965983954173972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 900805696441352220) (lf 936838887815823396) (lf 1597603)) (node (lf 12148056227) (lf 8265042150715703230492) (lf 12148056227) (lf 12148056227)) (node (lf 114912455598217) (lf 7896107289032050409536) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419363505) (lf 1130534362313244752) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302673) (lf 1026919677798285323) (lf 999906875724726340) (lf 1302673)) (node (lf 1351106279510458380) (lf 864785693569187884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839151123) (lf 1035945568885227606) (lf 5839151123) (lf 5839151123)) (node (lf 25636552798) (lf 7231916385199915925512) (lf 25636552798) (lf 25636552798))) (node (node (lf 84023517546408279781031942) (lf 1080969471201902603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 900818887560986676) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926440472734) (lf 1130517864806744072) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 7453250294686092181516) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 12953559201) (lf 9150548930943806783542) (lf 12953559201) (lf 12953559201)) (node (lf 128108608659657) (lf 1130494776941264932) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211615) (lf 6272631657866327261206) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221601413) (lf 1116978477548142599) (lf 999890383050309670) (lf 13221601413)) (node (lf 56628540137507) (lf 1080949679992815644) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906463941) (lf 1026926274868363328) (lf 15906463941) (lf 15906463941)) (node (lf 679987) (lf 5534689829625983565832) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 1044957173300052048) (lf 3288473613)) (node (lf 3288719403) (lf 9150548925446248644652) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1080981565830152278) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 8191237149027105013768) (lf 3318163) (lf 3318163))) (node (node (lf 5972959241) (lf 117656804606038) (lf 5972959241) (lf 5972959241)) (node (lf 30239992635415) (lf 1035926877187555380) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709957996704) (lf 1130517865075179532) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522871) (lf 7453160227091591118868) (lf 3522871) (lf 3522871))) (node (node (lf 2214846493) (lf 774704903854850076) (lf 2214846493) (lf 2214846493)) (node (lf 14161584323) (lf 1035927976967716918) (lf 14161584323) (lf 14161584323)) (node (lf 16175145161) (lf 1130517866820010022) (lf 16175145161) (lf 16175145161)) (node (lf 3441003) (lf 8191237156723686408214) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13490004101) (lf 94564040146955) (lf 882802289893998640) (lf 13490004101)) (node (lf 1450151) (lf 6715425585324827770924) (lf 1450151) (lf 1450151)) (node (lf 7449747535) (lf 1080969471202246720) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 855766401699463176) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 109955995090955) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 1035922479409578028) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882121) (lf 136347495776346) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 1071931485487562760) (lf 3293453) (lf 3293453))) (node (node (lf 711654513434574986) (lf 7114276871) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581237) (lf 1080962874132480052) (lf 1581237) (lf 1581237)) (node (lf 1876069) (lf 137998776188950) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7453232284685629177876) (lf 3227973) (lf 3227973))) (node (node (lf 1008894837821505680) (lf 9150395794262824747036) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1876165) (lf 1008916274136809530) (lf 1876165) (lf 1876165)) (node (lf 1957999) (lf 138000521019440) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 6125039693076896153626) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 117656804573195) (lf 127556100816928) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1116978477548388380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 1080987063388209210) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957436235950) (lf 16845045830) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11610988677) (lf 864790093561856052) (lf 1071971073275052112) (lf 11610988677)) (node (lf 90068884532267569981440010) (lf 900814488306401324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948559) (lf 9150593976835685220424) (lf 16174948559) (lf 16174948559)) (node (lf 16712130793) (lf 738665110377365512) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537312403) (lf 105562176700480) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 1035926877187293236) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 1035953267681312868) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144030826654) (lf 900819987072614454) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400238163494748198) (lf 1130494776672829472) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162451) (lf 909808494495481876) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483101701) (lf 85767946993671) (lf 999889283538681892) (lf 2483101701)) (node (lf 12148121765) (lf 8855337961075482624028) (lf 12148121765) (lf 12148121765)) (node (lf 1044949476249731208) (lf 8486403099391829803072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 141303419314385) (lf 5460866824533992112136) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1433739) (lf 98963160465415) (lf 114355115524166) (lf 1433739)) (node (lf 97318390292621) (lf 900814489514475564) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 8412724221582542372950) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 8191147077034557440008) (lf 17249018049) (lf 17249018049))) (node (node (lf 963857191810515078) (lf 963880277192015879) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 900818888634728500) (lf 1482805) (lf 1482805)) (node (lf 6510338129) (lf 1130534357481406472) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 882782498684698636) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 131950455947370) (lf 6375596055) (lf 6375596055)) (node (lf 17248559265) (lf 100062672404534) (lf 17248559265) (lf 17248559265)) (node (lf 16175145191) (lf 1130511269615927332) (lf 16175145191) (lf 16175145191)) (node (lf 3514795) (lf 747680006213517334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 810742494416699403) (lf 909831589742592042) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1008892085552283676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027366541) (lf 1116998268757950528) (lf 14027366541) (lf 14027366541)) (node (lf 2023635) (lf 6493920521460625080328) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 1008906378532012043) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 94565114265644) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 1035951066443415642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 74772696842248) (lf 3482023) (lf 3482023))) (node (node (lf 1261056276323008520) (lf 1035945571099918422) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11437512780695877238806) (lf 8412724202890844700724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 1130496974890811412) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 6272586620770541846548) (lf 3473723) (lf 3473723))) (node (node (lf 2214830097) (lf 774704904928591900) (lf 2214830097) (lf 2214830097)) (node (lf 55530236715013) (lf 1116992771199942710) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 127553415725078) (lf 3244399) (lf 3244399)))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 127555160555568) (lf 221195)) (node (lf 11879620745) (lf 7896017206044386557996) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 8265105225299742343240) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 675614716802023432) (lf 974903) (lf 974903))) (node (node (lf 5570207763) (lf 9328869434) (lf 5570207763) (lf 5570207763)) (node (lf 62125695672337) (lf 1116987273641803820) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510288969) (lf 8855464099248444571744) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 136347495645195) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 900819985864540214) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603336999258325028) (lf 1130525562327777302) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 7231889370199221420052) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453062800) (lf 7896026204447548293148) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 47833655337027) (lf 1080973869248479290) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584211047) (lf 1130525564072607792) (lf 7584211047) (lf 7584211047)) (node (lf 3424633) (lf 6493992588950267789338) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 774704900767711243) (lf 127554086813728) (lf 1204359)) (node (lf 29140078338053) (lf 8265006121918684200988) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 1080989262411497530) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 1130517869235929162) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 963869285364187188) (lf 130857454518382) (lf 253969)) (node (lf 94569476931722) (lf 1035922479140782124) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206673) (lf 9150611991234194735176) (lf 15101206673) (lf 15101206673)) (node (lf 2056429) (lf 7231871349203642138632) (lf 2056429) (lf 2056429))) (node (node (lf 12147925125) (lf 1008911876090232843) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 7896071253637961613364) (lf 3959857203) (lf 3959857203)) (node (lf 6376087639) (lf 1130493675550572552) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 7674539165976971395084) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 1080989262411497483) (lf 103914654638221) (lf 103914654638221)) (node (lf 21475368992) (lf 900819988146356278) (lf 21475368992) (lf 21475368992)) (node (lf 1108016365787996386) (lf 1130511269347491872) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391835) (lf 693636811892932630) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 127556100866086) (lf 4630618117)) (node (lf 15369412773) (lf 8412679153700431380508) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 963875879414054976) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445818464107210014896) (lf 6051162634893771505672) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1695879) (lf 1080962875676033076) (lf 122052099637318) (lf 1695879)) (node (lf 103915460010125) (lf 900814490588217388) (lf 103915460010125) (lf 103915460010125)) (node (lf 1720516) (lf 9150593984532266614870) (lf 1720516) (lf 1720516)) (node (lf 1157561459784024256) (lf 936853185225162760) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1543675913) (lf 1008916277022687304) (lf 1543675913) (lf 1543675913)) (node (lf 1387137825643986964) (lf 8265105214304626065460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 1130493675819008012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 127552744783884) (lf 3375413) (lf 3375413))) (node (node (lf 14966595743) (lf 1117024658043895920) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8486511180285328752694) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803301) (lf 138004279885860) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457381) (lf 765694405930991638) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 94561892663307) (lf 127556100898858) (lf 581639)) (node (lf 15503515811) (lf 8855464061865049227292) (lf 15503515811) (lf 15503515811)) (node (lf 114362766885004) (lf 9150593972437638709312) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056371) (lf 7674512142180183867400) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 1080963975187660854) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 8486511174787770613804) (lf 16040468655) (lf 16040468655)) (node (lf 122060220809366) (lf 1035953265466703962) (lf 122060220809366) (lf 122060220809366)) (node (lf 3178761) (lf 909801897425715208) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 1080981567373705302) (lf 32437539397651) (lf 32437539397651)) (node (lf 16577388695) (lf 9150593965840568942644) (lf 16577388695) (lf 16577388695)) (node (lf 6778806307) (lf 1130488178931875862) (lf 6778806307) (lf 6778806307)) (node (lf 3375425) (lf 7453205263087864905748) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 810733698726395932) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 105559156588602) (lf 1614019) (lf 1614019)) (node (lf 1630361895557480490) (lf 138000118366250) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408241) (lf 936831191771381782) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1269899) (lf 1035922479140667403) (lf 1044957171152568368) (lf 1269899)) (node (lf 1450121) (lf 810742498040643628) (lf 1450121) (lf 1450121)) (node (lf 14966989007) (lf 8855401035659521736776) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 1044919785072312328) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 123154631229498) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 819754094268170292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087627) (lf 9150666047623862812768) (lf 6376087627) (lf 6376087627)) (node (lf 3293463) (lf 6493920523659648335884) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1026943867054456843) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 100062672142390) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1062977070778040516) (lf 1130493676758532122) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457353) (lf 792714902975676436) (lf 3457353) (lf 3457353))) (node (node (lf 3422855203) (lf 8486322014807327686684) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 1026938369496236090) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210991) (lf 138002266832970) (lf 7584210991) (lf 7584210991)) (node (lf 3539321) (lf 84668301492250) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 747685504979615776) (lf 548869)) (node (lf 12013838499) (lf 963856087936090140) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 126450683035706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960495) (lf 138004682752110) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887580933094851559428) (lf 1080958476085461003) (lf 122058542137414) (lf 9887580933094851559428)) (node (lf 58827831877675) (lf 7896026213243641315372) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 109958277054536) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 7674566185375712411656) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 131950455947322) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 8855256909476329340980) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909905947) (lf 1117018059967381604) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 6051207673089068548108) (lf 3277083) (lf 3277083))) (node (node (lf 2214830093) (lf 123154631311456) (lf 2214830093) (lf 2214830093)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 61029808365639) (lf 1130511268944838682) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260747) (lf 127556100718612) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 85765799510027) (lf 936853187104210980) (lf 1597579)) (node (lf 10773348927599370608674) (lf 9150449837458353291292) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12101460469257547055112) (lf 131948912394298) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 202317723467824) (lf 138002668650576) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 81605370723245044590002182) (lf 1008905281637974068) (lf 909834882774548548) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 7896071249239915102252) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 9150666034429723279432) (lf 1728595) (lf 1728595)) (node (lf 140754267504828) (lf 7674611221371986198536) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 3691241495) (lf 105562176831552) (lf 3691241495) (lf 3691241495)) (node (lf 3691405331) (lf 8855301945472603127860) (lf 3691405331) (lf 3691405331)) (node (lf 1008928926440472734) (lf 1130511267736879112) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375405) (lf 1044926382410612748) (lf 3375405) (lf 3375405))) (node (node (lf 846764701413179532) (lf 126450951569419) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 17248559295) (lf 8412679167994082541622) (lf 17248559295) (lf 17248559295)) (node (lf 1108016365720846502) (lf 1130525562998865952) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178845) (lf 720658409657204758) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221568645) (lf 85769020735499) (lf 91265371258918) (lf 13221568645)) (node (lf 125906229436549) (lf 1026906483659063324) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027415749) (lf 8855401031261475225664) (lf 14027415749) (lf 14027415749)) (node (lf 974947) (lf 7453115184498247565320) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 100059450884107) (lf 127556905533514) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8412679162496524402732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 1035945569153761366) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 882780298453483528) (lf 3227907) (lf 3227907))) (node (node (lf 2214764553) (lf 1080973870792310856) (lf 2214764553) (lf 2214764553)) (node (lf 12148056213) (lf 9150548929844295155764) (lf 12148056213) (lf 12148056213)) (node (lf 141302345490593) (lf 1130511268005314572) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 6272568606372032331796) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 7084324429206577840156) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 1026920777712959542) (lf 6644359235) (lf 6644359235)) (node (lf 15638241481) (lf 1130511269750145062) (lf 15638241481) (lf 15638241481)) (node (lf 3457383) (lf 127556100734998) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899020805) (lf 963864884028997643) (lf 936853187909517360) (lf 4899020805)) (node (lf 8486322024707295297670) (lf 1080949679992946716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 1035933474525855808) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 6051207670890045292552) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 105562176487482) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 1080990361923141722) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 8781587002582412951560) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 126452897726554) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581239) (lf 1035926877456089140) (lf 1581239) (lf 1581239)) (node (lf 15504007363) (lf 1130500273559961622) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 123705863938193) (lf 8412526031313100505116) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369576645) (lf 1116998268757737530) (lf 15369576645) (lf 15369576645)) (node (lf 1941733) (lf 138004279935018) (lf 1941733) (lf 1941733)) (node (lf 3359091) (lf 1044957169407737878) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 909831589071503392) (lf 548899)) (node (lf 15235080355) (lf 1035913683047759900) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1026943867054456890) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058063) (lf 1130525565414785092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537279629) (lf 819754091852234763) (lf 127556906369098) (lf 10537279629)) (node (lf 90067113590792198824411146) (lf 819749697295401004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540187664) (lf 8486511190180933402696) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 25233924214) (lf 6272631650169745866760) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004465171) (lf 900825487650652224) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686381) (lf 98962086772788) (lf 16174686381) (lf 16174686381)) (node (lf 745501) (lf 9150666050922397696102) (lf 745501) (lf 745501)) (node (lf 3195173) (lf 8191029985643268849676) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397517) (lf 1117015861950873696) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935550638) (lf 8855301946572114755638) (lf 105565935550638) (lf 105565935550638)) (node (lf 65427854647335) (lf 138004279803930) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 936830091722801172) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 963856091224653852) (lf 90165859631140) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 8412616103305648078876) (lf 15369281699) (lf 15369281699)) (node (lf 128106595131529) (lf 900825484630753344) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507191877809) (lf 138004682096728) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433745) (lf 1026919680415924276) (lf 127556502880324) (lf 1433745)) (node (lf 1351104630041640972) (lf 8855301941074556616748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12470404365078690807826) (lf 117654858448982) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 25636487262) (lf 792708305905909768) (lf 25636487262) (lf 25636487262))) (node (node (lf 118209782145171) (lf 1116998269764829248) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 8265042163909842763828) (lf 12282388643) (lf 12282388643)) (node (lf 122609909481630) (lf 137997836812296) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522861) (lf 855780695619272716) (lf 3522861) (lf 3522861))) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1008906378532306998) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257893) (lf 1130496975964553252) (lf 15638257893) (lf 15638257893)) (node (lf 3277151) (lf 6493992586751244533782) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074183301) (lf 1116978478555529244) (lf 127554489614374) (lf 11074183301)) (node (lf 56628540203047) (lf 1116978477548650524) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713357) (lf 1035933474257322048) (lf 13624713357) (lf 13624713357)) (node (lf 1666396739890462770) (lf 5903624711100845686792) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 127558247759960) (lf 5435957261)) (node (lf 3288719399) (lf 1008900880974168108) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 1117010363385987158) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 1044942874816839688) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323024916) (lf 1008923973335646294) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 65424633159703) (lf 98963160776756) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589668512) (lf 1130525561656688652) (lf 140752589668512) (lf 140752589668512)) (node (lf 3359035) (lf 675621313871790100) (lf 3359035) (lf 3359035))) (node (node (lf 53328528793629) (lf 8264916049926136627228) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 8855473083357955145782) (lf 15235326147) (lf 15235326147)) (node (lf 16712016073) (lf 137999850078246) (lf 16712016073) (lf 16712016073)) (node (lf 3457387) (lf 936831191234428950) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900799099506311300) (lf 94567328858156) (lf 936845484885590064) (lf 900799099506311300)) (node (lf 1368201) (lf 810742494819418156) (lf 1368201) (lf 1368201)) (node (lf 5302214727) (lf 1116998268758081600) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7231799291609604079624) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 117653516009483) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 8855473077860397006892) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973401673) (lf 1117024657037197402) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 1044957168468213768) (lf 3162383) (lf 3162383))) (node (node (lf 86871888846986) (lf 7114276875) (lf 86871888846986) (lf 86871888846986)) (node (lf 2039989) (lf 1116991671688314932) (lf 2039989) (lf 2039989)) (node (lf 195719848542276) (lf 1130514567211335702) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293509) (lf 747678907909849108) (lf 3293509) (lf 3293509))) (node (node (lf 1008911880453079196) (lf 819740897981153308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613957) (lf 1026930672914726970) (lf 1613957) (lf 1613957)) (node (lf 62129856929895) (lf 1130514568956166192) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 6272613645666841002010) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 131950455947275) (lf 882793492593016864) (lf 1204357)) (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1117015860944044090) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317645164718) (lf 138003608223814) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11611119757) (lf 864790088797028363) (lf 122058542137432) (lf 11611119757)) (node (lf 96218878664867) (lf 94564040261676) (lf 96218878664867) (lf 96218878664867)) (node (lf 15101206729) (lf 8486529204579442917448) (lf 15101206729) (lf 15101206729)) (node (lf 17249018089) (lf 7674584199774221926408) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147925139) (lf 105559156588555) (lf 12147925139) (lf 12147925139)) (node (lf 16174817457) (lf 1080962874132086836) (lf 16174817457) (lf 16174817457)) (node (lf 53332690034775) (lf 1130485978969063432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 6493947545257412608012) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 1035953265466703883) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015575691422) (lf 8265042165009354391606) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407277777123) (lf 1130496975696117792) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359063) (lf 936830092259754004) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 85767946993675) (lf 1071946878650351652) (lf 4630585349)) (node (lf 11611185285) (lf 9150485866255372320796) (lf 11611185285) (lf 11611185285)) (node (lf 127556839309448) (lf 900825485704495168) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789224625) (lf 5534653800828964536328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695883) (lf 98965107064884) (lf 999913472794427462) (lf 1695883)) (node (lf 130304007577771) (lf 8265042159511796252716) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134467) (lf 8486511197877514797142) (lf 14430134467) (lf 14430134467)) (node (lf 17248952545) (lf 1044931879700398088) (lf 17248952545) (lf 17248952545))) (node (node (lf 963870385950048390) (lf 963880280480464968) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 29140480991253) (lf 8855337974269622157364) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338081) (lf 1130485979237498892) (lf 6510338081) (lf 6510338081)) (node (lf 3260721) (lf 76971720097804) (lf 3260721) (lf 3260721))) (node (node (lf 10805829787) (lf 131948912394251) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 1080963973643976758) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835915977) (lf 137999715713060) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 747680007421476886) (lf 3375461) (lf 3375461)))) (node (node (node (lf 73735) (lf 810742500255236140) (lf 936853187506864170) (lf 73735)) (node (lf 10847144912193109417990) (lf 8855446047466539712540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906513037) (lf 8412724209487914467392) (lf 15906513037) (lf 15906513037)) (node (lf 2023603) (lf 855765302187819016) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1026920777309929483) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1080958476085837868) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 123152416637018) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 999873890375745544) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1035945568885194763) (lf 1269787) (lf 1269787)) (node (lf 12819292327) (lf 8486511179185817124916) (lf 12819292327) (lf 12819292327)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 6493947549655459119124) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 8855211860285916020764) (lf 4362346525) (lf 4362346525)) (node (lf 1459205866317692932) (lf 9150666024534118629430) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1630363545429098570) (lf 1130500274902138922) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 1071939182068809750) (lf 3285391) (lf 3285391)))) (node (node (node (lf 352267) (lf 1008900883859898412) (lf 936845485422542896) (lf 352267)) (node (lf 1351817) (lf 810742496966901804) (lf 1351817) (lf 1351817)) (node (lf 7449731143) (lf 8412679177889687191624) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 8191029983444245594120) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 123151745236999) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 9150666019036560490540) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120967257) (lf 9150612004428334268512) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 5903624713299868942348) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 136348770959450) (lf 18143888236565) (lf 18143888236565)) (node (lf 172627285393450) (lf 100061598400566) (lf 172627285393450) (lf 172627285393450)) (node (lf 195719848296484) (lf 138004279771158) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 765693306419363860) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 819740900128636956) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 1117002666804314170) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856897103) (lf 138004279984176) (lf 62129856897103) (lf 62129856897103)) (node (lf 3449251) (lf 6494019610548032061466) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 774704907143184412) (lf 936836689329520672) (lf 1335431)) (node (lf 55528894341157) (lf 8412580074508629049372) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 1117018059967332410) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 138002265997386) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 963869282075574283) (lf 936856480001867844) (lf 647185)) (node (lf 95668988559498) (lf 94565114003500) (lf 95668988559498) (lf 95668988559498)) (node (lf 16174948497) (lf 1035937872572366920) (lf 16174948497) (lf 16174948497)) (node (lf 2056381) (lf 747672309632122888) (lf 2056381) (lf 2056381))) (node (node (lf 810733704834072708) (lf 1026926277217255488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187619) (lf 864790090541957172) (lf 3557187619) (lf 3557187619)) (node (lf 6376054815) (lf 1130494775062216712) (lf 6376054815) (lf 6376054815)) (node (lf 3162411) (lf 693631314334793740) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 1080989264223535204) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 8855337975369133785142) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266394278) (lf 137999447277600) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 6272613643467817746454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 1026906483658555403) (lf 1071961176059789350) (lf 2483200005)) (node (lf 15369281669) (lf 8486466129995403804700) (lf 15369281669) (lf 15369281669)) (node (lf 12175328513094792527882) (lf 8265105220901695832128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8892402629997261095088) (lf 6272523563778688778248) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1433759) (lf 1080962874132037643) (lf 15569977414) (lf 1433759)) (node (lf 6936768500368374268044) (lf 8855337969871575646252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1720468) (lf 8486529212276024311894) (lf 1720468) (lf 1720468)) (node (lf 3162371) (lf 104462732165128) (lf 3162371) (lf 3162371))) (node (node (lf 5972877333) (lf 1026930675263766600) (lf 5972877333) (lf 5972877333)) (node (lf 169328347742228) (lf 8412679166894570913844) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510223393) (lf 1130494775330652172) (lf 6510223393) (lf 6510223393)) (node (lf 3391797) (lf 5682272796012252938260) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 1117024657037197323) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1008906379203444790) (lf 5033730115) (lf 5033730115)) (node (lf 132506789388489) (lf 1130534359360454692) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539301) (lf 792716003695263766) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 94567328596012) (lf 1071961176328224810) (lf 1122439)) (node (lf 12282355879) (lf 9150611967044938924060) (lf 12282355879) (lf 12282355879)) (node (lf 129756332376204) (lf 8486529200181396406336) (lf 129756332376204) (lf 129756332376204)) (node (lf 1859795) (lf 666607517547266056) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 1080963973643681803) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1008900881645305900) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 125351439925338) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 1044946173351772168) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 1117010364392734806) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642742935) (lf 8486529193584326639668) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 1130491477466808342) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 720657310145576980) (lf 3408193) (lf 3408193))) (node (node (lf 6510092321) (lf 7379508363183486566428) (lf 6510092321) (lf 6510092321)) (node (lf 15369543875) (lf 1008911876090232890) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164155175485482) (lf 1130514568553513002) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3441009) (lf 8191291199919214952470) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1400971) (lf 94567060553772) (lf 107764890779716) (lf 1400971)) (node (lf 1908913) (lf 8855247897879028072492) (lf 1908913) (lf 1908913)) (node (lf 16040730831) (lf 9150548940839411433544) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 6051252706886319079432) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 125351036928011) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 8264961099116549947444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376087579) (lf 1035953265735155812) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 855765302456254476) (lf 3490073) (lf 3490073))) (node (node (lf 1946378261) (lf 1035951068658057312) (lf 1946378261) (lf 1946378261)) (node (lf 12953559221) (lf 1116992771199549494) (lf 12953559221) (lf 12953559221)) (node (lf 1062977070778040484) (lf 1130494776270176282) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490121) (lf 792714904183635988) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 819740901202378780) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 1035945568885194810) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449960551) (lf 138002669486160) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 127553684160538) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286727) (lf 3408255) (lf 855777398426517536) (lf 286727)) (node (lf 15235063971) (lf 85767947239452) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 7114276922) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927759) (lf 1130514570298343492) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 1116987274648551468) (lf 15570812998) (lf 9887652990688889487364)) (node (lf 32438747488291) (lf 819749696221659180) (lf 32438747488291) (lf 32438747488291)) (node (lf 62127843434569) (lf 1080973869248626760) (lf 62127843434569) (lf 62127843434569)) (node (lf 1117028512710705334) (lf 720650713075810312) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7748434236364146507923) (lf 131948912001035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 9150404814656219037748) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 6272568601973985820684) (lf 3391773) (lf 3391773))) (node (node (lf 1946329101) (lf 1080987064931844192) (lf 1946329101) (lf 1946329101)) (node (lf 12684992669) (lf 8412580088802280210486) (lf 12684992669) (lf 12684992669)) (node (lf 61029808365607) (lf 137999044624410) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293515) (lf 7453367392674450538516) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 85771235573788) (lf 1071961175925571620) (lf 1335443)) (node (lf 10773348923200854310916) (lf 7896107269240841109532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460473106039078920) (lf 136347495776314) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507192074449) (lf 1130525566220091472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187979) (lf 1008905279020367883) (lf 936856480538820676) (lf 1187979)) (node (lf 26941055082509) (lf 864785692495446060) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1008923970718351446) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652382) (lf 765686709349597192) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5838725143) (lf 105560230330379) (lf 5838725143) (lf 5838725143)) (node (lf 12282405043) (lf 9150449850652492824628) (lf 12282405043) (lf 12282405043)) (node (lf 123160269340830) (lf 137997836664840) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391789) (lf 855777397084340236) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 1080990363466727526) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 8486466144289054965814) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404901) (lf 138004279853088) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195229) (lf 8191075027137100775446) (lf 3195229) (lf 3195229)))) (node (node (node (lf 10000375941) (lf 85771235967004) (lf 127554489466918) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1035913683048022044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513099) (lf 9150548936441364922432) (lf 15906513099) (lf 15906513099)) (node (lf 974899) (lf 7674476113383164837896) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 100064886734902) (lf 999913472794493008) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 8486466138791496826924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 8855473100950141190230) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7674728314962298044424) (lf 3252619) (lf 3252619))) (node (node (lf 5972959253) (lf 1117002667811340360) (lf 5972959253) (lf 5972959253)) (node (lf 846776247694688404) (lf 1008905279020679220) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 141302345375905) (lf 137998105100300) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 855766402504769556) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 7379472334386467536924) (lf 14966841503) (lf 14966841503)) (node (lf 5570650179) (lf 8855464076158700388406) (lf 5570650179) (lf 5570650179)) (node (lf 136905372803273) (lf 137999849930790) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359083) (lf 882787995034877974) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899086345) (lf 963864887586111532) (lf 1071961176730878000) (lf 4899086345)) (node (lf 1368229) (lf 1116978477548781596) (lf 1368229) (lf 1368229)) (node (lf 5436465223) (lf 8855473088855513284672) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 6124994647185017716744) (lf 991351) (lf 991351))) (node (node (lf 14026940553) (lf 105557411708939) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 8855464070661142249516) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 1117019159478976602) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 999873890375893000) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 126450683035659) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688375) (lf 8855473082258443518004) (lf 16711688375) (lf 16711688375)) (node (lf 15504007331) (lf 138001461198870) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 7231871355800711905300) (lf 3178821) (lf 3178821))) (node (node (lf 123708011454621) (lf 810733701947621404) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 963880277192015930) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 1130534359763107882) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 1071984264730230806) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 104464342777888) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 85769020981276) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1035951066443415610) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058031) (lf 138002265882694) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11611021453) (lf 98959939239947) (lf 114361960693840) (lf 11611021453)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 1008916274808094792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161176) (lf 6493992579054663139336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3557007381) (lf 963875882433953856) (lf 3557007381) (lf 3557007381)) (node (lf 106114751766673) (lf 1008905279020417076) (lf 106114751766673) (lf 106114751766673)) (node (lf 794653) (lf 1117024657037197418) (lf 794653) (lf 794653)) (node (lf 3227941) (lf 5903651734897633214476) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638235) (lf 1117015860944044043) (lf 103914654638235) (lf 103914654638235)) (node (lf 105565935550622) (lf 9150449851752004452406) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400242012121219142) (lf 1130534358689366042) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 81369766608916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 963856087935844363) (lf 936838888352776228) (lf 872488965)) (node (lf 125905692565667) (lf 8486403079600620503068) (lf 125905692565667) (lf 125905692565667)) (node (lf 127557309112516) (lf 8265042170506912530496) (lf 127557309112516) (lf 127557309112516)) (node (lf 132507057856721) (lf 138004280361054) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695889) (lf 1035926879402246196) (lf 111056580591686) (lf 1695889)) (node (lf 1351106279510409228) (lf 9150449846254446313516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761491) (lf 1080981565830021206) (lf 1761491) (lf 1761491)) (node (lf 17249018097) (lf 7674638242969750470664) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782210711) (lf 1116998268757737483) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8412616116499787612212) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 1130525561388253192) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 909831587729326092) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 12953460897) (lf 1026920777310224438) (lf 12953460897) (lf 12953460897)) (node (lf 136905372803303) (lf 1130500274499485732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 1116978477548142603) (lf 1071947978161979430) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 8412724189696705167388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906463885) (lf 105560230543424) (lf 15906463885) (lf 15906463885)) (node (lf 2056439) (lf 6051198663690790535176) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 100061598367755) (lf 130857453863000) (lf 2214731785)) (node (lf 7449485359) (lf 1026915279752085548) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 9150666042126304673878) (lf 52232641372183) (lf 52232641372183)) (node (lf 3416479) (lf 909801896486158344) (lf 3416479) (lf 3416479))) (node (node (lf 1261056275651919880) (lf 1026938371845161046) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1396180759362289702) (lf 1080962874132348980) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1153045214564843680) (lf 138004279689228) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391803) (lf 8781325800401094754324) (lf 3391803) (lf 3391803))) (node (node (lf 4362346527) (lf 8412490002516081475612) (lf 4362346527) (lf 4362346527)) (node (lf 1613893) (lf 9150620988537844842550) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 1130525563401519142) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506539) (lf 82469278236694) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1138699) (lf 1008900880973791239) (lf 96762929397808) (lf 1138699)) (node (lf 1908903) (lf 7084360466799689891884) (lf 1908903) (lf 1908903)) (node (lf 6375989323) (lf 9150666030031676768320) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 675614715594063880) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 117657073008698) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 9150620983040286703660) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120901719) (lf 8486529217773582450784) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 1071984263790706696) (lf 3211535) (lf 3211535))) (node (node (lf 85772310036618) (lf 9329000538) (lf 85772310036618) (lf 85772310036618)) (node (lf 2040001) (lf 9150666023434607001652) (lf 2040001) (lf 2040001)) (node (lf 195719848542244) (lf 1130517865746268182) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162439) (lf 8781397857995132813332) (lf 3162439) (lf 3162439))) (node (node (lf 8265006124671624773776) (lf 7084369465202851627036) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543813) (lf 1035937872303685690) (lf 15369543813) (lf 15369543813)) (node (lf 7584211051) (lf 1130517867491098672) (lf 7584211051) (lf 7584211051)) (node (lf 3375481) (lf 6493974574551758274586) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 882793493800976416) (lf 1335429)) (node (lf 55528357404707) (lf 7896071240443822080028) (lf 55528357404707) (lf 55528357404707)) (node (lf 48933166964745) (lf 1035953265466703930) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436039342) (lf 16846225478) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 6346382602072256233604) (lf 900818890580885556) (lf 15570813016) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 1008900880973905964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174948553) (lf 1026930673317609544) (lf 16174948553) (lf 16174948553)) (node (lf 140754200477928) (lf 738665111585325064) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537312389) (lf 105562445135936) (lf 10537312389) (lf 10537312389)) (node (lf 8855301943827497320592) (lf 1116991671687921716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338139) (lf 1130488177992351752) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 855768600991186956) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 1080989262411497479) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 8412616117599299239990) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 1130500274231050272) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408215) (lf 999880487445659668) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 85771235835932) (lf 936853187238428710) (lf 1409392645)) (node (lf 15369347237) (lf 963856088204754972) (lf 15369347237) (lf 15369347237)) (node (lf 127557309112456) (lf 8855337980866691924032) (lf 127557309112456) (lf 127557309112456)) (node (lf 141303419117745) (lf 5682227753418909384712) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302663) (lf 98963160465419) (lf 127557308121158) (lf 1302663)) (node (lf 95119232770189) (lf 8412616112101741101100) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1008923971389489238) (lf 14430134419) (lf 14430134419)) (node (lf 17248952513) (lf 882809989696618504) (lf 17248952513) (lf 17248952513))) (node (node (lf 963870386419851398) (lf 963880277192015883) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 169328347856932) (lf 9150485879449511854132) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 936825694213242892) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 136347495776267) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 1116992771199811638) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712016103) (lf 1130514568150859812) (lf 16712016103) (lf 16712016103)) (node (lf 3391845) (lf 1044926383081701398) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 819749693805658123) (lf 104465013866538) (lf 188423)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906414733) (lf 8486511185782886891584) (lf 15906414733) (lf 15906414733)) (node (lf 2056419) (lf 7231790284410349322248) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 1116987273641672748) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 1080987063388209242) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3547567) (lf 127552476200968) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 1035945571368353878) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292311) (lf 1008905279691817012) (lf 12819292311) (lf 12819292311)) (node (lf 7181475939) (lf 138001461182484) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 6272613642368306118676) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 9150359765465805717532) (lf 6509830173) (lf 6509830173)) (node (lf 13490495683) (lf 900825483422728250) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545429098538) (lf 138001461362730) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309935) (lf 909809594007109654) (lf 3309935) (lf 3309935)))) (node (node (node (lf 614411) (lf 1026915279751708679) (lf 999895880608448560) (lf 614411)) (node (lf 1908901) (lf 8264952087519248678956) (lf 1908901) (lf 1908901)) (node (lf 7449862223) (lf 8486466154184659615816) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 1044917586049024008) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 123154362794042) (lf 5570256915) (lf 5570256915)) (node (lf 11215908654132681342992) (lf 7084369478396991160372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901705) (lf 9150621011627589025888) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 1026943867054456839) (lf 18143888236557) (lf 18143888236557)) (node (lf 172627285393434) (lf 1008906378532044854) (lf 172627285393434) (lf 172627285393434)) (node (lf 128108474425541) (lf 1130534358420930582) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 855780696156143636) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 117653784674362) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856897071) (lf 1130534360165761072) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473785) (lf 855777398023864346) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597575) (lf 810733698323546123) (lf 999887084515426336) (lf 1597575)) (node (lf 55528357404677) (lf 8486367050803601473564) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933703852041) (lf 126450951569466) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 1130525565817438282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253963) (lf 98962086723595) (lf 107758045675588) (lf 253963)) (node (lf 1417261) (lf 1080958476085575724) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 8855473093253559795784) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105581) (lf 747672310840082440) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 1026926274868150283) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 8265006135112823734324) (lf 3557187603) (lf 3557187603)) (node (lf 105784551419033653416149022) (lf 1130496974085505032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 6272613637970259607564) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228692) (lf 1117018060974129252) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953575613) (lf 9150485880549023481910) (lf 12953575613) (lf 12953575613)) (node (lf 1071984270166999206) (lf 1130514567882424352) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473755) (lf 855771900197208086) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 882796791127900198) (lf 4630814725)) (node (lf 99517413499013) (lf 963856089278496796) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328519692063694858) (lf 8412679173491640680512) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9445818464107209818288) (lf 6493884492663606050824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1695903) (lf 1116991672695062580) (lf 130849266401350) (lf 1695903)) (node (lf 8707709976289488486564) (lf 9150485875051465343020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14094467220) (lf 1026938369899003990) (lf 14094467220) (lf 14094467220)) (node (lf 3187075) (lf 999903580008464392) (lf 3187075) (lf 3187075))) (node (node (lf 2214780937) (lf 1035937874518523976) (lf 2214780937) (lf 2214780937)) (node (lf 12685058227) (lf 8486466143189543338036) (lf 12685058227) (lf 12685058227)) (node (lf 12986944728738332016672) (lf 1130496974353940492) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424565) (lf 5903633724897170210836) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 1117024658312331376) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 8855446061760190873654) (lf 5570601027) (lf 5570601027)) (node (lf 16175145189) (lf 1130496976098770982) (lf 16175145189) (lf 16175145189)) (node (lf 3359079) (lf 104463671541782) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 864785690750451723) (lf 882798991359115306) (lf 1237127)) (node (lf 15503581351) (lf 1035913683316555804) (lf 15503581351) (lf 15503581351)) (node (lf 129755929673868) (lf 1026926275271098432) (lf 129755929673868) (lf 129755929673868)) (node (lf 1859763) (lf 8191020976244990836744) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 8855446056262632734764) (lf 12819226795) (lf 12819226795)) (node (lf 135254360342678) (lf 1080989262411497562) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227913) (lf 936823495189987336) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 1117010363385823243) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 1026919678201331764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 1130493676490096662) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 8781370836397368541204) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919820304) (lf 7896017197248293535772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543875) (lf 1026926274868150330) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 1130517867088445482) (lf 16175177957) (lf 16175177957)) (node (lf 3457393) (lf 999881586957287446) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1663115) (lf 94565113888779) (lf 107764890927172) (lf 1663115)) (node (lf 1908873) (lf 9150395803058917769260) (lf 1908873) (lf 1908873)) (node (lf 14966972619) (lf 1008916274136957000) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 855771899257683976) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 125353654517818) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 8412535051706494795828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586635) (lf 8855473108646722584676) (lf 6107586635) (lf 6107586635)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 1946378253) (lf 1035951066443415563) (lf 1946378253) (lf 1946378253)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 1062975421309026468) (lf 1130496975293464602) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162443) (lf 8781442893991406600212) (lf 3162443) (lf 3162443))) (node (node (lf 3422871587) (lf 8855256896282189807644) (lf 3422871587) (lf 3422871587)) (node (lf 56630687948871) (lf 1117010363385823290) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076833871) (lf 16845881432) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 127553684307994) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p33814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc8d78391017e071c0e184431c6235dc71180f50a0e05928d7c09f074246ae34e869b05860b1c03e82df23590c3e04f869d0d36029c05580ad07220c3c8d582c3058e46b6101829ca357023c04f51a58ffa1dba3c2c46700b606c405286ed0de21afc363878b0ee6122c28a84008d931ffc377400982ca1c0438286c30d921bbc3c280a5001210ea1d3c1b905b20e9c1c846fb80f605b204fc09f00ba02e469991a9234a36a204fc6fb235236a404f8df707420e341ab8d7704f604fc69951a983720e8c1c8409fa2ee379c04f82a11b7a1bec6d482751a6646968d481c3234946a61ca91a786ae469609f8d76a34706fc8a046fb813e45dc6f380bd05b237dc1508dbd0df60e341d18da9232a468613a8d32a32b051409f8d591aee1c2e07c81308df702b405991771bce027c16c8df7054236f41518d510092025c1ab8d7704ea34cc09f8da9032e356413a813b1a65077e3fe86da813f1c2c8ca81df071a0d5c385919503be0e3404f91771bce35dc37d83690ce22b5c35490e121b9465632c864f038e070c71891951aed077e0ef91a2a32b386427184cf1581077e1cb91771bce1c2c54a8ad3051221b4434809f00ea077a385d1770e16379a0efc0ad01820b646fb81df23270e8c6d4517f900a1f928bbc07d23251c2e8ca839722ee45fc04f80750e1638c48ce80ad0166030416482e305b2374c6fb805923491c2e03a9195072e45dc8bf809f0e1646761ab83948e1745ec05982c905c60b648c38dd31bee363c02c91850a0e1c2c065919d1c4546568ca9176a33b38ac2248d50a2ef45fc04f8d77233a38c48d0839101820b7c2968de7098a1bee37d80ef01ea45da8d0d19d1c6235dc02b917f013e0e5c8d080ad0166030416482d905be37dc6f38075234b077c3858da921f638aa8d0d17f2345444603f9110a33b35dc02b917f013e45ec28d919d00ee141c6c7807b02e2464c0778de70df60e5c8d091a386ca0e528d0c07b02da027c05680c105920b646fb81df230a36a4065818d1aa11bee02b838d07220d2416482e30256374c37d81fd049e467e3658718a33b145c28d851322fe1a6432c864f1c4601fc2718ac309fa363c0b681710052110c06084790722466e0f3854ea2ff1a7434c86590c9e02ac05881c7038606fc0dc8e311b1e36a428d85170a0e45fc71184e313922b0c0d084490a9d466640387c990021f228cbc719014a1b2c37a519586ae0e328c9c2df0531027e8c78da9013e363c0d78d7723230d5c716c3a30719027e8c78da9034e027c04d807b02da062c0b9818d1ab2354401b80830dce1b0c398918f1b52069c050809b1c5a0e441cb83a705ee37da8c7c1a7035206ac6c78d77231701ec8c3518983fa093a716c1a70166030417182d905be46246e98df71bce38c40fe852923160e348c78d8f02e203fc07d8d771ab204f4716518f835e46361ab8d76a317069c050809f01360e5c8c582f71b1e1cbc0d486bf1b521c740f3828d02c2055c4e5518b82da05c40f380ff1b5206ac6bb5189836606c46bb8d8f230f03fc0b8518585ee460e05287358e5e1ff4376470b81b20bdc39786bf0dda02942338e1883bf035417b872f0e6a1afc36486ed0e1602948bd8e310a5214bc0ef817322fe05b46c751818af609dc2bf517f82e605d40bb8d591aa245f60238096a2f711cc70c47df815602b41ca46d38da61f7a36cc6670db21aa28bcc3eb0af545de8a08d8ea2eb0f9425d5173890a11628a0c07b02e1438e33390e2871f199c346438d871e02f41c6474b85ce186c05f83908daf1b5c3a5420da2821d32105c20b041a198a8b8c5b50d2d45be8a886d98db2200a8b6c08d08c145ae334868aa2d3199c355513da27a1d328b3c31b22cb1a3c8b1c33922c31fc48afc8010e791b463f986d10ebe0e6236cc6d90fde1a3a8a2c1c7228a0e428aec3e10975456e0848338a2b3042425e513b8d5e44ea8abc6670d1d4556102802ca2a71b643ad514d895e45328a8c6730d55453e0ee839aa29b046425e514b8db21d6c1cd514987360d448a3c75b0e8b20143a25145818214aa39fc73f07361b443af514390064506402873aa27f0c6419c47e982520d4237ec7e90c991b5636a86fca27b20143f7513b8b5e1a5a2e3c5c70d2d44e60f38550a26f1b443a483508f2b20143ca51358fea1cfa899c67909d244c609484d2a25f195c878512d85ea076c1ce512b85ba0a5a894c5e507d61162893c6b10d2d44961ea800f0ece1ff435e51238d4e1884890c803100a1f6288fc673069d447607c811ca2370bec88cc7130ffa1cba88bc37f0d4944562098ed6a2270174071806c840f02d405d802c840b08141038662a22311fc221510f868a0472886c4830185442e07181b703d507ce87d852683db07cc05581eca21311ec25151078802122c882c76f22071ff43c544e189c2194c26d51018d32154287fc5470d4943f62a086a48a4f34a42838d2e8a47149c05f8522a1f706ec2a1847b0a51091602e80e7085601b2118c245046200b287cc66d09ea1a3a87bc5e90cb243d61c386a4a1e71964878c3810d4943be1708298a1db1a342b790eb8fe243a640087b6a1cf1964872c5e90d49438e34686a921c31fbc86fc8051005437633584ef0d1d436e336868ea1b312c4259802ca1af0bc431250d586420dd2869c20905ba0992868c3fb0841) (ReplayFast.packedGroup 6 0x1bb437886bf0d8e1b6c3b991bfa37e01a2880d1e32201479e3f68772a203070c02f86590c9e0d5c8c88395026e4404060852909b1479621684baa3c710ac8f0c6590975477e205865923ae10ac25d51db8e321ebc3ba51d780ea474c32786570b4a0b3c34d86990c7e46f48eb8d410e261c5c35f86c70e5e1bc48ec861f1c22362c7138475036202928eccd0918420a1417d51d780ea0b3c6e58d7d1b9e11ac30f81b11a12308405282850dea1cdc17d51d380b2016c6e351bd80ea0b3c8de846b0c3e34246728c21050a0bec39786bf0dda1c4c0528d4102c235f28decdcb1c22350423a87190d961dd420184070782131470d8e2588fe14b204ec0d5013a35568c88da4813b035404c82cf013a35048c88d929a8307f4128409d81b2035404e80990e321b2c3ba8d41232236726a0c40b0806101c1dd84c71c4a10ac7054af19a822bc48ed8d549be3131c6f8517d8782100a6aacd21019e46446cb443f8ba6141c21f4af19a8203145788d6522fa476c69080cf1b2e04ec6aa83a3032e07a28c3c285184135066a081c322fb06e48e94d4195e201e40048dc1013e475c8f08dd5236603048c38d4122f9461e0fe82d500b2477c8c58d8123b20b5402c87170e321b1c36586f10eea02948c381b11b2e37cc87d91bd1bdd478616f91b2a3bb162c20151d780e601d46c08dd522820b7c013829ca2fb476416a8059014a1bc4363871723aa45f48e9cdf504fe474a8eac059049e46240fa8dd505be0a728bec3491c59350603c918722fa469c6cb4af1813e47640048dc105aa01648d58d4122ee01c46ea8af1071a47748f091d7014a0e5405980c1230e365c8ea8d6522fa06cc37d8df303ce14a28eac1fd05aa01648c58d811bd606c42c58df304a243ec8ea8deea30f06a40d58d81230e35928f0c1fd05aa016437886c70e2e477e128858b1bd54776578838d1a8203241d18d9695e300246e091ab22ee37540fe8d41013e476416a80590692093c38b86c70de22bc48ebc071034e06e405280c91b2d2bc68eb8def1b8246ac8bb8dd503fa0b5402c8349049e1c5c36386f11a8201c48ec8af1014a031c69091db84fe37d28ecc4751bd52bc6578918b1b0206c40d48df321f6365a8ebcdc1235645dc6ea81fd05aa01641a4824f0e2e1b1c3788d4100e2033423580a5034e2bc48c58d81036237cc8eac05900e211ac16a87170d8e1bc406680a5034e1c6436587750e2a1b0c3c091bd08fe37b46f585d323a30f0421e51bd88d6016429684c51be237ac209858b080d2bc60d38d6522fa450407d8d55027a37c2004c2e30012069c8d942b795da17f45784009813e0adc00482e323520b8c1aa826d071a0e541cb81c7038647448e991bd1a7234d409f8d10a3a7365c690813f1ac946f603a82a3019646f28e8c47708ea385215bc009235645dc15b51cf81de03d48d18d7e85fb0bf405251cd8106472e17b86e723931ffc398400984ce00228e3cc6b0bfa319a8e2c6f923871fb437842fd8dea0bf439bc6cb0e6d47060d781b11ae546fe0028402a37b0b3c8c2805700b635aa8d0c07300ea35fa8c7c0d901a234aa1eec3dd0af5374e6e98df7054245f66c081af1ac937de6bf81af1ac5374e6af81af1af536ce03c819722f90026171800900c2195c327835504ca09bc2cd42b784de3792004c027234600ac00b869d0d360b8c03c8de7057e027c34c825904b60e343ef8395072e025c05f81a7038e070c0dc8173088609b4137863b00120adc6b28d5f1ab635b46b982a10ba6141c56942b780ae0adc2e98db315e217cc5754db39b660a846dd4db39b2e04fc69040098012358a6a8cdb31a3610446da42b785a601d46f68db71b3e387c15080d508ee4612004cd951baa35fc6f18ddd01aa0b3c03980f508ee141c004409f8d3a1a6c04f8d5100f20adc04d82e31ba60afc6f3c2090539374e187809a9b7b160c204430f8742464a04dc2b71b7a374c0fb8059013e0a7c34e869b061e026c05081a7231e36a41d38df7057e0b7c1ca839106920e5c8dc430f9ba60c3c6fb82d9234246c404f8d510566379c168807500b2071c718917b014a1bc4363871723120d246ac51a1861e37dc1d38da9019e09ec6994d5987420e32187c2b71b7a374c0fb8d5100f2027c14f869d0d360ba415f82df053a009c8d18d8f00e60c3c15c80d5235236a2187c2df1aa201e414e801d061e118c8bd80c3038e38c215cc2cd00b202948c286f1072e1b1c1c687170692093a15bcd51013e0a7c15b82b91bce37dc03a82cb1ab2069c0e381c3037238c46bb8da922f6015c06a80a50de21b1c38b91a11ba646148ddd189072e0d241c651a19ab2069c6a8809f056e379c03a82b91bee0b2c0e38e3122f6070c6bb8057037236a406a80a50dda1afc397829f05ee46561cb919386aa0e328c6c3550729077e0ef87129ab346846a882751a6646546d4830f232607a40cb8d59027646328c9d1952325469e0c686faa34346547168da8a32b46848d980b9234e46528dcc2f72232093a8dbc7fd0e2546ce1ca8365072135466a880b1236d354604f91ab074e36a434e869b1aa20b148db81c31aee04fc8d951b7813e46ac8dac2d9236146ce1398d32a3630e841c851af8ffe1c026a8cd51013e46ac1d38da90192463c16c8071053e0ac414e8dbd004e00ac01c91a31b1e05dc04186e50d7e)) (q (ReplayFast.packedGroup 6 0x1a6c34c87b705f61cbc35f829115a633a48d584490c7d1ede15082771b550a4e04f80090386462c04e81f30b12446c8d0829285f3388415082771b6d0a4e04f858b03fa016457882cf1c1e0a4c3db828f0e3a1c7c35f86c30e5e1c548c48349071a0e5c17c82f70c3e032c4b5ce110892351a3dbc5fd013d0a4e04f858b1c2e2bc4167869b0d320a841518db51a8e09e4224863f1c22463c235861f0bfa07f402c8ce9184a0a4c0b086bf014a1cbc37882ff0d8e0e5c38b838d069246222c4cd7d0b0b162c6c341f3a236070c8c591a115e2002404f85d303e635f46c68585054209dc6bd45858386462c6c681fd00b20b3c147871d0e3e1afc361872f0e2a46241a4838d072e0bdc068827f1a2d07ce04f911b03860274578800903e6462c8d085d30b12371c2c285d30a061a7434d87b7042a0a8415f8ad28b1311c4167869b0d3206c428385f319d218ec2e58dc7190a25ac1e083fb08821e0436186ef0f56029428f80c501aa03442978d931a3a475c88542918dda1c74147829103f205846d580a504f2034468e41f3813e446c2e981c32316468404e8af10b0e07cc2c482a10a061eda149c6ed0e3a02940b082928f6f1a6c34c85f319d218ec2e485bf19d633742b791690d9f437c3da458983fa01642e982cf051e1c7438f86bf0d861cbc38a918906920e341cb85f305f1108e326917f0f6907ce04e809f0b16161c2c4911b0ba611c40e1918b23422bc434e869b0d3206c428385f319d218ec31f85c90b7e172c2428ceb19ba32148be80d1084607cc56944238cb20a842b787b70d9e1de42119187879e12ea8bec1fd05720a84876511b813a027c0048dbf0b16376a703c349071a0e5c2f982fe9bc301d402c81fd1a820a3c38a87ff0e3d07ce13b82be839b470c38b415780b2350204ec1c32316027c57882cf00121a6c34c86570c9e169404e8157039a07cc1508de1051618ec31f84492236174c1428e0f1b6e2fbc13c8d2908a61044703511ba3ea474c671860b0fa61b1c38b8d411afa140c6e44de1854201d48e982cf0c3e478c179828519c637842fc8449223602940b08d7b04ee363288dc07523a61bbc37886c30d8e1e0438b8d411b8e47446e44de180ea474c6e58e111b16350423a917d0e2d0a2e8c38d0883e707340ab80750012474c32786570b4a070c8c5809f15e20b3c34d869903e635f40fe8d410e261c5435f86c30e5e1c7c14785d31b12112431f8d8b01b2187c8ec41f38d36055c0f981cd00ea00248e9864f0cae169404f8af1059e1a64145863f1bc2187c6e581fd1a821c54361871f0bde0a3a6f0c09523bd0a2e0ab81f3039a01d404e800923a6193c32b85a50386462c04f8af1059e0384224911b1bc237240fe8d410e2a1b0c38f828f0bde477c8eb828aa2371a7434d8283057e0b3c34c861d0c7609e41458de18ba6140c671428b9b9234a46a080d1223507ce0e6815700ea0274004864f0cae16940e1918b15e2027c34d869915a22a6c57591f70516174c301863f01c211246e48d8902c2057c15c89d101aa03448eb81f31b3d07360ab80750012474c32786570b4a070c8c5809f15e20b3c34e869b0d3246ac8c881a123fa47fc15180cb15a22a6c57591f713a20a2c31f815f1bc235f46bc8adb039a0ae28ffc0751a7a34dc69c8d4101aa06a48cb51fd88c611ac23b84751a8e384470a82a30a52378624c91f68d9717bc15b41578012474c04f8af1059e055c8f68dbf1bb6347c23a80d10d9634fc88084171bc147ee0d4817723df02940428dd98dda1ff437246cb82ae47b468f8ddb23de10542088ddf08a637620abc1c323d6027400491d30c9e195c2d281c32316027c57882cf0d3a1a6c34c91a11b7e35fc6ed84750d96039c8eb815723be18ec13c82bf1b5a07dc12887130d7e1cbc8fc8d3f01960a9c17d51f980f2010404b4157859e1a7434d8de504f20afc6d681f704a21c5c36386f123c6055c2f78a5e82af055c0af80a505e62b428f1c5ef183d477e6728c2102be29828ebc05f00da1a74020804303451b2e04f8ddb013a002432786570b4a2bc434d86990c7e377c30f8c9f0826378204ec00923a6193c32b85a50386462c04f8af1059e1a7434d869908161b2c8d59177013a34fc6df8d7f1bb6032c23a91011a3e478c31f8ddf0c3e3394610815f14c246440d05101805e46fc03482510db6003435f876f080502760e1918b0d9646ac20580090c9e195c2d2809f15e20b3c880809d23be125c8eb82a323ef2bac2f78aeca3af474c69e8d471a22350423a91be813b035406880cb1a72344487d809ca203475c06c80cb1a951b2e20580090c9e195c2d281c323162bc404f910123da46848f786cb231e475a365c449059e47d436580d501a2346468b8d2903e6174c67151f588e211d470746cba3a61b2c6e38d871c1e35042e98717183e338c8bec6c702c247c2365d1f51a821c648df86cb1a521dd48be51f59afa37242e983c1183e338c20181610d9b1ddc05286cd0ded46fe38987190d7e1b2c36d8775237d47be00491ed23a6193c32b85a50386462c04f8af1059e36fc6ed8d1f08ea03448f784491bba0f04201876f0eea1afc36586db0e3201a40018250a3e71b1c8f8c6f1014947be34d86990c7e47a28f6c1c323d70b7c8ce51e9a31e0b3c8d08d7f1bb6377c68f84750c3e33946108161014a) (ReplayFast.packedGroup 6 0x1bc436386f902561314267852d1b9d0a2e1008009013a35841d1911a84030a44179809f15e2002434d86990cae193c10082770c761674710827504ee085402c82cf0fa60adc14591f7235608cc22486bf135233946108b670c06384418d81611b230cdc10683769aa320143a646bf8c3e38a2145c2b705f20a2c8f182851bc90ade2c58e1685170a2c6f2420185220bcc5788009013e1a6c34c86570c9e080431d859d1b761a6c34e8e2105f20afc15b85ed1bca0a848fb42b7856e0a846f242f980fe0b7c14e802b088602fc8d9420184fe0164179809d013e2bc416780090d361a6432b864f0b4a0be435f8db71b6a346c3e984750b16354431f8db90c3e105464f91bf0b8a1734128825519fe3434100834d21d9354668d8db500b211242228d3b1aa2440235fc09f15e20bcc02c82cf001207dc35f8d2903e647d470780d104a246fc6afc4171c391afe04f8af1013a0bcc17c82910bfa2bc43e981f70012193c32b85a500b2027c16782510d7e349c0a18e129a8b0f2423047d381a2032c8c784491a211afe04f84750e261afc39786e515e21f4c6a28449088a34446928071054e00ec0434d45813e2bc4167869b0d3218fc695861f05f6476414f91771a3d1f4e38986bf0dca01fc01991bf082a104409f87d31b4238248d483c90182110a3e9c449088a3514361c071054e021a17cc059059e35b46af8d151ad607dc06884750b1609448df8415082235bc2228d6885230bcc04e809f15e20b3c004917d0fa60a446b08d7504ee35ac6af858b05423782148c00915e20274179917d0fa60a0c03a864f071a0d2404f869d0d36195c02b82f900fe16943618dd11b2209dc8d482bf1b560304150844315d600a414891a31af91b0e004864f0cae027c57882f322fa0e341a4809d0fa6015c2d2828300ea0b3c0fe91890e2a1b0c38f828f05420a8c6fb8d9104fe09dc0dc8d3b1b6a346c8d3847501a2374c7034df78d361a6431d91c705e2385c2c58d0885f301d41678dc903fa462438a86c30e3e0be414747d3813e45fc3e98ddd1b9201f416f8299053a46a41c8829f03ea367c0d381c7037e035470f8d8908ee01cc15c47d380ae0e341a4809f059e195c327807f0b4a46ec06082df088636fc6ed802908ea162c8d18c65134a09546fb87170d8e1bc43e980a505ea182a8ddc07f0cb2193c1c880bf038e110c271802b053a46ec6df517f9ada358c03f82df053a0e4401580bf088545f6179809d22fa45fc6b68d6300fe477a8bfd17d05e602745788009013e195c327917f00fe16948e18dbf23bf0b7c14e802b08860d948e9c0bf0729470e03f8057059e0d941d191c301820b7c2218ddb1b2a00a41dc84750b1603540d591a3179604a42048773234247ca8e1c07f0cb2193c1ca80bf038e110c271802b053a46ee6ed8de30b16133c662517f9bba372403e82df05320a748d4829f004e07d46cf91a306ca03540d58d89072a01cc0e382b908ee387a8bec075013a2bc4004809f074636446e88d751b4e06ac06a8e0708ea385a6c8c09d001236446b0917f1b253646578827f1aa609dc03a809d013e0b3c8dd82a11abe36440d58db508ea381a6a9c0d501a23462179caf12386035406882f30746474a179d1c322fa354c0fe809f0ba60164238807715e20b3c34d8699071a0d241b491890e2a1c5c36186c70e3e1f4c14782a105de0bcc6368c6b0c16199c31d85bf0b0e43b462f51c3813e354c2e991c322fa11c403b8af1059e381c0d381ab035e46ec15082a31b22477c13b8d7b234e34ea8efcd4f234e36328e3cc650be6471a6c8cda704ee36428ddc1fd00b20a3c38e871f0d7e1b0c397871523760bda703c059059e029437686f10d7e1b1c39787171a82381c8c451d7866e473e8b0868c9aa7470c8eb91771aa6365409f8d1f04fe37926a9c09f15e2027403b847122fa470c8eb91fd1aa645dc8e78059059e06e48d483a3015a03041c6834903d205cc8ff91a71a7e0a9c8ef51ff80ee37dc6bf80a50dde1bc436186c70e021be40b2812b0a0e13142968de2a3fb45dc06280d501b203440658d951bbe347c69f81b907460174020806d092a07c26a9d17723fa06ac6fb8d531b2947f615c81f723bf477c6d64d53a2ee06fc8a080fb1aa61bec0b98059059e0e8c8d3838d1a7e0d2401b80830dca1b9c35f86c30e261cc412a91eb8be60bea8ebc69d0d36475c15f91df84ee37928ebd1ab00f20a7c8e1917d013e11c403b8af105be0a748d4802703ea468c8e882b901aa03448e9cd1904fe369a8e8c1ab035e35e28e1d17d013e11c403b809d15e2470c6b1807d05be0a6414e91a9053e009c0fa8d5d234603546ad81a90571470e03b82cf0ba607f46ba827f04ee34546af80d10542378414785f323231c7c8e482faa3070a8469d51138086444a8bec09f00122bc404e917d1b7e174c6b0869d0d36460c6c983a3071a0da41b18dd104fe09dc68e82bf1b560a845798a9d14f6199c09d831b22c7458c3465183801202741498d60a2ff09fc09f8d1ca2fb358416f91a92237364c149c13f1a3a09fc6e8409d838647ac04e41f39b92162c707409d813a070c8c5809f0012468488d81f30b120a4c6e485fd0521442e3ff86e69c23460c17d429180122bc43db809f1ba217cc14847b781b2032c6e584491a790a4604f80091b8e11d48e98af1059e))) (q (q (ReplayFast.packedGroup 6 0x141c2e98d689ab71d9c0db81c31a6b033c6cc4767a42235c457881a7017a01546ad8d611ae601cc90691bb0ece358c6ae8d7705aa483c6b580d1018e34d46b24d5d9ae22bc46ad92111ae602c405f80bd0ece358c6b082992376483403981a700aa186c30b85831aba35ac166830d1ac935ae8cb82508ecf35c49088d73237635849068af11ab601cc0d380bf017a015416887671aee186c30b858304a21c643d786f5014a357606880d31aca18b46b747679ae2358416892111ae646ec5788d5b00e6069c05e80550ece35b428385d31ace46a46ae80cf014a1bbc3ff87010f0235a6220800b02f205923b3c0bf016201542218d6b07720f242c58d69006a1044201876f0ffa1d9c1ea52119ae207140e38d669aeb09f46ba520f8b1635aa906c0bd016207d40fe829d1ac5446630d920d0c2d095688c8254a41b18a42d05119a2320bfa905c5eb013948260dd81c71b3135c66b892088fcf20043f3864ca413050c6ff4d71817a46a408f80631ae1481e8d48da4a40b020c375c6eb0e31379e05e80b103ea07f46f35203898a14bc29151ff805e47fa900c5830c3547fe0bb8082a2f70b2c6f44dbd88ee11cc8bd91ad1c2d099605f80bd016e02c46fd84431bf200ac1dc84cf1b7a09928fec411080546b605f80bd0b32186a0e6c1cd04a92bc68d681bf15e134d61598d34a37711cc6b551ad836a06fc8dd46c9801e029436486c09b5f36bc6ea807d23590d5e1ab8d588563080c158476b8fda1daa8fcc203058547de07c87d2a3eb1d643bb42b380f20acc14c4dd99bb202928f9c6ef0149440e24591030dd9477e16d8638a3b301f416e51d1a2020e72158c07d05620a6a6b8cda31ae1471e0df82d90721470e03a828ca34f03ec0d2517d85ae0a728a5c8070e9f20043a747238faa1c8a171c1bf05c60e42375c7af0dd544063f9875e85bb082416e829c9b47368c6ae814b1a29368e0a181411a3135c66b88da3027e34b270ec62d0c2d1e6e400879a9c1f146c700474da2961d323f9c7f50fe5355e37a80a496f7360c578d1011acd09ce09c833882df0c6c19c416d82de09cc5788b7b2202359c0b68d99027e05c60b88d22910311cc6fc471d8d321a6c06186170c3603842d9864288e309bc701417184fe380a0b6c8812202359c02b8de9036a05c40b691a7004e00a407d81731a86355c03880cb006e020c37386e50ffe1ff437787310e3a383c14e80c105920b8422182fb1c0a37ec30f84711bfa029487d81b31c01383e6a180711bd2375c165828f03fa07e46e182671b61379e14e8dd696f72bc46c148818d3a1a6c03e807905862202578c27302de38746c08b7b013a381c5784b7b85f246ac03c8e070d3a1a6c6f38267057d09ce5bd8e071c1e09ca8a9c3991af3454c3a64b7b84fa380a139c27d1b1905be6bc816f04e6360c880865b0c9e09ac1af917d16f505be6bc91c302de37a28e2d161066d05be14f91832202359c6eb82a1054636c46a1827502dd470e6bc8d82a3171a6434d8e2f893218fa714c61d0c2535ee33885190d5509ce1398d799c0e0a7c8bb91b3235236d40df8d791ab635ec6bf4273a31638bc3a688050eb609cc6f482711b620e647144273a316360c14f91831bae38bc3a688050e760a84139919d86360cda8c5d18b22fb0d248ce829f2306375c8808d6722fa0a841528de91a8609ec0b7c16f1a4546ee09f8d98a30701ec8c1517d80f60a7c6d8827504e2348c6f4917d1a860a8c6eb8203053545f68808d6702df05bc8be519d9c0e463e0df8394a3170d2414f8d8322ee381c1ca8d7f038606e46ad8d791af735ec09f8d16a3070a6c14c8027017a4502714c6570d3609f42be918317162f1410e8e28a3070d941b18b23043a317a8bfc1b5234d38be1bb837906420c6c139ce2f04e6387468b8d7b84f609d46c082a11af509ce14f8d831a4644046b382731a86036c8fc816f031a355c09c8d9884e70a941518db104e637a2717ce2f2237360c03d91011ace446c6cc81b502e203ec8bec13b1aad446e880813f1acd44060de918a82df01ec07d819102dd38be7038e1d1c520e440e181b91ab604fc6bc4e2986ca0dac5814e1d9c0e383e0df91b29c0f0b9c16c809c9bef0c841bb4db381ba36ca6e9c2e708fa189c30b4803900a200c8b44dd186360ddc3a688050fde1a326ddcd7f0ba63622293c5271a2d26a632b864f135136e616582cd1b7d0be68bb82e9013a0b9c8d48db5236602fc0d381bf038e186c30b91a10c3a16cc6dc826d1aa636ec6b18d151aba35cc165805505f238426ddcd5300ae36ec6ca8da51b3a0b2c2398e109b77015c6f282cb1c2238bc17cc47305f2349a6dcc6570c9e16826dac1c3233936b606d91f89b2303ec8d14af18cae193c8d980bf1353186c30b85b30b411f4e02f81c30fa50bf6309861b0c3a118c17e496b85d202723e9c35702611ede18d8d908df347446ad81a91ab91b1e0d38d95035206ac6bf918b1ac51afe14780a50d921c7a145c28b230634fa17cc13f1ad50ae603e82df05320a7414f81f505710bce4b582b7805e0212149c1cd23110a463f6871685170a9c1518dac84031fb436f412b80ae02948e2812a813b002404f8af1059e027417982011b9235843db807f00ae371c23a82f91b7e01d4145838d06920a4c6c981b9235203042218029234635f40d780f5014a) (ReplayFast.packedGroup 6 0x1c4c3d787fd0dea1cbc05282f7035237cc1d38da482bb05740074d7785460a3238ec71d074e36826b9d1b11bf1358e0d38d4da362370a440c34907291c7603f847901da1c742214767813e3812062c07f034e031406880c701a6358c14e801d018611e46f782b31a950a36017808684cb01548c4420180e6069c02a826509fa35c403f84810f0a110c70a8de307720f2470680350822220471384491a9a031c3b382c905b60b946f98dcf054607f4146806904021c823b3c07f0902110c00f87670c2d2206440846701a6185c30d861d0b0612348828d5c9ae313f42818e1e9ab7119402a83c11ab5357602a8d5b882a100a578d1890e2646fc144c7fd0b061cbc1448612850f01f414e801d050d1d9e03f8d5a850f1a7434d807d05320a74061820315e1099614382650ece22061738e008ecf35cc700813f240d0a2630e82fe84cb057c0b0807300aa0994242828905920b6c17382e10ece375c4408de9018e00bc1518d379bb2020a144c26508fa069c30b82891a6b01fc221849d0e3b007c061428984ca11f430b86270a0e3882132c0730d360a2403f848108860ee41e4846101021c7416482e70ece09946fc471d8d360a2403f848108860f24230801f034e030c06f871c85f30a8417c42898a0e0a1c6ae8dfb05ce04fc8d48d9e850f0a1c69b8e00850f0a1c69b8df8850f141c0b1815f02c201cc0d3805508e634d4144848508fa0bcc3b38dfb018e00bc03f84430772021437486e70fda1ffc36286ef001e0a1c05242f388fa195c32782e71ba60e5430d835d0b410a262838d350d3635c403f848108860ee41e4846101020a2416482e705e61d9a144c69b0a0e35c403f848108860f2423083b900be069c34c86170186186c06f808d0c8616c41448db51bf90a260af841505e60a245184d719a6e37ea6adc49d018534d669a87851bae34de1738db49a6b37748f68dfa95e30384163478580fa0b8414e802b0902110a21fc47d0cae193c03e82dd05c2185c30d86270b410bce039826581a610543c241c3814a00cc21f41a7817a02fc57881a701a2031c06981c31b0234dc6c584491c3a0bca0e1c1c31a6a06e46fc41c39a6a06ec0dc81b7034e034c06381c323b209946b88dd70cb2193c2718e011ace38146fe8d43099e11246ad8cac9ae334d40dd81b9034e034c06387669adf35342248e268ecf38046fe8d430a0e1d9a6b1cde31a7e377c28384491bb909961328d35834e034406781c31b2e0c3c69a81a69ac31bdc0524d5d9ae6141c6b64d5b8ba637ea6a7cdd705a63812238c0a5087f1bb43fe86db00d1069e0e1826b034d0bce0e191d915e205b46dd8d8e84d3174c22041a7834e37d413781c2834f069c0e191ad04d2369c0d38265838646b40dc8e02834f09a457881c323b246840d3805500122dec9048d991b0638146eb8e01036e22046b380a501ea1bbc3ff8781087e069c44080a50de21fb43b98265069237e4267812a84d3070c05f80bd04d2185c004847084d3070c13482f3001204fc70081c51acd1cd68ec8dd68e031bb405242f38e021cd415186990d36070c8d686430c3a2bc48ec91a1034e015470b82f31a9e11b42248e208ecf11246fd4735838646b439a47018d321a6c0e191ad0c8609a430e8af123b246840d380550d3a1d9c16184490e02378c6ed8ddd038e11b45bd8e108e031a6434d81c3235a190c34e91d90ece0b0c22482690c3a0b2c6ad81c70e01356e0e18af123b246840d380551c2a387c2368e108ecf0be4380c1c3235a380a134c1c31b7a187457881c323b246840d380550d321a6c38080090c762dec8ec82690ecd1c0657881c323b246840d380550e022dec133876696f745ec6eb47679c22375c1508db08e03070c8d68af123b246840d3805523260e5c3b382cb0e0202923b3c1c30e6b47646f242f3a3b2379416580a50dda1ff439782ff232a380a0e1c76703860bcc6e147018e6a0bfa179c701017e02f4179861b0b061d9c0db81c3242235c40d3805516f636646f38e0100e6033c4408d6a8e0302fc05e82f30c2e1d9c0e180b11ab60b341688dd70e0237a26adc7670386370a380c30d05310bce3b381c305e6162670282d51b850bce3b381c305e638122c2c315076d0bce3b381c3242238046ad87670386161417985891b861c040e18de68e0311dc0d3805500e6029437687fd0e5e070c6b580bd0162375c6f48299053e47aa2c4c76703862bc46c142f38ece070c57882f31b05161623b8d5b15e2069c05f80b100aa1c040b68d7d0b0a46846dd80a508861bc42c48d8707720f243f68d850ee647f22c2caf1034e02f40588055053a0acc0fa8d3700e216146b547018ece06dc0e18d9908ee356c0d3805500e6029417986ed0ffa1b943b381c300e602f40588dd705320acc14f91ff1a850bce23b8d5b034e015403980a50de21fb438b87730dde1ffc3c087010dda1ff43728767036e070c05f80b11aba110c1dc8d61079212142248d631aee35bc6a3817705e535de0398dc51a7a00d40bb80849adf01546b4c58b1a81358e02a8d931b3a366c2c591fc9ac302c405f8767038606dc23b81a700aa01cc05286ef0ffe1c043c08d5d08860ee437887ed0ee635846c98da11b3a10548ee4d618ece070c23b81a700aa01cc05286ed0ffa1e2c6fe8df90a7610542454d5d80e611dc0d38d991bf6)) (q (ReplayFast.packedGroup 6 0x196417286170c36166432184df05e6380a164c16102b20574062807300aa0b243b384750d9a1b1c3b987ed0de202940d4809d05b90b260b08159034e0574164830f08da0bfc20b84111abe37fc03f844305ce0f2430b8d351c110bfe0ae815902c20b24187846d018a069c29684c50a52055434e869b05fe0b9c1708dfd1bd237ec6eb844921f6350c16181a11b3212540bb82a3138d0bfe16481a700aa195c32786170c3618742c185a10c4e37f46f786e7072210141cb82fe8593195c32782c90c2e186c2d086271b960b346f7430f82c2056406281a702ba14b426280550cae193c18784171bfe0b9c1c886170c360e5c30e85830b42189c3738def08120bfe3bb82ff0eb21ce2373c3b9078234e470d430f82c203140d3815d0a5a13140398055061e029437686f10ffa1fb436d87731ae21002187c0c5035226a417382dd9bfa43ec6cc416182b203140d3815d0a5214bc29684c500e6015423384150dce476418787670012375c6f482d30c3e123c3c787910fda1d643b986f7080e02940b082dc861f0b9418746e7882a119c0ac80c5034e0574294852f0a5a131403980550e321d9c363871302c21b9c05247138c9e195c2d2871311011c6620a846700aa0c3c16482e705c2375c6e181fd0e3210041dc83c11a7237ea38cc76f0eea1ff43d7878b0e32123c128861d0b0618420acc26b02b10d761ae8394861f119c30b861b0c3a0ade2c1878c82b305740628073034e0154100876708ea0c3c61086cd0ee61fb437880a50352056415b8d9f1b320b6438e42b7a1f60e9c6fe415982ba08043b3847500e6069c1878c2100aa031436687730fda1bc4052815902c206a43b787fd0dca10e439782b71a951b3623a81a70a5a131402a86cd07720f0469c81f31abe101a69cc07f0885308616491b10b111b3623a81a70a5a131402a84010812105c2c58dcc861f0574100876708ea03140d385290a5e01cc02a84150d9a1b9c187858b1842370c16983a7014a06a46c9430f80aa057406281a70a5a1314294852f04021d9c20a86e708ea193c32b85a500e60c3c4404c2183e6162c03f84431b7e00ac8be488188ea478c3c6c407220a123a373c47522051b3620a815d04021d9c23a80c5034e14a4297852d098a01541e09106861f058405282c905aa358a0aec0c5090605746fc809d034e03046b9815d818a120c23d815d1bfa02740d380c1018a11ec0ae91b11bf90576062848308fe0c3c0ae80090a0637ea0aec0c5090611ec34c869b061e18fc3b3815d05a6105423f846300e6055402a86570c9e16943c685d30d9a02940b086e70be630923c6c1a700aa37b40f991bc8d9b1bc43f687730dda1ff43c5841500aa0f046ad84010b1613146e085230c3e35ba187c30f018a11fc06081a70a0637ec1ca83a706ba367c09f8d6c861f03140ae847f0182069c18786cd236237ea366c0c50906193c32b85a50ece03040d385d3183e162c6a6430f818a120c3b3815d05a611fc23180c100e6069c02a8161014a1bc43f687730e2e358c0fe858b1ab6095c4408dfa82bb0314241815d061e47640048dd6861f0314241847b0d321a6c0ae863f082a1d9c23f8463018202d40aa86570c9e16941878299053e1b340b086e70e27162c16e8dc08dcf478c61046cd8d8e01cc02a8d3b1bda187c70846c7859e0b546e0430f80aa018c6ea8dbf0b1647a20aec15d23b20c3c6eb415d818a120c3b3847f08f6118c06080b500e6069c02a86570c9e1694373878d1a7a05741598dd71b7e0e9c16a87130d8e1b320aecd4302ba0e9c0d48d389a7b1a6c040845c8f1b37740f98dfb0532478c1c8831118411b9e0628463018201cc0d3816102be1e34373815d056646c46eb415d818a120c3b3847f08c634fc0ae8d3c8f1b0314241876708fe118c6ee8dc902bb0b540ae46e7805e0f0404286e90dce1fb43ff87730f1a351a397c6570c9e08042d28d8121f6367c6d48d930ba61cba6c0ce1b1c56174c6c04d959b2e43ec6f74d4b9a9643ec6ca82b31a71352e6a582b31bbd360632b864f1b02372a6c5c6990d3612142358e191aab0b946aa47698dba1ffc3b483d49aab355430b4d85882e10447054d838c3e12326b8c00500d135be297848e9aab186c2cc86429a8f015420a84012406122a69dc07300aa029437887ed0ee6069c1e08d3b1aaa030429684c51a8e10026aac07d0dda1ff436d8055053a080c6d5803300d2351e20b8dcc9a770f0403e8055014a1bc43f68773034e162c20484c50a5a030414e81f51ad5057603e807300aa029416b82b105660a6414e829f03ea057437687fd0dca01cc1468d4682bb01cc02a80a50dde1ffc36086ed0ffa1b9469d80331aaa372469e83c102b9355602a8d829a771bbc3ff86c10dda1ff4372807300aa36dc69d83c1005e05760ae80828e27069c02a83c10b1610246ad84c51bbe11ec29642018cae193c16d9118818b080427e8d711c2a03146b78e010e2647040d48d548e2738c438982d308ea01cc02a81fd1b07162c6b54d6f818e034c6b742dd8d321a6c242861f0c7e17f461240c5840213f47188e1508ea378c06282dd1c01031627e8de31ae2034406282d71be536062d2872f8b16307a159c2d705651c4e6e786f5861e002216ec073034e015403e82dd05be45dc6e7829d072a0e4414f82d503ea0d241cb824f0e32) (q (ReplayFast.packedGroup 6 0x344004809b1b2e027417391a881370bcc004c00501a237a4135809b018a001406380d3001237f46a18767089237ec2e98dc30ece195c32785a51bf2162c67140a38fc61d943b1839c813700140688de9000a031c0ac4009800a0344004847d059237a2004c00501a637f2002c1f3000a027412a80059bf2026c0048463000a03140aa81a70d3a11b42398e011bf614a416e90fb0892111424a81a11a8636140bb8a28801307cc004809d04aa00266fc81c302c200140ae807300aa00240f980a323b22dec05286ef0ffe1e0437687fd0dca03146fe876704d237ec2248d771a85070e39a80a282c3001405182e51bfa11f430d85991c05028e6fc800502ba01cc02a80a30b12029437887ed0e2e05846e18d690ecd058632780a30cae16942c4800502ba0024062807300aa370c6eb876700fa162c6718d6b03ea17bc14d829f1c21028e00280a302bb06a416e82fe8147028c04d81f322f601cc02a80a51b861bc43f6871708fa01546a085830c22189c70140a3813610fc6eb409b800a37f2004c1f304ca027412a8264800b07cc00284630146119c2358e191b1605742338df8800b07cc002809d0011001600281a700120b9c1ca835503e637ac04d816102b9026e0d382e7072a0d2403980550906371c70a82cd03620ae405282931bb500266fc8005890a07cc06286570c9e1a6434d80050c7e070c004809b0b4a080417e8dc10b1617bc67141c3890a07cc34c869b000a18fc0e18415018a069c02a8de905120bfc3b3852d0a52187c10084c50a5e0ada144c005060247646a781f3051237a2180c48503e61a6434d80050c7e031432b864f0b4a1d9c6f482018c3e0bf2002c1c3082a12140f980c50d321a6c2f5800505ce185c30d86430b6216bc8718c88800b07cc24281c30402069c00282ff0a5a14a4262852f0e31080634c869b1aa900160e1841503e601cc0d38055040245ec05286ed0de21ff43f686db0ee61c5c6e1830f231201a42c18349000a186c20080b9098a04a409b8d668403099410082cd1b8508060e1807300aa02946eb878505c24804100426583e637a20e1c48503e6031434c869b0386476413280090c7e37a418082ff0ece375c23f861f1bf6174c674430183e6070c8ec8265001237a46a78289882a01cc02a80a50dda1ff43c58d830ecd09960e180c1034e120c13282ff06ba4702132c1c30182069c8c68481018210540f9807300aa123439a81c3882a12140f980c50cae193c34c869b038618fc2d282650ece0bf430f82891bd10bf667485fd19c90a2602a8dc10dce162c8df42658b121b1c04d41c3818210540f981a700aa120c0e180a103620bfc6e78df307220e541cb834904ca2bc46f14265818202d414e829903ea0a7c8dc41c3890603040f98073034e01540e18395069209946e78df3059a029414986f684cb07cc144828304ca36e41688dc084cb0a240d380c103860e541a48391072e120420a81f300e6015405286f10fda1dcc38b830105fa09946e442fd80e6015405286f10fda1dcc37787ff0f021bb43fe878b082a03141e08d5b088210042c184c50c260bf430e82850772123a180c0c100aa37b41e08401099e36d46b242898182069c0e18391072e120405a841503e601cc02a8289053a0a64101829f0dee1c4c1668dc91b5600cc03486db0dbe1ff43f6876f0e66356c18085831c511c4e06081f300aa37b46d783c1006601a436d87fd0ede37c420046f7818202d420a81a707220e5c1448299053e015405286f10fda1c5c8c286e7834e03041ca8349016a47546e0428980aa37546df82cd014a0c3c14486ec8387030405a841503e601cc02a86e71bae0a741018dc31bd236c416681c28dcf1204060841503e601cc02a848da2f6029437682010ffa160c3c586130c3a1232366c4df0a59110e03c807f08b909a61e08268877314645fb42ff836238020f9c26b03e5080637887ed0ee6356c6fd41f3834e46d40f941cd839a02920f9c1f31bfa03b406281a704020b246fc87671b86195c327858b0b4a25944b48ce3180a030c2f782d719ca375c182828515a10b2616d8e1c840307cc6fe8dc3018a195c327847d1bf216943b3858b19c617bc67286351c0507ce1dc8dc305fe03140d382c90a5a14a410084c50a5e1d9c6fc86570c9e10540f9858b0b4a1dbc67187fd0bde1e2c24742c9818a01cc241847f1bf21d9c6fd858b07820b246ad44078ee210163ff87808773118c233846b040238620f9c055082a07ca17fc2ff1bf10c3e02a80a50dda1ff436d8069000635aa17fc0c500e6015432b864f08ce105417f82010b1216947008dc30ece06c42c580a519c61bb437885ef0ffa1fb43c58773091e14640f9c401080e0ee41e08d3903e6388a17fc41508ce031403980550cae193c7008dc303620bfc3b385890b4a162c0528ce30dda1bc42f787fd0fda1e2c3b9848f0a32101a17fc0c108ce031403984811bf60f041648d5b0b06184c3148e0285931dc43ff8781087505666a182b31bad03160d380c502b2033c06880d305ba46d46ca415985920564905815905e7069c8da42c982b21d9c12ac2e7034e46ca0acc1591bf105861668dc682bb069c02a82e707220e5430b861b072e0d2430e85831bd609546e34159818a05740ac816105920bcc0048dff02960b72179c0c5034e14b432786990d36) (ReplayFast.packedGroup 6 0x259a3cec79d0f3e21ea3cec79d101a43923cfc9a50f46265403880750976351c3cf83a11aaa25a4156480d934a47823d1c79b135a357c3d1479d934a1e744ca8d5d0f3626b43d1c5c30d2d1e764d2880d021212ec6a3879d0f460d0c89a875711620cf4602821d10f5357e4d28d5d8ca612ea4d2c3eb132a0f3c4d2855715e2356e2b687710f95356635786a49aab1e6c1b689ac9a9f19242b949558d2e19442be49418e860cda420c1c90a9920364b384bd095e351c4aa87590ce2146c40686aa8f3721043cd84bd1a9e12bc4a084eb12a9353e4208d4d87c2130a3cdc79b0fe2455a6a5c6490ad91e6e3cd8841097a351e0398077094a12bc4b389551a8b146c2844d438b7a15ea6a0c68509c534f635b83150c7534ee25784be9a6b1ad43524d338d6a127c2a84d3186320d42697c4af097934b61f184c2908321044b34d2b87d615fa480c0fb02d52106084850d1082046445889011a4b3494694c751226a05ba693c5ef0bb13496039807506f1348e35186a10c710b7e16f83909a431adc3524d199a320ce268fc3cf0ad9347608b84c09a37158c2b0802c9a33191c3474c0580e601d41c18c049a2b34542a74d17a2020e6a68ac1e503c2030a689c119068d344617882aa99cb0e843a94ce38e5a0ab2610c3eb0975301648088b116f70c6c1bd4af180ee01d44d449c78fe61f2a4d4c5570bb525a610e88b091030b7c8c7480580f2037406148018d4611623ffcd451a71026e201809b00d100ee065803b03e51ff63fa906f083a41a23fac411082e41aa3f6c5e908bd1fae05780ad0c2d1ea615081f90f511f960dc81f08fc302540d045698ad2198a1d6c3b5075a1a923ebc4af09751f561d486a48c6f071409846318c6e18c435247cd8aaa15ca3e3c5e10d491f0e0e387c28f3307e41478799044d1f16257915c8f870b9c88647bf86360dd23ddc3370f73457c3ae839886e718bc06e83728c5f18cc31786a48f6702b40558390874b0e9435247b1869204aa3d7c34907150d76389873a858312541ae42bd85821a8c15e47ad892e190a3d4c2cb23220a3a3d3c2e707210aee02480dd05761e960cd8096879b1d8c1cd43cb879a0f2c33147a18e8a1cea3ccc70f0e411e4e166878d819600e4153878c8f231b74885808486e70dcc251478fa3b6100a3c6c071239907d603881f483e701c40f9478b80b235aa0e6c05903991e263368dd08f03016c8df477f88ce3572146c07105191df61688de08a4f0014293477b883e4452034c05500d1093e02c824e810f01c4043428f80ea0a3a0b2c07302c9059e03981668807016c201408380e2020a21ec0770879100602d84008813016c204425380b2094a12bc05904ad10ee03b843a810b01c4042408980e2022237ec7f50df91dde3fa87c28ee71fd43cc47498fea1d223b8c7f50f711c9e40087268e0f2004383400f8fda003a387c7ed0e1d12b63fe84ac8e031ff438046bd8ffa1af23b2c7fd0efd1d8e3b287628eaf1d943ab47438eca1d0a396c7650e591dbe3d987b08eb31ecc3d0473d8f661df239cc7e10f991cd63f087c48e5f1f843bd472b8fc21eea389c8050e251c8e40287c68e3f20143df471d8eb21e4238cc7af0fad1c463d787108e2f1f543d646c58ffe1b12360c7ff0d811c363ff870c8c9b1fac32647138fca1932288c7a50a211c2e3d485108d8b1e9c28844ad8f2612b2007c6c5001d1b06360800e8d7b1af400747059c0e46ca37fc07d2255171e35785c6853b01f414e429780fa0a5a14cc07d05310a6e03e829a8263017c098413780be04da036c05d00d9025e03c8096826b017c09a413380be04ca0b5c07b02d5002621c80088df319ec89d46f780c2434a379c0051a5d1bc60028d2c8ddf001469546ed800a34a2373c0051a4d1b7e0028d248d9b001469046c7800a347a2ccc0051a3916260028d1a891f001468a448d800a344a231c0051a2d11062f286a4887f06dc1dcc05f0e150e863f0872a86e7115487f435d8d6a190a1abc3b30d4a17941b5824686ab0dfc15f430f8d72445a180c38305ff17a415f42fd820612f2179c6b105bb19f434b42d9a3921c7a164c6b906fe439215bc1bb0a5905863918704801305c40b0817100123562159c519158103263ac8788801305c41d382d900ee0e841ab83910df2071c15b80c904f60022158c49708b100261a4800902da0adc0b882d907420e440e383a705d2001468c85271a3e313c603837307321d74400873d06c609cc5a64009856e05c416c83a10722071c1d383570df201dc00480c985620acc8bb829f04f6001468b8d190a4e346c68880f5007205dc064808302ca1b9415cc7fd0dfd00260b882d907420e4405883a706ae1be413d80051a3a347c16885d3001234ca15bc17106ae35d20fac2cd01964624151920482bb001469140a58cb2091425d400980ee016400282db001234ac0ae8465014a1bc43f68717056e095c0fa81fd053a347a15bc2db000a160c30986291a610a4e0028d30851301f4877426984fe3632122c045048905c6002817084cb0b8430d425180b2094212ac6f30149080606491fa83e7376404341c38c9e196436641a7860e030a0aec0051a32035c695400582ba001404e8255000905861d091c682bb0bcc00241598b96190a062c51919550016002911a8137469436d400988fa0b22002c005019e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c02e8ee71cea132c76a4dff80be138402e894d1bfe3b9c6f6890f016e02a402e81dd03e23a226f6c05f00ba39d40a08ded07463a226ffc36f1bfd380e30b85a29bff017c270894d121e37fc05b80a900be07740f88fa69bff017c270890f129a02dc05481f103ba050c80f4df58cde37d26fdc05f09c202ec05484a3218e3f7485a8417099624d26fac5f3224537ce05d80b70a5137c605b80a903e20e040f54def817602a42f084a29bdb017475f4deba2a237a61cc8de78ec6203a6f2c011003a17942f4824692ff0e1c4bf4de3a2be0ce26f0c2e90501377e49c81dd1219376e2af85a090cf02ec05488669bb30b343c547818f0209426ebc1af229137568a3839a9ba7197433082129ba307dc06dc2d504a1010602080db00d91e1e00c801f004a00ac3c1d0d9097d1dae232843b07aa1dac3c14719815e02b430d460b801e1c84147443d887a182c38c87869b9f0a7c15182971d49190602b81b31aad18f631e869f0c8137361a483951d75372e1f8804d0afd372668b86909203064c4804dc7870e06840d280fb228137163ff845c9b8310e42ea4dbf8d6a36f624c85509b771fc46dcd0e90ad936de25786850cc536d62ab856c9b6336c4395856f0c8a19243469161067536c63a087f70676191c34645ab8abe16aa6d3d1350ee2352e6a583389ab717bc2ab8d5b0ba925061958115068d23be2f6855d0ba90fa61c385e9012a0b0a1ecc3d907d200b23eec7710fb9231e2ab856f112325043de487580f201f42f38241058921b61f284348b5716ac2bd48678c4e128a42cd0df0d51215618a8642903b17ac3544181847615f20bdcd9902f606046d3885910da2074423850b10e92076436836b10aa01ec40e88ef021e057c79e81291a5e219a42ec5e11b7d21462b788278e561d020c0c36f10a2231c33681810fe21a320c0c17b10ba0dbc42888c70302209c8af88909b530dfc03c807d062236c2448c36b1122261618c810f067123be010801311b30dac08e4181908e36e447d821511b204241a288910632060419d48d986fe208603c807b034505ee1b788511b3205ec41088c6908f0e0403c807b1b6d208e34084de904319b403f8021002601f41b588910632208408e8827021e0ce439d879511e634bc47784ef0252129c2698f451e96141c6e3482191220c6403c807b070236540f388fb21f21fc48af8db5067105ee1b788511b7a05ec1b583811b2a0ebc1d181e71042208c03c807d20a20a9c793482386d60e046ca83af0746079c410807d20460a7c009802307020d5c6ca482180f20a146e288d9117226148ce8181a2c243e20bdc36b053e36f4009802302f60ebc1d183ab0302208c4108dc106ae36ea410c0210026047403c815f10423bf41518f7690470e8c0108013023a01f403d8ff702be3dc4410c10f1141060603c807d00f6208c4108321030236a41bd8f131fea1d441538503a26a46720c0c07f00fa20dc42382850a06414a0bdc36b1b3205ec0c08da9850a211a0c0c0210026047403e81811eae3d140a08f74830301f40c08f9d027a40220c0c139028e3eea0bdc02100260dac08e8d9900f201ec0bd8da91b8e060478181391e1d36a61b58021002604740bd82851b51060615182a503023fbc1388fe89b8f01e403d8ef305460a947aa82711ea1371615282a11e59370e3f8915f2339370603c807b054a0a8478a4dbf80fe01e424c845c9b57155c2b7417b80fa36ac6df817702f63d5a6dfcdab00f201f477c81751e3d36f605980b1072a05c26d4cda9108d36de0f381a09b6b04240d148e39caa050c7c147e98cf21fa2428c90b11c636d4428815f12e936d61c08d9503ce2644285897491c701e403d8db510a20e044718db9111636dc03c807d00f636ec4dc82851e260a9c7fa4dbb80f201f403d8f111fe20a8c7f948e386d6230c4718321042a467439d8d5106f6369c4458285137136e61c0807900fa01ec15e8db7875e06826dacdb51b6e05cc03c8021002601f403d836b023a230c0878ef31ea20a947a94db782e601e4010801300fa01ec138836b023a230c0878ef31eaa0a8c7a94db5911601e403e8db511160dfc03c807d04e217a41614db586120af22ddc5bb0d2d16562ca86629b4b0e0c6d24da78bd20dfc03c807d1b4d36c62f182c29b5f1ce43a94dab80f201f403d8f131fda06047a94da982be25ba6d3c3090585369611982c49b3f19b46cf4da1a26e20226cfc3510d1e1b5c3fd4d9d87d6091a6cdc4a308b9366601080b10261365e24a85509b2b01e403d81a09b270f943eb420f841e0844331470180ee11bc38040cb8196035471c4d8d83ee088a6c5c66f0d51361622586a487fb03a40dd80c284af03d40d7805723e647c409586c105220ff412b480390061fba6c1d0cf209a162c85e4d818aea35de875868c9aeb017c2704d738aae15ca6b8c9c70bad35be3118d6d8da61fda6b5cd1721b535a62aa855d1789359e25784de9acb0b341678f6e9ac70b2c1668f228f231e440344d5f8cc212f236ec6c10db935562b286830cc50b6616582f705b2470a6a3c5e50afd301616581f905420a3a4d6c6450d4d269689a875e932b0a142f7905c92ff02540d24969a1be1a9a4b3c5550add22c638f87b490f717bc354480d89761e8e32e857a8f3f1abc3e3479d8aa6176a3cdc79b135a1e74358897f0a16) (ReplayFast.packedGroup 6 0x17c00e8297102226cc6b18d651cca3a5c0a08e7c9acb00e48e580869ac7018402e82cd05963a624d9c05d0196018402f80531c8638e47228e351ac606ac2369184930302e402e801d053e0a5c4728e3b054238f24b4c66d124b473c89f49058256102c202858d093221f2472c2a3054e3a32441c95b121e0bc4431487d816e02ec1f5852d0f273bec71085ce8ef302e405b839100ba220c43e85ef1d851b1e05c80b70722017436389b3120a0a1475146c780ba0bc44728925050a17bc754458d80ba3b9c76a8d751c0a104c2078ee11dda3b2c13b858d0d3e1a8435c86b504fa243c4ad8eb308a60bc416388628b1b017476a8ee7081e3b2c2098ee10de602dc054854d1bda07a40cc852588a21a92210c2a303e50be617c86c6801302ec030805d003e34e400486ec880b1084202840b017602dc2c68415082e14944be8d651df614ac2d98dfa8a4b102c0308525209a4124433904f0bfa26022c6c05d1cb637cc77345259bfe26342c6858b0d1625a43f74421884202ec05b8e5b217612ec2578524884304ac02e8421090a373472d90bd1da609dc6ce827d20de389c0f5c0b7015207ac0f88173032e0e5c3c98f34884310140958dff131a382405d80a90816128c1e78ef31cb6108485e87790e5e18bc8af87f706861a2c45286470671396e2028dff09ee2632714c7f11c3f457c89f4e09931a13dc8594dcd80c2411470f90429b3b40b420f902a8a5342dc20f90bc878b3e3420f8f8e825701740958e5900be0f0e7a481431f1d0d3620b84151f2904ae09584171a5e3e5c05d80b70a5904ae697805d1cbe102c0958e0d1cb904ae02e805f1c9614a472681411cb9002e2c582d523e2479c204800b078a0f0c095834d06961a2c6abc7130fdd14a62a184279cba104c72d440580ba14bc20285291cba14a4297840500ba109c76945298a5e37fc05d80b700be13c4272895d0a521382213c4f3084d1cf61c38d9c884f109c202805d1d2e09dc7744427880a13cc2138f028b47197432884de884f02ec054840b080a168c2518e291de637fc00d80110c5e355c1e783eb084e0d0c08e442782320e1c75f84f10d22109c39e87f89aaf02ec05b805d097612bc2928ee7081e3b2a2d1ce291bfe02e405b805d1dbe13c4272895d1c121a146e688de82430b340298d57233e0484127420180e60802202cef71c52102c77f8411082e168c34887f90ede14fc285827700be3d0c4338405027e3ec2202c1c900be385c09f8fc91fc6111423a858b1fae37441e0843b080a1c527a5c05f1e8b04fc7de4f4380be37c609f8fda9b7309f483a45a39dfe105c77b85a31c52102c05d80a91b72128c13b902f04fa41d40309049059a017c7ed80b7015204fc80e81eb03e205cc0cb83970f1a3cda6dcceff08223bdc7148dff0b6626ac1fd8df112ba16fc4cf85551c1219943538db9100d37c620b840b1de601842c590491bde18cc3528df11c2d3bfe2798ef71c52102c77980bb015242cc2518eff203237c43174eff80be04fc7e74efb8d02382277bcd65017602dc29490c09deb37c469081f09acb105c6f990cc8b4735942d184171f313bc68af833c8b4735947c8459f8b4619442cf4d659c5237fc6b28ef109e21394697895c9de33bc428589709de3017c7a486910ff21dbc09f853e9acb38a42058ef30822105c7ca843d817602a425188671aca01847b38f8b0b160b5423a861d017200747788f87078210f42e9829d1ee53bc60308f670c6a3de40688f8b05aa187405c801d089218bc77f80711de20a5c7b982a302ae1bac1464d658c6a187422284530c5e35947c9807708da3bc46f88f449de302dc054805300360a7c1c3837f02d607bc7788f591df63dfc7aa802f05aa0802778c05f00a603441668e1105f61cc4885828d1dea06ac7784d65816e02a4030805f00a6006c7b28f431ed63bdc0688d6508da00bc7a5829f070e0dfc0f9816b03de06bc0d58fea9e9701847b78f6b0172007414b8f630546174c43e4f4580be3d147a7813f1ebd3d1602f8f451eb604fc7a54f458b160b5423a80b900be00741e0843d0ba60a5c7a2813f1ead3d460ce80969d13192c32384d09c5338a420d841f0912389c7798dff016e02a46f881f1076611047444f3d827e3d32744c6a50bc23a244dd89990aae3cb66dd86909e3f199c3534e2989e638a402e8ed29e2b17a404a84609e230e8c0f84e918b9e09f413b85831d563a44787c1f71bb13c0e02e8ee89dfb0f0421d4e29882637cc7144ef984fa18fa779c0bb016e017429486f29d7f221c45f821d133d3a968af83369d3b15542b6409b843a15d2006c73f02dd000e006800301353a262f089b29ccf177c2bd4e2b8b92256a090c12502421b22714c05d1dce105485d4e2780be10547e78e23827e40623ddc3190f75388633e8e089c3f018402e8413083e3a721aec35d066d387644889669c370174775858b1da537fe6f98dfe9c333ec474b813f2005385e030805f00ba3a7c7da813f20093856030805f00ba385473381491e853856030805d028604f47284e0d9c1a253427989349c1b13a427689389c13017c6b345b5817602a437c85b5094537fe1b78dff017202dc1b48393212937fe6ff8e0906de381402f8fd1082e02dc05481f11f4e377c02e85cd1c170f8421a4e0986de37fc2658369016e02e41c990849c0b)) (q (ReplayFast.packedGroup 6 0x1ae435283ab0a99002602e8009069a09f4730434d80120d3420b827d1f310d3613e8f90825704ac1a683c4825701742138e588013021c004812b0b1a1a842898d75081602ec054806100be37b42a6827d094618b42cf8981082e41347f090cf099e162c4a9458d8d42144c6ba840b017602a402f805d1bda153413e84a30c5a16347698e6f1d06132429c894c8b1b01842cf85131aea017c02e858d1ce63a7c70d84cf12a5163602e84c7129a14e47454009801204aa065c05d01ae3c0c2098ee28013021c0658009081602ec054805f0c6209f425185470b1a21f420b879290fb0174774881780be017474581411ced163602e89811dad1016851841d21790fe620884172159032e004851308161a94065854d1bde04aa06bc41701ad070e2898d7500be01747438edf1ce614ec267894c82570ba402e827d02561dec0e1858d1da1070e20b8ee282573c0c2c680d7882a4322065c0090d4a02e405b80a9075e07c42a486310bd20c5a043c12b080a032c0e18415082e021c06b827d2191035e208841701ae00141fc84510d4a37b440b4819803600441c18d64902f017c13e879287f309f485640878196070c095840501ae0fe40438ded0aa1021e09584050196070c1fc84170822017c6f68087202e04fc7e4481583fa1e2a043c12b080a032c0e1841707f237b402f80870f2740840fac13f1fc1021e09584050196070c20b83f91bda017c0438fa51f7a0d0c13b8fb100661e4c4d98f0b054e05de02f89b31e1601847da80b9016e014c00e8901052e3e6c7dd817703ea20641a48fc107020e2a3c9c01b00223592043c12b0196070c20b8ded010e04fc80540878256032c0e184171bda385c06581c30f26114c14f80868f27032c0e18405093204ac4d9808707d6102c3c980cb038610440958343102e220c1fd881505e2224c491891d0b6e08746d88904902b22ec4cc8579843a0cf4210c8270ae9021e20b8087027e3c82043c2cd01a2105c029802f010e1ba4148813f04ee400c0fb8d63024a093a1fcc0d707f2105c20880050172018402f8053003a1a9422890ab1f9241043fa8543088e03441669017214a06ac2f4845508da0a5c799842120bd0fe620b8411082a0014205806100be014c8649049214e3f6c83a86a504ee03442f08579205e1e4c01985e908ae3cdc15388151ac5070e09584050196035c02f81c307f2119620f81431f990fe66e68529000a102c02f80531f9e42cc20d80d3213e09dc2a8902d1bda00cc35285e10af209f43c9906f1b0a17a422b82cd215e3cd423283f882af0b440ab41c38196017c43e8fcf080a04ac0e185431c4521f606584050256070c2a1887d1303406c02f813f1fa521f606584050256070c2a18dbf01961074202812b0386150c43e901500be04fc7e34421805e108243ec4050256032c0e1840b10f924164dd82f11259205e1a1801b002226020e1c0d7000a42ec20e841f214242d42a68ded0a49035e06b81c30b1a1504838827d21811636294827d20da107c83741c3882a105c0e185411b7243220e1d0cd04fa41da06bc06100be014c06880d7082a104420b81c30b1a42ac8638fdf219a09dc2a39033203e114c01981ab1ac63ce22c6c05f0a8a15046f8901c8387412c2a0904881af070c09f80d68387017c7e78fd1083e15047e640d7828642ec2a2901881971014095840b00be01742c681c30196035c7698dcd1da239bc76b84191d8a205c2a28904902f017413b8e9300be39bc76880530aa237b435285e10af209f43c98ead1b0a115c2f480d9059a3b3c721846500720fe6153881503e5035e02e858d0386102c030805f00a6373c7398e9f1dbe3ba420684671d9209dc74b81f701ae15446f686a50bc215e413e87931d62115c2f480d9059a392401c82a707f22056093886281af018402e8e9f03ee3ba402f8e73017202dc02986b90d6a1ac42a2827d1d0e3ac40d580d7059a3af41c98349049e0a448f88817102a187c36c4dcf80ba16340e1840b00be104c2078e711dc63b1c2658dcf0a8a05047424dfb90060e3a6e7c05d017200742a88ded0d4a17842bc827d0f263abc22b85e910c6373c7234ded803600441a1819902391de617d87318e1a1cc239ec05d07530ea476b46c78bc61a92065c405025616342a181c300c2017c02e80530036004406586c70ef23b4c7398e9f1d0e3a5c76481ab007e3ba413e8eb101aa1cf487e83431ac639240ce811c9ac70b340fb82a707f126ce05480111ea10fe60f9808707f21ba414882508e7b018402e8e9f059a3b4c05c8053003a111c2f484551db60a5c724846d0e791de609584050b1a032c2a1805f00ba1de4737890582823a0a3bcc54300be01742078e6d02823a0239ec8e503e51b1e13b82711ac60d146f28499038602ec05c8011003a43f44d9873d070e0a5c123857b0abe185436387788e7b0d1400d801102390ea62078ecc81971014095858d0386114487e83430196006c008801d0e7a0472065c12b080a1634222845308a2241406581c321fa0d0c24c80b90152006c00883a91ac60c5c6b2c3870239358e02e8eb487532414030805d1bc1032e2a181c3075226cc06541c3817602dc02f81c293670d1400d801121fa26061c0811c8753017440890fd07523ad2408c05d00121b32065c39705d2032c1bf82c68197260402e80cb0172) (q (ReplayFast.packedGroup 6 0x34bc21384c703d510f60848d2e84af34e422e40cd8e2a0942065c27d0879002e002813b001500de02f8df309c1002e002813d000a0424261805d000a04e474380b70152002c0f883a31d79002e1ab840b000a042402e81391d0e002c05d80b7006e0ecc2a48d2f0a5900de205835700ba001408481391d0e002c76f84670196018474f80b70152014c0f48173019a095c34f827d0bc23ac425e8d2f059a036487b8457110639240938071006e47ba12bc35700ba3b7c06586f10d4a09f434a85450d6a3ac46ba8ee7099e256c4ae861f21c50336233806100ba3a7c05c80b7003a066c0c783871c9239e414b8071006e033475382d103fa095c3d78ebc8017017437880b7015211142288edb08d2150c87f8d751dce0d3426781e9031e002c73c446988a202ec05b80a91dea128a1abc00506ae04ec02f81491f9d020e15381f7059a1e3404183970dd21c3c1488d8d049e0ccc1a4837081070a9c041446585e20e72223d0a3083642da21ec2710af90fd60cd86a487630424261435780ba00141ab8ed286e701d40fe86c086af017402f813d1cdd0a2e32984bc850f0fac2bd81f38cba13020f5c4e509d637fc4c641c38d3e11820bbc0610d021682095c513017602dc02f805d003e006c32c864f091e34e48a084e3099e149c4a541218b06173a043c3b10fa902161c381e880cb07dc127403b850a435201cc5f30b1d00be2f98d8a8017141c4a540098cd61a3a002c0870a2635d4030805f00ba0024002812b001600ec23980cb005e3ac476f8e731d3e036416684cf102609dc3208e97233e07dc12783491d7a019401c854880cb02dc0548f11038500be01d80cb0a2635d420584c71c1a35d4017403b80ba144c6ba805f1da23b4c7378ed70a6e13244a6802f891a1522005c05f001611942948dcd0a26017c859906f1f9e034c23482cd036609dc6ce8033005e07ac711402f816e02a402985490a961ae40f48173032e3cd403882a71a6d002e2898d7500c2017c23980d7082e10548248fdb20ea09dc0d984cf01a240bc409806503ee37641fa8120800b0024043851300be014c0058005005e00ec2088417010a05dc7a68fbd1f923f840f980d108a209dc87f8fb11f4a00cc22981ad1ac63c2a0bbc0870012002c002802f0076104420b851302ee42b47cc845103e643fc09f902082ef021c01d84cf0012002c002802f0822105c04285131aea02dc05481771efa3e24228813f069a09dc7ae81e91ec243fc1c3819b10c60a9c7804177899e06cc2058417082200142898d750176014c0f9862f12b60a1c3fa80d100ca04fc13b901720520dcc6b18f32810b144c6ba806100be3db47da9041209a07cc26780848077021c004800b005e00142898d7500c2017c01d90451ed23ecc20e84c903e640fc82380858c5e021201dc0870012002c01780050a26017c01d8fcf1e9210740f98fc708a243fc0a58fa08077021c004800b005e00142898d7500763dec3fe906f03e6114426486a520e618cc042c28712b500ee04381b30012002c01780050a26102c05d80b900a600741668143027e3e3c80c81f321fe1144202909f06e6111c3f68f35215e11bc14b803b0546418201cc0b9016e1ae41c9402f800a144c6ba840b017602a402f84a3007200bc0428f8f1f9e18bc6f68e22810b102c01785131aea00e405d80a90946001405c805f003a1044317843d1bda0214032881913660a5c1458fa51e163eec15181768517144c6ba84cf027e218c79082a3201102167a5900a805f144c6ba803900c2017c02e80530036004414583f91f3241e48268fe1088a114c06882cd0366431479d8701005e0a043728085068a05cc08e428b8a2635d401c840b017602a4251861d00c2017c029801b00223e3c8378fcf208a101406881b3059a111422990af1e6a01dc2378701005e38443728085054e05cc887902c8073102c706400b8072002404385131aea102c1458e0d0816144c6ba805f00ba3ac47698e7308e606cc2678ee9102601740308e9f00be39cc76986f1017602a425180530c5e219c6f68eeb1c363a1c4a980d50b6a002c4ae428b8072002404385131aea02e402f805d002200740f983570de23ac47698e7308e606cc26784f10c5e163434f85e908aa15344418863052e0a2c724458d9aea0174378862f12b6204c0308e9f00be39cc76980530d4a0d3434a890f12ba0bd400586d889e301747748357810e144c01c81f3001201741ab873d08a20a4c87f881686af144c0f9805d06ae189c317817112d61b321abc51303e635d405c805f00ba004400e83570dce3ab473784c9091a1a942a685e908aa218c44182970516390a246c69509ee25721abc40b0a2607cc6ba806100be017423984c7081e204c4ad82871d560d5c34a86b90a8e243c74082f504ee12ec7368e9b03563a4432e8d4686af017436f8d750172004400e86a50a9a17a422a886311060a5c720828b86ae2392143c485017602e405b805d08a209dc22982c710c61234352828705161b32246c6950d72257448790d71ada0e3a0f9c6a11bda153201cc009010e144c6ba840b00c2017c02e8053091a394c72c8e4b1ca2397423981b3099e0b342078e611cae11441e2890f084e12644ad845305ea0bc471981f304ee00e47274427881602ec05484a3129a18742788e2b12b90f166ba8e0d069b) (ReplayFast.packedGroup 6 0x3a926d8c21d1b6204247a68f4f879e130a7a6c21d1b02026c32388909e97011c04b4eab8cba12ea66accd50a1e3aaa66accd50a1a294a5abcb4d0a162d5a7a4c98515193d0e28789fc9b13145c6c44901821e07544804f3b99c2142c67a4f398a36145c65d4f379e6e33642868a569e6f142c2878a4c9e6702441f684609e232d242858b5293c73c444f1850d168d3c462858f038a1e2782780ca190a16286a76ac51b19650cee89a877106763b542b94effa1d61a2a77bc109227d3bd662d850f14493bce2b1822d0af9169e2ef855f0b4e15ea775c6810cc53b867488d729db7096c2b382129dab0f3c08484c09d9f214419e4ecb890218f275ac0d51e1d3ace0ec839a9ca317f472891991b15215635b88548f23178c3c84eaf8da21a326bbcd771b6939be1748e6e9d5b39448cc8ea89d57142c5244ea98bfa19bc3534ea78a321a9a72bc69f1cad3a6e1fd84eb1d361a3a751c71f0fdd3a6e3fb87350b1d3a662aa866921d93a5e18c86770e25351624c8d449d2715742fe88109d23209c19e4e85a3be190a741c5bf0c853a066f48ce28b7719f435785ba9cfb02f40f44e79843a382670490da88d30c542344e718932153a737c1c9073939b624c86389ccb19a43464e61843a397e18c83369cb708547194e57893e1522729c21d067939462ae85fd0ba9393e0e488629c8f09842d24e4588ee3842721c8270675390618682be9c730ba415f4e35890a1522719c55f0b4e15f244bc5af112d38ae18686429c531a042cd4e278902186a711c3cd101d386e11b82be9c1b001449c4e0986324712702c44508f212ec6f9c4b11a7137c623c84a29bdb05bc19c831916f1376634085a49b9f173421747fd86fe1ff26e6c15f145921d643a868e9b77044c0164db9a2c21a426cecd3908f211826c7c1d71439363627b8c8a9b1314646544d8783aa35aa68ec3ed1a3936163e587711b6935fe0028946921b00144864d7d83b235aa6b2c0051285358e0138029053a030469c49b3817a02fc4d94d5782aa2dea6a9c6b10d49351e8e8868e9a8b1ad42a44d378e461f62671c6730d51327e0848155034521f624c86b510f900c62ae86690061083610687be993b0e3c89e87be938f05bc8b0838e93670a744c0c02b1a7114a6334852911dd25ae44f87938f2620224b2d1430d5116ae1f185aa92b703ac251491da38a1a42480c73f227d16d633385b50f9523962e1877a91771f24455c7db0c41227e33785f30d4d225e33d859a912744d419e48838bde17f464f487d861a18fa43acef10fe1219e4d2839c90c71ad42a74819817a07c240bcb7b041a4672409c8030d1d20461fd858e8bbb15742fe85dc8ffb0c24163448d891a32823fac5ad0af91f562f786d88f9f38a486d47b18e8644fa3d7cd270bde1eb639c880b0d51090e1f782430afd1e9624b85bd07c610ca3c9c7f3071d1e4618884688f1b1fc41c747858b7e15f23c0c005112d1dee11b85808ed7199c876473d800a20aa380c9c71a4d1bfe2dc859e8df716fc2c0430b86160b1a376cdf70dd7452c35446e58be6438a363c67322dd00e63378038888f0ef43b54405890a111a1b9c05906e50fe61fc84048d8700cc6c646c1894e3512309c5e10f5916660db8132851b031c146448f80e601dc6c48d8700ea35fc8ec8d7d0f0a363c32b864f0c2504ae37d81bf02e1007e00e80b9053a006c05b91412342017c02e848f08c603d4373801f017634e4376846d102201842cc82cd02561bcc29684c5035e05c48d48d530f620e52320c38310e918ce0388075108a206c284883c8c5f09ec13f863c8007162c00146278b9610ca30ac07300ea2dea309c58b0b4a1e6a308c21d055916d63f9868c8a132bc410e8ce30fa10aae28488990bc222f415585e50bd222ac42988b705e22bc42ab88950f961f243f987710fb615b42f786210832455c1b788c08b1b19c435345098b1a229c44f869f00e601dc2f2915d092a22ac45b84a50a922bc428987cf0eb214222c6c50b113d0aae03880750b1a22f42f185df10a622dc4558af10fa21cb4155458d80ee01d445b8d270fa21cb40388075055617a4429454581ba1e9229bc0c70f2114a64e3868e89e318946b6869089c70b8430a400380061e02223c415088d12362f985ef1939035e06b8ee30ef63ba206bc0d70a5111ce33183cb08df159c01644698d6e18fa104c2090dfd0416082914088af03fc3e9442d870e0f1635a86c686af18440608612869b17cc35488090e921ddc1a786490b21036e0258096810b0114216806c810719a42aa8dbb0d1900c66ab868c8017162c06d400580c2017c205800506ae002c04284170062104420a8fb51f923f6c7f0845304fa3c2c7de80c70106219c7f1858b04ee3ec436186eb1ba1020e02f800b06ae00140428417082a3f6c0418fdf0a8607aa041c05f010a105c04181eb828a3e92041c085082e017c20a8fdb08223f24228805d091e144c1a68d7500c23ed47f0827d1f7a114c78580c7088a3f5c01880b7015243fc13b8fb1054e07a40b98387031e020c4318f9b0b6e0fec2838964810b017c02e848f0212102c05b80a91ce6104c2078e711cda39dc228845304fa38d473481eb08ae35d41e28e75098e11a44ae86b10a9a1a9413b8e65054e0214431446980be017427b8e7288af017c02e8e730a86109e0a38e6283d7)))) (q (q (ReplayFast.packedGroup 6 0xa723f6c0950fd941de2dc90768ae7172c2b9519b8d72466a121c5e9048523962f388e49a57179469551d58bce47522ccc0f90b31375e0d48dd691c704ec471478f8b161e3c005486790ce05ba901c04300d948062db86968af715ec77983d8a3ff0e0c87251fd87061a928fdc38721c91e162ef8784a3e3345c346512f86363eee087916487fb0b6c1fe41818abe0602742c51722a1389e05e80bf0c2d099e2ef85bf04ce0e1411d857d0cbe344a133c5bf04ce38361f585df0d6a126474286390b4e389c22c42679f76177c2df8ef3225e0fac1ee85810af6085432e865f0ca2130408991ef005a017c05b80b90722099c70651ef80f201fc22f51ed87f23ba28f5c12d09bd099e133835ea3d3142c64951e7863646e2897c5bf0bbe1adc8979178a3c71a0c13085a087bb15841ee4fbb8bbe0fc47dd493b89ea13dc49d51478cce451a8f0c38103ce06928efc5130a99477634185a09c1b1e044868d7f000a232c70690430632382429c91b8a3b70b7c0dc81bf034147562b1822f0af9183e307829c903302b440c51d1836a45028cccf39233233628e6c4830c350c1616282c7060a0a724b2c9652339472e142837885530a1415451c9850605541bc51c585420e623c3c3df0f0d470e15087be8f6706e43d981f09e7b1a840d24ecb80fe3cf2249c4931d9506f616b829881ff06f407f81309ebb06840d28d9102e13cf61e4802c9cbb07ac7ae8f3d1cb9470618882c683d746fc0f58e72a37f04e409d8e86a37b46b453f42f9a2ee0be28ddc027234605c28dcc73f066d393e0558e4ea36b1d3c3f3850506ed451e338914682d30b9c30d410782d2067c0db8106a31319cc69847a19cbe1e846984f83a3123e0a8d9c28522f546c634191a10cc53de627a8f788207040c33151ad962e0a145b651a986520cac01651a1865a0cbc01651998a3232c28cbc6ab22960de28cac941068e0ca40165193984e17f46115191a1b200b408984bca31f025422e518d8dd60de28c4cfc102763af26a0c12f1a8146163a48808a2fb02bc05f81f0a2f708348ce517386360c645bb4f1f9b860e3a045c08b03411e4e3c98f1e9d9f087476747ff8ffe11728b8c80721d236d21aec66d06b918de340859c8843108419b44d989be18dc26c516f8b9610ba8b5cb8b0252310a8b0c3e1092a457426184b122c21a7c2308459032e44442a551618aa215240cb911108b5456e28d8f74a2930014430513b850644ea8a3c66f199144ee21c85daa26f2bbc10e8b68a267155c2ea50d38ce2434a898c49f086d44ae24a8430a237146c88d51238a26454288dc4a7226144661e78082902317b440851178b921a5a88acaf5043a2dba455d0e91155193610e86731cc2410c18c874309f21932887c8090d55443633f85c6a20f0bc46f447ff88fe1ffa882c5cd219d440e6f386a8a203388c67150f98cf61ac48b84e4f815e14b2248c5131c9d030e24d8491018536362778cb30f8a363287bc4ef1965390e10e8e431ae543be32e85a0a1d71a04331846f8aca11ba158c5e107c20ac27e4c5671f91434e86f851b0d5542d628d8ac2a15f0f3c7b748558f263dd2409c667102515ce2f0849710a90d7610e835d094a087418c83370e821cac8c38572912322446b950ab85e2435c29e839ca09f1dc489a833d066e0424324904f0981429625884bca1430f6c2605079845608e401650778d0609842b285a0a0eb178423050738e4e1d72838c0d905b136166c2903e90b32164348506d81b2187c1678e109d031a2c42cd0eb1b551f6642c87d88e2f17bc740425584aa1c5c28f435d86320d72835c091034941a609484ed07f63f3a830c21d203d417e0aa819ea0bb40fc8cc86ac935b26b42eb5051879e1f5a827c3cf0ae5411e28b8519195d0ace28b82b2a08745448a18e5e8677087419d504187b612ea7b9c5171ee51eb63d6903f8aae175a449c21d11260ab2819c21d118d028e0518624a05f0bc486b8ff59fea0e62815c50b163926968a789a5067140a608c8d4ca047209c2b9501f8632387280ec5cd05b94056057852a9feb1b4c3b04ff3820604d27f8c43922e53fbe2f78d6e9fdb10e41e784588a2b129c28a91329fd717bc6714fe98cde31da7efc2f10c453f7638f87d89faf17cc3114eb5835a3ad27e8c5ef05e235ba7e6cf6b1ada45aa6a1c5df1a853f2612d85a09c67177c7194fc78bbe160272dc5df1cb53ef62f786209f7716fc7d9c23d0b0135c66b8868c87df179400c809107de36727d0c55d0bfa175a1a6c67306993e7618c866d069d136e21f84da9b3701e403f80a7016a366a7cbc49d08b93e5608984c09f2715742f685d69f1b16842cd825f0c2d1e8e25d869f0f453e2e28c851716713e2627a84ef16753e1e13883b69eff06e40cf4f7d89d232c27bdc0a7016207c46ca4f7989de13dc6394905920a221a6cecd9d08bd3dde17883989eeb17bc78f4f618d0609842af85ad0b39192e252864b1ec13dce28c8c3a9ee3177c6ac4de99bd21aa22c6c51b0b193dbe25284ba9adf35bc1c74f6b8be618827b4c5e50b553d9e15086229ecb04248b24f638a361a9a7b0d15b09813d7e2578c209127224c3944f5b8bde175432286a89eb336b42194f5781062baa7aac3fb00713d4e33785f30a32448a7a6c6671e993d46178821d0f7536e66dc833c9e9b0e3c87687f10c92) (ReplayFast.packedGroup 6 0xc342f192538932190a7facff50c450f261e48d389b8b1a8c6e252518052006408e50cb892a118283dd0cb0c3e41ea927d04719ad467e0e09140a31f0f8423050a79d4a106c7694eb1956a142c559409f9d62027a3eec5550fb911d616884749f770c647dd4e078bda18821c8ce07072115fe2f3857e9a270e146894fad81aa384279fc35109924542784d0d51bee0a3c0b0c16102c93c161e784390fd93b7e190812909de367a11fc23f02360d1a764c5e9231d1fd62f382370fe937ce1c08d209ba30e041db462d85b618b418b46e1806a106c69442538e221b820efc2530066077a081c1010205077e0ef80688eeb071409944098812162c3ba919f1ba134a60698068902b11fc6f9447580ea2052204c58b077611d420445979a5223da2cac5970b293a967528ec9082a429a752c40d08223b7a751c5e3061a3a922c9ce651d4615542c942a5828605240a58f3e85470a8c15282a11e110a8e78282a31f5949361c486a4a49709cc1cd520381ce480a924c1d522013fa63388fe8a48f07740064ecd882a10347664eeb895e3baa922c21d2365490e3b18398830317940c042478bca091a89ed0db227a43526d2c07900fa3692920c07900f64842123c3eb23dd004e0098023048d20861c2811910413a3e7119150848f0c341234e3f8d423dea71ec30d0c750b962ef82e49c7738f47478e3b054238fa747c2a3054a3a3a1c5c0b3016205ec1c54f4182523d02750c07f00f2116a746c36502f538f671e8e8d054e3a820acc6a10d460c340ac460f84c20c342f185b30502010416382bd0d42190c31d80e70c1e005c03641f387d607cc6954eff9dfe36d291ed23d180248fe2878a06a47b14342858a089ab7118422e83cf0872356a780cf010a1e1434624523ba2ba0f842588d9c845f158c1178d2aa4730fac881cf151c0a1fb2752c38304660afa18fd1030735043618f810d0671252e4a5839a9a9f43a46a78ea483ff07dc0ff833684a707dc12952378cda473c72f52358c920cda309c5cb061a184a919c1e70a99108e211856c84a307dc16682508917119c2454e978aaa3a5a918c66d23e10ff61fe8638a45f1a0c1af522d86360a141bd4d718aba17b46b8471f8e3e1cea71cd0d507320a0c71c52298aae48a4346522b85d234c2914c7f10fde35dc1e78de29c5316e471452278b5a157c8bcc5e522f115f611b85e70af90ff624183fca44b0c7419c522381a20b2c0fc803305420bdc3988222a44312bc69784bb009e447290fc6671aed4876697921b809e12ea90cc5ef0bad3ac62418eb0a42f17942c0521589321162001c4750005484e170829ca2a7454c86a4f458a9203ac2a6413b82761892758c2e70c2d39a6734814b1e8939a673481411d6114962928550a4230e040d0520f9a5e071425e84b30265118e0958462a41b29f40b78a9ea417071409b4f1380ea01cc78942d983f20a8416c40cd85a20332904ca5103ba287a8dbca2b0a2e28a28d7c6b10aa13bbe2af85a90af9368607181f09adb04dc09a80ab002a01b26a3c1dd03ae285a3fac55f0fe90d4e02b805906a503361b980cc86ab178c1aa47ab81f204d2028c051048d147e28f8165235e1eaa3eec6210fba15b2215c73510150b9618a86b71c6616fc321863b0b0211f430d871905ca0a04022842b00d91b3e01786cf12cd34c62ab872b0e7248242b748bb8bde438a2eac8bb0ba926360288eca8f4319cc3d049878ce636848a8416b831a06d40b5801b100911c602a847088032e4c2858b94878311b41e084009297252c3ae497180be3e9426790188dff018437f49198ce236846bd48a5801624644528dff130e25c4285800a930f002c273881292fb37fc33e88a492f309342c8494d8d120dc23c7c47503ee1e3a4a5c74f11ed24e6329915c9233142c4a548f786360dda299c5330c41234620890a8914b002c28c8517129521c628c893483f71adc3e341778b960a02005cd31131a002c4a6817712fa07ec4c385f30f2620e62898d7483f7017400289390b9607ea3d2c05d03f7125c21b41778016253402f8005127216e42d1817683d7188c09dcd6d0d19002e005897d1a6226340308005127216e42cf85eb09de07aa005c00b03f62344698898d06ca0d8c45284ef000a24e405480b703e220e4005806100ba04ec6dc821505020c3443887a5043a25e2468cd31131a0d9448c8363114a13bc05480b703e220e42c1800b0cd602ec05c806100ba261c09d8db9042a0a0417486191a8e17cc09f8eee827704ec09c8e8a907320e44688d31131a19ac00289390b8a25e41b188f71149459618d871291ef34c44c6868d0fe243a42aa856d079e1fbc47b8de3a2be0c6c3258712907304a400541fb825223420f5cd310db22632005cd31131a017c00584ef1f9d002e698898d00be0174277920b1f4a3974005836b1232075408c88388017017c02e8d31131a13bc7398de324163e9406781eb000a19ac452916510ea07ec01980690db646dc00586d8a417017c05b80a903e20e8c7e04de380be0184698898d09de3ed236ec6dd00d134c6698836911a134c66988dff0a2635d4094894c9a6334c41b688a49a630da41b780a9016e07c446883190172017c02e83930ce634c47358f9f0e8e05146f15209a07e085414182bea40f178c35b83110c751e9602e87a48b57177c2d55205841e)) (q (ReplayFast.packedGroup 6 0x201c40790e90e9e1d8c91a856d11ee1efc1cc80f10ab2058c165860aa4f319c443d8a66a2171cec8af90df1aa21d7435486ab10f61efc1cd83990bf617e40d6910a87630ec40b7471f870e0e0c4f58a1318b21c7c520525789663d7238fd19d0e76437c33887b70d5613f452646fb87d60e1c509838313d6316452086a30fea08dc31686fb14c634ac0f98a3514d219d42a9810914ce05bc38f8810a467308432e8d2aa43b05544a55215870e3cda909c36913e947ce2868b4ea38314345a451bf8e9a37da8d3c50b1451468e2868cd099a729442868cd2a2ab28ac88dc50d18fd442e06a82a29e0f043c5044e838a1e2c3a1e4c481079118ee11b830d1f8e18ec8ea8e8308a63c1a876ca010a1a2eda7a3c5211a81395672a81431e8d392e0a08e4a94a71a1452950a783aa0a947264a53895e294a097c521025e138284fc437121942761148235005931661bf838707063162836d0fb09c131666978ec5023a03e42578c589e8b3d140f4854c98b331646b3868506e141a60e491de9a330e6c3ae875f22be1fcc68c40dd81ba07a22c9c6690b25417e86f8d8a9f9b170c2be4f7d83ba07545044f5d8126047262cc67d14a7488426f41d783ae31640ea8a529e4b00146ef4f13842a1eda37dc2370df503c647b8399073606a4078417582ea0e6a77ec65f0caa196c330820f23b2484c2ce44d1894e146c2684e3d8b9238f2741c5df1d053a9e3388ea688db11b477e477b8d7248ca316c5e90ef508fe1c1823e81db03b43164ed18bc248521aac31106a92db62f18b6c9d8f01c47894ec5895e4872182c5e306093a96357911688d711ac8364e358cd63a6a471c06311c538b634e8f5c9beb19c488d4de789ea3df26ddc13d237d2db61bf91c096d731c428c8c7e96cb01348aa4b5f96be3a9420b8413081e3b1a5afcb5f16ca107420c8ed096cb427420f8ec496bf429c84f4b578d6215225a6c117022611ba0ebc1d703ba28822fbc2ed0bee188a5a0c2e90c4b12143124b338bc643d2591d15d0ca6171a53dc5e507d60f74733865d0ac6130468e8dba91cb0fac47249e78e920d3a45bc12924ad22ae8d391a2900704a4401452b8406484a23dd10908f602ac295480386422462386c5eb0f250716131821281132d5c0e2870d16da1ac4044851310062dac4558b4105e616dc45b48ab93ce29ec3868b6d11562c0e2db912691572ccc3868b6d0112144c40188ab16d529ee599870d16da0224289880316d619ec455c35716ca17cc1fd88ab2186170c5af49e7838a1c345b686b10112144c4018b6b21f222de5b28551090a37d20e2c70d16da200c5b589e70cfe19f433d8b0306ae2d040e28b65116e04a42f985cd1fcd279e044870d16da1ac434b851310062dac2db85c30b9a0da45b28b5f166638b41ab8df50be622ac2099098916f2ccc5b28b41038a41a2459c3210fd10bf633883991bce1aaa0e2c089038a04cc07c82fc87b317141ec478b8212417a386c08909e3144c6fd41cd8abe34aa044ce350d622db433386b91646200c5b588b3116e49f45a68b3324f22d7c27b838f1f9a13c43f887f70fde1fec17482f105da0bd487486d30e8a1d8c31085f9250247cc3868089039a447c3c58f0f0ab643b20e6c649064643b42b683d3044502263588b6d071e1fec3b1928116ca2c0c1308a7b16661ac45b684f70d722c8c350869f116622dc8f981cd221649fc0ea89e70112025416382771e494a0635c8b23039e0e6a5a6c495169949fe8248547200949f64018b6b1c6a1ac45b686b916460e3c3fd876324fa187c1cc527d8d62438c5b6527b881a22e293cc8031c6a1ac45b68b6b24f21fd43728b64a4f3200c71a86b116da1ae4591927916d52d3671a86b916461ac45b6880316d62d3493cca7b0da30bc4368838e969b0f8478a8b4c8ef70f8c2e2877aa4ef17147dc527583aa0e6a71ace35164648cc5a64e359c6a2db442092018cce47c271ace350cf6480271ace3516ca200c5b592738be619bc3ec44db9a5e12bc26d4803900635125a6c9e70a1a2d3268bc1d51a2e4372938c4b124a24282738c6b51ce122d62898792900722d45b6838f16da144c40145a787d6169a937c5c905e522e62aa858e916b178435a88b5117212642a885c907f9429e85390b29c37179c1bf83091c3549b63348083079e39943f88de30fdd49ae10e8e1ca4d349a468685fd1a1d49a62f785f31a153c1e90982bc9157155444f842b00711f762f788ab1b691f663ec86208d7f17cc3ee43fd87fa190a151c0750d7d020604082a31e0d48d61e783eb1b6a297226dc4db0a9903a607481f09adf137c07c84d8980b0d9c55140cd83fa033219ac5f31add058619087e681e30cd41bb80f10f7e0ddc0b08c04950b2a141b48aca9b870874874915f246a15ba0a8c05700aa05421e6d15710261fec29a83cc8663370c8ab420b84160cc28ebd0e31afd392609f81411c9138f63578e3c88430c6c2104fb987c6485a7d5c66923ad020604082a31f560a9c7dc4e7d815a39f2933c5ef207d49965f581dd17ad07be05380b103dd498e1428f92a4c3175c6d783748aff346c120857ea32b0e0c1209194a4bf05c43314fb38c9e0b22779c5e11a6915ee0ea923087b315ec7798d1b07b23eca8a1ce5f2286338a92ec3ed0981496e0ea8dc8a4b30e1c0cf52578d22053436a87f8a4ab) (q (ReplayFast.packedGroup 6 0x18640f180b700c2017c1b68369115e0e4c46b8901107e426481c8fc121063af42fd813f11c6031c80781971e6113a61e78005127e02e405b805f07ca264c27489ab06da0da471088af0726235c4a9831902520ec44c344e980c201743338d81042a378409d4409892a26ac0f180b7015226620f8c0a303e200142d985cb127d07c60518409014600140f888db1afe24fc27484ef1df624d2274c0610b3e13262f586d883e302dc054800b03e21e946bf8f2509ea4082204c0050df224fc46d85ba814702e405b80a30812132435786970cfe0e4c33e800500be13a446d88cb126a04a47e244e9800a002c6ff85bb10e113262048369014602e42c180bb0c32018402f8913099213a47db858b1fcd13a605c80b7072601740a18ec08993017c02e8ed702863f4a204c0a3099210244cf805d000a251c21b8485086a0f3c35f87a51375028e264840903c6017c02e873d1072267c2e5827d0aaa26ec2748887120a028a274c1e3081220e413b827d09d207544a1884c89d3102441c873d04ee09f4274486d80be01741528e63027a3932274c0b70152017c02e801b0022250c0f48d4d023a0f843e283630862257446f84950252002c2748fa49073173439e40a3929e39a4051875d090a43a468f84308e7b132420480051afe24f41b6836904fa09dc3c088cb0632387410e88611286171e3c081e3016e02a402f805d0036004439e44c9881213242e285c31afd132602e886d099116ee4be85c68993102400280b9016e35fc1b683690f02232c1c984c9128a1abc2dd85df12aa24d410a905a8993160c05d80b90c3a248c30c909a88130014334840911d220e434687fb0ec6132449e896b121a09c411b894f22912436030805d050224346b2496b84ee0014919893c8993382c2e2840911d2132441c494f83c6017c02e82f11cd21192264c583017602e430c896b0be613242898d75129d243617481ea91d3102400288e9121a24f470b8eab1ccd23a6204800511d2385e2e585bf127923a60f180b7015223a446d8999801607c427a81dd204123a600283eb1279236e02e91309073001402e89451332171443644099cca1fbc86f8f6b10724464204836311d2338c46d4ddfa38a4352474c3631cca1fc42aa866911d2243602e85cb086920e673287f90ede44640f18005016e02a402f805d0036004448689450f0236c443088391e2a1cf60f4873d023a043c8538e5c9073001424284990016377c45284f5107214fa4b8c495113d10262aa81e31cca1fc43fc876f016e02a402e911906c642fc21a843104ee121424a800b03e213d40ee853f1c2e400c80c901712e2102285fc66911d3001446584bb094a05844744fd58232130a7b5ce650fee1b4c3f890e90aaa15ac344858300c2017430e89670ada08541e7833505d20a042e78431090a3daa486c89f00ba44aa264c05f0f26243426384c91fa942ce1c382be83d719a40f5509f861a250a0f5c5ed03d542362f58fde9fc704240f94fc3a0f23f0a771cd811325382e02e8e0a9bb30ba44a1417780c201740bb4943870e02542f482c6925301741f08430924717bc4a148b18aaa0fec2b688b10071244e0308d82921f1254005490d80be248a0f1c1e3113f00dc45241e383c6227c494890e913f244c0f1861d017602e402f889f121a160c2f98619124742fc2678fe2921b017c4868fe1099e42f2486c9230b722432496d0791f81227e48981e31bb224b4333868f0fde437c486889f1dc61a9a6ecc61d121a02ec05c90f9124618642f991049227244c6ec892c9227078c494890f0ce21a343f790df211a146c489508d83c624343c9889f1dc717ac37f89229bb3078c494890f0c3a243405d80b921f2248c30c85f300be173486184cb1fcd24a6486805f1aea168c2898929125a1ac480e49298e1a25ac491470d80c21c346ec41e392523b8c0f1890c9dc7002c285891283c7127c486805d0b96427a045c1e301152346335866d119910162028ee311a242da766d269213510162028ecd1dad1e8e190831b15f90a1e2f282868b8317041f287a30d2d416e09487a0890f17c424386209f17194c8ba4b47a13642342e9905a8e3f3e2c38f8b46a15b42b485e840d21913c6603880771e314216526851b148141be859861f20dd41e683c84cf0992420a83cd085099642527dfc5e921953ca62a881bb0a91027e04f81709ae3127c8b745d78d1a1fc43e481eb0542175a16cc6690bda399445c8e9903d61fdc16c86d301b2188245cc6691ae11286250863e8f83329459a8c9d17e51e6601e8798818f031c0014721815602fc251471f8a362cea262d0db21c2338a236c4c51ef213a4649440780ea01c479443c188da101c1e040db8d6a1264321845d01be036a37dc661096212cc83c8d128c17388c01744a99ef231f42798cba8763131c2648fbe8383070423f9141005234e2147c6550cbe167206dc45d01b611620b1c0950bd23672078c215233902861c386fb14ba48541c189eb14260c6c425884f18b2290435086a3053e03c418686130932190c31f8a350b6617ac53186750aaa0fec45c87c121d2457c3a787e7066e129c25484ab0c960864110800f079e1c0c3908db511ee1efc0b280a1051d03c61c386fb14ba212c4278a1306fe28941c189eb18b2290414f8a690e3e08641108671221605bc1d883cf24f2) (ReplayFast.packedGroup 6 0xd762ab835c810302040a18e3a91b30f3c6c048d7895e17c2468c467097923360ea846489a7129c27e84d2919728542878c2e917f27c445bc50f172922be501850f17d5229621c889f850a26a244dc9f10a1a2e4a443ca030a1a2fa2386c70d192521c650a850d185921b60db813690c302bc05f81e890b312f4259801f803e068a426d141242120fe2858c2c907308543c0482d966e13bc594482b87b600b2408cb411e29201672f913f042a04243c047c3991213bc63847a5850a17b47c98d371fbd1e3e734900a8f0707746ea88b28f0325fc73789428eff21640444103870e040a1f1cbed193632646188b9707c62cba3b7c65d0b491cf60df8f7e8627322c2858c80834f0c4c0d3470d8a1e28d2001c0030f051bfe0018b648df7000c37d46e380064272370c00316990ff600183fc8db7000c53d46d9800646522bfc0030afd18660018d1488df000c23745f1800643aa2e3c003131916ee00191b08a83000c68d41a78006069a1ecc00307b114fe0018eca8a4b000c8c844e9800646a2061c003018512a600191a088e7000c23944a380062012236c0030f8508c60018230805b000c016446780064362204c1d5021e0032201c39905060ba41f4413b842a04ea15cc5eb226505961908df71b3e375c1cd80f502f2059415c851087c719b418d91630f123abc918810902aa0bc40e49259156d0f5610a87fc87870da454143af86d22dca1c9c5e121e10c1621c8ed08177121405d41df8a1e31fa0bbc50b191504ee18489428097012c2a241038bd2025416240c78da648ac31140bb8872200205cc095034502a62f18e3c810f037c18b405f8fb63f7a02ec46d0951007e8e881a4803b06d40c581e8803702544bf81a3060a009c8e8401181f204ca002c1030265000e001836f000900262ae8810800b0044002800900ba09f421a401187c20012005c6b92271001600280030022002c0f386b91afe0e0400f84670a4a1f5a002c00306d61e040028365119635fc00483092292007c008838100161ae400d86a4801735fc00180090612007c005836b06ca021c00291490f02232c27a801b9cf2031a008c00306d6004400d811d1a5e02a4001836511a200241d780110036100c08e805f003a233202fc05f00ba0074416889b1f76043c09d401d89de0072054c0110036100c08e800900060c2402f884d12ba22fc08780a904fa0d946bf8fb911be3afc7a040a984e20022030c3bb07a900de27788b6803b000c02f805d075e3972004c009006e100c02e8061050210d46f2801d07c6150402840378012100c1c98003003e018402e801b00220a0410a8365000a35fc3c088cb1c12119c01b8d751a5e1f5c08e8451070243f2004c39312e202ec00180b90702100c1c9801f04ee02a435c80090d4a48cc20440bb9afe100c05c80030b7217141b28277133e237c29f89431d7d02e62018393090a000c02f805d0036004405d884d117e0474087836504ee00146bf81df11be02e40bb8985135626ec3a086d30c42162c1e18e588177100c1c9801b002204742748429098502a6001801f017602a42518def1a410e4e49483928ab70c6c7d545418006007c187889e8a7f26ac80f88be87270e4c6bf84e99a5e100c004c467000600143c0893500120d94465400980121fbc3a283190fd1100e1b5800287270e4c00186b90aa2079c201446789ee13bc49a44099df617842e744038006006c00888d88727000c00580051afe0d941b588cb114a1e0427a866d095e0c647b2800500060d94465866d09ea0dac3c08fbb105613041c983eb128624f473c91488727000c27a800506ca232c1b58781042a3822145c5130ef502de05b834683e304646af8d1283c7357c1a341df80c238547b6413b854a392c43641278516449a091c5ed1fbd031e2f2893c816f198426040a38bce43d2029c2331a25000e00281e3003e02ec05480a303e202dc13e8123018e24fc13b80b900a612142518127126a19ac86e84ef02761fdc17882ed05ea1b4c43086210bd2250c00185c7080615048fe4127800a049c05c40c783c6001405181f1016e048c2e682770b7226ac0298485018e254c33590dd09de04ec3fb87f905da0bd4369876f0c42000c1c984028007017c02e80031da6133c739400380c2017c00190451f9e40b409481de8007018402f8003099e3ed2201c06100ba3b9c825800321750e4e24281e30a26243c0ee853e824725142dc89a6817316dc2dc894680a7001405180b70172014c09181270b7224d2093c05f1aea168c289870c8247254c063c4f11ae902e62d685c5127d014e34480b923ae02e405b805d08620f3c2dc866b0d1a1fdc36987f121d2028c002806100be01743cd89931dc613bc2b686230c42156c2ac80d900a63b4c74f8e7308ce049c787405380be014c0198d290dba1b6c09191a50efe3f3a05cc0b91aca17ac05186ff134502e605b866b0d1a1fc4874827d01460014030805d018e24f42778dab1aee02e42f8906f0776100c3c791f51d3e412437186e0817302dc13e868d0ff61d8c4a780b8818f017421883cf1aee16e44c940b9816e1a343f887c904fa001449e886104ee40fc6bb913305060f3c21c87ed0602171a05bc1f1016e02e4030859f0176185a05bc0a3000a017449f84370812028c0f889a700ba001449f8435086e121427480b90176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d4578899a9c1304d43d584b3097928464ff8a6513aa00ec5084dff89de2d0a66bc50f2345295652a850d19ad37be335866d174937961f085e922ba353425884b31eba36726f0c6530cba3e326ecc47d0c2d375e1f28fc69b130f9c02684c2934736244d14d7d8cd235f26eac65d1f2a15026e6cae3182e00ec67e4dc18bc2125c1f08f5908c136f61f383d709d1136634084b5895e35bc6974029805212d426c4dad8cc20cac26c4a81950208745c34da7892e367e1f0842e9aff0fac90b4d7d8cd619b45d3463b8bc618ea6bac25b08cd07c608c878703e212f425982308acb3bac2b3856498ff1a2409d4997978e265c4cd829f18fd35966818bc715ce344c60d4d5f811229f401d8b148a43148426d4d378e9e2aa462f803b17bd34a62878c549a43389c1ca4d1f88a638b45b54d1ba272114c8f04c7f898a31fc4094d158bd625aa689c285227931fe30290db0ff61d8c26284771ad631ce1cc81ad1f5931c606a825498af11bc2ce460d8c1a167a25bc4b7156530b611d9232901b17944064be987ca12ec90b84b1172712cc2b143d9850e044c1ec4b6b8d7243c22b1c23d045a00b21d2c5610ac624321cfc39f07492d96430854e969b0e1469a4b41921a1b62559c68523d529ee0ea92089357143c62b480d87d6203206dc96b0bc226ac06d49bb8d6a4952313d1570ff61d8c3f8874f0662470c1cc4613892e17841f0861308c236b431349ab8bd637024d3c50f1479268e76a8cd0815702ac80a499f8512084a4ccc98d005912fe02184be8acb19742b2890d0979264e27784f717cd243608d890c931b486c25e497d9a8a0ff46df484190820e6a4b5c6b50bc239b246cc6b511b125762368e7092ab1434653495398aa143c50e494f8e660bea494c51b22d10e461c881709233197437084bc921b045401648b7943a143462547b98f724672131c26323b921c608980028f8711443eb47898466250a363cef71a5d18de10a8dd889e304ec1be813b1232324c2858c8883bf04ec0fe837c827722dc0ef88b7027618dc3c488710d8e143435b84f109b61f0a45bc13b0c6e1e244388a03116e469c51548b78d6e13c445b48d98bc2494a363c6b722ae1fc43a788d9110e1b1c6fb851302be3b7c63884db0a1e243246cc6b714061b1c28991b7116f3b7c26d8a2690e318dc44d47898c6e04ec45b878910e222bc46588d9240207644868df70e9e1e32486c15f18fd236651592010a7237ea438d157102623643f887fb0e9e1d8c6fb91b702be30b47598c7e8f131e2443848b793e22dfc45b87898f1224341cd47898eb6437c3c49168921b07246df48d997ae280c6be8bea8c6f07f409d817b123224344a784f50cce2fac645832112a62cb446c892911c61d1c4038d2f191a0d3c35486e10b6609242f5863692a704646978928929f13d45ca490da2ae1fbc86f840112a6253c4ae8e8512aa455c3f8874f16560cc473c87bf042a24345594955a2ae1fbc86f8e850fe2199c642855712aa05824aed1570cce1fc4647855702c2255446c8b2c92ab129408c84c1079e3bfa4a9cbeb0a162fa24a7d1570fde437c6458e85190124a676f8c72923307f409d890f8d6e079c6de490d85060d5246fcb6b0a2e146c63948d9a2be1d3c730919d21aa2ad410a82830bc60e1c72047898a2635122fcc3870fc107f64a28370827704ec0fe837d946a0c4e2868c8883fb04ec64d8b9f03fa0c4c59b837d19110f8e094891886fb2fd419086730a16324c1be82d118f90df669787d702121dec1e78da70a26443a189c1fd06e10b46094851b130d07f609d81191292237a09dc13b06fa221c168889b071e1fc43a78df712aa0e3c3f8874f1bee457c19081fd0a1a05f419c8b2a85a32e5c597890f0f1104ee0b9837d05a20e041f18313027607f459a8789138e36c40aa810901722af20fec3210cda0e3c8718dfb0fe21fbc2fd874f21be1d1486a8df706a20d3c0d880f503fa243209dcaf91b623d3409d8a8286270e045cb8b2f0f12271c0aa8109033e079c18943e397da2c2c6d88f4d02762a4a168c17306fa0f8c1c787f10fde457c3a790df0e8a17e446c866d064237dc1ba8351069e0b440d780f503fa243459a8c3704e648c2486cdfb1bee19b443d84fd165636c478448d9871e1fc43a78af9121a36c44e388f703922a0c084815524b117e61c787ef0e8a437c5f988eb16e62c2c5eb90e30cda3d347ce8dfb005e48c475785f91d690df64a78945125225ac4be837d14660e3c3f8874f12a637da1bec98d0cda257435c837d064219b41c78dfb0fe21fbc289874f21be1d142a685491bee3cfc21f906d09fa31c21bec37d098623640f1498d8cda1a2c40987d50fe21d3c6fb84fd190925f664c90e312e317bc64b496b929e2514494838f1bf61fc43a78df709fa28a42bd8c2c92bb37ec298911b236d2556519895382be321a4a7c9451135251e1429266928b208408c88de925324a4443493f8bde2fc2494cb730cda24a45f6493d812a216249ac6b903ce3742494c11903e2130c46cc21511b1248e3be8f9c88eb0c8433384c521b635ac3f887ef0ff61b1c0d6874f0e8a1d8c23b90d5069e0e6406a847492270bc492140c78bde031a487cdcd190124365cf920116fd24167e08ebd027e403a0efc50d03bd23a62878b2c91c7155493648df8df612f246dc285207d) (ReplayFast.packedGroup 6 0x229422c421f9afa1a2c3fb86d30e6a1fc48748c7f174a36d410f823917123a7c5c642399afa1a2c3fb87350da61fc48748db50ff61d8c28682391d3e2ed211cca8b119a2f3210fc9ff13e600244fd421793fa496c5c540df869634cc10b821f07ba08e46be868b0fe234dc6be868b0fe243a46da83cf0aae1f242868bdb02c21294260811b0bc239a476880970872037c15c84a087bb496c11ccd7d0472285450e8a1f142e155c1ee42399afa1a2c3f8823918fe1a2c3f787450fe215743a78207140a17f471a42398e9e274401d8a0c843f35f434587f70e6a31fc10f925b04723ad42ae868b0fee1b4c39a87f121d236d474f8c4507bb17f474d42398faa319a10fcd7d0d161fc43e4821f138a287450f8a2324c60b6210fcd7d0d161fdc10f82390da61cd42f680091fbe272211cc68b0fe21d3c508421f9c16298210bc34b1a6635f434587ef0f2a085c10f8c351886319462f916b07f6020c26b84d5079e144c2528e691ce236cc260421f9afa1a2c2bd87ef0e8a28fc4598a0e842f0d2c6998d7d0d1631fc10b857b0fee1cd46218c6518be293c63542178d161fec3b187ef0f2a1fdc36987f121d228845328843108a297c51f8a5913a611942fb912d0aaa3a641fd81291c6a156410b821f039e13542fa823886971a241b8834b07e208cc1c18d331afa1a2c3f887c91d460a0c18683330dee0f747d084e88aff28e46a38d6a89d31fbc86f84e9135629ec6e444e994a235ec51e43f18bc60e0c69a83df871a05c21eec5e3058e010430e829f07ba07b40eb90032016401474382cd0d8603443bc43dd8bc634d41c6815c86971a241b8834b1a661a2411b83dd0c821a1c05b83df07e215dc36c84e90972198c13f86f0816f0e0c4a0857f023602da1eec6410bce0f748ea858107e22d021a5c68906e231fc6998d7d0d161fdc39a834b1a122e965e38bc3178a00245d24d09870608cc63f86890b9e35f434587f70e6a1fc48748d091b6a0f3c05b811b011e01b48f64d0997962f445d48a4f8aaa3d524cbca4f03aa363c62a434b84660e0c4a0813518fe34cc34485cf1afa1a2c3f890e9132e3f8468485571b6a0f3c25d84a50fce0d2c8f6826d2099342634485cf0706250409a8fe11afa1a2c8b58d09025239ba4cbcd7d0d161fdc39a8ea7132e317475acc61001230fa4cbce0b132d3aae65e802f19813a9e52c857b18bd3a7e2f6927b1c0d34266848a651996020c0ea83cf006e39e608480b69cdf1fbc86f802f198918ee2df863a9cdb17847cb401b870e006a250c6b50941022e1bf808a89a319c42684dd78b7a375a290c12f0a4107c641081f09cd3126483a46dd80e63c6202ac0550db9147e0d8851e8db3190436c46db848e1b6a2bfc6410afd002633a80089ccf19ac6f14e658f5604d4731c4b3098139666d58da5879e08545df4d3380fe253268bcbc51b622a325dfc10322761fb22acc3d10ab215b2527ca1d03ba293a4f2c1d512fb07744fb48138aae036a37dcf4913a511d67a78db4861747044f243039c1611d214ac6530edd023e2f4808f0615006600c8093009e367211fd041121901fe1b5807e82770b1c1628303053901fe03f813b06c60e342578681070608cc4a085e91b4a060411f846f24bd04ee344813b0b6601fc1b185e91b4a1fd42dc84f104662efc13e84f7070625042f482c7012611bc333868d0fe21f243a7830112860e3409a85831f820a541e788130df63bfc6994295850617a42c184bb0ca6119c4be8295087211646ec85a49027199c34687f10e9e1f54409916b1752345c4fe497d92fa1bec4d48d33932e22da4becd2710262ea44fe8d171715204e4098e590653143450741818cc20ca209dc36b00fe06041b187f50d1225f409d4bbf84664764135830092fb0d8c27b8b468df72efc5e8418186d601fc344838b0302369c35d4181a3fe19648ae407f80fe16b40c0407f86c601fa264c4990bc221744be407f86d61bec03f868909b234cc09d84f70b6613244b54d33928a1ad424f8d330a92359643082b69a2716cc6d346fb89b201fc2d986fb168f0e3484b46fb9b4e3de203fc36300fd11d6630925b14b501fe1b5807e847312ac364407f80fe199c344868d0fe243a42c184d90472134c27884f71aca2d1c41081190df613041e78db508ea2f425a3c6670d1a1fc43a78a110a1a2d1a5dfc66708eb11d4612423989b201fc333868d0fde1d143f8874f128a08e25a3cce9176a30246898ad489a716e41c5423989a6143c508422b845608e41a288d089a732e45df88b3182501fe1b184d900fe160c269461f8c3e435c92d89d289a71a2427884f706d6134a409cdf7102613f476f8cac89a7199c34587fb0ec61f545a386670d161fec3b1847517c23ddc54e44758d161fbc3ca87f10e9e11d46fb8c4322d6134c6274b47968e2a3272ccc4f08ea301a720c9f90a1a2eba71ec9c30a1a2a526cfcc0d0a16300a5decf4317790ca6194832b06824974850802c968f3ddc5c5461f8732187c262407fa05216e403f838b892a367a103cd131bee35ac0bc88b3139101fe2dc836322ba3534329865d0cc2046c03f822b04b6084c144859c80ff457425884b30b720a6c233820700fe02cc1c58617168e335207dc1e723c203ec9084e21a30a21ea70bc4f521ed38562f78ea699af335c527850b1489382e2f784c4936b)) (q (ReplayFast.packedGroup 6 0xf3c89f8db516a5081e27a84ef0cda1a343f8915f21d23e24659913f021211d20fcc68d0fe2155c6bb90af0fcd07c60f98d2b0397045c089854080a73c5429f8ec8806f014c0f88b8b0d221fbc3fd90df0ec6081c5e881cb13fa07542328a8d006e1fd40178bca806f014c0f886910fe243a401b8bc50476022403f81f9179508ee34887f122be43a411d42b99022250a11dc7d71a5e08961e781091a95081e02981f117161a443fd8763040e16fc11289fd03aa0e7417488d91779089602a820780a607c401b8bc5040e345c044807f17964144041420780a607c45c58207061a1e244a641f1806e3d7c02981cb006e1a443f890e90fae0f3c6da8e40839700dc8a6894c826f0a142fe903e80a7014c09b81f10476072c336868b0ff61d8c3fb86d30c3e361c53241cb839608cc03f803718b208ec0f88053026e19b434587fb0ec61fbc86f87f10e9e1f5c1e782b90bce38e411242b98cda1a2c3fd876305b21fbc86f808305710b6693a8a5e8573340c0178cfc844b30940178c1e83e3014c336868b0fe2457c874803703e228844c2808900fe31943eb83cf1d3a30b462f41378cda1a2c3f790df006e04dc35a912309b504de0298225026e08ee01b914d0395089602981cb00fe19b434587f1006e089411d82b8844b31948748c5f03f3414474e41f18396014c03f8c6503e23f540ebd11918bd072e33680530d161fc48af80370d8e022209bc1d71ad5014e0298f5f006d041e139918880ab16fc36d4053929a01fc01b805321b61fc487487d7079e36d486d87f10e9e13142fe8dcc80a7014c02a83a506060fc44cb8d6a80ab04dc01b40538cda1a2c3fb86d30e6a08cc03f8333020e317402983f106ae31842f980552069014e4a9892100a5041e3458107006d053e04e8170826f19b434581078fe243a48288db481a33f8409b87ab1ada06dc7cc8ee9028a408202ac55d09aa22e42f681eb1c0e07e42eb80d905ee1cc4112403781a2015401b814f020e072c103d25b13f9072e01b8107178a34cc5e5868906e244647ea4107806e041c7208107029e00dc0688d331afa1a2c3f890e91b6a0f3c0e581db8716125413f843083a7125425d86a1100220542a441cb9afa1a2c3fd876313ca0e6a0b5c55709d1053e01b8d331afa1a2c3f890e917122e2c5c38d691b6a0f3c0a78fd513de14345c1414f8d161fc48748b871b5608546da87c915ee2a0426b89ef225e2dc201bc037020f0344344902906e100de068803700ab17141f2843504ea485a01bc0d11a6635f40838323006e015445b868b0fe243a46da83cf1b5600fc3e48af10fee1cd41dd84d50aba102c3fc86d50976130c70484a50212058416c81cb144604a40ed4055942e143461d4037829e34cc0688107064635f40e980550d161fdc3698e09040e382409481d5006e3e940c3817d1cfa2184785816b1f35081e4e781230252296c0edc5cb1fc1074e34587f70da6074c0ed83dc83a71a2c0e987f083b7172c6e041d3a1d236d41e7855d0695073e4ef850d1671059659e89851475053e69980d1020e0c8c1928d7d0d161fe436a83830466250409a8165039e074c50e81291a5208cc1c1833307e2078c7d88c61021222e40f59223029d074e1198383081635f434587f10f9243a46d58db515e20f3c01f81db0d161fdc39a83bb09aa1fe436a87ef0f2a081c73c81cb825200dc0a781cb03a611c2103c2071435076e8748db5079e15746be83f1097612940b082d917c5073e6be868b0fe2285c61f81cf0a1e30f20e7d0e91b6a0f3c2ae83f109763114252816105b1059611983831afa1a2c3fb873509aa05941dd8055128204d434587f90daa04a420581e31f62042401b814f03aa073c0ed8033107a11c202acd7d00a90eee2ae85ff07fe163a02ac68b0fe243a46d58db5007e0f3c3e48af1081612ec26184a50212015401841659afa1a2c3f790df0fe20eec34587fb0ec61fc43a7857f0a1e14340b28bf889ab15743008978877715748748d7d07e23aac6da83cf069712ec252816106532fdc2868a04864b379406843239d4e041c2aa8d331afa1a2c3f88083079e12ec25281610652301a083c0d11a6635f434587ef0e8a0d2c0838a1f0a1a3132083c68b0af61fbc3a281070d161fc48748dab0aae36d401f83cf0f36102c34587f10976130c25281090fce015619283230d161fe436a87ef0f2a04a401b84d5029e076c1dd80548af731046c38a3c8a2b143c65a44e99b4a36d226bc3cf177d0f765628123198108e672f8239227d0346068868903f9041e65e88b3182d040609a81370202041a1d2c82100a70604029434b998a22cc60f40d18d1203441b842b987d60a5e2df92168307060c2324239842a3f8a10bc5bf1c19034661680d081bf34ac12383a503e5034669980df01a2085c287821f8a1a2eb210bcc7f03da27cc4fd89ef12fa0fec80c40d181be034478042078a2a2862068c0df01a20d2c6998d7d0d161fbc3a287f10e9e081c91e40d18d1207b41a58d331afa1a2c3fd876303ae40842e7827704fa09fc30e900320163a1c06887a92012085c7d2839b22d5085e09a8137004e02f414b40df869634cc6be868b0fe21f2406f8217043e1ad411c8b7f170e2e245c085571d3617ac24c85e11df2036a11cc21724b635f434587f10f9227044fd89f9010612642f083cf13da) (ReplayFast.packedGroup 6 0x3bf41a340ed826a0a2418084530102078c1198383068203b20f1c3830466114416240eda3b20a0417082b5027502061448135054e12f41808289026a077c19f836d08a611141b581e3068a1eac076825b04d6097c6ec838d01020ffa19fc36d06d617c46974301851204d425d82a78ca619746f0847d0b350a260ef813506da0dac06b81e3994a28d461c8b9f194617bc92441df86d600da076c28101da167a09ac26f04ee09f41b5836d026a078c19f84bd096612c432e865303c60e0c26183ed060200b410982890edd04d613b827d00ba0db41b58341068604d2040c29b0ba60204274413583be0e344a0803702ba0c042b2813509e612142fa845108a643fc16382a709da13a4667902f188d13ce0ae85f50972165427985f6860301f418080b4854f152c70c82a70f1d13ce30f84ed199e17bc666423f89e608fa02ec36d06d6180402e827f04da1b6c1a184bd0ca643ba36dc05d04fe09d4136818103c508ae02284c08303010c03687eb0b3d01764a2836b06da07b402e836b071a0db40ae86bb23fe060405a822a80bb0d0c69784bd00ba12cc09a8e5c83030e340f680b503020d1c2f8805d0f5624122f8c4af071a0d0408a811b016a05742f842a7854e275c2868ad68db3381422f46c7808a01b2320cf2903d215422fac6410d8e17d2300c357006e0e343004641a0fa3adc20b907e816b00dc05980b50c811b1e20e840f1d711b0e60e828515d11a1e6f8845e8c83185c03e838d1372222c4858995137d18b633986a913ce202230fc61f0826107c76c461f9dca105c85c4419a15a106485484132145106620c840f216d18062e78ecc8bff341c0178d008ba7422c82b85d3213117de8478ebd082a420a2facebd0822420a2ebcdbd0981171e2858cfa8b77142c67345818a0e3b721d4c3a923d915fe52e850d19c115ee33984c68a973c2c7248f2085c3159c2cf821305c237622a0cc1b178e3b7c66044f38cc212c4262c90d068d0ffe1ff8a6680bb131402e448d91061232262cf790989094e12986c283eb40840fa8ee887f30b9c69043a987f20ea2274c4ed1595135e37786df081a1b9a26accc30a363382263c5ef0fb1131627984ed197511d6823847488ff04a45e044759972146c92744718182474a1ffc50d19d50f762578d2f0cfa35ba1ddc5c517d10e762a084a91b6d038612383eb1ba9012602481f2812f393c2a54049848e0fac2f287871b3a0124001822f012e02bc0708d3922510e2e35a8d4509323b447948e2481bb1ad46df8499064a3ca406e435d8aba17f475484c70b1d0d2e87487c91b6a3fb489943298cce17bc2eb41d387c2074a192c4990ffe3512191c5110eca10ea181cd5508de16ea16cc94302060b5c902420392860fa478a8ec90406358c2e3417591ee05d40b742b7879e487a10fc21f0a1e142c4fa4241a33a2dd211dc2850f7d087e10f89f6846301f403c82c4840f155c72c8d7683fb47cc4f441d791d2277203fc6b5093e365c22c8d4508fe0ada01bc03700fe075c27784f717522e6c3eb84d91b260f3c5e580831789075e10381fd006e13dc03f866d03ae1a343fd8763046249d451842318fae0f3c336868d0ff61d8c26c8d9305b2020c93a8a5883af01fc61a84d90fae31946c981d6840f07f403f866d095e251425e8089021224920fec03709de01fc336868918861a343fd876303fa49d451f41db8a1a32b203fc1db006e01fc1188f5f040d08c60ed803709ee01fc118820789de27cc2868ba083b700dc03f84ef09ee13d40ed823b1ebe081a11dcba31b262e520edc03700fe13dc0ed82318fae0f3c90f87c5172d076e27784f709ea076c103d1611721076e5dc8ba309b21f5c88c8bba82cb397c10a927681bf48dc10a9232816f0f840ed407f816e3d7c01b81650606264c01b807f09de13d405b8165060607e4336868d0ff61d8c3f8915f1a5a0f9408484bb227e197407e84b11a864584103823b01be07542868465195d037e418823101bd08ee560850d1391081e4ef8b43119a29ca0fccf5f17f1073e4aa8a3882cb02dc01b84f709de01fc33681651b262a8c34687f10e9e00ec5eb41658cda30ac696810918761a343f8915f227e2c6c4a2850d142d02de01b84f7016e1f1463f40b7806e02dc4a281f9060613bc19440b78cda1a343f790df0fe2457c87480b70fae34bc1e781091b6a44fc26c8ce30bfa2d7205bc03709ee13bc03f8689016e2ac4416835d18e902de01b80b709de45840b240b7840e00da03fc323006e13dc0e7866d04820c0c34687ef21be08ec05b807f07e22fcc0178bee847700dc27b8c7f0f8a08ec1208037060613bc2868bf68477090401b830309de08ec3e28a048483073c12081f9806e13dc63f87c5006e13bc3368c3f03f20c845ec4323806e13d427b84ef04760c8c18183248483090406f43258cda1a343fd8763064a49d451543258f8a2fe2191c03709ea13dc2778c3d0f8a30ba05bc24107ca02da0e7c03709ee13bc11d866d0d121a343f8915f039e3d7c316882d130a289a0e7c66d0d1a1fc48af90e902ca1f5c69783cf021236d489f8de5165d0596336868d0fe2457c0b28d77079e130c084913f039d08ee4a2823a860719b434687ef0e8a0c841a88141246108ee91c803709ee1a24103916109e1081e27a866d0d1a1fc48af90e9040e12bc69784bb0212))) (q (q (ReplayFast.packedGroup 6 0x3a7c70383d70b1e0b2c06c806105ee1cdc3b642b58fde1d143f8915f241a370c58282b5168511663f787450fe211645808b3f11662c4a22cc74f22be370c1b68a9a87e3041426043e78112370c8b38a9c87af1f246e182a1207e02221c2c7f121d236d41e787f70da61f2489986210c4610e424282e908b21a7c1db438381ce45b2129cdab011236c4129436d82de1e2c47b4363871e1fbc3a287f10e9e199c91488e312461efa1a3d1f708ae067a1a2d0870b1640ea1a1c5551c69053e0a78036868312541f085490976130c2a888151b66116a180c5eb0695053e33383411aee0f3c180837f071e1fdc2f480c7029e04c41bf86b921ce12ea0a7c38f06820c041bf85e90fee1adc1888d310bd6053c3e3434180523354044834106020dfc1c787f122be1ae42868bb3227e05f40b690e486830c0414f838f0fde1d143f8874f13fa0d0453280890632199c50790d50dca1df41a7434199aa0c04195c499047e1e42180c029072e0cac180838f0fde437c3f8874f22be199c286832915a6155c6bb83cf06820d0c6fb887b02fa48321a1cde314d50d061c787f121d236ac2ab87f70da61f2454f8a6d0bde3fbc90c821920e21882194c38f0fe21d3c8748db10112155c6d583291abe2c12180c32b00520e3c3f790df0cce0c041a089d310f62752195c02906550cfe1f08d7086570cfc1a38343068a0caa1a3c33f06020d041954345871e1fc43a78db10a1e022401d8afc86870d0c2878a96868736c47414341871e1fc43a78db1011200ec4ec433f8bc2126419f85eb08d10cfe24c85e1071e1fc48af834b011236c437d432b8656142c28689cc86572b3428789ca8603270c6d889da85eb259c82f87b485cf04e41a842e18fe21fec8af874f0ec605d209ac1351b623e2215ac8b3162907162b381c4854f12c4820428f9f161702144c3871279097e35c8d1a84a72a742ad8aea847f17ac871404588ee011204dc827013508ce17383b6844716643ba854c840b129c8b241cb8cba072c26041339cc604ca0e2c32d038907de2578ab3023903ee0f380fb109907a614188b881cb039416341df8796077a0f1c5df0b7a0b020f0c77506bd077e1028568837b06f45d58675179d06f633b8679199104d627a84ef158504c652a850f0a16292a092c50b15b100a61b180288237051423241158d86341207ac66b0cd232f205ace071fe214a2040c62100d712141a5405d89323be44b54029985a01741b5802907e201741b5838d005201ac2f086b5169a057424c827f04f6190a035c36d03be43b405a836d03be00a402e86b50a5e01ac07a8a671096213c4eb808114b903d60ea839b237e3a3c3af815f0a261d2445984db196101ae50981d5220217ac0359192816b0174014836b07e20dac1b681df18c62abc5c78be5064201740148c6d0aae0a1493085eb0bfa31a4035c5b312d5017602e836b06da00dc014806b19f230545e0898b19ea263c339832101022b84751828321aa454c3d687510ea61d5c3a786050c061d2439c880f0eba1fa41a889a922a20e6c09284fb18e10206190867300760a143a887530eae454c3d687490e72203c17782eb0c061fa41a889a922a2049427d825480d701741b5836d005201ac040823307060c342f18ea3058e0a0c04a803703ba0e6c3ae874f21aa143c500408186d60db402e806b128a00dc2878a671402275c0ee874d007501ae1b5836d006e142c605405d86d60db401b89451de9011607a851e80671c642504029985a0dac1b68029006e49a40198d0f1a1a2f54614855d1ca219bc6c5880702c213fc676403380520dac01b836d24d20e341ab804500ba08cc813829f08160ccc035909b04fa09bc13f9067207a3b0c17a803304a601a2035c36d06d60ccc6368c6918c619bc3d6909b04fa09fc83392231d85017601b840b06660174035894514d101ae2868cec80bb01ac02e8081016a19bc2f9802f0aaa1b3c4038809101643a43bb86d31d3a16442c78fdf007e07dc03082230e221db205acbcf15de0c8417883991bd61d743a7837709fa339a040cc23154217cc01791211fbd01762ff805d15d101ae6348c63171e2abc5f285f3005e1b3c190880710161d3c3698f6706e90176489880e80530114269836b06da00dc1c6802900ba1aec1c190e50a4646647004029808a017411983830b721a047e48135005204c46cc84c480bb01741a2808080bb0dac1b680b5008a017433083410bad01761b5836d016a011402e834300d6096c25e84c307ce119a035c0b50b7212f426186530cba12c425983e718ae267c016405d86d60db405a80450b720d1c035825b04da017421a406b868e0dac1b680b5008a16e408d806b022a11bc49c85a082370d1c1b5836d016a01142dc8281037a045408d846f042608fa0c0c1810296050473541819cfe050c7cf41358b72208c27085a31c52120c6f041318caa36b2040cd4d008901761eb890c808b0db41b5860100ba02040208275008a0e1408c81a503460d1c0f0832b228101161b5808104fe09d41368135071a01141a3832b051e389c3f581e902620602022c05d01021a840f18045048a01b4071855083c7020409a827f0d46010422f846108f2378426041819f0a3f1409c9012826b020413f826d030102064a2808081db120c2964081826a0a241808453010208cc1c181e301da) (ReplayFast.packedGroup 6 0x15b618c89a48ad3170c179456583ba156e00684ad021234bc05d44ad9c4635ea1e0c029166903ce64c8b351b622af407982151e3e2fca079c68902060a0c3e040bb8aca12b461580f318ea02ec1e082e5042a156c5c88e5f0e7635445588be7007631e22adc4ad06ca30aa1e0c4ad185602ec35b8568817702ec63b8c7b0be63fa42ad8c7d071e0f0463c455b895a156a2b4c0f30c7631d2256c4ad17cd0f062ae87f10fee1fbc3e4873521be23bc2c786a709f60f02256c0bb1fd203cc63a831b095a25943548215100e203c3a7876302ea0dd41cc8a2705060ba41508ab10bce42ca256c0bb18ee17f463c40f397ce03cc10e91b318f103ce05d8c771fd22f9c2b480f318f615dc55840f386361554017860b24e6201c407853d21d2457c3a787e702ea15b40b788f701e60efc28084ad0a2115de4998937017631dc7f48be70ad215dc63e83690bc602a45c885eb2286338c10a8807101e1d3c3b181751c720e1c5134577a40232746d890e31bf63abc06a81ad05a617cc72245698ad630ac2afc36f06e70d94278405f9b86017a05dc3730176156e1b78c2a81770dcc2af80bb0bd6156c2b2c0291651156e671854b901e1d8c4048749100e457c18c83c7a49646221b9c0bb0bd6438c63e41578dd600ea05dc0291652055c63e80bb06e631d47b0923717210dce63c85570ed502ee0ab8c7d18f200a45948215039a31d410e8ab10cce0e3c3f887f71aee1f2436983cf0bd20dcc2d98c7b0bde188406380bb22650dce63e81cd18ea04d4130859e82af31e40148b290b06156c63a85570df231ec2f7856504420da45c883190ce63fac2a587ad100e055c8af87c90fce1c5489f9133078e03cc1b9456580522ca48a1855f86d22e422adc67b0b6e31e40148b290abe1fd47b0859d15622e441248319223e152c3a38c7b22be397c10a821d1c6631d22a5c6731c420d3a294c5b70ca6449c0f686970d42216228fcaf9043a2a0a27ac199071105d63b187430eae05d2279c51905f913a652082fd14490196166806489cf322c0ee8c30898f3d343bf4143826a17840a1865d098e47bc269c6e10981131e1f083cf026a050c2a9891910ba24ec79641438b66478a0a0c14102863a2a253c21d094d0c0624c86b50bc20c0431f44c5843a1f3225fc6b90881129e0148b06884f00a45ad84af09760f3c69781091ebe33d42138bc1094e1ec43de44a79b6a33e2213c4b700522d6c25784bb079e34bc0848f5f19ea26341538991023a33e42138ae10dc6129c0818cfb050617bc6c24427843a109a253c30d0dc6250a213cee119f10a9672e82a5094e36ec21344a7854a392c7264181830224121d8c3b11f85052675c84131d7504f67c18e55029204f473540e9834a03a40d144a1a2fa256a0dac6a11e7a068c0da8da088f3473c19e445f80da021425f42438cba090c23340e9836a03a222dc6831c8d116634587f70da602d2215c6711d5210ac74944478cd619a465a43f98b5a157c8f143e7854e48cc5c98c2087af15dc0e543d58a2e32020b4c1690b110eb63ee8f050ba90ea68a386aa870b17bc8b886a887070a9c29283ed022e130a1b1c80710390ca6287850b09ce28da17cc4fd22d10ad603e807905850a5610a8109003502062f78080817f02f405f861a84a700a4114c3e122ba353492b8fbe8417201c0f5d15f0e9e0db20b6c229046a21c43714135806e0186014806080d717bc43d84c700d6201a041c447226501861c787f103d6020c1e790e91b6a053c03085e9012a0e043338135034605540b683ad128608546c04135821204d20f5c14f00c20e3c3f890e912fe042404183cf1b6a04d62f4809501120f547784083829e440c030c14f0702018404186b70f8e0e8c0b8408384a6130c0a7806103ce0e3c3f887ef21be04243eb915f026a082c3ea832880c3053c030890f0106002c06cc4511a3d020e0a783810106490417c8295098207ac00186530cba389c06c429585f2018435c814f068215ac63f829505690ca6194920c856b1ae41a082b4852b09bc13e893507f20a5425d42f980c21ae40a78381068215ac63f80830d12173c1b182f923c2010422a840486c72dac12d829285f315ac34480610d72053c1a085cf18fe0ad600592030751096e1c1806c80c30184129c38f079e1fc48748db50112370c54e8363151905a617c86cc80c31f5c0304083822e41aa030c061029e0e0404186b70b09020e0a7924107020e3c3f887ef21d2437c041816920d6082c6d58db5042a0f3c0f584c1000602f433082991db5082e0448dc315ba35ec5644169871e1fc40308667021204d41f387f122be053c1c08329241a17bc1c24083871e1fc487480831e9e3a746da832915d5020e1c787f100c2199c084813507ce1fc48af814f07020ca490686cb070901860a783810106042433381350d161fc4874806107ce178435b8db521e6461a041c19f0e7a041425e40618cce04d434587f121d204241f38db5079e053c92080611d0208546ae86e1022e044c1fc917701061bd46ba820b0cc5020e25d8dd308cd0186238814f070205a403086b70f8e0c5404e4061829e0e0433381350d1611641cb8083079e0184084873d03d501860418667026a1a2c3f890e900c2094a0f5c3f1033d036612d85a480c300fc2aa8d7d0fee1b4c39a87f107ce0ad42f681eb1172)) (q (ReplayFast.packedGroup 6 0x303c10a866908f107e60b68029161e02d447d81f9181a0f6478341f9821202d40b6910d182a00a45878f4d042a07e20b6c16d06d230520b6cc1300522c3c05a816d0f8a0f845fc866b0d1a1fc43fb915f0da60cf410a9277181a36c454b82b9247907e66978bf90cd61a343fd876303e648f46068029161e36c47a68839152d05b60848d4d016b006c913801b181e02d460985bf03f230540b686690d161fc48af8d7f042a00a4587833d02120a1a05ac1f9182a05b400d86690d161fdc36985e507d602d460841f986d2006c2e1816d06de2d1a0b6c01b17d613b40fc401b805230343668c1517d62c3c27b86db17ba36c43488a970fe21fdc3fd90e922be1b4c3b1801b18263d3410a816d044b0ae4112878080372fac6068029161e1b3460a84f70db62f746d88a97061a006c10a894302db496c504401b8d221fc48748db1152e23ec48e8db90c9204240878571214a28241e7816d00351b6e3668c150c463032366cc0d00522c3c1b486cd06de1b0a366cc0f00522c3c8b986cd0b9a2fac36d926b1c3a2a5c10a8c5906de00a434a827d04fe1b7c4a190e503da48846d146df98b21bc487246db981e2ddc5fc83fb09da0512366cc0f036700a41b7838d17ba2c3c5bb90970d9a06cc60946cd805e182c40381471c3d1b2e74e87b521be00ba0d9c6cb06de00a45878b7717ba30440d98a9701520c342958901141106ce2ab8029161e23d447c821d03651b2e09a8c148d872f7433d8b7711f61b0c25786f918263d444808a97141231643eb84bd0b6e0f6c08982dd070617a404a86e30d32083c16246c3a2e62ddc5fc82d11801162627681290b1117162e285d68cef2d445268985176d11fe23f8cba894f129c54743d98bbe0f6232ac67b160518fe2f98a4f1fba188231bcb57235e17241fe462b8d5e19f488b44fb8b5213ea311c36500c1187e02680fc8c37143451a460580522cda300c5fd011117fe3378de88bef3b0420b908689d3421427445f5876202ea253c4a7179117c61538998875b17bc2f483ac82031eac7f981008bdb02249318b0e8baf45e41f5824703950c8e18a88d883fb07f42eb8b610112199c1918d77079e1f5c6ff45d78bae07f224dc49b22d90ef66da808886470e3c3f887c921d2199c04481730bae2d8409a8db5040e0f3c53e8b15050a236c4d48603077a0c8c5ac83cd06ca2c92191c7ef0a5e1f5c19190d31685175e1c787f70e6a199c04485d722c23d7c59a8b431d26489c5b345d796b2142c5a744d788163bcc24c8e690082135a2eac2850af9174e52083fb1469068e1c380950346040a2e0c2e90bd637a22dec2151ddd16ee2ae85fd057d06ce730915f0eba19cc18c873b0e261d1432691430f761e84821911f07360b5417781b3099a11dc29a8254857f0a14190926084cb18ac13282be88fb11f421745a5805204722d1c3bd0ed116868cc8135134503f608e80fd09750eb62ab80951ab612141d645038636140a2cac2850a0717bc1ba92610eae1914407887a85530aa428187288a6717bc2998f748347068c1418d5686f705bc39d8d5106360e1c081894305060ba41bd886702aa07243f0457d8aae1eb432392608a57250c29583e889f719ec34b44038ffe2d946e243a9846e48ca121c6570fea18ec2be835702e209f404e422f936645020f1c22f04863082019c033184505e60bc810902de1cec8af8d510eba100c3df4179812a0e1c4bf81a303924872019c4fb06661654174803322f60a0c0bc83e915de0a1468540338b2a0ba4199803318d2168c3df874f0eba0ea467b85a10b4a2bbc89b82f11a0234340f182668b4b18dc2ca45a3842a165414182a115de040c2d0c33302f11656199803318d20e643dc875d22be1d3c0b787bf02120a0c10a8179020644dc0f98d00875300cc8a78c6882f300cc6348b6914c605d440783a902de003439d8d5102f223da1d4c1091a5e33241d4851b19cd117e04a845f0eba457c3a7816f193e23da22fc39b0732072417487e112860554789423b8d6e2cca019cc23006616545314033847600cc2f389af08be166e13383d98b7a0f6222fc23b0066179c93483570ece2dac2d040339a0200cc685855706ca2f3c19092690ce61aa440387c90fce44cc27f8ce6806708ec2f183110d6e0dfc87286590b7633dc19f88d90066462c22f80bf0e0a057211dcce70b36168411d8aee8b4316ec67b41578ce6055a2cdc50d14c516562868ce689f700a45b4423b84760dac5b4423b9a16308c1428ce704761d4c3ab8739101e243c68692691a4e13ec4d641498ce217bc7b140d38bee034c0a443b1876224b22c7c029011105161a481290b123f3c13f886d0f563b4c80c81451f1d16262058fcf10da1eac6b6901b1f22051476b45778bc642ca233cb1f16b20bc453b40d3883e105c84040cf819e034c7d143c1822e119a079c57714660f046528589186e0dac0798589186e0dac59a83c1194a0e3c3f8915f0b1e08548ce8bf28b1f162461b836b166a0f046528bf31fc6271a2c4c589078232948718ca1078232942f5839711063d8401b4589878232942bb8a33005203ca2bbc50d190d1596142820d841a05ba1e0c3c10aee32441b78c370aca2fca2bbc6b117e60da45ce83210aee02ec1b78c370b0b04a43f489870e92144c3af88408aef1ac433e83690a4212bc25e83b909bd) (q (ReplayFast.packedGroup 6 0xdfc7a281db016209148fe927107d60fb415b837104fa1a4c15e829d041e12e409e42b7895248bc1b485ce83b7316412281cfa12e17dc2fa41bba3b209ac15e418382621a84351869d21ea0dfc20181ec82631a84351869d21ea0dfc73e8861094606ec0f680930262114c2a441318d421a8c34e90f523fa0f6200cc4c300320f6203fc13100fe458427b84ef017501fe2778131030601fc28684f701760cfc45d8cae80ff060c03f81cf0052277a0e7c6670aae35dc34683cf0fe21fbc6f18a0480ff01fc0e781db1475073e28681db195101fe0e7813109d601fc28681db02ee0cfc45d8cde80ff01fc41b8a290776291203fc1db02ee0f8403f8a5b0a3621520edc02908cd073e277818383b628fa098c1311ef2073c27782a707c235347ea81630212060c56181591b620c6c70b91631ed2111a111c16f02b1073e344850b1bcd04c61118329039e13ac8aa879319aa17f42f78cd31a2604c2111c531056e33540e7866709d61a3446f87f70fde22ec39a90df08ea088c6d385b119a50ade27f8531247202542f482a709de36346ce82b7196d13fe3c6853109fe05643a784ef194e32dc27e91ca8ab700a415c44ffa16a2b32273c4af1add136e35785e30b9238aa24ad19d02b112366d5808888cf0fac024861f24651036084857885830b0424f827b086d0dc6014837087cf0dbc1b4838c84cb099401743d981fa130a1eac3cf1dee130a1d4c8bb01e50e1674884c486bb0774256405d8bc20172131c56704c50cd612383e6837b35f40de432583fa2dba111c66f06b903762f080dc80ff178403f40f981f2088a02ec6b500b90a5e2f0832484871a6412140f182ee082c1b4838507520e3c1b287f70da61fc48af829701e60f5419a80f103990f5614b848d21c50cd65eb8a9305e23f7c19a85eb1ec22fba1c2c94907cd0a5e10b836904ce0fac14b82150e1a0e3c3f8915f233a22ba1b3c50f1405082e0bb880d0b7e170c2d680f3173e1b945cc417797da119c0bb855f1862082c64d86670d1a3c7c64e8eaf05c2085414182e9054228b42bb8ab68417157c618817706d22e5c1c68673070a172435785e1041612641b3438586d22e5c1ec8c8a86cf348c2e08642841717840b88d5882ef32040bb851304162e5c1c28c3101e60d9c64d89710f2505de1058b97070a30c41b583d519361034342817708f312bc6978ec50ef6447426e440d8cce03cc34687ef21be02ec8ad8c9687ab082c5cb838506ce30c2105c38518620d2463f8c9b0d66082c2898c8107aa146c64584db0175082e5f6820b145a4544403874f1bee057c640420b870a30c41b58b2f0702103464581e717da082c8a8440d86920e14618836b165e4544403915f1bda04241c28c3106d62cbc18c8d2f08190f660148b2f06320f64206c3e301750f6669781090ad90e161ec8bed172e13c42068385191611e43c180ba88f3322c1cb914d165e139c2ad438597da13c45cb8321070a1ac4179858501751036516840d192a19ec2878c8b070a449a233c029165d0f6664b80f30bde438c1ec440d81e600bc407802902ea2cba1ecc36919350e160798385156e0bc41cc8ff50ebe17cc3f98c95071e16dc64d438581e60a7c1c28c9b0052438c59785fb0bde3c7c64e8799138d0e1664b80290b6e2cbc64a831b0cde00bc2ae8e5110121bf427f8c8085730a1c5ad81f903d22d6435b81830c76188c5a9428786de07e20f4c08903060ae40c187f516aa07a40fc81831c360d9c14188b916b507a60fc8183070a2d4c1438b5b0fea386c0f48b54850f060c143838595fa0e1459d8679030617a4035438595fa1f5c1e78673070907e604482af16b2060c0fc8b550fea0ae65a983ad13c50abe1578b5b03f22d544f181832472050c5a942af83f21be45aa41f983060abc0fc8b5b071e1fec3b187ef21be2c7c14f88a3114e438c8b486070c1231cc1cd42af83f21b945ad41f983f22d642f9802f100e202c87486d3055e2cb41478b531d3a18841e784851b9d0abe0c18265050f23945a942658aaa17cc4038809101643a43bb86d31d3a00e4206862083f30da459185c90d5e0b745968b3b07f6162457e41c38cf616a46ed418383062d6c0e1836915f9070e044818716b2060c5ad836f08ce1c5c58f4187830e2d540c186f916b5061e0ac808903062d6c53b83690b762bf20c1c18316aa19a453b818716b21a343f887c90bd9061e4f1868903062d5433488a90d1a1fc43e481b3030e2d4a0d9c5df0b35060e9138b530306278a0c3c15914ee04dc0444183871e1fc43e4818314ee05640a18b59030b251c0444183871e1fc43e490e90cce081c044416582ca087417882af0306061c19e4183a2be1d740c2846482cb087439483a1226a1d840c1833c812f0f843e284950682070c7a58db3012d05660ac8029161e02d40b28c0d026a305413285cd03661b0c6074165816a07e40ac8b7700522c3c05a866d0d1a1fc48af816484cb0564030836f182907e61478c1482db1adc31d415982b20d945ee415980522c3c05a816d221a30540fc8287181a0e3c3f88ef1057202d40b6910d182a00a45878db1152e0c3410a8943061a172c2f184970562184c249863d02b2099215cc029161e02d40b6910d182a07e41438c0d071e1fc48af83390c8e050c7be91f0850f02d40b6910d182a00a458785ab1bae) (ReplayFast.packedGroup 6 0x63442d8ff920a63cbc0ca879f120e0bc483182d7010d06360c7838d00e601dc0388ff91e5e06440c68f81201a0704469850b119d0706039807506f21d443a4867306420b9a0c9c91b0a1624520c7c073031e144c1b4819311ce23246fb914b22a1064e0c7851306d2064c0ac88c5037f0774747419380e601d48cb8673056a234a0c7c18f045e0da403a838d20b1063e042807300ea063c3cd819310e6216c28c837910ca1d4c39c81bf110a1abc2d782dc837f01dc03a8d2710fd064e0c7879b00ee01c403a819311ce1be44838d110e4a437c3918f5b1205064e0c7879b010a01cc038807506f21d4c1d08739032607044c18af1055a396c4bd4193831e1e6c28c807300ea0de43a7875d0ea61ce40c981be856b01cc03a83790e9e1d748a741bf80ee01d429a839b1256349c493419380ee01d435785af0326176c2ec85530bd6225a0c9c2dd12b1063e0c9818f056a064c117818f0cfa01c403a8f27037e041422b84dc856b0644697418f856a063c03980750a3219bc8c688ec856b08bc0c982b5031a0adc03a90070892415429d85fd13050ade1178193056a06440df844d07e10ad60388075080e162c79182e31e4d08be1178193810a064c14c829b018226020f2c07100ea0ad20e0c07300e201d448d815910e626241bc8ce51a21064e03a807307ce3fda0c7c07300ee01d40ac898306f236bc2ec408580ee0214038809500ea3cac1c391db1e5d02160c780951d8e02148e383e8810b0254042418f93660b7c117809500e601c478b408580e201d4793406f8d6201bc8fd807700e201d424780951a7e08bc6a4406f8d6201dc038807500de123c8c18d3f1bba45fc22481c10a9d01be11d802900de1ac41a0406f8d6201c403a82b7112a0aac44c88531aa6223c03788bd1a221ca40c98749113a22cc1b4888c80df01bc03980711b7e12646a2818f07ea07941fe8f1b08c23c74042841f1c6d0ade15d8d530bc20aec03a82b710b62214281887e856f354c15b88e7058e1cb41d087e30ec20b642f0890685b31ac41788465039218942a842c780e201d430888fd1a22085c48342bd89f61e6a15dc2bb03271ac469787d709ea06740c98551088a1b7215dc2bd056e0aec47684ed11d50af6039807710ca216c30a87550eb21b0443542bb856e195447588ed00e601c43cd83fb1e6a06547fd42b780e601c403a86151a4a205c3a98109043a0e8409382b71a22170c48f42b78b92170c4cd42b59a2241cc232423b86de08ea117cd63045d0a76095848e847708ec123c84f0a1a25ca11dc9b70052230411d89a115e21f443ab8615121108ee91c8889136e08ec03b80750052230412389a1042e26f414e873b06ca238489f81091a5e257c33c87ae853b08ec12389a1042e26f403b80750e46349a123c07100ea142211dc23b06de142c4b9423b86de263a11bc5e50c6508d60148b1a83ef188c0fb42318a6602220fbc1f71b6200a481581f883ef00a4333868d0fde437c6d882b903df0f34298916883bf1adc1c941bb9c123f3a0c5c5e11c5d04b6287881e81ff088c15c40b981e22cda045c01306e1013662c804d017201ec0098371054e3a3425780ff0226022c37f82d881173ecc0268013011610fc2fc408b89c204b4026808b0f8a44448848ec8825b03fc03d801304760dc2029c09500a503fe00984af0c9e35ba03dc01307b9013600984af01fe013433e84de809b004c1b8830907d2004c1b88d2f03220c240c5807b18b222041db869f005a0132029c6871e29013608984af0be100b68fc82c68043008c010822a80271f14016827700a600b402680130d0a12bc3eb81df012709d41494053805a08d40098053025a00840498d2e825b014c62c90e50bd2004c46b8443056a18c46cd8d2f0a8e36542d240538d0a359c25b8052820709f4149402d9a5e17a401686851acd024e6db86e1037500b662c823100261a14257812d0fae013c02983cb005a083c081802903ed014e3e98170809b3b1400982431b6e158462c85e7046e08c425b839c8027004c029832f065a0c9c257804d1a76047414e85f88027024c196832f002601e441540138126014c1978327095e004c7a38d2f1b8e0472009c32d064e0cbc62c84af0f8a17a42f882470276366c00982b481270cb40264053865a014c026cc59095e17a4049925d009a04ea029c65b18b24394197832d064e07bc697854700a604720f7c32f065a31641d981ef056e00b20f7cf7b03dd0ade15b83db07661fb40f642b7865a0cbc29f87d6853b0cbc8cf8d412281039602080e500d908ae0168f7b023907d662c90e4837700a4529414183ea05040dd41db898612ec6e983c083a7130c02183d8839f21b4905854c837739dc0a58fa88137026c73041b988fa138a0dbc12907f613b47e787ab1f1d060e0148b3e81c739cc77384cf1da502c688980e3045601b200cc0190d421a8c34e90f506fe07b40c184bd096212cc0588641014e1b8a058c37f03da1a842a18f4501621b8a0c1c0190d421a8c34e90f506fe07b48fe8c590b3201341ec81830a8609147a281b903a6316413b81ce83071a8434e86a323fa43d400c837f10c2494469c82bb08b904c613e8404803304c435086a30d3a43d48fe8018826304c435086a30d3a43d41bf8e7d03da060c2a18f45036e06e40dd80dd03a61a84351869d21ea))))) (q (q (q (ReplayFast.packedGroup 6 0xae42858b2a8093006c0bb80b9006e0dac105866d0d1a1fc43fb87ef22be1b4c86f804904ce03cc06f823103d101260eb8ef70091020691b821505c9006e05c8135071e1fec3b187f70da61fc48af90e90052006c079822d0bd2004c03f8081098e323c04482150a1e28c404a82250ffa30d2116c38f0fde437c3fb86d303ee2aec2998ab4803702e40fb8eb1017204d41c787ef0fe200a400980bb00fe19ac26382150036323c287909f1461006e3e490e90ad6081c6da855703ae0f3c6f183670035076690081c906d902e630280b917e905b669583eb047a08b4438856281730c6c1898a35017205b461c80f302f207620b6c37d17ea02e4079836b166e0c6c0b681d9957e1654651416da4720dca05cc0b9157e2fd46448029166e0aa410b816d192630e41558a3502be07644a542ab84ce0aa664491e917ea00a459b80b9157e32241548c3902f2186a154c0b9157e0dfc18886b502ee328c0148b3701722afc2f18bf5031617ac2958a351a62043c3a0816e817300a459b8bf5017205dc10e82a881730aac1a480290ad602e2155cc8909e2085c8f442a9a366328a14ec0c30c32153c24083f508b908ee06a823a847315542ae8d048467307410e8b1683e7431486685071ffd078e1c088ab242106f616d823283070ec403a83452135031624a82b880eb01d465e818312ae078a03ac0c500660e3c3f8915f00ea31040148b3f03062ff48ce816f042a0424087812d147903161b48ba700ea31040148b3f0306031465a813500661ac45fe8179147a05d440791510a2615340e4800d02fa46fa062cba700522cfc0de91511d0a03120dec0751882060c403880f22be1d8c4028eb31479060e0c18cbd037a00a459f8ac7043a0da45d38cc50aae01d46208e6122be1d7439d90df208619341cd8535055506f60c18cbd158e00cc0148db1167d060e5638183158e06f401482a9167d06f60148b3f00ea310410b8369196a07cc5d3418380660a740c1407586de00cc03a8623197901d60198029167e0a7456381bd00ea32d20dec033055a32f415a8ba7037a060c8e78238856b0ab465e8033056a2b1c14e8361167d0ad691c89a6855b00cc0c1852f03ee2b1c1bf830917fa14bc1c787f10e9e07dc5638f1f042a0bfc4a18283147a2dec0af8caa855725448a8839b19c611dc1cc80d5035a0b3c12041f386320aac19b83391cc2085408481f319790aae0ee873e85530aa41b78c4085530aa410a821d246632f2154ccc705e21ee45fe429d92ae0a741c787f122be07c410a82a8853b0a7406f8ba6853b28f428a838f0fe2457c10b8cc7053a0aa68ce8bfc853b0e3c3fd876312ae08546bf8d2b07ae0d9451e88cd1881019633785f30aaa1cac39a896700ca164212acddf1cbd091e15c8cf915c20aa40ac4243952600a45fa81771b622c2a037c06f224909060378254847701bc364423780de11aa117c06f0d7907d60378d60801f01bc00741e580de384206dc1f5045e0794014838f0fe21f2404485570b66183c0a180da83cb08bc0f281f5043a16cc307838f0fe21f2455d8143102508be1c787ef21be1fc48748029045e02245988db51d520f3c3eb80bb0a362caa117c38f0fe2079410e85e1093208bc55d8ab90bfa0d2a117c5e1047e21f20fac21503cb00a43c690e922be12346d5919d17e10706738846d0315065655381dd1599064e10e88511cbd06462768e731da604a41fd8bb0831f2d3c56a8db119bd063672f8240825b068c6bc878081c30fbc0708d2a810f19cc376408594d217bc5334077812a478203ac37f048612fa039c5e31e2a3b241e4863880e304240d1406f80e201bc0398af10f961fcc3b886911b6a414403f407380de01cc03a807680e301bc039807500e201de1c787f10e9e0de4481407180de16d4038806f00ee0e3c3f8874f031901de03780850f3601dc32286490d1a1fc43a785a700ea0dd447e407780ee01d42ed408580ee01d42ee407180de01dc03a8701071d01be037823b0052064442f889500ea01c4043810f11260cd448f406f832201bc042802910a50216037808703220214039807103aa043c0c48709226a26141b4885680df063c014806f032604b415c4193810e07540c7808500e601c408781890e1244d44c2850f06d2234a0c7c18f010e0214039807100ea075408781e5112606243849135130a064c1b4821711a9064e1b488dc831f02141b480290556021c042888d03aa079445e85c905e622741608129113213b42e480d0810f01bc0c7806f047620a40c8881b010a01c403a81930d5e212468887251aa2021a0c9c06f04760ccc0c8829d046e49320c8c191032606542868962832b064c0ca87d10eae1434039807506f223c20cac0850d6201dc03a81950bba0af403b80751a4e17744da879b0cf616bc89341958a1a25b20c9c06f032220ec0ca87590325065604286b100de20d414e807300ee1b040fa882e83271d54043419180de143c2858834831f00a440f418d80e601d41bc8906810f01bc039807506f22092042c24700df01bc484823b00de24bc01488c1010a222403980750c2a349440b874f021208543ae8780810b01bc11d892f00e601dc0388075005223044848615102e1d4c10a821d07421ce44d08d11137a1e143ce89b680df08ec0378369031e0214039807700e201d41ef838d0326) (ReplayFast.packedGroup 6 0x33459c8afb025213b420580d081e32d3c2e185b7169209945a540cd818e19f4179808100522c744f081d51d4a2d3c2db860b1695031e01489e3019a0da407980f1148627d418c856d07c6031a078c0f1120203ca07bc0d503c903ce0408f00819b020478080cd19b2290c01482b9071e0b840ac40cda47e00a478180cd042a3cdc8ce915f0eba1cec86f8331073614e48b440cd9e6e48cc2878097071e1fbc86f8a4503ee272c0098d7b146d031e21e8a3681732b4c6d88cdc81030d941b780b91e6e031c04080870035031e1b780b90102006c1298f368103020405c836f01e6338401480cd06fe33ac2f480c70e8219da066c36f010202e40798ce115ae00a45a8821d176e19cc18c8a4d18161b3c6e184210f6e1d1c1e983d102fe05f40ad834f019a224a079c08101720dbc01486770e76437c913802f006503c62878bac8173025c01480f1003602e44f080df81be27d2078cd2d07ca48cc6c480fc8173025c333802901722bec7af8ba116ea13ac89740b9812e00a406f8f5f16723b7c5864097829e00a40788b4881030dbc040809719da053c66f4097812e02e4040814f01e32ebc522810f12d102e6040809706de293467080f10172302c087820d05060d5413b832281e30dbc56b8bb7063202ee8198cea81730dbc79b408186de020467682171e6d020604b808101be2ed2040c097042e020410f409780520dbc5a78b51029e2d24014821713c5023e19a8ca8810f025c6a6406f81aa06b40f2406599de07dc56d4053985217bc61340398bfa00e201fccfd0bde33fa01cc5f31a05006e014801b06de00e4029801a807300e46198065003600fc358803900de194c332867f097a2e64084913f0e76457c86f875d0d56020e834839a80df00fc00d80650072449c0378bef0106021c55c40838036020c2e18176810f00e40bc8bee8107006c032821d0f723a9417880f280df00e4517850d1905019600d80391662014e32a803f841600fa024c109025900fe00d836f007e20fc617403f80361004029803f145600a44808286807f006c01f867b096a100400d805300520a1c18c803f009202ec037915f00ca397c2de817680df1d1c3f440658802006c0298029050e01940e4915f0e9e398455a838706da0562032c053080200fc00d839b0eba1d7c8af874900520a1c18c9189223e092403281c302ed01967308ab5009a04a405d40538802077401f839b0eb6437c747805301e63fac28b8c8480a71be400d403f8072323401c850b190500e601f80390052082c57c403f807200fc0148b0a807f0cd41908039010619bc00d8177007e014c05d802914e202a409485eb06a246146c5405382ee014c01fc5550cde03cc2f9802f0d9e0d34043880700b2092c0b086cb077e03dc01f806e80a718ac00d40398106006c01c805300ca0cd435781770b92023c16e80ba811f155418c866f11660b4409487470dae261c8af874f02c2203c28e8e5f130a1efc2558d8b04320b4c2fe8f0880cb00e402983190cde03cc0178807101243a48af874902de0d4408480650036049c26185c3079e3a740bb40658692006c69780bb06de0e34291907880a7020c5498039110e019407985f30b06012405c8053247205da029c387063238743658215079e023c02940b9870e012400d81491aa5019600d85c906de02a45eb85eb220226ec932403980360ebc041803901e6019400d866f06d20dbc0548b7f0bd60c7c6c584090392201c4f8838703d501961e1801a8073020c00d80651506301401c80f080cb17cc30e85830092019405c83870d4a05261ab87668173082c44d406580361ac43598065117e004c05d88af119617cc33781e9063e28ac29e8f5280cb006c35986a1247205dc1d68c3508be2fc201cc5550be6362c3058ff524e6202440580d500ca14f43bb871b00721c7424540838106006c014836915f202e418d8b728173006c1b48029053e0cd40bb851f15f2155433780b9066d020e041833502ee00a400d906106de2c6205cc7410e761c4c39584a5230e1312041c029066a05dc2aa81930c020cd40bb8555032600a43378ce31bd20bd440382a10e9e435458540498bd202e40bb8049010600a458c8b0b14e2052407982f107321d743e4818481731a8c00d869b1ee203cc024808300522c645858a7101120a14178915306d22be2041c0b901050526351869b0f3e006a05cc5e9009202e45518c3520660c6c5eb40b98d36006c35180b90f3e03ca05cc5e902922aec1058a83063202e2105c369003507a60178175101d052602f821d05e21ee449f40db8be6017a05ccfeb0172201c407915f0ec6492a05ccfeb230a4622041c5e502ed01261b7801b817200a400d804902ee0e3c3f890e901b612340448db5007e0e3c3f890e91b6a0f3c3f790df0fee1b4c3e487d70176020c1c580f281b702e40248177026a0e3c3fd87630fde437c3fb86d30fe21f248af90e900363d3410a822103d208b402680bb01b60d94079820b010736d42f78fbd0292020a116c0b9009205dc3338db1071e1fc487487ef157636d42ab83cf1bc6090a105c225186907a6333838f0fe243a43f7820b03d228c2105c667071e1fc487487ef0a1a32140f4cdb50aae0f3c6f18886809302e400d80490ad6037c07841d791760222024c0290112085c1d4401b803601241a480f10052)) (q (ReplayFast.packedGroup 6 0x11405c8081008a015418c80c70d62020c2c2913f011f0424697808e818f0cd46684045808a015435880a3043a036c063836900aa1be47528bb10ca6155425e84bb02120f3c811833c818f028c02a86b101b602e432a80c681b7020c73040c781462ed406d8bb0808b028c10e833300aa003c0b98159018a0c6c39d90df0e8a35441b480451759028e063800f009a028a066c3192371028e02a8369014603344b08ca7001e031c1c38bad063204a43f489870e8e1b5c3a481010a3a457c407875f227e338c1cc839b021208dc0e4814709860a941228fda819b028c1cb800f018e0e1c0ee80b906ba2e8418c856d2372042410a809501d2250a063c0a3072e01545668195018e0acc7478369150d031e0518397032a34bc084800d1529028e02a80c701462b54066926f1581033606380b9150e0c6402a86b10b09028e066801b018e028c567805504ca195456840cd818e02e4543831900aa1ac480e85851581031e05c80550d62003c1cb83df23f5028e02a800f018e1ac406680a30cae3f32066c0c701722a1c18c8a8700aa1ac42c283dd1581031e05c80e1150e2b3418c856d07c604246978ac0817702ec2eb800e8177170c02a40b986d2015605d80cd00aa36c405c8029161902e605d80cd00aa07dc05c838f0fe243a46da83cf0f92031c182889e80ab031c0078055019a02e407c8285017600a464e8b4881f3031c00788f30366300a066c00f01fa043406692391805033600780fd01760e3c3f8915f018e03e4086802901760e3c3f790df018e03345a48b1d042e48048b481f90a720f32086c00f01fa02e405d838f0fe21f248748667040d03f60668aa7017648041c787fb0ec60e6406a88690fde437c8b481ad018e187487182cf0172180c0f240b9821a03f405d80b90b1d0436063800f12de06ca07ec0cd0052313c0078387180e117c04440f9a33a0a540b740e1a472003a063c00f018e48e407080c701760e3c3f887c921d2003c0148089021a05ac5a440e1801e031c05d838f0fe21f24874866701c233a41038cde81c302ec066800f018e0e3c3fd87630fee1b4c3f8915f21d203845ed80f919ba3d3410a822481f302ec1c7800f018e1fdc3698fef1f7a0ba4242820281c302ec00780f9018d01c63a7915f233a05bc10a8070818f03f409680c701c22b4c05d838f0fe243a45678db5079e155c8af87ef0c962a54333916481c302ec0668db118963f4466e40c7818e03f405d838f0fe2457c096919d180e3fbc05d838f0fe2457c096919d066603f454a82f101c1031e063800e825b03f405d80cd00522c740448fd114e904362468b4881fb03f40148b4e81fb02ec199818f001e031c05d838f0fe2457c8ce8c0881e70e3c3fd87630fde437c3f8874f11ee327490091690732438c0d882d301aa11dc15140e1819a2c748ce8bda819b00a406680e11692300c07980bb001e03e61c789c71e3e1fc408482150e9e068a079c0cd01c22b3c06680e1180602ec66e838f0fe21d3c01d8365175d038631180ba81bf0e3c3f8874f138e1e2c91640cd819a02ec007838f0fe2457c070821506ca0632066c00f019a00a445081b3169d033605d800f005222ec0448c071e3e031e10a80e0808b19cc8a887e91bee1aa40228350817725d400780cd19da02ec0d98ce08177302c00780c70176314a063cc0b018e2edc19080cd19da178400786b721e633ac2ab80d115ae00ec3a8836b06762d42068c6b70bc20e04352809516da0c448d5852b02ba09e490340c786ca302c629800f017702ec56b8179018d02ee06380bb181503360668ce107d6003c0668ce112ea072c0668ce10bca4602066c00f019a302c56b802916a202ee18d80ba819b0eb467540c780522d42024c04906f5020e39d915f21be1d740419150801f031c014800f0036025e114808681030cd45d7400f812e0334040800f18a60754068810f001a302a007c09701a2043c27b800f01be075468c40df818e199c0408c4b042e314443a8215039a0fac2f28c4d08b2313a007c4f70cce025c068810f01020e3c8b387f10ff243a4383915f1b863bc436a810d244a088400781d517b5003e0a88153029a037c2ac800e81bf1ba4381828d031206bc0b340d18052025c0408b1d019a2d4433384f70d1e1fec3b19274812f031c068852f019a2934333802909ee1a3c3f890e91066278404b83f9148a3d342ac82190442281c8b38511021608ba068c0cd149a13dc0688a37149a291c04b834907f6031c29786670d1e1fdc39a87f122be00a44f080df148a0d0c2c982d503fe093c362871481bf031c10b8a4b0012292204bc02913c2037c04b40d1819a2934333802909ee1a3c3f8915f13c234bc5298109227e27d2066c0c7019a034452380f305e603e452285c904ca292a07cc0c70ad203ce0668a3709da034452383fb028a484a068c655018d033606680c701a203e425e8d2f0caa0da47f980f281f3034406380cd0d62195407880f901e70da435880f312022e845d884ed07f61a4c85e40f3821e1a5c752827f0b8603cc4808ba117622ed40c888b1083618fa079cbaf195206dc66d40f18cfa0da427340d1818e033408780810caa313406882f306d230ec0db8b8281a3020462685c90b8631441328c4a819b0da401480cd167213b457d81291c12034475286931fc1034601480f10052) (q (ReplayFast.packedGroup 6 0x85419e83eb0212072c3c3816c804308d4623801518860e3c2ab87f121d21f246e18db51b5636945524015942e00a458d810f138e2f62008c029016e00541b7915d0ca600842e686971c7e00548ae8653004217341c18fc9002100962cb8158802300542e6801107c21f14732852306de2c8c21a827504da076c0dc838d0305008600a83e103a6173421a4015805200d40088021004a04d400a8cd6806b179400a83e1097635341ec865d1b95009600a8f37004300541298086802b45841f084c30b8a0464084800f00221f1400a8135007500561f0801502321f1400885a1008e148c010802b0212399400781631b3a065c0218fa700c239d40a58024802b0f8408c87c500221684023852302123994007840b002a010c01a806184fe3f9200ac07f002900d60b98e751f9600d429b8f0d032e113c22a80cf1fb2168c0344047802215cc1b8403b9c2e37bc347803b0fe100861f0802123de0e0a012c015008a05643d18cf919f616545704021822e046400886a3070600940bd80208087142c23f403b8a16457c07f4015826a268c09a86910a821fc43f7915f21be37b47ba8088802300a400883e1007600541ec403b802200a46a683e100c20474023803a802345843e283e100c2010c1c787f10e9e457c02291ef00520ae407f80c502b2042410a84c1214a068c329865d0cc23674048800304b2084c14c9177017a00441af40438052010c04b83691e6d010e1b483e10f8a45841b28043092e172c15884332332003c21c85cb04f6124c69c90770066142c7568cf880870f84261916106d21aec3e28523233201840078083033a1a9432c86f3014a171c8f2827b008641ec7184083a47601862f483690d3e0d0403085e51e7601841b4800f005217a434f83410bc2171c2858ae1057208741b2824705e2316a030c0610bca17a434f83410bc20f841c787f70da6020c341826106ca02e40fb80bb0982003c32e850b0b3a33cc8468c54817717a434f8341017207dc014838f0fe2457c2f28109001e3c442858222817317a434f834100520e3c3f787f10bca0f843e280b9001e142c15c8ad9158605642ab8e668173011456e40838bd200a42f280b90bd21a7c1a085e10bca0da401483e10f8a0d94041406186ca01842f085e90d3e0d043e285b906d200a42f283e1010602e605c808915d62b944718a9c81731f142f285e90bc21a7c1a0838f0fde437c05c807500ca385457640b9808a1b9456f4083871e1fbc3f881f701ea020c62e8b2118be15746f18bde810707dc07a838f0ff61d8c3fb86d30fde1fc404180b900ca42ac67f40b98aba048c1928de31835020e0fb838f0ff61d8c3fb86d30103340c8558cf080c316e42f085e506d200a4019808306ca020403080b901121e9419240b9863602e49358d0481730c6c3d290331a0d01862f08c2700c230a2040cc63010231b2041c5e906d2020c1b28aae810717a41b485b900661a7c1a487c5150a19d41a08ae1005229fc2f2823907c22a848a7875d1bc61d6a040cb2720660c6c5f240618bca17a434f834102461f6c0228cf51b860ae2008c0110265010e713835700860044014826d20ee008425487a7245d00ee36c918e806f0cd401b801b09ee020c01d808100c2455c05c87cf021234bc3f78795001e143405d8df5147502ee01d8081010601848ab87f101721f3c084800f0fde1e54697874f0702079c0cf81551bee37d45fd40b980c22a24720838103ce2f1406f8b7881070184041408180c20204041c03b008a2ee41c789690fde042486f8d2f13464542040c08100ef079c35c837f0bd201dc8fd80950bf246ec6c88f870275020635c837f0076439c040915912d1020601d80810bd2003c187812b00c22de40af826908c5020603089f914b20c641c787f10fde437c3a786671416003c871915121aa17448da403b86d600ec03081d716c101ee286800e8077006c27b836b00c201ec57f8a790112455c3f8874f00762c4203dc36b0656015615c80458a16003e05d80db090a01540418045189602e448b80810036003c0708c51091201ec6248b570706393c1c6801700da034a06dc083008a036c62880e181c218ac02a40e1817201140418b83187604a4040801b09da00a458e831900aa038432a81bb07f63132070c0b9008a020c5c183e31891036e02a8083008a312c040801b01b631340708c3b09da16dc32a8c490a463dcc86640e181060114625807b8106011402a800f229a01ec3eb8d2f163a2a9c1e7840c81b7020c040801b008a18fc35f90511875020e1b78054810301541b48055010201ec02a808106de01145c180e118962a9c26c8c4d0052418458e408180aa02041b78045187643e435883690b9a2e0c0e7812901b6127c79480831cae0b02041c083086d036e0228c4d18a217cc1ab8fe6810301541b780b9008a30ec6248b8310062f6a022c029008a020406d40e1851e015206dc335169102060148080814706848e482c28103011404080b915f502060518081008a00a45a78a7501122c34063c3210b29028e0408045001e00a45a783ad0111023e2f780888103020433980550b9225ac2e088d8810703b4317408180aa01141cb8029055e18ac297804500521c7c0df40458146020402281dd043a479c066805506d22dd2040c04501020c642b683e3011d020605c8080808b) (ReplayFast.packedGroup 6 0xf6c01184a90062009c1c787f122be0024015919d02de085408488d10d6a178412c81c50426195c02e80bf239a0a72015c499066a020c014801f010e2c82004c031004e0cd41c787ef21be1fc43a7915f010600a400f80090056318405b81fc8013010c0188003079e0cd40088037071e1fdc39a87f122be43a400d8029003e2b9453c919d02de085408481c51a5e0022021c023070500ae0118031066a0e3c3f887c9010600a400f86d11642317c931802b18b9008e018802700060fb419a8011071e1fec3b187f122be020c014801f004601f403c80a701662484456887910ba014418b806d02de267408d8e3a80630cd400f88ff066a007c54c8335003e00a45888c19005602e460b402b802200dc00183ed07b612a40138083001e24640158db7025e0e42015c335071e1fbc041807f21a600aa013c335003e003c013850b19e1009e19a801f001e010c041838f0fe21d3c01480270a1601946cf8cef063648b42808030804f009c0268069001d010e0418335003e00441c787fb0ec61fdc36987f10e9e1c9c00d800f008601340628063016a142c6cf808118aa25dc6798ad9090e024410d922d050a11941008d1080c7003c0628215066a007c008803704c2020c00183db07da0e3c3fd87630b66183469c808d00da0a04174850b07323152021c063066a007c02140b5810600a40324063871e037c3f7404b8022003c28580b4807f000c1e78011006e1a14341807f007e036c025833500220e3c3f790df0106007c8a280cf071e1fdc397801b21a20fec242842500c6034a06dc335003e01d465f80b98bfa438a025c03f002200dc342807f0d06000c1e78335071e1fbc86f87f70e5e006c00f804b090a4344067404b809602e400880370d0a01fc01b801b06b609fc07190bb082a431a025c03f002200dc3428335003e268a01fc03f00ba00fc2f0864f1a6a004401b868300060f6c2f580bf116a126435a842d10ba1784738829d0096030412b40b9847e00fc00f8335002200dc3418685071e1fbc86f896b017201d4067cd7b19dd02e600880370d0a01fc01b83591b0500fe00880370d0a01fc3418335003e1a242e78357219e00e601c803e80d30cd400f812480071f5c00180278022003c1c787ef21be1fc43a780cf0a16029405a4003a206004401b801b01b601a435a85e1093239a426b849b1e6601040ce819b000604c426081c11ce2009c12c832d0ca60782034c3350022006c00f84f70172038419a801f01062aa4014806914f103861c787ef01061b4400a80dfa1a6003a034c069153102e657383350171036e19a838f0fee1b4c041801f1d42248443c885d090a435c4ce40cf866a0e3c3f790df0052007c4948b3c818b0e3c3f8915f0052011406240bb84ee024a040c083071e1fec3b187f70da6007c572808118bd02e60418029003e07f463086271835020e1b28082812f1ad40c54069871e1fc48af87ef21be1d3c05b402b803e30fc3138bfa8043134c331401f80d2007c1c787ef21be1fc43a780a4803f01a40108135071e1fc43fb86d30ff61d8c00f87ef0026003c28690d31409007e2f48387012a00ac852801f1b3a009c1e7813b042a353a015c095070e457c87485e902123bc410a813b005636741e78db5042a250c1868309184a08945f04069826a0e3c3f890e90052123410a87c9011200842ab8db5079e2efc007838f0fde437c2868013012d019628581f88043188c0148069004201946d881fd05e23fbc04440a591ee45a427e800e80d301a41c787f10f920194010802903fa061458440699b620086034802914de2a441c787f122be05bc08480650fde2ab40078d2f004202942ab8aaa80d300a4032838f0fde437c03481fd0cce21ec044409185da0e62034c065071e1fbc86f87f10e9e457c0348091016e2a7c54e866710f502de90081d922d2072435091de814b19ac102406980ca0e3c3f790df014a1fdc369806902b214cc54e406980ca0e3c3f790df0fe202948af80290cce07bc43d81f910de01a406240a583de2b7a032c0910f1a1784014806503ee370c24c8089069617ac02e40658022006c2f081430f1a43a403284991e6602dc1e78e691da2135c2a2819d1ce2429488840658052050c1c787ef21be01940528a6e80cb15ac007850b02b2238c032408d811a39b205bcdb51ead02960f7818681230e3c3f887ef21be0294048821d0e9e003c71e831b05f20dda052c029071e1fc487483bd00520e3c3f790df079e003c28687d7012f24a44ef409180520e3c3f8915f21d236ac2b78649066e0222043d201092237ea041c011006d01a610c80f280c305c41d1809503c5011e60e8f3b00c215fc0348bc918c6079c1c086b9008e0c6c0f587470fd2330c29085510fae114c07d4061808e003c1cb8c1d0636020c66184d50ce21aac403874f00c20dd2041cc1d0afe05e46978109022a0832034c36518c5018608a8c630a1a29740bc804780522d8a021c50b196500ee5af8431003500266da8ae715c600245624035843a0e1200ac021188a003c2f080150d5e24442858c3d093218da010c335187e00a458d8021154a08745ec831b118e310a010c021066a30fc61e850f142e0eb46214021802a008432a80748043004400d833504ca30fa00acc47002a30fc3448020802b0e3c3f8915f002a24440148b1b03e2)))) (q (q (ReplayFast.packedGroup 6 0x19c81240cb918e005a033c381074640041a3813f1f5d00fe1c08d1d00ce37f4848803f03f60482033c11b0702000c3ef806d0dde005c0fd857b020100fe1c08397000637f4848826f03f609fc13e90371d76419412882cd00ce0a4439982f7043a00fa05cc00b00720dc2044c2b901120232040c04d004d015600b80b9006202ec30082be807303c46974035a2a22e12009c0392112424c060909880173d7c01483691a5e04243428013095e000c0138113022e002c00b8557010201543eb812f079e0f6c2548db50f7a1d0c0658033018600d408640cb872211ca02ac0031a5e042400b85570026002c02a8ecf011a021c92380688103020476780f28187005c01880bb01f618042be400b801e34bc01381130016142c082400b87021f5c09781e70016114c8a081a080ef019401480db02f20c92002c0cf0ef60d9428980c300520dbc06886b9019e0e0403b8935002e071c38281fb0882000c0658009000a159402940cb802e41743568103100e457c01d83388187030c06583151c4e043a061c30706de037406180df01960dbc06e81a70906043e135827d0b3d03d601f803081bb211c01340cb81ba17941b780cb16d6009a065c657019503761b7803306120c54174802901a2000c06e83cf0fae19bc087832501c603d42f9880b0d4e045628d800e821f0c2418a82e900520dbc06880f50e82394c086c16f00d103d639586d312ce3f5c08040dfa336009a06ec0031d3a43a43ed80dd0af23f5c04740dd9fae0c9206cceed0b0239ea06bc4c30aa21534122920f0549034608484c304be033e1b7802680370fcc00d40c587ee006a060c413003502de208801a816b105400d40b3882e006a033c067003502c620e801a814f122400d40a5881e006a050c41f0035027e276801a81170fec00d408589ca006a03dc011016101ce0f380d88057021419280730bd6178c013802b0d32003c28582b9009a126404a818b01c61ffc43183a71c1d01ce042832500f6000c02282b90d6a02ec013842d0ece005c2be828309320fa4314807280570a7c0158026810b005c03d8003075a009a03dd239004d00fe00280170176055c05c80bb002e0c9401f8365017900fe88386470b2900ae018842d003d009e03d8027019e021405080f50b660c8c46c82e90229009e19a800300f600fc0428027002e00a4015831b206603142f4867100d5021607a800f0a1a3d7c001803f002e027c04580c50baa0374042409f81ea0284007850d007e005c7af80030fae0f3c69781090d020dac23c802b0636390c06282c90046021404f40a1814200cc0528f5f0fae000c1e7800f1d3a14343da80c5007e1c8c09b8016814b004400d8033014a005a051c0fd06ae028a052c00f0a1a04342158026814300cc07a80110bd2003c28680a1014a033c779802310fa022c3a5810f1bf10296008801b00660cd413280028147173c861409da12e132c7e24089813601f2041c50b011901e621784190035011e06b801a80770c6c18c8062804b009415c402386ca0dfc6d4831100460f140b887df013a0e8c4ae402381a203d200fc5e3003e012c04a804d070e05e415c80e309e612b46bd82e90392201c3a780a2803f034402280de802f005c01180b700f201ec02380c0802f007c04480c1014e0e0c00b8011016a020c01180b7205e1214052800307d6179412d803a814b007c05a8023016e020c17883990eba370c2c74089805205cc00f80b50106008c05b808902ca119c001401f803e003c28580b3002202942f086b5052e36fc02086f107e90296008801b09da0a5c6df80a5032e34ba023c1790b1d000e001804680a7000c029411d800608ca042c0030109046e00184a6822b000c274410f8006174a086c003210900ce0018032820b000c2134103800646f2080c0032229028600180a081fb000c93440fb800646b207cc0031e7103d60018f3681e7000c46140ed800624c2074c003199d03960018bfe81c7000c5a240e180062f9206fc00318b5036e0018c6e81a7000c52b40cf800629a2062c00313ad03060018a66817b000c59340bb80062c5a05cc003160d02de0018c6c816b000c68740b3800633e2053c003137102960018ccc8123000c5c7408f80062bd2046c00315c1021e0018aae8107000c57940818006222a03fc00319f501f60018bc080f3000c613406980062a82032c0031851018e0018b7c80bb000c485405180062a3a021c00317a900fe0018a12806f000c5654031800629fa015c00313d5009e0018a408047000c61380290112007c01181e706ca2f4c1c081eb100e0a2c8a840238006011467c401f80060ffa004c00315ea17bc5794005811e0c92001c335071e1fbc86f87f10e9e000c014801f001e143418580a51415000e00283870bd2025400183e904e20b12001c005070e17a400183ed0022002405d894301ca040a004c005007e000c1ed83ed0012083c25c8288801301f42924005807e000c1ed83ed002200dc01184a900120a6c104829922ee084405e817106be36dc00240098062004401b800307da0f6c01184a9066a0e3c3f887c922be020c014801f001202f41c880270212044c25c816f0606022453c8b5d050a3e82013c011003613dc69780370012097406080bd0046000c1ed8383097a374c082800f1a7209dc29681f28013004401b800307da) (ReplayFast.packedGroup 6 0x964d8801d80261fa200ccccb066a018c5624017835603da009c6d70e92203c3af86ab073601bc1cc4009804e09fc0094005a226005c0238053000a112c00486a503320062004c6f10dde03043734005802e00142f08019032e1172002c00d0016444c00b804700a600ac03982a70052013c2cc83cf003247ec0cc811306ae0014032807b00ee01b414c8008800b00140094019801600dc0168064802f444c01480eb088a114487d801d001e005c29380530d4a066400c805a802f07cc06c80b300f9003600b800c803f0124701400d8056012402a8051006e007c08c800c803f012402a80510062130c25e8071002201042298012801b014400781c90212142c15c80ff02b2009439d800d09fa437c00f406980a200dc020911300d101fe12682cf0c5900be2aa807f01aa020410e83190ce600bc02c83530c5a1d1c2f987e705f61cdc29a84f90e1500be06a807f035a0c640f2802f100e20248af8749020d020623b8ce3100e20248af8749227e04e48c4407f863245444c38e8f100e457c139407da16243042838ffc800b11c40024035801621b2018c7df0061008e01d81828027008c00980a101823ae2011cebb210202cc84740139d7a02d484140098052002401a8023001609dc1378dd3097a042400780130a160ae42bc83b1158500d602480171f91007e00f803480f7007c40c4077803e08aa039c01f07bd000e26d800280e3000c00f852880db007c3d9406b803e1282034c01f0369007600f801c80cf049c001406596ae000a031c0a9000501868d7800280bf3a94001405d8df2000a02dc01f0711015634b800280a71a5400140518d62000a026c6930005012e33e8002809319ec00140438d5e000a01ec01f18bd005600f80148077007c1c64039803e318201bc01f03d900ce00f8aa88063007c3f2402d803e3592015c3690005009e2e680028047170c0014021848a039c343401f86de000a00dc01b003e3ae40589082803f029405b8ebc803741fc75b80b320f9005e2db800280131724001c335000500160e3852c8007009c00180050071000e00b8009000a000c005802901c6030c08180f50ce200cc01d87ac8013004400280090052006c00580e301760ae40818d7b0a32021440388090e9e1dcc744837480130e940154005800a00241998003002e008400f83ad00ed0086001804b001e49140414009805a008c01080030016010c01b8671007a0ba400b8031011e002443d831f00d6201c0e486a303d500c604b830106c500b60118069005a0084001806500a6017a016c6b500460ccc034811d0022002c072809f003640b413b84c88047004400d8003001600b4072809f004600c2016c02100060c6c02482150195008e709842c8043004400d800500160054070802300e21e5c04f802080470014070831b00160054008801b0006021c10e8337013e1cec3ca802189a2003a00dc02d004e006c1c38023000a002c00880710bd202540bc874701da0054459808b01220084019402d809a00b400580e500660044045404d800a0dc2018c065075a005a016c02700ba006c1c385e9012a00861c1826304fa00b200dc0230006002c018804d01ca004404580330036197400780211b86201a00dc04d0046000c018821d00160394008808b0066413c00d8809001e008600580e5043a146c2c690430bd6116c031401b8006009c0188023043a013468e801100160394028852f011600cc00d805d02e6016c32b865f0ca211bc010801701de0f3c4488ee11ae60c7408887b5045e434c28840518096013601880230087000c10e831b019500fe338803e8063001401180030016021c0348037002200f4338805b018a006c018803f822a1aaa01ec11505f900c6403880f22be1d3c3b1919d02de1efc47b839b043200f408582cb035208ea011c023005200ac01840238052000c14f80230016038c05d801101ea022c01980170baa00ee2d98d14804702ec00280bd0016038c001805b0572142c25684f31af6004406a81d105d6201c062801b03ea1f24064843b007d0016002804b0016003c07c83650046142c03e91510a1a201c069874f00c237dc86a8155050617e41f483b523f5008e1b2804b001e008c285807f00fa02340638016804700ec2d380030bc2008c2d98d3d002e17ac02285d502b1008e0118045011900ee021800b066a000c01180050066005c2ae802906ca015401d9033006e02341f18050808703f41ab80330016004419a80030b9e028c867808b0182029435f80e8807f227c00b4039805200aa005c039010200e4013803f0072002c13b80930086077c1b840438052414401f8f5f0072085469780030aea1ef43a18109067a03d201fc039010200e4008803f009a002c7af8029017200140368067000612bc02183cf098204247678557002d010e03680670112026c053804280db023c053808c80cf0ae40538324809b00e405c86b7007e121400584af062a17842348643009a16cc01383811ba202fc0de8394809b1adc1d583a30f8e01ec0ae403f8072009c01f80390022002c257804d1a3a019c05c87c30fae01cc22982450e4201b44ad847102e20ecc878406d8702069471683b9073e0602033c5e1093a01b40338df306e1019e149863502d2057201fc039004e00e40148f5f009a02e4008800b095e00fc818827f1d2a)) (q (ReplayFast.packedGroup 4 0x2c033801ba10e1eac04e40198076001c26184bb0ca601540138017a406006a009c543006a0ec2007c03b001e004c004c00900ce01e400880048027003c01d80350016148c1d8400f80c2156c030803b0666004c007851b007e4254808880722be051c07f40138016148a003c01100a2010c34f800700820084003826d001600ac704805300a2010c03c86c7015a02bc0558617003e008a003c00b0056382400380530281001e0298051008601ac03480468003000401486008003000400384a51ede0f3c74e87bd0e86456489f40078aaa0c643378e9708461cec1ea40018bfa000419a803c80030cd400083190bfa004c88f80071831004e18c80130ea21d3c89a87490eba0f1a009c66f0c12181c00080590b0e004c2fe854b22a2306418c8ddf0eba46d4007401386320cdc06687a120861eec39d81ad05de354438984cd03ba09042828df700162fea003c7470e92457c3a7875f04a900062f985eb00020cd401c80630065000618c85f30c1219bc00980570002001c04c83530f421d24113875f0e1e253c1cc40138bd617cc2fe801d0032012c18c86070c1219bc009911f2312161c08f802d0a26005c3ae87e7094a137200bc39b002e0e6200ec3190bfa181c2f986090cde17ac00e8024805b3a3c00b8dea803b0cd403188770039) (q (ReplayFast.packedGroup 3 0x1c0088003001a01d400283350001001601a800901d6001426186c70279001600280168007004401d8003002a004c0074015866a0174001800b0022001c01d80750002004e01080172406007c76090970166421a000c029002a05645d182b90f4632cc33980010bfe362c18f896500fe203c0ba802e8007002c014800700c22e8c15c800f066a017465980750aaa064c0018ac2801f002c0038015174619cc01482b91972152c43d8cb6800f0044007803b0026001c00580550ca6006c25e4013809a002c009803b1c12017c23d83b0802700ec0098019003a007c010c00701ad007e005842900761eac9018180803b) (ReplayFast.packedGroup 0 0xac022803b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33814 : (runProg 6 (evenMask 217) (s33814,get4 s33814 0) p33814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s33814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,Z7406,(R u1 Z3 1)⟩,⟨(R u1 Z827 1),Z4964,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,(R (R Z5559 u93 93) u109 109),Z1787,Z1787⟩,⟨Z2838,(R Z6592 u31 31),Z2838,Z2838⟩⟩,⟨⟨Z247,(R Z4240 u117 117),(R (R Z7777 u31 31) u99 99),Z247⟩,⟨(R u84 Z1019 84),Z5209,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2019 71),(R Z5681 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z6785,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4403 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),Z5322,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u46 Z2302 46),Z5855,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3443,(R Z6897 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4658 u117 117),Z663,Z663⟩,⟨(R u126 Z1542 126),Z5434,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2612 u122 122),Z6252,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3663,(R Z7139 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4060,(R (R Z7484 u52 52) u108 108),(R u65 Z28 65)⟩,⟨Z884,(R Z4987 u117 117),Z884,Z884⟩,⟨(R Z1839 u52 52),(R Z5578 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6668 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4284 u109 109),(R Z7800 u99 99),(R u7 Z314 7)⟩,⟨Z1077,(R Z5233 u93 93),Z1077,Z1077⟩,⟨Z2076,(R Z5702 u117 117),Z2076,Z2076⟩,⟨(R u126 Z3203 126),Z6818,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z496 12),Z4448,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u57 Z1248 57),Z5346,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2434,Z5988,Z2434,Z2434⟩,⟨Z3521,(R Z6942 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z702 u110 110),Z4687,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 Z1637 92),(R Z5473 u109 109),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2663 u99 99),Z6332,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3739,(R Z7195 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R Z7608 u108 108),(R u65 Z62 65)⟩,⟨Z908,Z5027,Z908,Z908⟩,⟨Z1897,Z5620,Z1897,Z1897⟩,⟨Z2929,Z6723,Z2929,Z2929⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R (R Z7830 u52 52) u99 99),(R u71 Z332 71)⟩,⟨Z1125,(R Z5277 u109 109),Z1125,Z1125⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5804,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3319,(R (R Z6854 u31 31) u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z553 12),Z4495,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u92 Z1317 92),(R Z5386 u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2488,Z6060,Z2488,Z2488⟩,⟨Z3568,Z7039,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2706,Z6408,Z2706,Z2706⟩,⟨Z3786,(R (R Z7261 u31 31) u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4206,(R (R Z7669 u99 99) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z5048,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5640,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2963 121),(R Z6746 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4363,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5826 u109 109),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4621 u109 109),Z615,Z615⟩,⟨(R u92 Z1421 92),Z5405,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z7091 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z788,(R Z4944 u109 109),Z788,Z788⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5517 u93 93) u117 117),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6480 u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3830,(R (R Z7288 u52 52) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7430 u108 108),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z4972 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R Z5563 u93 93) u109 109),Z1791,Z1791⟩,⟨(R u63 Z2843 63),Z6612,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z271 u38 38),Z4247,(R (R Z7781 u31 31) u99 99),(R Z271 u38 38)⟩,⟨Z1038,Z5216,Z1038,Z1038⟩,⟨Z2047,(R Z5685 u109 109),Z2047,Z2047⟩,⟨Z3071,Z6790,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4415 u93 93),Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z5327 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2321 u61 61),(R Z5863 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,Z6906,Z3454,Z3454⟩⟩,⟨⟨(R Z673 u30 30),Z4663,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1547 u93 93),Z5438,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2631,Z6272,Z2631,Z2631⟩,⟨Z3670,(R Z7148 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R Z7542 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R Z4994 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1856,(R Z5584 u93 93),Z1856,Z1856⟩,⟨Z2911,(R Z6684 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z319 71),Z4288,(R Z7810 u52 52),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5241,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),(R Z5790 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6828,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4458,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1270 121),Z5354,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6008,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3530,(R Z6975 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z707 7),Z4699,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1643 92),(R Z5477 u117 117),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2694,Z6348,Z2694,Z2694⟩,⟨Z3747,(R Z7200 u52 52),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4111,(R Z7623 u108 108),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5032 u109 109) u117 117),Z917,Z917⟩,⟨(R u102 Z1954 102),(R Z5625 u109 109),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2946 57),(R Z6727 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4319,(R (R Z7844 u52 52) u108 108),(R u7 Z336 7)⟩,⟨Z1129,(R Z5281 u117 117),Z1129,Z1129⟩,⟨Z2196,Z5809,Z2196,Z2196⟩,⟨Z3324,(R Z6859 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u12 Z561 12),Z4508,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1341,(R Z5391 u109 109),Z1341,Z1341⟩,⟨(R (R Z2501 u108 108) u110 110),Z6080,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3575,(R Z7046 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z758,Z4928,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2710 84),Z6428,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3803,(R Z7268 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4221 u109 109),(R Z7705 u99 99),(R Z164 u20 20)⟩,⟨(R u84 Z1000 84),Z5054,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6753,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4374 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨(R u12 Z2249 12),(R (R Z5832 u109 109) u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3375,(R (R Z6879 u52 52) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z626,(R Z4632 u109 109),Z626,Z626⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5410,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2556 u117 117),Z6204,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,(R Z7100 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R Z805 u76 76),Z4949,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1754,(R (R Z5524 u93 93) u109 109),Z1754,Z1754⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6500 u31 31),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3837,Z7293,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R Z7458 u31 31),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4976 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R (R Z5568 u93 93) u117 117),Z1822,Z1822⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6636 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4260 u93 93),(R (R Z7789 u31 31) u52 52),(R u102 Z291 102)⟩,⟨Z1047,(R Z5222 u93 93),Z1047,Z1047⟩,⟨(R u102 Z2058 102),Z5690,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6798,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z454 12),Z4436,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1223,(R Z5334 u93 93),Z1223,Z1223⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5956,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3495,Z6918,Z3495,Z3495⟩⟩,⟨⟨Z683,Z4668,Z683,Z683⟩,⟨(R (R Z1603 u93 93) u127 127),Z5445,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2635 u52 52),Z6296,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,(R (R Z7156 u52 52) u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4088,(R Z7559 u52 52),(R u1 Z37 1)⟩,⟨Z899,(R Z4998 u117 117),Z899,Z899⟩,⟨(R (R Z1866 u99 99) u108 108),Z5592,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2920,Z6708,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z324 71),Z4295,(R (R Z7821 u52 52) u99 99),(R u71 Z324 71)⟩,⟨Z1103,Z5249,Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5794 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3302 126),(R Z6835 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4464,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1282 u93 93),Z5358,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2455 46),(R Z6024 u52 52),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3546,(R (R Z7005 u31 31) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R Z4709 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1650 92),(R Z5483 u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2698,(R Z6368 u31 31),Z2698,Z2698⟩,⟨Z3762,(R Z7211 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R Z7634 u31 31),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5037,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1962 102),(R Z5629 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2955 121),Z6735,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5287 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R Z5817 u109 109),Z2210,Z2210⟩,⟨Z3333,(R Z6864 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4601,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5395 u109 109),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6100,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3593,Z7054,Z3593,Z3593⟩⟩,⟨⟨Z768,Z4932,Z768,Z768⟩,⟨Z1715,(R Z5503 u117 117),Z1715,Z1715⟩,⟨Z2732,(R Z6444 u52 52),Z2732,Z2732⟩,⟨Z3809,(R Z7275 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4226,(R Z7715 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5196,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1993 7),(R Z5672 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6759,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4391 u93 93) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R Z5307 u117 117),Z1197,Z1197⟩,⟨Z2259,(R Z5839 u117 117),Z2259,Z2259⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4642 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5418 u93 93),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6220 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3644,(R Z7109 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R Z809 u76 76),Z4954,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1758 106),(R (R Z5528 u93 93) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2828,(R Z6520 u108 108),Z2828,Z2828⟩,⟨Z3859,Z7308,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R (R Z7470 u99 99) u108 108),(R u65 Z23 65)⟩,⟨Z873,(R Z4983 u109 109),Z873,Z873⟩,⟨Z1829,(R (R Z5573 u93 93) u117 117),Z1829,Z1829⟩,⟨(R Z2876 u127 127),(R Z6652 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4267,(R (R Z7793 u31 31) u108 108),(R u7 Z303 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5229 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u102 Z2070 102),Z5695,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3195 126),Z6806,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u106 Z485 106),Z4442,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1239 57),Z5340,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2407 63),Z5972,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩,⟨⟨Z690,Z4682,Z690,Z690⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5449,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2646,(R Z6316 u31 31),Z2646,Z2646⟩,⟨Z3719,(R (R Z7168 u52 52) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R (R Z7601 u31 31) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5022,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨Z2925,Z6716,Z2925,Z2925⟩⟩,⟨⟨(R u71 Z328 71),(R Z4300 u117 117),(R Z7826 u99 99),(R u71 Z328 71)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R u106 Z2171 106),Z5799,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3306 126),(R (R Z6849 u31 31) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4486,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5382 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2461,Z6044,Z2461,Z2461⟩,⟨Z3551,(R Z7031 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z739 71),(R Z4716 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u84 Z2702 84),Z6384,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3778,Z7227,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4196,(R Z7657 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R Z5043 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5634 u117 117),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2959 121),(R Z6741 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4356 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5821 u109 109),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3341,(R Z6868 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z603,(R Z4607 u117 117),Z603,Z603⟩,⟨(R u92 Z1376 92),Z5400,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u57 Z2515 57),Z6168,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z7071,Z3613,Z3613⟩⟩,⟨⟨Z774,Z4937,Z774,Z774⟩,⟨Z1741,(R Z5512 u93 93),Z1741,Z1741⟩,⟨(R (R Z2743 u54 54) u61 61),Z6464,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3826,Z7280,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4232,(R (R Z7728 u52 52) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1012 84),Z5202,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2007 71),(R Z5676 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R Z6775 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4395 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1204 u20 20),Z5315,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2296 46),(R Z5848 u117 117),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z656 46),Z4650,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5425 u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2598,Z6236,Z2598,Z2598⟩,⟨Z3653,Z7120,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z5552 u93 93),Z1771,Z1771⟩,⟨(R u63 Z2833 63),(R (R Z6576 u31 31) u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3863,(R Z7364 u31 31),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R Z7407 u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4967 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5560 u93 93) u109 109),Z1788,Z1788⟩,⟨(R u63 Z2839 63),(R (R Z6596 u31 31) u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z268,Z4242,(R (R (R Z7778 u31 31) u99 99) u108 108),Z268⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z5682 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z6786 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4407 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5323 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2304 46),(R Z5857 u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3445,Z6901,Z3445,Z3445⟩⟩,⟨⟨(R u46 Z665 46),(R Z4659 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1544 126),(R Z5435 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,(R Z6260 u31 31),Z2613,Z2613⟩,⟨Z3665,(R (R Z7141 u31 31) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R Z7503 u31 31),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),Z4988,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1841 u52 52),(R Z5579 u93 93),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6672,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4285,(R (R Z7801 u52 52) u99 99),(R u7 Z316 7)⟩,⟨Z1079,Z5235,Z1079,Z1079⟩,⟨Z2081,(R Z5703 u117 117),Z2081,Z2081⟩,⟨(R u126 Z3208 126),(R Z6820 u31 31),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z497 12),Z4450,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u57 Z1250 57),(R Z5348 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5996 u31 31),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3522,Z6959,Z3522,Z3522⟩⟩,⟨⟨(R Z703 u110 110),(R Z4694 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 Z1638 92),Z5474,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2664 u99 99),(R Z6336 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3741,Z7197,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4105 u117 117),(R Z7613 u99 99),(R u65 Z63 65)⟩,⟨Z909,(R Z5029 u109 109),Z909,Z909⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5621 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2930,(R Z6724 u99 99),Z2930,Z2930⟩⟩,⟨⟨(R u71 Z333 71),Z4308,(R (R Z7832 u52 52) u99 99),(R u71 Z333 71)⟩,⟨Z1126,Z5278,Z1126,Z1126⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5805,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3320,(R Z6855 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z555 12),(R Z4498 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u92 Z1326 92),Z5387,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2489,(R Z6068 u31 31),Z2489,Z2489⟩,⟨Z3570,Z7040,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R Z4923 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5494,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u84 Z2707 84),(R Z6416 u31 31),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3787,(R Z7262 u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,Z4218,(R Z7699 u31 31),Z141⟩,⟨Z958,Z5049,Z958,Z958⟩,⟨Z1977,Z5641,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u122 122),Z6749,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z4364,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5298,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2241 u99 99),(R (R Z5828 u109 109) u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3359,(R Z6876 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z618,(R Z4623 u109 109),Z618,Z618⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5406,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2542 121),Z6188,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7095,Z3619,Z3619⟩⟩,⟨⟨Z798,Z4945,Z798,Z798⟩,⟨(R u102 Z1750 102),(R Z5518 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2813 126),Z6484,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3832,(R Z7289 u108 108),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R Z7440 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4973 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z5564 u93 93) u109 109),Z1818,Z1818⟩,⟨Z2848,(R Z6616 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z287,Z4248,(R (R Z7783 u31 31) u108 108),Z287⟩,⟨Z1041,Z5217,Z1041,Z1041⟩,⟨(R Z2052 u38 38),Z5687,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6791 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4416 u93 93),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1220 84),(R Z5328 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5864 u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3472,(R Z6913 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z679,Z4665,Z679,Z679⟩,⟨(R Z1600 u93 93),(R Z5439 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2632,Z6276,Z2632,Z2632⟩,⟨Z3689,Z7151,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4074,(R Z7547 u99 99),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4995,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1857,Z5589,Z1857,Z1857⟩,⟨Z2913,Z6688,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z320 71),Z4291,(R Z7812 u108 108),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5243 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z5791 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6831,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4459,Z519,Z519⟩,⟨(R u121 Z1271 121),(R Z5355 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2452 u127 127),Z6012,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3531,Z6976,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1644 92),Z5479,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2695,Z6352,Z2695,Z2695⟩,⟨Z3752,Z7203,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R Z7627 u108 108),(R u65 Z68 65)⟩,⟨Z932,(R Z5033 u109 109),Z932,Z932⟩,⟨(R u102 Z1956 102),(R Z5626 u109 109),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2947 57),Z6731,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R Z7846 u52 52),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5283,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z5811 u117 117),Z2198,Z2198⟩,⟨Z3326,Z6860,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z564 12),(R Z4590 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1355,(R Z5392 u109 109),Z1355,Z1355⟩,⟨(R (R Z2502 u108 108) u110 110),Z6084,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3579,Z7047,Z3579,Z3579⟩⟩,⟨⟨(R u12 Z759 12),(R Z4929 u109 109),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1694 65),(R Z5499 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2711 84),Z6432,(R u84 Z2711 84),(R u84 Z2711 84)⟩,⟨Z3805,Z7269,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4223 u109 109),(R Z7708 u108 108),(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5193,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1987 7),(R Z5647 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R Z6755 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4375 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1184,(R Z5303 u117 117),Z1184,Z1184⟩,⟨Z2250,(R (R Z5833 u109 109) u117 117),Z2250,Z2250⟩,⟨Z3378,(R Z6880 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4633 u109 109) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5412 u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2560,(R Z6208 u99 99),Z2560,Z2560⟩,⟨Z3635,Z7101,Z3635,Z3635⟩⟩,⟨⟨(R Z806 u76 76),Z4950,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5525 u93 93),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2825,(R Z6508 u99 99),Z2825,Z2825⟩,⟨Z3841,Z7294,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3939,(R (R Z7459 u31 31) u52 52),(R u65 Z20 65)⟩,⟨Z859,(R Z4977 u93 93),Z859,Z859⟩,⟨Z1823,(R Z5569 u93 93),Z1823,Z1823⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6640 u99 99) u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4262,(R Z7790 u31 31),(R u102 Z292 102)⟩,⟨Z1049,(R Z5223 u93 93),Z1049,Z1049⟩,⟨(R u102 Z2059 102),Z5691,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u92 Z3106 92),(R Z6799 u99 99),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4438 u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1225 84),(R Z5335 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨Z684,Z4674,Z684,Z684⟩,⟨(R Z1604 u127 127),(R Z5446 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2637 u52 52),Z6300,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3697,(R Z7159 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4089 u109 109),(R Z7561 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4999,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1867 u99 99),Z5593,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2921,Z6713,Z2921,Z2921⟩⟩,⟨⟨(R u71 Z325 71),(R Z4297 u117 117),(R (R Z7823 u99 99) u108 108),(R u71 Z325 71)⟩,⟨Z1105,(R Z5250 u109 109),Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5796,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3303 126),Z6836,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4477,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1288,(R Z5359 u117 117),Z1288,Z1288⟩,⟨(R u46 Z2456 46),Z6028,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3547,(R Z7012 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R Z4710 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1651 92),(R (R Z5484 u109 109) u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u84 Z2699 84),Z6372,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3763,(R Z7220 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4191,(R Z7654 u31 31),Z88⟩,⟨(R Z941 u20 20),(R Z5038 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1963 102),(R Z5630 u109 109),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2956 121),Z6737,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4343,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R Z5818 u109 109),Z2212,Z2212⟩,⟨Z3335,(R (R Z6865 u99 99) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4602,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1365 u28 28),Z5397,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,Z6124,Z2507,Z2507⟩,⟨Z3594,Z7056,Z3594,Z3594⟩⟩,⟨⟨(R u12 Z769 12),(R Z4933 u117 117),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1728,(R Z5504 u117 117),Z1728,Z1728⟩,⟨Z2735,Z6448,Z2735,Z2735⟩,⟨Z3821,(R (R Z7276 u52 52) u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R (R Z7716 u52 52) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z5199,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z5673,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6760 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4392 u93 93) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1198,(R Z5308 u117 117),Z1198,Z1198⟩,⟨(R u12 Z2260 12),Z5840,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z4643 u109 109),Z652,Z652⟩,⟨Z1464,(R Z5419 u93 93),Z1464,Z1464⟩,⟨(R (R Z2585 u54 54) u58 58),Z6224,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z7110,Z3645,Z3645⟩⟩,⟨⟨(R Z810 u76 76),Z4957,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1767,(R Z5529 u93 93),Z1767,Z1767⟩,⟨(R u63 Z2830 63),Z6524,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3860,Z7309,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R (R Z7472 u52 52) u99 99),(R u65 Z25 65)⟩,⟨Z881,Z4984,Z881,Z881⟩,⟨Z1831,(R Z5574 u93 93),Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),Z6656,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4278,(R (R Z7796 u31 31) u52 52),(R u7 Z304 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5230 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z2071 102),Z5696,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3197 126),Z6810,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u106 Z486 106),Z4443,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1242 57),Z5343,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2413 63),Z5976,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3506,Z6927,Z3506,Z3506⟩⟩,⟨⟨Z692,Z4683,Z692,Z692⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5450 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2660 u99 99),Z6320,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3735,(R Z7184 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,(R (R Z7603 u31 31) u52 52),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5023,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1893 u38 38),(R Z5617 u109 109),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2926,Z6717,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z329 71),Z4302,(R (R Z7827 u99 99) u108 108),(R u71 Z329 71)⟩,⟨Z1119,(R Z5254 u117 117),Z1119,Z1119⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5800,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R Z3315 u127 127),(R Z6851 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u12 Z548 12),Z4488,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5383,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2463,Z6048,Z2463,Z2463⟩,⟨Z3563,(R (R Z7032 u52 52) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z740 71),Z4722,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5489,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2703,(R Z6396 u52 52),Z2703,Z2703⟩,⟨Z3780,(R Z7234 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4199 u93 93),(R (R Z7658 u31 31) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z5044,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5636,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2960 121),Z6743,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4358,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5293,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5823 u109 109),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3351,(R Z6870 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z605,Z4610,Z605,Z605⟩,⟨(R u92 Z1377 92),Z5401,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u57 Z2516 57),Z6172,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3614,Z7076,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z775 12),(R Z4938 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5513 u93 93) u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6468 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3827,(R Z7283 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4235,(R Z7730 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5204 u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2012 71),Z5677,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z6777 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4396 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z5319 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2297 46),Z5850,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3428,Z6890,Z3428,Z3428⟩⟩,⟨⟨Z657,Z4651,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5427 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2607 u122 122),Z6240,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3656,(R Z7121 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z819 1),Z4961,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R Z5553 u93 93),Z1773,Z1773⟩,⟨(R u63 Z2834 63),(R Z6580 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3864,(R (R Z7379 u99 99) u108 108),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R Z7419 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4970 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R Z5561 u93 93) u109 109),Z1789,Z1789⟩,⟨(R u63 Z2840 63),(R Z6600 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4243,(R (R Z7779 u31 31) u99 99),(R Z269 u38 38)⟩,⟨Z1032,Z5213,Z1032,Z1032⟩,⟨Z2030,(R (R Z5683 u109 109) u117 117),Z2030,Z2030⟩,⟨(R u121 Z3060 121),Z6788,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4410 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5324,Z1212,Z1212⟩,⟨Z2308,(R Z5858 u117 117),Z2308,Z2308⟩,⟨Z3446,Z6903,Z3446,Z3446⟩⟩,⟨⟨(R u46 Z667 46),(R Z4660 u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1545 126),Z5436,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2625,Z6264,Z2625,Z2625⟩,⟨Z3666,(R (R Z7143 u31 31) u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4067 u93 93),(R Z7534 u31 31),(R u65 Z30 65)⟩,⟨(R Z886 u20 20),Z4989,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1842 u52 52),(R (R Z5581 u93 93) u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6676 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4286,(R Z7804 u108 108),(R u7 Z317 7)⟩,⟨Z1082,Z5238,Z1082,Z1082⟩,⟨Z2083,Z5705,Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6824,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4454 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u57 Z1251 57),Z5349,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2449 u109 109),Z6000,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3527,(R Z6969 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R Z704 u110 110),(R Z4695 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 Z1639 92),Z5475,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2665 u99 99),Z6340,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3742,(R Z7198 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4107 u117 117),(R (R Z7614 u99 99) u108 108),(R u65 Z65 65)⟩,⟨Z910,(R Z5030 u109 109),Z910,Z910⟩,⟨(R u102 Z1951 102),Z5622,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2939 57),Z6725,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4315 u93 93),(R (R Z7838 u52 52) u108 108),Z334⟩,⟨Z1127,Z5279,Z1127,Z1127⟩,⟨Z2189,(R Z5807 u117 117),Z2189,Z2189⟩,⟨Z3321,(R Z6856 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z557 12),Z4502,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u92 Z1328 92),Z5388,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2490,Z6072,Z2490,Z2490⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),Z4924,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R Z5495 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u84 Z2708 84),Z6420,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3789,(R (R Z7263 u31 31) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4219,(R Z7700 u31 31),(R u12 Z156 12)⟩,⟨Z969,(R Z5051 u117 117),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z5643 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6750,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4370 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R Z5829 u109 109),Z2247,Z2247⟩,⟨Z3372,Z6877,Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4630 u109 109),Z621,Z621⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5408 u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u121 Z2547 121),Z6192,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7096,Z3620,Z3620⟩⟩,⟨⟨Z799,Z4946,Z799,Z799⟩,⟨(R u106 Z1752 106),(R Z5519 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6488 u52 52),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3833,(R Z7290 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R Z7455 u31 31),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4974 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5566 u93 93),Z1819,Z1819⟩,⟨Z2857,Z6620,Z2857,Z2857⟩⟩,⟨⟨(R u102 Z288 102),Z4255,(R (R Z7785 u31 31) u52 52),(R u102 Z288 102)⟩,⟨Z1044,(R Z5218 u117 117),Z1044,Z1044⟩,⟨(R Z2053 u38 38),Z5688,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6794,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z446,Z4422,Z446,Z446⟩,⟨(R u84 Z1221 84),(R (R Z5332 u93 93) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5866,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3489,Z6914,Z3489,Z3489⟩⟩,⟨⟨Z680,Z4666,Z680,Z680⟩,⟨(R (R Z1601 u93 93) u127 127),Z5440,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2633,(R Z6288 u52 52),Z2633,Z2633⟩,⟨Z3690,(R Z7153 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4086,(R (R Z7548 u99 99) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z4996,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1860,(R Z5590 u109 109),Z1860,Z1860⟩,⟨Z2914,(R Z6700 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z321 71),Z4292,(R (R Z7813 u52 52) u108 108),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5244,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2105 u42 42),(R (R Z5792 u109 109) u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6832 u99 99),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,Z4462,Z535,Z535⟩,⟨(R u121 Z1276 121),Z5356,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6016 u108 108),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3534,(R Z6983 u31 31),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z714 7),Z4703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5481 u109 109),Z1646,Z1646⟩,⟨(R u84 Z2696 84),Z6356,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3754,Z7204,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R (R Z7628 u52 52) u108 108),(R u65 Z69 65)⟩,⟨Z935,(R Z5034 u109 109),Z935,Z935⟩,⟨(R u102 Z1957 102),(R Z5627 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6733,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4334,(R (R Z7849 u52 52) u108 108),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5285 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,(R Z5812 u117 117),Z2202,Z2202⟩,⟨Z3328,(R Z6861 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4594,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1361,(R (R Z5393 u109 109) u117 117),Z1361,Z1361⟩,⟨(R (R Z2503 u108 108) u110 110),Z6092,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3589,(R Z7049 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z762,Z4930,Z762,Z762⟩,⟨(R u65 Z1695 65),Z5500,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2712 84),(R Z6436 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3806,(R Z7273 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4224 u109 109),(R Z7713 u99 99),(R Z189 u76 76)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5194 u93 93),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1990 7),(R Z5648 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6756,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4387 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,Z5304,Z1191,Z1191⟩,⟨(R u12 Z2251 12),(R Z5835 u109 109),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,(R Z6881 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4635 u109 109) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5413 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6212,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3639,(R Z7103 u108 108),Z3639,Z3639⟩⟩,⟨⟨(R Z807 u76 76),(R Z4952 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5526 u93 93),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2826,Z6512,Z2826,Z2826⟩,⟨Z3854,Z7295,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R Z7461 u99 99),(R u65 Z21 65)⟩,⟨Z864,Z4979,Z864,Z864⟩,⟨Z1825,(R Z5570 u93 93),Z1825,Z1825⟩,⟨(R Z2874 u117 117),(R Z6644 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u102 Z293 102),Z4263,(R (R Z7791 u31 31) u108 108),(R u102 Z293 102)⟩,⟨Z1050,(R (R Z5227 u93 93) u109 109),Z1050,Z1050⟩,⟨(R u102 Z2067 102),Z5693,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u92 Z3115 92),Z6801,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4439 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1226 84),(R Z5337 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2402,Z5964,Z2402,Z2402⟩,⟨Z3500,Z6921,Z3500,Z3500⟩⟩,⟨⟨Z686,Z4675,Z686,Z686⟩,⟨(R (R Z1605 u93 93) u127 127),Z5447,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2640,Z6304,Z2640,Z2640⟩,⟨Z3716,(R Z7163 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4091 u109 109),(R Z7563 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z5000,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5594 u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2923,Z6714,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z326 71),(R Z4298 u117 117),(R Z7824 u99 99),(R u71 Z326 71)⟩,⟨Z1106,Z5251,Z1106,Z1106⟩,⟨(R u121 Z2123 121),Z5797,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3304 126),(R Z6837 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4478,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1296,Z5360,Z1296,Z1296⟩,⟨(R u46 Z2458 46),Z6036,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3548,(R (R Z7018 u99 99) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z733 71),(R Z4711 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R Z5485 u109 109),Z1652,Z1652⟩,⟨Z2700,(R Z6376 u99 99),Z2700,Z2700⟩,⟨Z3775,(R Z7223 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4192,(R Z7655 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),Z5039,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1966 102),Z5632,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2957 121),(R Z6739 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4347,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5289 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,(R (R Z5819 u109 109) u117 117),Z2213,Z2213⟩,⟨Z3337,(R Z6866 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z599,Z4603,Z599,Z599⟩,⟨(R u92 Z1372 92),Z5398,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,Z7057,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z770 12),Z4934,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5506,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6452,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,(R Z7277 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4228,(R Z7723 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5200 u109 109),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1996 7),Z5674,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6761,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4393 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,Z5310,Z1202,Z1202⟩,⟨(R u12 Z2261 12),Z5841,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3388,Z6886,Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z4644 u109 109),Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5423 u93 93) u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6228 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z7114 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z811,(R Z4958 u109 109),Z811,Z811⟩,⟨Z1768,(R Z5530 u93 93),Z1768,Z1768⟩,⟨Z2831,(R Z6528 u52 52),Z2831,Z2831⟩,⟨Z3861,Z7332,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R Z7479 u108 108),(R u65 Z26 65)⟩,⟨Z882,Z4985,Z882,Z882⟩,⟨Z1833,(R Z5575 u93 93),Z1833,Z1833⟩,⟨Z2878,(R Z6660 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),Z4279,(R Z7798 u99 99),(R u7 Z306 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u102 Z2072 102),(R Z5698 u117 117),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3199 126),(R Z6811 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4446,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1244 57),(R Z5344 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2420 63),Z5980,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3517,(R Z6928 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z695,Z4684,Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5451,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z6324 u99 99),Z2661,Z2661⟩,⟨Z3737,Z7190,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R Z7604 u31 31),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5024,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1894 u38 38),Z5618,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2927,Z6719,Z2927,Z2927⟩⟩,⟨⟨(R u71 Z330 71),Z4303,(R (R (R Z7828 u52 52) u99 99) u108 108),(R u71 Z330 71)⟩,⟨Z1123,Z5255,Z1123,Z1123⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5802,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3317,(R (R Z6852 u31 31) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z550 12),Z4490,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5384,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2469 46),Z6052,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3564,Z7037,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),Z4723,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5490 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2704,Z6400,Z2704,Z2704⟩,⟨Z3783,(R Z7244 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4200 u93 93),(R Z7659 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),Z5045,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5638,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2961 121),(R Z6744 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4359,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5294 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2238 u108 108),(R (R Z5824 u109 109) u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3352,(R Z6872 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z606,Z4614,Z606,Z606⟩,⟨Z1384,Z5403,Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z6176,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z7078 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z777 12),Z4940,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u102 Z1744 102),(R Z5514 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2745 u61 61),Z6472,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3828,Z7284,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4238 u117 117),(R (R Z7769 u31 31) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5205,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u71 Z2013 71),Z5678,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),Z6779,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4399 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,Z5320,Z1206,Z1206⟩,⟨(R u46 Z2299 46),(R Z5853 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,(R Z6892 u31 31),Z3437,Z3437⟩⟩,⟨⟨(R u46 Z659 46),Z4654,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1539 126),(R Z5429 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2608 u122 122),Z6244,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3658,(R Z7124 u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R Z4962 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R Z5554 u93 93),Z1779,Z1779⟩,⟨(R u63 Z2836 63),(R Z6584 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3866,(R (R Z7381 u52 52) u99 99),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R Z7425 u31 31),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R (R Z4971 u93 93) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1790,Z1790⟩,⟨(R u63 Z2842 63),Z6608,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4246,(R (R (R Z7780 u31 31) u52 52) u99 99),(R Z270 u38 38)⟩,⟨Z1034,(R Z5214 u109 109),Z1034,Z1034⟩,⟨Z2036,(R Z5684 u109 109),Z2036,Z2036⟩,⟨(R Z3069 u127 127),(R Z6789 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z436,(R Z4411 u93 93),Z436,Z436⟩,⟨(R u84 Z1213 84),Z5325,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨Z3452,Z6905,Z3452,Z3452⟩⟩,⟨⟨(R u46 Z670 46),Z4662,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u126 Z1546 126),Z5437,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2626,(R Z6268 u99 99),Z2626,Z2626⟩,⟨Z3668,Z7146,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u93 93),(R Z7538 u31 31),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z4993,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1844 u52 52),(R (R Z5582 u93 93) u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2910,Z6680,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z318 71),Z4287,(R Z7808 u108 108),(R u71 Z318 71)⟩,⟨Z1088,(R Z5239 u109 109),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5789 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6825 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4455 u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u121 Z1265 121),Z5350,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6004 u99 99),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3528,(R Z6973 u31 31),Z3528,Z3528⟩⟩,⟨⟨Z705,Z4698,Z705,Z705⟩,⟨Z1640,Z5476,Z1640,Z1640⟩,⟨Z2693,(R Z6344 u52 52),Z2693,Z2693⟩,⟨Z3743,Z7199,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u117 117),(R (R Z7616 u52 52) u99 99),(R u65 Z66 65)⟩,⟨Z915,(R Z5031 u109 109),Z915,Z915⟩,⟨(R u102 Z1953 102),Z5623,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z2941 57),Z6726,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4316 u93 93),(R Z7843 u108 108),(R u7 Z335 7)⟩,⟨Z1128,Z5280,Z1128,Z1128⟩,⟨Z2194,Z5808,Z2194,Z2194⟩,⟨Z3322,Z6858,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z559 12),Z4506,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1339 u122 122),(R Z5390 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2500,(R Z6076 u99 99),Z2500,Z2500⟩,⟨Z3574,(R Z7044 u31 31),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),Z4925,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1677 1),Z5496,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2709,(R Z6424 u99 99),Z2709,Z2709⟩,⟨Z3801,(R Z7265 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4220,(R Z7704 u31 31),(R u12 Z159 12)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5052 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1984 7),Z5644,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6751,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4371 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5300,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z5830 u109 109),Z2248,Z2248⟩,⟨Z3373,(R Z6878 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z625,(R Z4631 u109 109),Z625,Z625⟩,⟨(R u92 Z1427 92),Z5409,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u121 Z2548 121),(R Z6200 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7099,Z3632,Z3632⟩⟩,⟨⟨Z800,(R Z4948 u117 117),Z800,Z800⟩,⟨(R u106 Z1753 106),(R Z5523 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2816 126),Z6492,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,(R Z7292 u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R (R Z7457 u31 31) u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4975 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z5567 u93 93),Z1820,Z1820⟩,⟨Z2858,(R Z6632 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u102 Z289 102),(R Z4259 u93 93),(R (R Z7787 u31 31) u108 108),(R u102 Z289 102)⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨Z2055,(R Z5689 u117 117),Z2055,Z2055⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6795,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4434,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1222,(R Z5333 u93 93),Z1222,Z1222⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5869 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3491,Z6917,Z3491,Z3491⟩⟩,⟨⟨Z681,Z4667,Z681,Z681⟩,⟨(R (R Z1602 u93 93) u127 127),Z5441,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2634 u52 52),Z6292,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R (R Z7154 u99 99) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4087,(R Z7557 u108 108),(R u1 Z36 1)⟩,⟨Z897,Z4997,Z897,Z897⟩,⟨(R (R Z1865 u99 99) u108 108),Z5591,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2916,(R Z6704 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z322 71),Z4294,(R (R Z7819 u99 99) u108 108),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5245,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5793 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3301 126),Z6834,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z538,Z4463,Z538,Z538⟩,⟨(R u121 Z1277 121),Z5357,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨Z3545,(R Z7003 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1649 92),(R Z5482 u109 109),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2697,Z6360,Z2697,Z2697⟩,⟨Z3756,Z7210,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R Z7629 u108 108),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z5036,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1960 102),(R (R Z5628 u109 109) u117 117),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2954 121),Z6734,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4339 u109 109),(R (R Z7851 u52 52) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5286 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z5814,Z2207,Z2207⟩,⟨Z3331,(R Z6863 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4598,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5394 u109 109),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2504 u110 110),(R Z6096 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3591,Z7052,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z764 12),Z4931,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨Z2713,Z6440,Z2713,Z2713⟩,⟨Z3808,(R (R Z7274 u99 99) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z194,Z4225,(R (R Z7714 u99 99) u108 108),Z194⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5195,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u7 Z1992 7),Z5650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6757 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z387,(R Z4388 u93 93),Z387,Z387⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨(R u12 Z2252 12),Z5838,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,(R Z6883 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4636 u109 109) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5415,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6216,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3642,Z7106,Z3642,Z3642⟩⟩,⟨⟨Z808,Z4953,Z808,Z808⟩,⟨(R u102 Z1757 102),(R Z5527 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2827 63),Z6516,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3858,Z7296,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R Z7464 u108 108),(R u65 Z22 65)⟩,⟨Z871,Z4982,Z871,Z871⟩,⟨Z1827,(R Z5572 u93 93),Z1827,Z1827⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6648 u52 52) u99 99),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z294,Z4266,(R (R (R Z7792 u31 31) u52 52) u108 108),Z294⟩,⟨(R Z1072 u117 117),(R Z5228 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z2068 102),(R Z5694 u117 117),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6802 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4440 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1232,(R Z5338 u93 93),Z1232,Z1232⟩,⟨(R u63 Z2404 63),Z5968,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,(R Z6923 u31 31),Z3501,Z3501⟩⟩,⟨⟨Z689,Z4681,Z689,Z689⟩,⟨Z1606,Z5448,Z1606,Z1606⟩,⟨Z2644,Z6308,Z2644,Z2644⟩,⟨Z3718,(R Z7167 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u109 109),(R Z7600 u31 31),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z5021 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5595,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2924,Z6715,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z327 71),(R Z4299 u117 117),(R (R Z7825 u52 52) u99 99),(R u71 Z327 71)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z5798 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3305 126),(R Z6848 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4479,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5361,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3550,(R Z7027 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R Z4715 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,(R Z5486 u109 109),Z1656,Z1656⟩,⟨(R u84 Z2701 84),Z6380,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3776,(R Z7225 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4195,(R (R Z7656 u31 31) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨(R u102 Z1969 102),Z5633,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2958 121),Z6740,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R Z5290 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,(R Z5820 u109 109),Z2214,Z2214⟩,⟨Z3339,(R (R Z6867 u52 52) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z602,Z4604,Z602,Z602⟩,⟨(R u92 Z1373 92),(R Z5399 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2512 57),(R Z6136 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7070,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z771 12),Z4935,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u106 Z1740 106),(R Z5509 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6460 u31 31),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3824,(R Z7279 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4229,(R Z7727 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5201,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1997 7),Z5675,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z6762 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4394 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1203 u20 20),Z5314,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u12 Z2262 12),Z5845,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩,⟨⟨Z654,Z4649,Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5424 u93 93),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2589,Z6232,Z2589,Z2589⟩,⟨Z3651,(R Z7119 u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R (R Z5551 u93 93) u109 109),Z1770,Z1770⟩,⟨Z2832,Z6532,Z2832,Z2832⟩,⟨Z3862,(R Z7334 u31 31),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R Z7483 u108 108),(R u65 Z27 65)⟩,⟨Z883,Z4986,Z883,Z883⟩,⟨Z1836,(R (R Z5577 u93 93) u117 117),Z1836,Z1836⟩,⟨Z2888,Z6664,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z308 7),(R Z4283 u109 109),(R (R Z7799 u99 99) u108 108),(R u7 Z308 7)⟩,⟨Z1076,(R Z5232 u93 93),Z1076,Z1076⟩,⟨Z2073,Z5699,Z2073,Z2073⟩,⟨(R u126 Z3201 126),(R Z6814 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,Z4447,Z493,Z493⟩,⟨(R u57 Z1245 57),Z5345,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2423,Z5984,Z2423,Z2423⟩,⟨Z3519,Z6934,Z3519,Z3519⟩⟩,⟨⟨(R Z701 u110 110),Z4686,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 Z1633 92),Z5452,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2662 u99 99),Z6328,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3738,(R Z7193 u31 31),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R Z7605 u99 99),(R u1 Z45 1)⟩,⟨Z907,(R Z5025 u117 117),Z907,Z907⟩,⟨(R Z1895 u38 38),Z5619,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2928,Z6720,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z331 71),Z4306,(R (R Z7829 u99 99) u108 108),(R u71 Z331 71)⟩,⟨Z1124,Z5256,Z1124,Z1124⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5803 u117 117),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3318,(R Z6853 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z551 12),Z4494,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u92 Z1315 92),Z5385,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2479 u64 64),Z6056,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3566,Z7038,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),Z4724,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),Z5491,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u84 Z2705 84),Z6404,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3784,(R (R Z7258 u31 31) u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4203,(R Z7663 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R Z5047 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5639 u117 117),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2962 121),Z6745,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5295,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5825 u109 109),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3353,(R Z6874 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4615,Z609,Z609⟩,⟨Z1393,(R Z5404 u117 117),Z1393,Z1393⟩,⟨(R u121 Z2535 121),Z6180,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7081,Z3616,Z3616⟩⟩,⟨⟨Z782,Z4943,Z782,Z782⟩,⟨(R u106 Z1746 106),(R Z5515 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2809 126),Z6476,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3829,(R Z7287 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4239 u117 117),(R (R Z7772 u31 31) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5206,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u71 Z2018 71),(R Z5680 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z6784 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4400 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5321,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2300 46),Z5854,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R u46 Z661 46),Z4655,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u122 122),Z6248,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3661,Z7127,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z825 1),Z4963,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1782,(R Z5557 u93 93),Z1782,Z1782⟩,⟨Z2837,(R (R Z6588 u31 31) u108 108),Z2837,Z2837⟩,⟨Z3868,(R (R Z7393 u52 52) u108 108),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33814 ok33814)
