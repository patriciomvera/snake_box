import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37705 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 891797395594592282) (lf 90117)) (node (lf 88859811120685952352403462) (lf 9371972893730832941080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 9371981940512506298464) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 792708304429383688) (lf 7315693645) (lf 7315693645))) (node (node (lf 106507) (lf 1026915279751708683) (lf 101166210482214) (lf 106507)) (node (lf 4228243499) (lf 9371972904725949218860) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1130512368053829652) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1144024265844047944) (lf 108858631192646) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9371846811632964010042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048137830297449857048) (lf 134702523777060) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3547567) (lf 7453340366678639755276) (lf 3547567) (lf 3547567))) (node (node (lf 2214813717) (lf 139646433312779) (lf 2214813717) (lf 2214813717)) (node (lf 5033746499) (lf 8265096220299510841420) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971941) (lf 1130534361507938372) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440955) (lf 6272586621870053474326) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3424633) (lf 104465953177632) (lf 1138823)) (node (lf 7046832137) (lf 9371765739143089799212) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 1130485978969063432) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 7010510420318724866056) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 1008906381418037302) (lf 101166478983210) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 7822320307239519846454) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 828744804203675660) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558434312338) (lf 1026937272601968724) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911211163) (lf 1144016568389943354) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 101166210834470) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 6051225691885624573972) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 7527091320773662916632) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 16845176912) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 792716004769005590) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 828753601907441700) (lf 4630683653)) (node (lf 837765199679471754) (lf 900814490588217388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 137997836812296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 792708307113869320) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 102263910252602) (lf 909834889216999492) (lf 1433735)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1130507970409906202) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 747674506507845644) (lf 2056429) (lf 2056429))) (node (node (lf 12282159251) (lf 9329000538) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672815) (lf 8486421118188385828936) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114603743) (lf 1130514568553513002) (lf 17114603743) (lf 17114603743)) (node (lf 3244321) (lf 81369229426708) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 9150593983432754987092) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 6272523563778688778248) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 855768595756744730) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 83569997447179) (lf 909828290805055524) (lf 1122439)) (node (lf 130303739125925) (lf 9150539918246993887276) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 1130514566540247052) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 891787498379329544) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 918844284475113544) (lf 909831585313407038) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 1026920777712959542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254024700054) (lf 138001997414432) (lf 135254024700054) (lf 135254024700054)) (node (lf 14093884496544902398014) (lf 6272640659568023879692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462601) (lf 1144037459983581280) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866543) (lf 1144024264971337800) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101313244) (lf 16443179096) (lf 15101313244) (lf 15101313244)) (node (lf 3178801) (lf 792714904183635988) (lf 3178801) (lf 3178801))) (node (node (lf 368677) (lf 954846691000483864) (lf 368677) (lf 368677)) (node (lf 98531217785703672605851654) (lf 1035953265466703962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 6124994647185017716744) (lf 8121032777) (lf 8121032777)) (node (lf 3408225) (lf 6494019610548032061466) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3342701) (lf 909811794104107034) (lf 155659)) (node (lf 1035927981061849222) (lf 1116976278525526040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1035953265735155812) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 74772696530952) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 94565113888779) (lf 1071957877524906022) (lf 1155211)) (node (lf 7449600047) (lf 1116987273641803820) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1130525562193559572) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 828743704692031500) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 999910174259609674) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 9150503897146556252218) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961290) (lf 1130512369127571492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 909804096448970764) (lf 3227913) (lf 3227913))) (node (node (lf 6241345549) (lf 6862963498122637312024) (lf 6241345549) (lf 6241345549)) (node (lf 13624713411) (lf 9371900864724097204300) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206628) (lf 134703462809670) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211583) (lf 101165136347158) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204363) (lf 3539321) (lf 909831583300042784) (lf 1204363)) (node (lf 1400875) (lf 837764094731173932) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 1130493675550572552) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718383) (lf 747672310840082440) (lf 17114718383) (lf 17114718383))) (node (node (lf 385035) (lf 1035927979182309430) (lf 891806191687614506) (lf 385035)) (node (lf 11879686289) (lf 8486403093894271664182) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 137998776336406) (lf 1745107) (lf 1745107)) (node (lf 136905708437688) (lf 6051225687487578062860) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 9150593969139103825978) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 1130514568285077542) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 828747003763834900) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 9150404799263056248856) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 1117004865827848268) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731273252903) (lf 16442523736) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 7453340372176197894166) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 819738704393715736) (lf 747687705076613156) (lf 11074084997)) (node (lf 24741897609229) (lf 918828888023990316) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263322349706) (lf 1130534357481406472) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 101164197216264) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1071965575314260038) (lf 1695919)) (node (lf 837769598262853778) (lf 9371900852629469298742) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 137999044706330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 891789696731185164) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768341) (lf 139647305891930) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325111) (lf 954873078205808712) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 134701583761450) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 9150485864056349065240) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 5682263782215928414216) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342681) (lf 84668301180954) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 819749699509993516) (lf 90166933520420) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1035922479141044268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 137998105378828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 8781541966586139164680) (lf 1859795) (lf 1859795))) (node (node (lf 96766755176584) (lf 109960223211592) (lf 891820484265033796) (lf 96766755176584)) (node (lf 101717107957911) (lf 9371981917422762115126) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 16442392608) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443547838) (lf 828755799320117260) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101165338640532) (lf 1117018059967332363) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819341497) (lf 9150593976835685220424) (lf 12819341497) (lf 12819341497)) (node (lf 1843420) (lf 16845832296) (lf 1843420) (lf 1843420)) (node (lf 3375413) (lf 101165002719252) (lf 3375413) (lf 3375413))) (node (node (lf 6778363941) (lf 1026904284635807768) (lf 6778363941) (lf 6778363941)) (node (lf 13490512067) (lf 126450951569498) (lf 13490512067) (lf 13490512067)) (node (lf 61030076801099) (lf 675614716802023432) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 765696604417376282) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 909817289648668704) (lf 548883)) (node (lf 2617548809) (lf 7379517379178834346028) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 1144039658134257764) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 828752500516749320) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 1144008872681259052) (lf 909818390100131878) (lf 1155085)) (node (lf 16040468655) (lf 7527109351664846848054) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1130488178931875862) (lf 16040845519) (lf 16040845519)) (node (lf 17114783927) (lf 7453151215494289850380) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704458261) (lf 112157300195339) (lf 122052770775128) (lf 5704458261)) (node (lf 136351858475160) (lf 8412670162993851039802) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810525) (lf 134701180977188) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 5682272796012252938260) (lf 3244301) (lf 3244301))) (node (node (lf 1279072873453092876) (lf 774702704831594520) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161600707) (lf 1144026463994593356) (lf 14161600707) (lf 14161600707)) (node (lf 130307497681061) (lf 138002265997386) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3391869) (lf 111056580591648) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9150422824656682041388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 134702523547656) (lf 58829979623499) (lf 58829979623499)) (node (lf 1949932) (lf 828755799051681800) (lf 1949932) (lf 1949932))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 909828291610361904) (lf 1187975)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1130534358420930582) (lf 1728659) (lf 1728659)) (node (lf 1007723) (lf 828747003226963980) (lf 1007723) (lf 1007723))) (node (node (lf 10256632915856673923078) (lf 123154362794074) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107373) (lf 9150620990736868098106) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 137999850209318) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 693635712381304852) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 8264979098121896673304) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 1026937269984641108) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214755541699262988326) (lf 134705073422430) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260753) (lf 909809594007109654) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221601413) (lf 918817896196046872) (lf 7453250307880231714852) (lf 13221601413)) (node (lf 59926403915789) (lf 918828889097732140) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1103466580496564236) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 7453340364479616499720) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 102261695397895) (lf 12348883024) (lf 2214731789)) (node (lf 169328146415636) (lf 100062672404534) (lf 169328146415636) (lf 169328146415636)) (node (lf 14161600663) (lf 1130534358689366042) (lf 14161600663) (lf 14161600663)) (node (lf 1810621) (lf 76972793528332) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233367) (lf 1035951068926492768) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819292335) (lf 954873079279550536) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018385) (lf 1130514568956166192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 828753600833699860) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 8265060162915189489688) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 1117009263874359380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 828743704423596040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 6493992588950267789338) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760533807327459983364) (lf 900814492802809900) (lf 828759099599880230) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 8412724198492798189612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1130488178797658132) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 74772696924168) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1008916277022687304) (lf 107758045757508) (lf 1812127763)) (node (lf 101717107859607) (lf 7527172404258653405242) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 16442523680) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 7453277316283856453644) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 126453166194790) (lf 1269787) (lf 1269787)) (node (lf 104466222612656) (lf 9150611991234194735176) (lf 104466222612656) (lf 104466222612656)) (node (lf 7181492323) (lf 138001460691006) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 891794097059708948) (lf 3506485) (lf 3506485))) (node (node (lf 125355869642914) (lf 8412724187497681911832) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503777987) (lf 139646433312858) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261609034) (lf 6125012661583527231496) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 7453277323980437848090) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 101166478606368) (lf 1138821)) (node (lf 7046750217) (lf 8264961094718503436332) (lf 7046750217) (lf 7046750217)) (node (lf 57730333810761) (lf 9372063008604333998182) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076833871) (lf 738665112659066888) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552868493) (lf 918834388870463542) (lf 91266445148198) (lf 112711552868493)) (node (lf 12819226791) (lf 8412553067204515938358) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 1130494776001740822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 666609717644263436) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 116557561413716) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909034) (lf 1026922976333479994) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761947) (lf 1130534359360454692) (lf 761947) (lf 761947)) (node (lf 3244303) (lf 7453160227091591118868) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 774702705905336344) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 9150593979034708475980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 16442392656) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227975) (lf 828755799991205910) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 6980042784) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 900814489514475564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 1130512367248523272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1933488) (lf 765686708812726280) (lf 1933488) (lf 1933488))) (node (node (lf 1302667) (lf 954865381221548043) (lf 909823888732012592) (lf 1302667)) (node (lf 3959873587) (lf 918834386655871030) (lf 3959873587) (lf 3959873587)) (node (lf 12544200349672429731860) (lf 1130494776270176282) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056379) (lf 693631313797922828) (lf 2056379) (lf 2056379))) (node (node (lf 100615985504407) (lf 126452897726554) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576148511) (lf 7822338331533634011208) (lf 34638576148511) (lf 34638576148511)) (node (lf 105785658228184424664121374) (lf 138001058709546) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 765693303332274196) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 9150422813661565763608) (lf 2214797329) (lf 2214797329)) (node (lf 125907840311491) (lf 1144030862041104468) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 138004682096744) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 738675003700281370) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 1008889888743620632) (lf 7453277329477995986980) (lf 73735)) (node (lf 11068532859376786243596) (lf 8265096202707324796972) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947140) (lf 1130496974353940492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007219) (lf 882780299124572168) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 1116994970222805003) (lf 891817186803892286) (lf 3288473609)) (node (lf 34638307680279) (lf 8486511180285328752694) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577519767) (lf 138000118136864) (lf 16577519767) (lf 16577519767)) (node (lf 69826975096895) (lf 7010501415318493364236) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 48929945329673) (lf 1117015860944044043) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325151) (lf 1026930672914874440) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 138001461477438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 765693306419363860) (lf 3440941) (lf 3440941))) (node (node (lf 15235113123) (lf 954846689926742040) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 1035951066443415642) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047274569) (lf 666607517547266056) (lf 7047274569) (lf 7047274569)) (node (lf 3244383) (lf 6494001596149522546714) (lf 3244383) (lf 3244383)))) (node (node (node (lf 900799099506311300) (lf 954857688331354156) (lf 855785095410728998) (lf 900799099506311300)) (node (lf 3288719399) (lf 9371954890327439704108) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1130494775867523092) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 999873891047030792) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 909835983359918150) (lf 10403094675)) (node (lf 105015642742935) (lf 8412616119798322495546) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 1130494776941264932) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326211) (lf 909828289194442764) (lf 3326211) (lf 3326211))) (node (node (lf 86871821664394) (lf 1144040758518464614) (lf 86871821664394) (lf 86871821664394)) (node (lf 12617973936) (lf 9371981927318366765128) (lf 12617973936) (lf 12617973936)) (node (lf 15504007363) (lf 1130534361105285182) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 81370840432660) (lf 3424567) (lf 3424567))) (node (node (lf 125355869642884) (lf 9371954879332323426328) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7305604282303086018568) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 101165405241370) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 909811792493494298) (lf 155653)) (node (lf 127005875298467) (lf 1035911484293300248) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 1117015860944126048) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 101164196823048) (lf 7315693613) (lf 7315693613))) (node (node (lf 221195) (lf 1026915282369413164) (lf 101166210547750) (lf 221195)) (node (lf 7449468971) (lf 1035922479409578028) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1130514567077117972) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 954875280517398604) (lf 1071965570348154950) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 918836584605384762) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 138001058660388) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 7453376395475658784780) (lf 3383707) (lf 3383707))) (node (node (lf 2214813709) (lf 139647305891946) (lf 2214813709) (lf 2214813709)) (node (lf 5570650179) (lf 8412670172889455689804) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 1130514570432561222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 828747003898052630) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3449251) (lf 111063023042592) (lf 1204359)) (node (lf 1333122667527847972) (lf 7379535393577343860780) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13490503876) (lf 1130488177992351752) (lf 13490503876) (lf 13490503876)) (node (lf 16040911055) (lf 7231871349203642138632) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401546) (lf 1026920777309929483) (lf 101166479114282) (lf 918828891648401546)) (node (lf 11879702701) (lf 900819987072614454) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1130512368188047382) (lf 6107603027) (lf 6107603027)) (node (lf 206716307046488) (lf 7453160222693544607756) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 954846693886673028) (lf 1035944469373550603) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 8412724206189379584058) (lf 102816351084699) (lf 102816351084699)) (node (lf 761941) (lf 138001058676774) (lf 761941) (lf 761941)) (node (lf 3227927) (lf 6125012668180596998164) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 819738701105381400) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 9371972922318135263308) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391796839) (lf 138004682096720) (lf 65428391796839) (lf 65428391796839)) (node (lf 3244363) (lf 909828289865531414) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 7010510435711887654948) (lf 4630814725)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 1130525561388253192) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007715) (lf 792708308187611144) (lf 1007715) (lf 1007715))) (node (node (lf 1695879) (lf 1008908580172857402) (lf 107764488208452) (lf 1695879)) (node (lf 12282388627) (lf 8486457137089800208438) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1130511268944838682) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056413) (lf 765688905285763084) (lf 2056413) (lf 2056413))) (node (node (lf 12282224791) (lf 136347495645195) (lf 12282224791) (lf 12282224791)) (node (lf 11732412989545260630046) (lf 918844282260521032) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321375) (lf 138000118448170) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 81369766297620) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 8412616101106624823320) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 9371954912317672259668) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846534) (lf 6493884492663606050824) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178841) (lf 891797393312579610) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1237127) (lf 83572212711448) (lf 101166076330020) (lf 1237127)) (node (lf 103915728511141) (lf 9371900847131911159852) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 137998105182220) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 891787498916200456) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 954873077803057159) (lf 104460584615998) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 9150611981338590085174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830006422) (lf 138002265882656) (lf 135254830006422) (lf 135254830006422)) (node (lf 140203773386943) (lf 828753600296828940) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094446217) (lf 1035953265466703883) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551833775) (lf 8412724213885960978504) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101313244) (lf 16845832280) (lf 15101313244) (lf 15101313244)) (node (lf 3211569) (lf 792714905257377812) (lf 3211569) (lf 3211569))) (node (node (lf 6778363941) (lf 9150539907251877609496) (lf 6778363941) (lf 6778363941)) (node (lf 12027736546106405347334) (lf 125351439925338) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084363) (lf 6272568599774962565128) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 828755800259641370) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 84669375381530) (lf 286731)) (node (lf 1035927981531652230) (lf 1143997876692402200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 9150621013826612281444) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941709) (lf 6125057697579801018376) (lf 1941709) (lf 1941709))) (node (node (lf 1269899) (lf 94567328989228) (lf 7453340380972290916390) (lf 1269899)) (node (lf 11879702699) (lf 1144008871808679980) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 134700107366420) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7010429357724455305228) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 111057654448202) (lf 1220629)) (node (lf 16711622839) (lf 9371864826031473524794) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1130514568150859812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260681) (lf 909804097522712588) (lf 3260681) (lf 3260681))) (node (node (lf 2214764557) (lf 7379472332187444281368) (lf 2214764557) (lf 2214764557)) (node (lf 14161584323) (lf 1008918473160212556) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 138001997692998) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244351) (lf 909809593067241494) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 3187075) (lf 104460584468512) (lf 1335435)) (node (lf 58827831877675) (lf 8264979109117012951084) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490503816) (lf 1130494775062216712) (lf 13490503816) (lf 13490503816)) (node (lf 140203773452495) (lf 8191102041038283653128) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 100064618692662) (lf 909820589123387434) (lf 647215)) (node (lf 1450157) (lf 900819988146356278) (lf 1450157) (lf 1450157)) (node (lf 14295916739) (lf 1130525562327777302) (lf 14295916739) (lf 14295916739)) (node (lf 16712106168) (lf 6125012663782550487052) (lf 16712106168) (lf 16712106168))) (node (node (lf 84022336846697872777953286) (lf 1117009263874179083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224218816401005428890) (lf 9371954898024021098554) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 137999850012710) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 7010456383720266088468) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 7527109335172172431384) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 1144026463994724428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 8255242328) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 855766399552307222) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 837753102903230488) (lf 8781397866791225835556) (lf 13221568645)) (node (lf 59926403964965) (lf 8265060173910305767468) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 1103463281961631756) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 101164197281800) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 1026922978950807610) (lf 111063023091786) (lf 7600842271574581133446)) (node (lf 3422855189) (lf 1008906378532306998) (lf 3422855189) (lf 3422855189)) (node (lf 1098999269653250196) (lf 137999044771866) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007229) (lf 909804095509102604) (lf 2007229) (lf 2007229))) (node (node (lf 13745439023113) (lf 1026943869403299936) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 8265096218100487585864) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 138000118644778) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 7453223277486374420500) (lf 3457321) (lf 3457321))) (node (node (lf 11476967587) (lf 9371846792941266337816) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9371972926716181774420) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 666607513789169672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359067) (lf 84669374922778) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1677860873) (lf 837764092583575559) (lf 828755801064947750) (lf 1677860873)) (node (lf 8707709976289488486564) (lf 94565114265644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464460) (lf 1130534357749841932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 909801896888844296) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 109960491647048) (lf 891820485338775620) (lf 1204243)) (node (lf 105015777091751) (lf 1116992771199942710) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 16845045792) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555359906676926) (lf 7453250294686092181516) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 828746454143238280) (lf 1117018061242564708) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819341489) (lf 9371954905720602493000) (lf 12819341489) (lf 12819341489)) (node (lf 1859683) (lf 1130512370872401982) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7453340371076686266388) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565667) (lf 83569997987864) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893181639) (lf 1117019159478976602) (lf 13893181639) (lf 13893181639)) (node (lf 61030076801067) (lf 8191029983444245594120) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 765696604954247194) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 765703198936973344) (lf 548899)) (node (lf 7046750245) (lf 7527091331768779194412) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745221) (lf 9372063007504822370404) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906480301) (lf 7010501413119470108680) (lf 15906480301) (lf 15906480301))) (node (node (lf 3020038157) (lf 837769595577647158) (lf 8191264187117543702566) (lf 3020038157)) (node (lf 11745452199) (lf 7822257256844736544822) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 137998775877654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023655) (lf 666609716033650700) (lf 2023655) (lf 2023655))) (node (node (lf 5704458261) (lf 112159515033676) (lf 130849266532440) (lf 5704458261)) (node (lf 1531963) (lf 954865382698156090) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 1130525563267301412) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 675621310113693716) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873855746060) (lf 8264916047727113371672) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 15235342531) (lf 8412724216084984234060) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 1130525565817438282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 7453223278585886048278) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3416479) (lf 999910174259494944) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 9371783753541599313964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 138001058430984) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973843120) (lf 7010528434717234380808) (lf 15973843120) (lf 15973843120))) (node (node (lf 1302673) (lf 900822189115768890) (lf 101166881767472) (lf 1302673)) (node (lf 450611) (lf 918834385582129206) (lf 450611) (lf 450611)) (node (lf 1744981) (lf 134700509429786) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 7010456379322219577356) (lf 1007707) (lf 1007707))) (node (node (lf 10256632915856606773254) (lf 123154631229530) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548461) (lf 1116994970223198266) (lf 1548461) (lf 1548461)) (node (lf 69825498701903) (lf 1103512761730449446) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375389) (lf 8781343814799604269076) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 8412553050711841521688) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 1035944469373599828) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118569510) (lf 138003608305758) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293521) (lf 909809595080851478) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074183301) (lf 954846693215076376) (lf 765702102512386084) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 9150503889449974857772) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928551710733) (lf 1130488178260787212) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056437) (lf 8781505937789120135176) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 102263641948218) (lf 12348883032) (lf 3288473613)) (node (lf 20669825044) (lf 1116992771199811638) (lf 20669825044) (lf 20669825044)) (node (lf 16577716423) (lf 134701180551200) (lf 16577716423) (lf 16577716423)) (node (lf 1126034063100707004) (lf 6125057699778824273932) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 48929945346057) (lf 123154362876000) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 9150539933640156676168) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 138000521101360) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 7453232284685629177876) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 8412634115505134338072) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 1144030862041235540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274597) (lf 7305577260705321746440) (lf 7047274597) (lf 7047274597)) (node (lf 3490139) (lf 828752501724708890) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110511187435657) (lf 918828887084204043) (lf 7453277330577507614758) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 8486511174787770613804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 137998641659924) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 74773770665992) (lf 2007269) (lf 2007269))) (node (node (lf 3422773267) (lf 1035937872303685643) (lf 107759119499332) (lf 3422773267)) (node (lf 135802102669479) (lf 7822320309438543102010) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 16845176864) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 792710506137124876) (lf 3252619) (lf 3252619))) (node (node (lf 6107127827) (lf 1117019159478976523) (lf 6107127827) (lf 6107127827)) (node (lf 12752224440) (lf 9371972920119112007752) (lf 12752224440) (lf 12752224440)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 909808493958610964) (lf 3522869) (lf 3522869))) (node (node (lf 1026915284114751620) (lf 8486511163792654336024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 1144050653250650202) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261609002) (lf 6272586614173472079880) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 855785094605422618) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 909820588183601184) (lf 1204357)) (node (lf 3288637449) (lf 8412535047308448284716) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852041) (lf 1144050653250650218) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324303) (lf 6272640657369000624136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 954863185889493046) (lf 7453277332776530870314) (lf 112711552835717)) (node (lf 16040452263) (lf 837769593363054646) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1130496975025029142) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528440295513) (lf 8781316788803793485836) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117108257235077) (lf 1008922874092453972) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 1035930175722438714) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 1130496976098770982) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 675621313871790100) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 9150359763266782461976) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 9371954907919625748556) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 134705073340496) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 7453250300183650320406) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 130849266532384) (lf 2483101701)) (node (lf 783720904639398026) (lf 8265042159511796252716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385855918090) (lf 1130514566271811592) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007735) (lf 8191120055436793167880) (lf 1007735) (lf 1007735))) (node (node (lf 1433739) (lf 954865384912748602) (lf 909831590682116158) (lf 1433739)) (node (lf 3959840803) (lf 9150503894947532996662) (lf 3959840803) (lf 3959840803)) (node (lf 12544200348022960848916) (lf 1130496975293464602) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007725) (lf 693631314334793740) (lf 1007725) (lf 1007725))) (node (node (lf 10671562903) (lf 126450683035659) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705591) (lf 918844281186779208) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668928030) (lf 1130507971483648042) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 101165002129428) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 9371783742546483036184) (lf 6509830169) (lf 6509830169)) (node (lf 125908377182403) (lf 8412724220483030745172) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 5460866824533992112136) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 747682203089240090) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 1026904287253135384) (lf 792723700276658212) (lf 188423)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 138001058463756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056439) (lf 882780299661443080) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 1116994971498381370) (lf 909831583702794302) (lf 5435957257)) (node (lf 34638307581975) (lf 1008906379203444790) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104774) (lf 138000520839200) (lf 135254830104774) (lf 135254830104774)) (node (lf 69826438225983) (lf 7453223273088327909388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233353) (lf 1117015862219309152) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911309487) (lf 1035937872303833160) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517664) (lf 138001998348358) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 8191120062033862934548) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 8265096191712208519192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 123152416637018) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 666607518621007880) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 828753601236353050) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900803497552822404) (lf 94567328858156) (lf 882806693175001126) (lf 900803497552822404)) (node (lf 4228259887) (lf 8486529189186280128556) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130496974890811412) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 5534689831825006821388) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1117002668079775816) (lf 8781560015069509140550) (lf 12013707411)) (node (lf 135801968320663) (lf 8486403096093294919738) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210304249880) (lf 1103475378200330276) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3350935) (lf 101164465651724) (lf 3350935) (lf 3350935))) (node (node (lf 102265185853578) (lf 136347495776267) (lf 102265185853578) (lf 102265185853578)) (node (lf 1597507) (lf 1117002666804592712) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130512371275055172) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 81370840498196) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 8486529178191163850776) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 9371972933313251541088) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 7453178234893030866952) (lf 7315742821) (lf 7315742821)) (node (lf 3539303) (lf 101165405372442) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 909811793030365210) (lf 286725)) (node (lf 819750800901554310) (lf 9150620972045170425880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 1144037459111002208) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 891787497707929608) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 1035922479140667403) (lf 999900283486847014) (lf 352267)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 137998642053140) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 6272559594774731063308) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 112159514902604) (lf 111056580640842) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8265060181606887161914) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 1130507971080994852) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 891789699013197836) (lf 3178761) (lf 3178761))) (node (node (lf 6241394715) (lf 1144050653250650123) (lf 6241394715) (lf 6241394715)) (node (lf 6644392003) (lf 954875278302806092) (lf 6644392003) (lf 6644392003)) (node (lf 59930162274341) (lf 138001997496390) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 7453178242589612261398) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3473785) (lf 12348751904) (lf 1335431)) (node (lf 1333122666856742920) (lf 7527109346167288709164) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 110514207752328) (lf 137997836353544) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 1026920779927552054) (lf 7453340383171314171946) (lf 918828891447050372)) (node (lf 11879702701) (lf 8265042165009354391606) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 1130514567211335702) (lf 6107586627) (lf 6107586627)) (node (lf 16712122612) (lf 675616916899020812) (lf 16712122612) (lf 16712122612))) (node (node (lf 116558232961156) (lf 116555346771979) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 8486511182484352008250) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761933) (lf 1130507971215212582) (lf 761933) (lf 761933)) (node (lf 3277079) (lf 6272586620770541846548) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 8264961083723387158552) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1035940071595622476) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 134705073340504) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 101165136805910) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 7453232293481722200100) (lf 9463472261)) (node (lf 26941055131685) (lf 9371846803936382615596) (lf 26941055131685) (lf 26941055131685)) (node (lf 113263389532298) (lf 134699302060040) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007699) (lf 891813890416492552) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 1008908580441292858) (lf 108863999836230) (lf 1433759)) (node (lf 12550824099) (lf 954863183674900534) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364884) (lf 1130512368456482842) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056381) (lf 101164465258508) (lf 2056381) (lf 2056381))) (node (node (lf 6715326495144419672198) (lf 136348770959450) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732696719070832476190) (lf 9150503904843137646664) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862863) (lf 138000118513706) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 81370840039444) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 8486403077401597247512) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 8486529211176512684116) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 7453115184498247565320) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227993) (lf 909811792090497050) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1368199) (lf 1116976278524854283) (lf 101166076461092) (lf 1368199)) (node (lf 97318390243469) (lf 1008900880974168108) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464516) (lf 1130525561656688652) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 8191246156226359771144) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 954873081225707592) (lf 104460584681534) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 9371972910223507357750) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568218308758) (lf 16442327072) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1148555360443678942) (lf 7453232280287582666764) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 828746454143238280) (lf 125351439925259) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551833759) (lf 8486511190180933402696) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101313244) (lf 138003608961118) (lf 15101313244) (lf 15101313244)) (node (lf 3244337) (lf 909828289731313684) (lf 3244337) (lf 3244337))) (node (node (lf 303109) (lf 9371900836136794882072) (lf 303109) (lf 303109)) (node (lf 12027736546106338197510) (lf 1117018059967332442) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030211084331) (lf 828744803935240200) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 7010528444612839030810) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 765702099425329184) (lf 548875)) (node (lf 8486322024707295297670) (lf 9372062965723380514840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 9371981942711529554020) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941677) (lf 6272631650169745866760) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 7453376409769309945894) (lf 1400971)) (node (lf 11879702695) (lf 9372062976718496792620) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 137998642249748) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 7231790286609372577804) (lf 17114783975) (lf 17114783975))) (node (node (lf 172051) (lf 1035940071326973963) (lf 6980042832) (lf 172051)) (node (lf 136901614297241) (lf 954865381624414266) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357895706) (lf 134701180911652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 8781559983183671934988) (lf 3326217) (lf 3326217))) (node (node (lf 1279072873855795220) (lf 7527046284777389129752) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 15235326147) (lf 1026932871938129996) (lf 15235326147) (lf 15235326147)) (node (lf 13134568224772871192612) (lf 1130534361642156102) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277119) (lf 82469277925398) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3219847) (lf 108858631045152) (lf 1597579)) (node (lf 58827831894059) (lf 8412553061706957799468) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490487432) (lf 1130496974085505032) (lf 13490487432) (lf 13490487432)) (node (lf 1144045712428351662) (lf 747672311913824264) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 909820590197129258) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 9150485880549023481910) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 134700241584150) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 6272586616372495335436) (lf 2056315) (lf 2056315))) (node (node (lf 10256524826167014998022) (lf 1117009265149542484) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9224227823600260169882) (lf 1026922976736215098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135106764) (lf 1130525563401519142) (lf 123160135106764) (lf 123160135106764)) (node (lf 3244315) (lf 7453178241490100633620) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 7822257240352062128152) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 9372062994310682837068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 16845176920) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 891795196571336726) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 900803497418096664) (lf 828755800930730020) (lf 10000375941)) (node (lf 59926403964941) (lf 8412634126500250615852) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 1130484879725854732) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 101164197412872) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1035930175722176523) (lf 111063023157322) (lf 1187857)) (node (lf 20669939748) (lf 1026920777310224438) (lf 20669939748) (lf 20669939748)) (node (lf 14967005383) (lf 1130525562596212762) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 76971182915596) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346069) (lf 1035951068658057312) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325087) (lf 8412670170690432434248) (lf 12819325087) (lf 12819325087)) (node (lf 1144037465621381278) (lf 1130534359763107882) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522857) (lf 738671708655091732) (lf 3522857) (lf 3522857))) (node (node (lf 12013838499) (lf 7822338305145354944536) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 9150621005030519259220) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 6124985639985762959368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 6125057707475405668378) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899086345) (lf 837764092583575563) (lf 7453250308979743342630) (lf 4899086345)) (node (lf 8707655931444491223180) (lf 1116987273641672748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1130485979774369812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 8191264170624869285896) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 909834882237677636) (lf 1543675923)) (node (lf 105015777091735) (lf 1144014369366818870) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 134705073340448) (lf 66526426865737) (lf 66526426865737)) (node (lf 9408965512754617893054) (lf 765688908372852748) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101165338640520) (lf 1144039658134208523) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819308721) (lf 8486529204579442917448) (lf 12819308721) (lf 12819308721)) (node (lf 6913040483) (lf 1130514569895690302) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 855765300040679444) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565637) (lf 1116976278525394968) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 1144040757645852762) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 693629111553441800) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 8191120065332397817882) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 101166210138144) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 7822239236948668891180) (lf 3288653833) (lf 3288653833)) (node (lf 48933166948361) (lf 1117019159479009382) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 7305649318299359805448) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 900819990092513334) (lf 909818391173873702) (lf 5167751181)) (node (lf 12819226795) (lf 837769592289312822) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1103472078725873686) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 666609716570521612) (lf 16577781943) (lf 16577781943))) (node (node (lf 172037) (lf 1117004865827602443) (lf 172037) (lf 172037)) (node (lf 34638576050203) (lf 9150539925943575281722) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869909) (lf 134701181108260) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 6051207677487115059220) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 8412490000317058220056) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8486511192379956658252) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 138002266128458) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 111057654333472) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 7527172396562072010796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 1130507969201946632) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973843120) (lf 7305676339897124077576) (lf 15973843120) (lf 15973843120))) (node (node (lf 1433745) (lf 900822189384204346) (lf 7453340386469849055280) (lf 1433745)) (node (lf 483379) (lf 8265060179407863906358) (lf 483379) (lf 483379)) (node (lf 48933972254741) (lf 137999044313114) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 7305604284502109274124) (lf 1007675) (lf 1007675))) (node (node (lf 100615582834835) (lf 125351037190155) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 1144016568390074426) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1130534359494672422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 738671705165398036) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 8486340027006813945880) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 116555346821204) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 1130534363252768862) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 82470352060438) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 83572212580376) (lf 828759099465662500) (lf 13221666949)) (node (lf 11068532859376786292748) (lf 9371864818334892130348) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388872717) (lf 137998104789004) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 7305793433487435923464) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 102261695397899) (lf 122058139566174) (lf 5435957261)) (node (lf 1499191) (lf 1144014369366687798) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 137999715434528) (lf 14966907031) (lf 14966907031)) (node (lf 2089087) (lf 6272631652368769122316) (lf 2089087) (lf 2089087))) (node (node (lf 18143619751945) (lf 123154631311456) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114325175) (lf 9371900862525073948744) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 1130525564072607792) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 747678908983590932) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 8486421091800106762264) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 9372062998708729348180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 7453151213295266594824) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 7453223280784909303834) (lf 3539291) (lf 3539291)))) (node (node (node (lf 684626317392527492) (lf 918828891312324652) (lf 792724799788285990) (lf 684626317392527492)) (node (lf 1433647) (lf 1008900881645305900) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1103472078591655956) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 1071931485487497224) (lf 2007253) (lf 2007253))) (node (node (lf 5570256915) (lf 1035937874786959432) (lf 107759119564868) (lf 5570256915)) (node (lf 105015642841255) (lf 900822186095870010) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 138004682096672) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 855785093665898508) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 1117019160754192486) (lf 6107389979) (lf 6107389979)) (node (lf 12752224432) (lf 1035937872572366920) (lf 12752224432) (lf 12752224432)) (node (lf 15369789635) (lf 134702925938750) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 8191264177221939052564) (lf 3359031) (lf 3359031))) (node (node (lf 125355399856260) (lf 1008889886529028120) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 8486529217773582450784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261412394) (lf 6493947543058389352456) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359079) (lf 909828290133966874) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 909823886718533664) (lf 1335429)) (node (lf 7046832165) (lf 819749697295401004) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503516619794991923246) (lf 6494001586253917896712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774698310208405636) (lf 100064886997046) (lf 792726998811541546) (lf 774698310208405636)) (node (lf 16040583343) (lf 9150422830154240180278) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 1130500273559961622) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264484952) (lf 5682272791614206427148) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 83572884127876) (lf 1026937272333533268) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957843482) (lf 102261695660090) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 1130500274633703462) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 675621314945531924) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 6863008534118911098904) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150531) (lf 8486529206778466173004) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 138003608223824) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 765694407004733462) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 6272640672762163413028) (lf 4630585349)) (node (lf 837765199746654346) (lf 8412616112101741101100) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291233317385788735498) (lf 137997836746760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 828759097586614280) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 102263641817146) (lf 104465953390654) (lf 1695883)) (node (lf 3959840787) (lf 954863182601158710) (lf 3959840787) (lf 3959840787)) (node (lf 12544200349672429617172) (lf 1130500273828397082) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 893021) (lf 693631315408535564) (lf 893021) (lf 893021))) (node (node (lf 12282175639) (lf 126453166162010) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705583) (lf 8265060189303468556360) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382577569822) (lf 1130511270018580522) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178785) (lf 855765297221861396) (lf 3178785) (lf 3178785))) (node (node (lf 6509830161) (lf 7527172385566955733016) (lf 6509830161) (lf 6509830161)) (node (lf 117111747322053) (lf 8486511196778003169364) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 5682227753418909384712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 765696601867157530) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 1035911484024225803) (lf 792723701350400036) (lf 319495)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 1130507969470382092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 882780300735184904) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 918844280247222279) (lf 909831584239665214) (lf 3288604689)) (node (lf 65425170161703) (lf 9150593966940080570422) (lf 65425170161703) (lf 65425170161703)) (node (lf 122059885166742) (lf 16845832224) (lf 122059885166742) (lf 122059885166742)) (node (lf 14093884496544902529118) (lf 738667310608580620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84122774184073) (lf 1144037459715145824) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309471) (lf 109958277054536) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600452128) (lf 138002266783818) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506477) (lf 765693307493105684) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 8412670144302153367576) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 1117015860944044122) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121032805) (lf 5682272789415183171592) (lf 8121032805) (lf 8121032805)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803498022609030) (lf 1008900883591462956) (lf 891813892429758502) (lf 900803498022609030)) (node (lf 7449485359) (lf 1026915280154820652) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 134702523645972) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1144024265575612488) (lf 108857557385286) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 900822187169611834) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601361141784) (lf 1130496975964553252) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3449251) (lf 101164465717260) (lf 3449251) (lf 3449251))) (node (node (lf 102264984453258) (lf 136348770959466) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 1144024264971468872) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 138001863278660) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 693636808134836246) (lf 3359035) (lf 3359035))) (node (node (lf 3691372583) (lf 1026904285038542872) (lf 3691372583) (lf 3691372583)) (node (lf 57729259987013) (lf 1035951066711900256) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 693629116385280008) (lf 7315742797) (lf 7315742797)) (node (lf 3359083) (lf 1071957876719599642) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 8191264180520473935898) (lf 548869)) (node (lf 1035923583015338118) (lf 9371981900930087698456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 9372063005305799114848) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429720636300764741676) (lf 909801896485847048) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 614411) (lf 1035922481624170540) (lf 101166210678822) (lf 614411)) (node (lf 7449468967) (lf 9371981911925203976236) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 137998642118676) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 6493920523659648335884) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1008918475777507404) (lf 111057654382666) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 918836585679126586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1130511269615927332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 909804095912099852) (lf 3211529) (lf 3211529))) (node (node (lf 1812111373) (lf 1144050654123114616) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422340206660) (lf 1130525565549002822) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522875) (lf 693636812966674454) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3506553) (lf 12348882976) (lf 1597575)) (node (lf 1333122667527847944) (lf 7822257251347178405932) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 110514207752328) (lf 1103472077786349576) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718415) (lf 7453232278088559411208) (lf 17114718415) (lf 17114718415))) (node (node (lf 385041) (lf 1035927976698888203) (lf 882798991359115306) (lf 385041)) (node (lf 1450159) (lf 8412616117599299239990) (lf 1450159) (lf 1450159)) (node (lf 6107586579) (lf 137998776270870) (lf 6107586579) (lf 6107586579)) (node (lf 136905708437688) (lf 693631310576697356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558434312324) (lf 116557561544788) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227824150620029082) (lf 1008908578226700346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 6493947549655459119124) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 819738702179123224) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 9150621000632472748108) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 138003608223832) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 101165136936982) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 116557561364487) (lf 747687704002871332) (lf 10000343173)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 112163810721930) (lf 137997836943368) (lf 112163810721930) (lf 112163810721930)) (node (lf 1007667) (lf 909828288926007304) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 1026922976333217799) (lf 108864000032838) (lf 1695903)) (node (lf 12550824083) (lf 9150539923744552026166) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 1130514567479771162) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007277) (lf 855760899175350284) (lf 2007277) (lf 2007277))) (node (node (lf 1253401) (lf 139647037456474) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 9371864833728054919240) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862815) (lf 1130525563669954602) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 1071938082556870676) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 900803495471939608) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1026937270387376212) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 5534689829625983565832) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277145) (lf 84667764310042) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 1116976279800709144) (lf 909817291662245924) (lf 1630343)) (node (lf 103915728511117) (lf 1026915279752085548) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 134699570495500) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 891787499989942280) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 954873077803057163) (lf 891820483728162884) (lf 11879456905)) (node (lf 101717107957927) (lf 9150620988537844842550) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 16844980256) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678910) (lf 747674510937079820) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84122707067016) (lf 125353654567012) (lf 84122707067016) (lf 84122707067016)) (node (lf 9371806279240076607646) (lf 1008916274808094792) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843422) (lf 16443179112) (lf 1843422) (lf 1843422)) (node (lf 3309873) (lf 101165002588180) (lf 3309873) (lf 3309873))) (node (node (lf 827429) (lf 1008889885857890328) (lf 827429) (lf 827429)) (node (lf 113812943986883) (lf 1144039658134208602) (lf 113812943986883) (lf 113812943986883)) (node (lf 59930564976683) (lf 7453160220494521352200) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 7453250302382673575962) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 101166075904032) (lf 286739)) (node (lf 3288653861) (lf 6863008545114027376684) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874309) (lf 1117018059967381604) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 6493992579054663139336) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 909818389563260966) (lf 1663115)) (node (lf 12819243183) (lf 7379535399074901999670) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1130534358286712852) (lf 16040714439) (lf 16040714439)) (node (lf 2089207) (lf 7305577262904345001996) (lf 2089207) (lf 2089207))) (node (node (lf 204821) (lf 1035940073810214988) (lf 130849266532432) (lf 204821)) (node (lf 16711622809) (lf 8265096210403906191418) (lf 16711622809) (lf 16711622809)) (node (lf 104576584816600607743361050) (lf 137999715794980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 76972793987084) (lf 3178765) (lf 3178765))) (node (node (lf 1279072873855795212) (lf 7822194189957278826520) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 13624729795) (lf 1117004865827717196) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422339960868) (lf 138002265931850) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3350935) (lf 82470351667222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3375485) (lf 111056043720736) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 837764095804915756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 8781397851398063046664) (lf 16040960177) (lf 16040960177))) (node (node (lf 1187979) (lf 1116992771199516683) (lf 93465468403754) (lf 1187979)) (node (lf 1450129) (lf 9371846809433940754486) (lf 1450129) (lf 1450129)) (node (lf 1728707) (lf 137998776467478) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 6493947545257412608012) (lf 1040507) (lf 1040507))) (node (node (lf 10256632912558071889926) (lf 1144030862913814612) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548475) (lf 9150611983537613340730) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 134701315325990) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 693635711844433940) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 837753099614896152) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 1008922871206723668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 138004682096728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 909809593470238742) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 900803497686532120) (lf 7010528450110397169700) (lf 11074117765)) (node (lf 26941055082509) (lf 8486421102795223040044) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1130485979237498892) (lf 44535388921869) (lf 44535388921869)) (node (lf 13651140118577370775602) (lf 1071957875511640072) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1140957193) (lf 1035930178205564986) (lf 111063023288394) (lf 1140957193)) (node (lf 20669939732) (lf 1035927976699183158) (lf 20669939732) (lf 20669939732)) (node (lf 14967005335) (lf 137999044902938) (lf 14967005335) (lf 14967005335)) (node (lf 1941693) (lf 76971719786508) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 1035951066443415563) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325179) (lf 8486457146985404858440) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1130507971886301232) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 6494001592850987663380) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 918817892907712536) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 9371981933915436531796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 6493920521460625080328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 6272631660065350516762) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4899151881) (lf 837764098019508268) (lf 765703203097755686) (lf 4899151881)) (node (lf 8707709976289488486540) (lf 1144008871808548908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097415308) (lf 1103466581033435156) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224480056518695862450) (lf 909801898499457032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 1008916274136809483) (lf 909834882774548548) (lf 1812111379)) (node (lf 135802505339063) (lf 9372062982216054931510) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972287513) (lf 138003608223776) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 8191120057635816423436) (lf 3187075) (lf 3187075))) (node (node (lf 101165338624136) (lf 126450951569419) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685090993) (lf 1026930673317609544) (lf 12685090993) (lf 12685090993)) (node (lf 7181475939) (lf 138001460625470) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 891794095985967124) (lf 3473717) (lf 3473717))) (node (node (lf 94569074278532) (lf 1143997876692271128) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503794375) (lf 136347495776346) (lf 15503794375) (lf 15503794375)) (node (lf 58830516477995) (lf 6051225685288554807304) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 765696606027989018) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 909818389160312864) (lf 1106053)) (node (lf 7046832167) (lf 819749696221659180) (lf 7046832167) (lf 7046832167)) (node (lf 57729259970569) (lf 1144040757645885542) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 738665111585325064) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 900819990360948790) (lf 8781559997477323096102) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 8264979114614571089974) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 1130493676490096662) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 8191020978444014092300) (lf 2023607) (lf 2023607))) (node (node (lf 696341) (lf 1117004867103031372) (lf 696341) (lf 696341)) (node (lf 32439015923739) (lf 1008908577555562554) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 137999715991588) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 828744804740546580) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 8486276976612030644248) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1008918473831350348) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 1130534361910591562) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211591) (lf 7453232285785140805654) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3473789) (lf 6979977248) (lf 872488965)) (node (lf 102815948431523) (lf 7822320301741961707564) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 1130511267736879112) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1949872) (lf 7453250292487068925960) (lf 1949872) (lf 1949872))) (node (node (lf 1695889) (lf 918836587893719098) (lf 891809490222497840) (lf 1695889)) (node (lf 417811) (lf 8412634131997808754742) (lf 417811) (lf 417811)) (node (lf 12544200349672429731908) (lf 1130493676758532122) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2089211) (lf 7453178237092054122508) (lf 2089211) (lf 2089211))) (node (node (lf 10268893331) (lf 125353654517850) (lf 10268893331) (lf 10268893331)) (node (lf 34638576148527) (lf 9372062984415078187066) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 1130500274902138922) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 747678904554356756) (lf 3440925) (lf 3440925))) (node (node (lf 999903581552459926) (lf 837753100688637976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289283) (lf 1117009263874228308) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 134706147213416) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 82470352125974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 1008889888475185176) (lf 7010555471708161441828) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 954857685043019820) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 1130494775330652172) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 102263910383674) (lf 130854232637544) (lf 2214731785)) (node (lf 34638307680295) (lf 8412724203990356328502) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716375) (lf 137999849668640) (lf 16577716375) (lf 16577716375)) (node (lf 69826975227999) (lf 828752500785184780) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 48930482233365) (lf 1117015861950873696) (lf 48930482233365) (lf 48930482233365)) (node (lf 17114325167) (lf 1008916274136957000) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 138000521297968) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 7453250299084138692628) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 9150503878454858579992) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1026943867054456922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032807) (lf 666607517010395144) (lf 8121032807) (lf 8121032807)) (node (lf 3211615) (lf 6272640667264605274138) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7379382255801213173892) (lf 954857684640038919) (lf 792724800862027814) (lf 7379382255801213173892)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1103473178103300116) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 74773770731528) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 109960491778120) (lf 1071964470836396100) (lf 10134659219)) (node (lf 100617327796375) (lf 8265042167208377647162) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 1103473179177041956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 882806691430170636) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1144040757645852683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12752191664) (lf 9150620998433449492552) (lf 12752191664) (lf 12752191664)) (node (lf 15369789603) (lf 138001460822078) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 909808495569223700) (lf 3408183) (lf 3408183))) (node (node (lf 1026915284114751620) (lf 9150593950447406153752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1026943867457142880) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 828747002958528520) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424615) (lf 101165405175834) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 96764002959392) (lf 1597573)) (node (lf 7046733833) (lf 9150404810258172526636) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 1103463281693196296) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584176538181550126) (lf 828753600028393480) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918813498284261508) (lf 1008906381149601846) (lf 909828291207708714) (lf 918813498284261508)) (node (lf 1450033) (lf 7527172402059630149686) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 138001058545686) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161192) (lf 6051207673089068548108) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954846693886673028) (lf 1026937269984591883) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 1116994970223067194) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 794717) (lf 134702523793446) (lf 794717) (lf 794717)) (node (lf 3326223) (lf 693635708623208468) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 7379517368183718068248) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 1026932872340865100) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820014244) (lf 16442523728) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342663) (lf 7453277321781414592534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 6494001601647080685604) (lf 2483134469)) (node (lf 837764100167843978) (lf 8486403088396713525292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113813212455107) (lf 134699301928968) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 7453277314084833198088) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 102260621656075) (lf 104465953521726) (lf 1302663)) (node (lf 12550856883) (lf 8265096208204882935862) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 138001058578458) (lf 117112149942421) (lf 117112149942421)) (node (lf 208915397443676) (lf 738667307118886924) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10671546515) (lf 7114276875) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 8412634141893413404744) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321423) (lf 1130512369530224682) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 909808493555613716) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884619280) (lf 7822320290746845429784) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840344261) (lf 1008922871877861460) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 630578716770140168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 101165404782618) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 83569997447175) (lf 882806693040783396) (lf 581639)) (node (lf 95119232770189) (lf 954857686116761644) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 1130512367516958732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023635) (lf 7453376393276635529224) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 918844280247222283) (lf 8191264200311683235902) (lf 5436088337)) (node (lf 65425170161687) (lf 8486529194683838267446) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254830104726) (lf 138001460477984) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544902529086) (lf 738667311682322444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462613) (lf 1144037459110920203) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866551) (lf 1117002666804461640) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944727638820388896) (lf 16845832272) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 7453277320681902964756) (lf 3522861) (lf 3522861))) (node (node (lf 303139) (lf 8486457120597125791768) (lf 303139) (lf 303139)) (node (lf 12027628456416746422278) (lf 1144037459110920282) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047258185) (lf 675614713043927048) (lf 7047258185) (lf 7047258185)) (node (lf 3342687) (lf 747682207518474266) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138699) (lf 1008900883859898412) (lf 909828290939273254) (lf 1138699)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1130507970007253012) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 666609712812425228) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1144024264971190283) (lf 108858631127110) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 9150485882748046737466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987383320) (lf 1130500274499485732) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3514795) (lf 101164465848332) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 139647037456490) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 9372062992111659581512) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130525565414785092) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 6051225692985136201750) (lf 3391803) (lf 3391803))) (node (node (lf 6912663591) (lf 9150611964845915668504) (lf 6912663591) (lf 6912663591)) (node (lf 40136939708425) (lf 9150621011627589025888) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 765686706262507528) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 7453340374375221149722) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p37705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1611891ffa3fe1d42961c5690a991f3641987cca5834b0496286ad25861dda962c2b90d021ab41718129257e46b442092c390661dfc94c52b38d724aca960c2b90d5a0c6c3be883f0ed2194c33186b70d820b340ee81e70b32304295fc52f257b196c33284dea57748d43a852b98c2a18ca410c82310414ade38e80aca56b33048f38ca0a56706b40bd52b1a3ce32fa3dcc8330f714abe15a82cea55b1b141ba52ab889235b2954c2411a754a9e1b68cbea54b0ad416652a39ada11fc6bc52a1835a0d9a8f3c1ab23cd4a7e045929d8d724a6e07c817ca5330ae419d831a907b20fc41e91b6a52f0ad418d877d107e207434f5295997617b46635293a27a308a948c4910a99499e240847d24cd4a3e2df84e4a51b1adc35c81b105da0d9a945c0e3244d47f607c91fca51307240f751e3816602e48f15275a4ea4a24626818118a54a260c5818318e14a1e14f92858d8218e2941c06303620bb40a25265856a499292cd2591922065c6495281825603c40768c70a4ff08c4905c0ad24161d3a93ec8290d3d49ee0718074a4f335048ba8d3ea4ef206c3a2527598aa31cc0c38cb4a4e7058403a5271830231ea937c7410e13206c384526d987645d461c526b85aa1d9a934c05b0259499e69491751a4d1d9e02d8766a4cb0b348d3831aa4c720fc3be5261a2ea361292fc0dd01b2309292ec2cd24b746d434f52598332067c65a52579a5216ac6c151359972331c2d5917519891c0e32786bf226a204a370c7030dc1495638191b6a3eb193c8fa87e8a4a720b43a752518e2a20ac387524f80a20282913c089244d493623f84831b051bee3cf80ad0df61c7a925c7190159492605683e10e32491e40d8798a48b16ac921c38107c949062d583e0a47f00bc12051e78116479a91ed1751b0d48ee3608634a473011c03a523783063362919d233015948c691880aca46b206c39152338e46206c38c52318e36457c0954767815a1c64379c6f30e4604ca37bc6f70ecd48be0cf81a3195548b60418085197548ae04491e2a45320ac3905227808a0272901c05b240548960a38074a3cb02b48f28704a4470a64910c06505d6081290fc80b0e5d341e6838c2907fe342290ec19f0255486e14c83028ddf1bbc390812ca433018403a5217905a1caa90ac2732427072c120521190561e52907c47500be068c906c0ad0e321bcc3cc83dea41720b438b51d58d8a4752904c0ad240f479439e4c8f991e060c0448c6aa40b1b1435c86b706ce0a3c1bc51dd8cce196c031806506064772901c0f1240302b438c91ff8de61c8c09651fd835a47328fdc04f013947e60b18074a3ef1c844158704a3eb20fc40951f38d7207e604681f8a2ab023c8aa51f18dee1d228f7d17509c947b602280748fff20cc3ff51e78d72479a0fcc295047907c60f8801d03f147ae35c91e9811605ea8f3c0ff02fd47964158714991f06040c18c8f18d6478e026809ca3c3120423e91df9b1a45d46cb51dd8d721adc05f80c106cd476e05980b506cd4766032829923af0724102407b80c201ea8eac0e706f1474e36086630ca60124025859ca3a3007c8e7c03303dd1c0e41e8703105f20bc35f51cd8d72472e045817ea3931b0431851218cf244828e3c6210dcd471634b8309027a0b04180477b8cea0ef429584c28e031c043bd51c384260b828d3d1a70ef947060e981d50cdd46fe25c91bd8f7e1a8437fc6ff104d469628f91a4a37704f418151b982ea06328dbc679235546d640f91b390661daa8d8c6970d4946be8ab8034a35b1a043704775907e1dd23f0c7b910661f828d5c6af0dc146a641e91a7907e1da28acc2cf0edb1afc8ac876ca34b06ec2ad4817902e193a8d1c7370f77208c3dd51a180a607ca8cfc36d0c6d46763e987e70f091ede3db87cb907e1f2a352c6710d491bf637e877905c5466e285864f0f9e208c40b51998d720c9c19482c50475465e39b919590461db28c9c37523230abc15380caa31f00bc018857ca31b076414b823aa3170a5411c5189852608ea8c3c52b0c1e0f1c23251858ab21f8e41088230fc5460e33985970d9a130a8c0c01b00620f428bfc1cd039645aa8bec32722d602340e58295047545ee26a84cd021145e6030917781ce01d2220c38f088145d60478487071e11228b9c0f7023945c65c385dd170545be8b78e710806398a8b7ce671ce6101c730516d823a00bc0fa432b8d720cc4195516b8d720caa8b4c6b722cf0ccc3694e6788321004733516580ce1a4c1fa5163825a45863cd915f90161c928aec0bd018600d28adc6bf0fda45664118834a2af07340e7866ea2ab122422446898d121a928a9c6310c720a448a8c4910195453e294846aa29b197433484dea29711cc24d51498a5211ba355c6710d55451e35b86b91669451603080e700f1450e3ca914190561eaa220c08f090e1102271c65b09bd1376271865f09b944fe3618568a27b30ec2838c42a27719f427b86a0a273145c35984310bfa44de28486bf0f9644d641f882ea2670a5c11e51318d6617f421885f4a25f1a7c2c4912d903e1fae41987eaa2571afc3ad8811106d44a633286570c26449e29486d2a24b1acc28b84310a1d448e289850aa2431a7c36f911f903a447641f883ca237041c0bc51198cd2197c2e485c30536081288bc5e109e61a8a88ac67d0d4112b625584ad0069) (ReplayFast.packedGroup 6 0x479c66d4cff889200c40be4cdb843e32ba30cd1e701721ae430c8cdb25ca4b9c6274cdb835a4ab230cc06925da186406b925f19b5186697692e902e205940d78195018e031402c82150422336c67f861910164be297ac48523c14bb6062821104324bb4974817102ca06bc0ca80c700b24bd430c880b25f233ca97dcce322ea338297cc725032a4bde02c814f02614bd668b92f3a59e352a978c80b0f194bbe66c92cf19a94bb606b8cf2a59b065405c80590d72053c966812aa5d306b497482db25d708646bb5207815a481c0df52e9835a1b141ba91e725ca313c05c86b925cf05f48f38c9301f2062c63652e5a3ce08443b58c96a53b11f42408ca522ea328a643cc87048131fe0d68cdf029e065402c929d18fe03b4096529d81724a7264ecd4f05b6327230cc27f038e021435b871b0e8e02b410085a10c3218b48f08db4a5431adc35c828f254133fe35c8cff1a6e484e0469212a5c70a4431652cf83964b3a3c9c81b0f254b8607b9282a5bf1e3c3cf52dd81121ae412e823ca4a3494405652db839607ba96cc71701594506056849d22821c5296bc2910c614b5606b8cd6a5a702343be52d183061dac62d52cf8d72023412d823ea2ef052c8bb5223855609ba455c1c92445138e45584e2a597335c95fc18318ad4a6e0c18c4e8e231c24388528f81e204aa8fec0651995321e017817c97c32f842188b9c98e702141174a0b8c464722430c28b04811df635c877c82cb0b64430830b00d20c248f386670cb605948fe830090c30c2c8f3808b0d7221846398155029e4a6c63649eba51e18b2430c30b257e06bc0d68195018e479c35b8a0b13d64b2c4308c871955218635c830b01162184966c0eb02f9218606b89eb10c21ae44db86b714160164185808b05b20b5409587210e4a20ac405873d0e3606fc298817d1ae600c419e8449015a364c2398d9ca59727ac35b8a0b19de321e2988c8713e94afe8f5830a8eff20cc3bf52b3a46a1d02940c80b0ea545de0aa8c9298e7479c649814b067f4a7c639430ba50a0cfc63882d90d86199c32d86b70cca0c2c030804701ce01e403a816302ba0c041a992bf199a13841f592c28617308c953833f18e20b64333865b0d6e1ae48bb8c9106020c1c184830b196a053c50589b714120ad416787730f2220a4963821f196e014c0e49239855607ba8bbc33f18e24b2407b9239197208448bb523985b20bc465f51d38f1e1c4a8bbccb7134f014c08e433f85b20cfc1848cbe90bf090c150476b8112039413291fa867f043c19f8c230d5a1ae44db885f1972269c65b9265066a1daa4d3c06103ce083c4fe8cbd23a645da42fc8610d7226dc431885f0d6e282c19f8c23197e0b6408582d505e20bac6488cc1034a4a0419e872510161d4c3b58cb703be07841188cbb0efb074414982408ed71b143be917906e90cfe16c8cbf0616042c35b86b9134e282c4db886114120cfc419881f258e175c110821f0432280c65e8cb71972080c155877d03dd0cfe15a805905b20b54356876b0efe0b3418d831f03be0784108833d067e08c465c875105e2206c64887232501269e0aa8cb48efb042c36186530cca015c26482df821e045c4f042d98d860b7c0bd86b705b21df491c833b18e2194c4d352398d860b7c0bd8c710ca6199408b84c5158905ee35c808b247206bc0bd5239a3ce4af28a3c28d040933ae34f8ca98d7e207c41988308e9720443a549a78cca131408b8bd292ff196c33284da85bf1ae416f808b253522ae4558c9302b63082455c15302a23092271cca919d6053c62042df8efa0cd436283750efa0cd427189a718464b24648810b05b222ac65f830f05bd22ae35b897f067622aa16fc2d90d6e0b7c5768aeb056a0b3c3b9879110524b1c10f8219196e332c65c42df85b21df435b82b906760b7c16d8c1b19720b3c6658773196e1e4410f927c934f1b140b1837289c70b643be83350d8a138c64889a7228e308c030804700ea039c1ba5147829e32d24d3c6b7134e0cec50548d3816602fc91c44e385b21df435b806301ee05140d98cb5199a321c6648555180a0cec56d42d98efa0cd435c9147163a234c16c84e319224acc07b92c9028a06cc6668531190e2c9a964c6c52583057c1b952b389c64b2a643c6c30ac9138e16c86b911ae1df419a86c523ce05ec0be80b3003603e41ba8c9318da062c62782ab01390b6609482d90d72235c33284e302f50b66362877d066a0b6435c88d715360dd416d88d30d86194c3328cb918e20a346658205196e49d408b801d03ce03945898b2d013e0f1c26442d9990e1ae43be83350d8a0b64599830f06e50b66643877d0d722a6c16d82d9228e1a0446988d7066a1b1496092c916260464959817d0ee632fc65c879102c620a46118375258e332c10f8cb6a5931ae436184e90ad22c9a960c6a1103e20cc3b592b382160b3a8dfc4a309e214548df46ff8dfe1efa665c28d23ad321e35c89b7190e32d40a88cca990f1ae446b929b25661ae44db8c7302a2321a959c6b9136e1b0c32986650216044c964477d8efa4acc95a8cc10d72235c0bd81290cca138e0d784e2a5671ae43be88d725824acc965c6b90d86194c3328c71022e4b262628b12a58347f465f836d250e32f23bed2c10ca6198c35686c1056a0c6c3be883f0ed20b340ee81e70b322b82963c6790d3d)) (q (ReplayFast.packedGroup 6 0x6148bb833f042a084410c8cf3199e355c06386b7018a18b436186630cb61ae42e48d170aca36848ba92cf0aaa36546a585070a070c5458b4383870606c49754385818a0e0c0d88c79070a0a1413c827f256a337c69d85031a9d0e16062838303620cfc65c8cd71a4a0a0413d8d1b1a3a4b7495f4185870606c40c282dd85ba0a1c1448d2485bb34d41428d78830b475c1c181b122ee031405c86b9030a34d467a8d791b6a0b746a682410396084468c42dd867e3344041819500b247840568717105a1d3c0598315038e08bc1218c8e830b475c1c181b122ee0cfc0c28d2d1ae6333416e8d47062a0e1423f84830a0b48f46c9438585ba351c0e3833f199a020c0ca80c70172016405687170e3220b440d874f0f3208d42f68d9322ea11246c3837b071216ac94e8d7e85bb031405c86b904820b5e0e582111a2506161c181b10d8a0dd424291d7067e065406380b900b206140b28cb905ae48b465d9295015a17b48ba84490e3244d4662837b0712206c661879925390b5e19f92cf042232da0c2c48523ae0e0c0d8819500b2020c05687190e36206c40587990fb6061416b838519be0b746714385890a475c0ca8059010602b438c881b0f32061416b871b10161f6c1c181b1018a141436d83850a0e350496e818318c114160628d3b0a074b740c18c5c870b065429e42dd8db6141c29e42d7818e031405c80590d7210bc224803306f60e241208d3d1a360b5c93c4185a3ae061216bc5ab2539061605c80c7070606c4242819500b2020c0568717105a1d3c3d0871b10161e340c2844906f645d438c881b0f320b5c66b8ce719c2101492042d7870602e406381b1090a065402c8083015a1c5c416874f0f421c6c405878d030a111422591750e2a20ac3d582d70db60c541a242d79ade35ac2aa8405092d06160418485032a1ab435b86b9070a0b5c6928c7f1ada141c2f68b1d04622fc421d843d062e1b5c0c242d78d5a1adc35c86db062a2c841a38b350a0e141428185eb0bca34a416e82d70e050e1635c838519bd32662f68b1c870b338c18a85ed0a0e2c721c1cc79193106163028383070a0614381517798f206cc64ccc99043232ba643c47f09064bea63ccc7922ee321a968c1b519bd205641988150c9d4b363a487dd0e4e04ca956c2191b654aa60e3831523df090c1175177843233ca643ccd718f331e4643928506da348a643cc87042a08646ab4d0381e204b267fc24323c5321e1b68c870422340a643c33f25a232fa63cc14f01ae0cfc0ca8059190e31e410a8cff1982353c9478721030620ac4f58c5d0e0a01c43b5803b1a0933fe0ca8c8718f2053c06280b900b21b1435c82850422086467f823d22ee4a3c391818310361e2c1ba8343062a31643b58cfca2ef0cfc6674cff8d8a3276155837498f3321c19f814f032a031402c8cb91a4a4a3c64e872318ae060440d8c790f16478c67f8d1b050233e618a8342990f0cfc0a78195018a01646438cb91a4a020c0788c9d18ae060463c91e3048633fc68d8281062a4ab43b58cf9038a47fc1174cffa5ba097c68e821b19f1327619f81831971321e16d812913d61bbc01b803b18ba34143b5821519391bbe19f8cc101e2053c06b819500b201c4377870498ff031405c86b90382071c95449eb9ade106c6b8461f8306316230ccd4d259e346219fc0c501721ae40d78619067e321c696433f835e479c06380c50d6e4b4c67f861f067e121423b848123c218b42df8d848c3f196c3328085010e47bc6a0433fa5a606bc0d691e7032a016419f8d3b19b2035c4f5861f015927ae96980c7018a196c35b8665051227ac6a6461f8c3e4b4c66c814f25990cfe30f91e718fe45dc0a7833e98ff475c63f861f035a065406380c5017e02e402c86b902fa00bc01880eb089204ac392880b0e361e6c05682810506081c6b68d790b4216fc9218d6aa59b31fc30f819500b21c6440d8723026133fe9698c7f0c3e06bc0d6819500b235cc6778d4701ae02141408cff015a1c6440d8723259933fe0d780c701721ae494f8cff1b254a7e06380c50d6e11ec23f8d871b6a36e62df862c98ff31fc0d782d50c3234b49748d13043e36ca63fc619018a02e435c8c7f190f36e46438d1a9b7318646dc92670c3e335c0a781ad1a4a4b540ca8059010a0a04056871510561c146988071083a34aa6dcc039253e31e2683c059007a105c0384c7f818e031405c86b70d7231fc23e84850902478431685bf19fe360a63fc61f1a0e1e6c405872518fe36e496992fd25d94bfe1448d4ca5fb341c3cc881b0e32065402c8085050202b48ebc0d701b6339a6dccd070f32206c38c82d5035a065402c92e925fe341466a80850502035c0564d0785aa031405f8db925fa475c06380b900b201a46859175089234241bd83891a0e0f7a97fd2d325d233f297ecdb905aa031c06280bf017208140198449043e36526dcd2d305aa05c40b28db90bda4ba497cccfd25db087c6a552e9818a02fc8eb4db985aa031405f8059040a082c0e485a124864b9c68c821f1b714b9e2df8d09043e362a94ec3ff07c1336e2d082068c3f479c0d78cab253a06b4650861919324b4c64d82811926035c0ca8059010a02b438e87dd101a1c5441587ab018a02fc66d8c970392081c2d0861f196216fc6578ca3194e102c972c5550939187e36d861e99b7) (q (ReplayFast.packedGroup 6 0x1b04117808f0916187e2228449004e35e2117c61f05022c2c28381a302ea020c02c86b71912363c06d8477015a1c5438b8719105620b440d87ab0e9e1e643a2822f0c5a168466d8d831a9e34a416d81c7040108be6c7847701b602f4061822e8c3f141c30f89eb011e122c01384489617018c0ba81850d861b044f582811616023c2458445089235e6065838908de039431c4b0b8a0e068c04180590d6e363c06d8477015a1c6440d8799161618b42d08cdb1b06353c69482191b29336e23b8c6180b210141f14b0b8106141c6c780db0346016423b80ad0e32206c3cc8717105a1d3c38a882b0f56018c05e822f816e123c6c1840518c22c2c1174c8f80220f7a630c0590382004c0e383e119b634a2585c6c30d82090c585809d014601442324b0b9b1e11dc36186b70d821ae42358c61012a2c2c298849693d7141c30f8c8f13d649e230fc6b91a8202343be861e9a6f4a346b24d0b9ada0a749468d5c991f1ae40468297048200cc245844898f3172431649eb8a0e061436186c10d721b5c047848b088a1124019837b071211bc4f58c4f1a860a5c1204c4f8106036c202920e93d71ae413a827b019609040728d368daf1ae46a0808d0efa0a5c30fc2411a52072c2f5c2111a150cfe6a78d84830b475c0c2833f018e031436b85eb198a45d46a791768c370c540bb45eba53e17ac0da8c4f0dae1adc35c861f13d631e48ba92a3062a2c8458e861b24cd31e66c68c7908f249824f5c61f253e031406381850dae17ac0da8c870366313c942833f25a648b40ca80b300b202b438a8717105620b4382872b0e9e1e846478d1922ea35e40788177062a337c6b689eb029e35f400380709af332846528d3d1af934666b5831523dd17ae2f591c8991f33d46bc8c8f062a090c0bb800f045d325e35b8d3b19b249046a38d4d0db614e40dd92c913dd17ae0c286d71a320cfc969922d032a031c06280590bd64a743da81b10f1e321c38fc71f0159322665585071949321e6438281050635ac6a78d78990f4b4c69d8d3f1a9e343a627cc890366313c94f8c97190e33d264bc18525a61b5c64b80ab02e605d4942833f245a06540c0818324ce11e423f9261194a320c630876b23c6342c12181c5045e4a9e3a8881b0e464782933d1df08e6368a64bd27908fe3532627cc89036a0614969929f189e31b66879266989f322494f81750dae4a1419f818525a648b40ca80b30172016405687170e3220b440d872b0e9e1e84391861f23de45d46278cf525a2338c69e85ed087208cc22580950486028c62a4c4f82e605d40d99285067e0614969922d032a06040c191e118da313c3b58c96a3df33840c081831902317c3b591e323de342230fc18525a64a1430f876b25f14a7e36b9285030a031c06286b70c5a353c670818318be1dac9734c899912472494ed285030a0cfc0db836d0dae031c0628d4f1ab532260c286d71912346606380c5253a4bd46c3929f1a314a766a78d8708ee3612644c18525a61b5c93881b1252a0a0418a833f245a065402c80ad0e2a1c5c38d882b105a202c3d5874f0f1a17ac94e8d871b6a33bc8ba81810306364c6448c650bda478c1218232a53b4a5414083150a0e477c36d83448bd71b5c0c280c7018a353c6c38ce11b1617ac6c252959ad635cc8ba85071ad949c693c85071a8d1b5e36b91c8a4cf34ec1418d78a49b1b6c29e5241a4e2336291ec14b0259325e64d8c4f192e478c8f7c1c523dd478602c814f025945de0c292d3067e05948b1d29519a135f62f6843c8c3f06149698cd9067e187c65d4d0f85024bfa681c2d504091b5e1ed9285030a4b4c19f80c7017201a436186530cc61b0435c86d7090211ec23a8d9d1a8633246d08d8f036a102c22284491ade0e2418a84270b2e35f42378af90b061dac68746d7818e1adc062862d0b42061419f92d3245a065405c80590dae340c6a58da1050210140568cdd0e32126440d844b0f3211141f083811b29355e1408cd89a07340c02c80c7032a0614969833f245a031435b862d0b421b5c2058cd9050202b438f92df22c5340e02c80c7032a0614969833f245a031435b862d0b421b5c2058d5722c61e643cd881b10161c6439280ad050232ec6a381b31936053c681516380b20f8a6abc0590172031c0ca818525a60cfc91680c50d6e18b42d086d70816337419a9285017e14bc0db92e5043e343c6af82f1199533763d787b510361e3c3cc871f07c202b41bd8381050211246a04c9f8aaa450236bd285067e1b5c9538cc08daf031c35b80c50c5a16840ca86d71aee36840d8840519e6355c65746d78dae337c94286ef86da337236bc40b018e1adc062862d0b42065402c8c9f0a5e06d436b814f01e21bbc8b183e08ddf001c3774c9fa50a327c6b9913586da359264fc40b018e1adc062862d0b42065402c91350362327c6abc0f11aad44d606380b91ade155424e87af10361e641f0837b07024aaa64fd285067e06dc1b68c9e9b731c243d74d5780b2053c096916107c5353e35b8db89a7b0a0418a8011002605dc21a82349a3b1bec1f14d19a2ea364a63fc14f251d31e69268d8d08f6365a36bcd73036632821c2c715015906160c28cd701ae0cfc65c8083070a065402c91771a5a499c056871510561eac6988d2b0bd7155420e849c830b06148bb92ac870711f46c741858706) (ReplayFast.packedGroup 6 0x33ca68bc1a10106016468b8d2d1a62107468d8d81050202b2954c6b9011a08f48e9c2ad0195360638a882b0f564b9466b4d178342020c02c8285015a1c5c10c8211105a365468b872b0e9e34f4979461f8926187c6b5848f239131ae36d8d9298cb1b0c35b86c10f3e1b6c29c8495086e2e4493c920f08d51e7e6c98d47086e483c2278c648c3f124c02c822f23a611c404181a105ba02b4635879f0e36202c3ed8d810c3e106c0d084711b4f49346d34c6b8e2e20b43a7872b0342020c8ef86191a7a31aa6c0c1a108e234b49268d348c3f4aa430f4c6b8e2e20b43d08471016e02f4117808323be10dc225844d089e36046358051013d187e8ba871b10161f6c38b882d0f4208bc35c861f0c320c541f58af48c3f068423880c9017a08bc041924d0c3e364c6be8d46a5531c5c416872b0e2a20ac3d58705034211c492bc22f01060164003801100e205dc108831525de06ec24e479f845e1adc35c8d871a4e363436d8b21062a1e7a8e9c1a108e2032405e80830d72122c2478d831a4e0a1405687150e2e20ac416870f0e561d3c3d08d7b086e001c69e8c5f9a7e483c11e8c5f0486025a6bdc285016e02f4041844b089a113c6bd8c5f241e014469f92a90141315e0d080831a7a1e7e69f8211259e3422249c08300b20f6c23a8405092631e416e8c571ae6068c3cf4c5787b6124c63c82dd080a11d4041805903421e7e056871910361e6436b45038d86159411786b91b6a33d430c85550a051b5e1ed83df07c60dec1c092ff24ae365a249c4931ae634940d191c908ea08bc0418059091635b41c086d71a6e16a46bb46d78f2e1e64416881b0f421c6421b80ad089e09fc62e920f1a75124e23a83db010601640d086d705ba124c056871910361e6438b882d0e561c5441587ab0e0a068405e840508ea08bc041805907be0f8c1bd80070022111c038817708960c5424b8619037616ac66b46d78916068406480bd080a11d404180590d724ba40568281050a1b5c68d8381241e08f41ef8c5704861e7c22791d31aa94c2e2278b8aa5d3016438b8719105a206c395879907be48ee0d0822f010600441c08177062a1b5a117c22f0d6e0614974923a9aff47243608d4f1ad635fc31c53098d6e48ea983cd6b09aa32846b880f1033e054c9005305830a49ba981c37b07024bfc6c752fd85364bf292cc1710d6e1ae40cb925919be4c0617c8366a5fb11d435b862d0b424bf297fc08f08914bf697c83e2a5f731e48e452f98f2a20ac3d5849ca5eb101402c838107bd4bb635c8d4125d70aac11e52e9845e4b9e24891c8a5bb12346c252d580ca0a3406552d198c6483c6a14c798cc6196c35b8c78a593104424b52bf811e11241c48027088a1b0414680cb01ca45226a7c29b1a9d49be331865b0d6e0a4431692450b91362e93781be99631adc0c2854d0a9e0a6c6c5412d80b232c4078812d02a636ba95ac28d1b170cfc6a7849d083a362a658cd8d09aa32c2917c1a1010648ba956c2191b414aae24684911b194a8e2028d8e98f30a4463c529f80b21adc94e83e50b4218b46d1529d8922368a91bd23718b14a3669f84d5193603c409681531a89493e969838100b2350c20283dea48b1b0c35b848d25851df6144808303420164056871910361e646a08d1b0efa34fc26a924e8efb016492246199a9a02343be8d3504221862930d2611b06499e2398d84a4c311ec23a8d8ea49f48bc64d52418d6e124491dd13f0a9948be0788d7985b61d9a1a3d22f0106068418a923b22ea49046da8d8709060a0c02c80ad0e2a20ac38c881b0f32493c032871b10161e3438b882d0e9e1eac1468d9d1af235442d082070416070416a82350c2e0d1a6bcc08f06f635e2927cdb51b0e120c02c8d2d0b560f8a920d1751b0e10146ce522f81b63672907c28b25b9450e1b68d5e9aff0db46ad4d79888e112c24c4d55806e025a627c80b0f1a0d1216bcd8f0d861adc35c856519c61554595422fa39208bc16b808f22ea122c22284491b0e112c1bd83891afe0ffc6ce8c4f08ea036c35b862d0b4212648a18d5085af08bc16b8c4f85220a6c6aa82151a590b5e1178d9d189e0b5c6a38d7922ef065c6774d798d6e18b42d0822f1b26061435c91ef1ae60d9c6bc91771a6f11cc02c83811a6d47be35b862d0b4211cc06d808300b20a0405687170e3220b440d872b0e9e1e6469e8d5122ef361c6a792ad1a59354602c8d37880a0f8216bc22f0d72023416b4c4f845e364c6ce80bd016e123c6c38d511ae6187c6a38c4f1a6e48ba627c405045e364c06d8175010601646278277226a3552627c473189d35e616a8d9308e6036c04180590f321e6c40d880b0e321c94056827f1a5a0be46778c7f19113546117848f1b0e101405b80bd08e6036c0ba808300b2068430f8d470502313e05687150e2e20ac41687ab0e9e12642258431089a113c1198d7f18ca090c927461f8d720b5e3be824105ae34b2117c22f05360a4413a80c90176141c30f9175088a1124225837b0712313c69582151aa5313e0d1808300b2036c23b8c4f015a35ec38a841113d720ac3d584988c3f354410a8d28845f061436186c113d608bc047861e845f27ac0ba822f0a0e061436186b91ada363c9428b0b0aca338c685c55511892c2e8c8836d23b927ae11785070cb61994247848b1a161392117c1850d86)))) (q (q (ReplayFast.packedGroup 6 0x450c07a8013051a4b4c1178083030a016435b80f30a0631b405687170e3220b440d87a10f3235bc19e861b068e153495f853925460e04387929e867b020c02c801325a60a3407a80f30a0631b419e80ac8a07016435b862d1a8616846b793031b420a04205924881e703d400992d301060164079850318da02b46b78717105a1e8407a850300264b4c11780830c320d1c244929d0e1e363a281c4911b3903ce07a801325a608bc02c80f318da35bc0418059015a03d419ec22f0d6e1ae4281831516421b6c6d140f381061ab435b86b90916363c6b78d4307020a0418a80ad163a2c8438b85e70bde1b64416872b0f4203cc0bb40f580260a340c280f505bb068492c40f5867a004c07a833505ba35fa39ec55512650b7607a8013067a0b748e4836d0892359216ec0f507b6004c0c286b7051a1ae41b382f90cb6199429784e481eb0cf4009828d0106016407a8c87015a1c5441587ab05ba1cf48e4412da5a608bc0c286b70d721df42a6812d257e1e7c18a8b1d0bda49146c1479f80b24a323bec6b91b0e351c6da9175062a32646c9473d9a9e32c46c342dd8106016419e8013051a03d464380ad0e2a20ac3d591c9067a004c6a792b50aaa338207ac33d01ea0b748e4461b8e32206c3cc8717105a1e84395801325a608bc041818500b21adc1a3854d257e0f7c29c80110c350d1e11780831b6a351c1a3870f1b250b7620283db00260a34969844905ba35ca224c405030a016435b854d0a9e4bf216ec22f00d21ae46a391ef062a11246c940f5a392101400992d3045e020c02c80f505ba337a353c44f12090b76297822d193d03d6009828d067a1adc31685a125a614bc20283db045e020c02c80690d861ae42b286a705ba3364056831501ea11264608af5088a11241d884268d4f1554972893319b90cf619e836d0d4e47242478d5a8d4f1a9c8e4470f870235f2353c665067a004c0c286b7051a1ae41b382f90cb60f6c24884e4867b0cf48e44619a5a6351c24485398e32206c3cc92d3249e3502281c71b10161f6c117924d0c310cf600992d3045e020c02c86ad0d6e1ae4248848b091e0e0c19e8d6b1a7e361c6c1831505022c7459080ad0bce17bc36c8717105a1cac3a787a102ee34f4079c0f3086d0e0e0d081a31ae50cf60418059070602b419e850305023562281c01325a60cf469c422d8d8615542b2822c87070cf4245840525d2356219ec48f0922004c14680650cb61994311820b05e2139216ecd5719bd08b635b86b9162e2f7c5ed822d067a34ea07ac71910361e6438b882d0e5634dc6a8923b1ad9004e0c286670cb61adc35c80f5051e0d9c1b68303002611c41c191c918f2135416e438388e211d49848504802703d48a1801301ea061411786c3261215941c18cd71a5a15544998b0a87070e0c0c286b706da0cd411786530cb61ab42818b0b0d4e25244a282192241140e37791350106016414380ad0e2a20ac3d5873d0aaa06fc03792e48027472407a836d1abe03d42488383091e0db40098d5a8707068c8bb401381ea0db4691849101ea0db46b280f5091602f4147836d0106004c13f85031aba0e041c18d368a071ae42d482ab047a352a1c1c36d045e020c3cb882d0f4210dc2278d39241e316a009c405030a1adc14786b906ce0b5402c80ad0e2a1c64415881b0f561e643a283831aa2004c10043838b52360216ec47118f245d41c18d9c81eb0b749568d2a81e7149407a80f30e05124e2d48da085bb124c16e847108ea11e4239930523bd0b7628184930106061402c86b725ce1534982854f05ba4c1c20292f90a711b5e41687a08a07124c0c2850308e211d423c847324de477a281c493030a1b0c35b85032585187e046828b019517ae04784448a73016420286d68a070684249808300b21234248848905ba02b438c881b0f32140c69392f51a51140e04181a100b202b438b882d0f421d3c38a882b0e1e122424680c9017a08bc35c8503080a4aac6c18d7b087610dc2f6800718bd140e04181a100b202b438b882d0f421d3c3958491091a122411785031b0635ec62b84368a07020c0d08059015a1c6440d87990e2e20b4395822f0a060c5464781768a07020c0d08059015a1c6440d87990c321df42d592cf1a6e17aa249c0830926187c28285031ae634946b581a300ce47240c28291255235dc69d841d04fe4bba282c47708e61412281c1a10c3e124c1178083030a016463482dd015a1c6c40587db1a62140c6968d350db614e42aa8cd68a0745d404181a100b202b438b882d0f4208bc35b86b90a06106c3cf8c65062a2c846358dae98cb1c6c40587db0e2e20b43d081a1045e020c63286188f3f020c0d08059015a1c6c40587db0e2e20b4395822f002205dc18a8da70c31140e8ba8717105a1e8411780830d6e1ae46c6879f062a2c842818c6b9afa31aa3cfd17500ce1c6c40587db0e2e20b43d081a1045e020c0c286190f3e1b6c29c85511a2e35126c6c717105a1cac38a882b0f561c140d092569a631adc35c8d871b1a1b6c5908947062a34fc68bc28b255131a611781850d6e1ae463c82910c5a019c8ba92a91a2e31a46988d1b083a0c541f78af498d306841178083030a016435c8285015a1c5c41687a125de10746ca8d4b086e113c18a8c691182039406552ef80b202b438a882b0f5608646d98d81a5ca) (q (ReplayFast.packedGroup 6 0x3ce0b286ef0d5a019c1ed848f248a0a44333865b060e1b0c36080f301ce032c044846b0df635b494a8d6f0d4e317237dc6b9062a224c46088d7116e322421882db1a5103ce333865b060e004c35c8c2b184230d494980f28ddf0a44333865b060e004c36186c1185a34ec6a08d1b1936018407382db0d5a123c0658089115a227436cc46b08622262356c65b0cca04b427245399b6a1b0c2b285391b45186e8b1830a82cb05948e442d78db60b5a29cc6b9062a140c58b855519e90596148806300261b0c36081650616331c6118cc9196a039c07a8c790196135404482dd0aca333423584310aaa24220b2c29102ca018c00980f518f2135429c8c4301ce032c00c80131886018c9398d648a731b0c26a856507b60a4403180130d7214e494992950a0e039c18a8d8f19c6342c06545398d8613542b2829100c6004c29c8315186a35bc66f80e70aaa24cc06545398522018c00986b911822c5c06580e71882154461e44939b1e037c67144459ade037c66f433d8026309406f8c3c82cb350419e8d4d08fe346c02e8cbb030a48b466c8165088911260ae807482cb353423f8d1b00ba1c6440d87990892135469f838102ca0f92224c71b10161f6c6a6847f1a8e141c64b4445815a037c6a1433d9a860a440098c2d01ce32ec6a080630d86336407a9241019615946a385070e7906160c2828104fe34920c2c4491a7504b62488c78802706148f5812d067a061435b86b905320d9c1758013197d0cfe950836d06050cf619e844500260cfa222c12d00260614333865b0d6e1ae4147836706da4ac4181434780b20d1c056443588e211ec6a78d6a868f016438c881b0e46340c095433f997a085465c412d825a4a1219ec18523d505fe0428766825b04b48e441659a9a16ac68d412d8026061419e8013030a124c096816500260b740bf812d030a31e4033919085bb1b0c360808b0112023c629846b0d4e331a0bfc065030a4642096c0130cb61994248848f02fe04b416e8cc882ff004c24881a9091e11c406180bd23ae0a440c280590d720cfc66280850502479c0bf80ad194603ac07c87191902206c0a5872302561ab416d8d26825b004c248848f0916196c332812d198e0b768f384e4825b0d1c9698013092206a423880c3017a475c148818500b21ae416e91e702fe00bc07580f9040e168469b812d0f360a044058c9b18f61c9491e42dd868e4b4c0098491035211c405b80bd23ae32ec14082dd089611342278cc318a6014415580a0868f004c24881a9091611c405e91d70522061435c84351a520d1c6638285010a186a21ac013092206a423880bd0522061435c843502fe00bc1208445050211261428d1a888b0e04043840523ae01649064435802612440d4847123ae32e4142812d0b52333a0b2c013030a059419ed1eb1981059600981850926475c21a8013030a0cf40b28d4f23d633120b2d1d7086a31e48ba833d0a720a040428013030a016493781a90a0a02b438a882b0f5605946948d95083a4bba0b2d1d700260594218914b093210746d9855519e50cf635b829123ae10d431685a10a720a04042801300b20f6c23a840518f211240d480ad067a1c5438c882b10361eac3cc8cdb093233346c9844b01161112249d1eb199110d600984910352123c2458471018602f429c8281010a061402c86b9015a1c6440d8723086a1ab42498cc923ce05fc65380eb01f248f464246ad8026061402c86b9198a479c0bf8ca3005e03ac07c8c81029604ac16a91468927004c0c280590d720cf466391e702fe329407580f9247a320a21ac539010a0a040098491035211c402c80ad0e2e20b4378848f091602f421a86ad1a56124c6c74435810a004c0b2818500b21ae46628d271b0605fc0e3843501d603e400a803919011ab600984910352122c23880bd030a1ae419e8cc71a52186e8f3817f194a03ac6bc45398026061429c92d323d632ea30cd2110e0914e630c82910026061429c8c7900ce0f6c95492791a86346c6a5808708e60a1420e924503524bba29cc6190522004c05e848b0922123c29c833f068e06a414284928c33033c06d92d08927021c2388059015a1c6440d8799067a124c921433f8026061435c8cc5067e34fa29cc013030a1ae465c833f1a350d1e00981850d72331c6a0833fa47e05fa19ec01302ca10c416e41a9834a06a465591e719990b76043840500b208be05689eb0e2904b602c80870df634da009c01301b2036c6a9812d0026035c377412d830a08bc00980d9019e036c16e86630cb61adc35c8d531ade368c96883150a062c745908d9d0bda185c6c78b1b22ea122409685cc85bb004c06d80cf01b2033411781850d72354c6b78c6325a20a4418a8089117a032c07ac491091e25fa079c31505b62a52009d285030a004c14680f308e203d419f80f508e211ec240812d8d6e36746c792bf0a9903d623886b708ea11e4239850523be15346a792bf1b0503ce009828d030a0b7407a8013051a4b4c0c286b70d7203cc096836705aa0be419e833f867e472219ec08300b2350c1a38283015a1c6440d872300b2339c63f8ca6825b03cc07a8013051a4b4c117808300b20cf419f8c87015a1c6440d87231ade04b46a185031b450cf696e833d1a860d1c6b7877d0a071adc35c83150db62c821a3cda3067b123c6c240f381ea) (ReplayFast.packedGroup 6 0x389c7ee8f97062a0684078901703023d4c953804d010a09ec11a82330382071412181ef20891ab60428089046a08cc0e2824323f641121f3c3e70342016413d928f0e46206c3c58cf887cf054c848439987320f9a353c04d02390f9e35383e6888b186c222839920e641b47138fdd1dca09ec042831501b2091c119874f105a1d8c13d82a0888b111430d808303421a9c839906d1c4e3e5c772827b062a016407882470d5a08ca353c1a10106017414286a721363e7c18a81c70de703c4377c2350d5b1bcc3a846a7850a01740d080830ca60c540e382350ea2206c39182151bce03c40994653842a38da30dd08b216a141610a8e50888b3f741f3cdfb042a3fc21d8c177046a4a04397439985b63e7c10a8de6867f1b441b84265a16208547234075807e199c32d807523ce0cfa03ac075007e0a3c35b86b906ce06c40da92bc80eb00fc333865b088a4774181849301ce0994046833d003a04f403a4265892600fc32d8667088a0c0c13280e70a090996073803f0cb6199c18191dd244e00fc0d8828f01ce022406580450cce198c332826524f601e40ed8135006a027c1f383b1073114168ee85048a731e3c3d24505889249d2281c04922f11126023844889270614222c36d007d10d6076814902550e0e01883d6867b1ae44304185802630ca01fc17b030a331c01f92d30c3614e4662838108f60a6c6608cbb050248b46648ccf080632d402f86b70336037c05687150e3220ac40d87ab0f320f842d0862d09224b9466641858d8a06141ba42dd839207d216bc1c903e506160c291c8845b0fbc2704185830a00fc14686b7092214e431685a1045a35b466f84351ade11146b58d7700be0e0420183e10f2a20ac3d5849d0aae35c2116c03f051a1adc0c284910c5a168429c92d3245a06841168d411b1e124c6c18d950502017c23a84031a3908b601f853907064b4c91686b7051a0614248862d0b42068411686c50ca6198c36083730556140c2cc82d7062a0cf416e85050d4e339c06a8c548d4f037c0688c628a0b039c913438388f6499a19ec6b900be231c43581e31a110b7614080e70342019405687170e321c6c416881b10161cac3a787990f1a34f467c82d5228e0074015807925aa0fdc1f08d1885af14e49698cd91a8649846a58d3f01be100c02f838107c21e5441587ab093a155c6a2422d802630b419e8c3d1872311c140847300be0e042019248830b00fc969922d070606146b68d730a0e47246b9847d19be4b4c29c8d6f088a35ac116855500be06a6056871b10161f6c29b4185807e4b4c0c28d931a820c5435382d71b2d061601f86ad05ba0e0c969922d0d8a0dcc28181a9030a33bc06f84730a0906a66ce81a91a85141636185651a1e1ae428281851b6a351c18a85ed038a234436cd20b0469061636185650d6e141c0d48d4d030a3362356c03f0d4f25fc29cc48f1a9d141635c8cfd1a26335418a85070d4d140e032804922f20c246654433811a44ca185c061009201e20b2c08d0d8a1b0435c9215047904b60708477015903d638d80ac81e7058493d403f807e4a1204bc243244d00fe35c80f3017203140ca80f51982331c65c808700ba0a14096861b19a24b3c907823d08fe32dc6298243007e059404b80d5199105962278cc8825b32e4667812d259e084c65b412d998e332423980c5018e1adc31685a1199e31e40438cb90026308c0ca812d01aa0594629412d9976071c142805d0026308c05682130e3232fc65b881b009245e43a2816104020b6c64840f5a39204b407980c5018e1adc3168d771a4a004c61a80f50426341402483ef2289059602280b3017e02e436186c102c90b760098c492526310c6128503185a483c0c18c1c825b04b48e441a98a0e140c29c41858db615545ef412d81ea020c0798195018e031405c86b70c5a16840968d291b2a01741428185194a4bb416d80f1050a01740e382dc830b363c1ed81950366338c2498d930a0a02b438a882b0f564b9420c8d90825b03cc06280b90d724bac333865b025a0c1c07980f5010602cc05f80b900261b0c360818503521ab418a830b185601140b2c165013d0c2e06280c70d6e18b405980bf00260c2c16d8c21008a0fbc03c430b838e017406280c70d6e18b42d081950d861b0435c830b15362a54100846508661d2402887dd0e3a02b419e842122891ab66a18cd91a36326c23980df245d06a636186c108d648dc18a830b03520b6c96541a9a536324a096c0f3018a02cc05f80b90d7204b49078241003a06a403a815d24e906a60098c1d03063092096c0f3036603d41ed81a9025a1b6418a86ad016602fc09d91ec8db31b0c2b286b70d72350c66c92711a8e15545658bdf06762c5a096c1b30d86031c35b80c50c5a0f6c05980bf0d8211ac09683150d5a04ec1f7807c8d5b1b0c2b280130d724a4c6218c3d184a1a9e2aa8b1686171ae454d8a9508622a420d4c14301e504b636185651a86336462c92711a8e155498540f581e6031c97d40f3a39203cc07a86b9011a0a2c12080252551025e928809681e703cc8e4830b198206940d4812d19210c2e0d0819f07063284096c4d502590b76966820081e703cc8e4416588ca108403c40f38cce196c0b2830700261b0c360829101e60c2c6608cc7184632e46488cc900c2039c16d86ad091e032c04486d905b9))) (q (ReplayFast.packedGroup 6 0xb54044861b1c4e0f9c7cb8063202e0d0c0c087891ea6494c02680f7046a08cc0e081c5048600d482284450149186e84590730de6186a1a3c065068d111600f84448dc31abc3704c338cfa4a5a617c0db259130b623b92e4907f0a14917483b88fa490a41cc6af24a920de3579120906b014c8b648338d7245f221ac199086920b607391ec905706648f0482388ea354240dc0811aa9206635a9264902f1ad494c481180a607ba407c6af2359203620d8e668027004c89e407180b201c22fac6b10be917de35885f68be71ac42f945f18d6217c2286c6b30a1914263598508846302141184177810605da1f0c05f07c110e6043843887bf017c1ef43e580be0f921f1c05f07c5080602e82008267016c099412f80b604ba098c05b026104ae02d812a886f021c21b443b810e10ea11ac085046910f6043843c8dbb1abc36e43198d6a0c62287c6b30a1d142e359850a90071acc891431f8d6a0c7a18ec6b506390c6e35a831a8dbf1abc36f4233810a08ca344c6710d11112603184488fef208c40b47ed90461fda3bcc8230ef11f9e41187ec8f8b20cc40c473590661cd23c8c81b0f890e1641583848f0f1e443c347738f221dca3afc7910ebd1d363c8874c8e771e4439d47e58fce1f923e9c7e70fa51efe3f387be8f531f9c3d447398fce1ce23fec81110051fe640887f88f4f20443d347ef90221fba37cc83f0df11fd641f87fc8f1f20fc3fa46078f1e181a405c78f101d1f7e3c787de8f931e3c3e447b58f1e1ed23eec7dd10191f6e40587da8f8f202c3e3474390161d0a378c82d0de11afe41d86be906320e435f481990621afa409c8370d7d202641a86be8c9f206432746f99026193a303c8090c0d005637c80148deb1bd400a46f18de20052615c31503420a041a14c2981e2016c90e4c2581c6011490c4c2380ca451a610c6b7238d3076046918c961702348c44a95811a462a052c0890149028604480a08b3319cc2cc420580ca0812221c08f0885111e0478446841b0194106420980ca0822103c065040d082e032820a848302341204239811a08e211dc08d047508f6046823c847f023411f46ed8d6e1bb2375c6b70dd51b9e35b86e6864f1ae419346e58d6e1b92374c6b70dd1131633a84c487eb019c1fa414580c6051203bc06100ed01f6030807c813f022404f409d81120272051c0890145165e33985968b3f19cc2cf459b8ce6166a2cec6730b39132e33a84ca898f19d426344c38cea130a264c675099101e603080788d5319c4354432d8d720cb2194c6b906510c9635c83249523022c88d4179811605e20bec08b02f901d62178074867b023419e49eb802649b24bfc15f25c1234634386a4918f01248a248bd80263102435c013187521860098c3890bf004c61b47a5802630ba3c5c01318591d3e0098c2a8e7f004c614472f8026308238bc01318450e660098c34825b004c62340f380c211c4065829d212e11e484740ad873202b48458fff20521cbc85a90291ffe065c852808303023dac079815f217503ce07b8063028a06cc86f8cff038e09e402e82310e9e20b438b812d21b502b607980ad0e7e1d6e3c58ff08e7f1d6c39f8fdc8eb71c6410a86a79c0e060c6e240ad873202b47f890b1203a06047af815f03021a9c7af40ad81e602b4356c65320d914ce0ad90aa84cb1dbc06cc8110eb502b60798399015a1ab439f853301b2057c13246ad9fba405c0c08f5302be41fa056c0ad0d5a1cfe10a8dfa8d4f03dc35346ad838e0174042827b00c60c5411a874f105a1c5c29980d901ee051410a81b3034209ec736812d1cd514ce0c082151c0d036610a8dd4815b021413d80631c4e3f7480b80d903420c540c08f5301ee051405981b3212602b4416874f0d5902b602c87170e7e1e2405683450a6606fc0ad90908e7b0ccc13540f387321cf47f880f30f173bc40c1901c81e703cc858473d87321e2c39e47a183063baa3cfc61304d51e2e3a4878b0f33085c804478b8f161e5677c878d8306408a3c5c77d00c605840a288d30ec11df607b87618ec2060c0c08e908ec33b2c0c38f3e8e931d240798ff48e93038c03180f308921d1681181811ec91cf67ee90170de61cae0c18ee48de741fc079c04500c603ca1ccc3990de6422c85a8fff214a3ea4814872b0e5f060c780472b9ffe03c40cf8083012e01140718061244a1caa04bc0e3012d1cae0e3827900ba4b12379c6f31fe241cc84d8f9f0ddf020c0d0831501e2017414281c705b61bba379c7150e3a1bcc392cfe70e473bac0c1901a8de71bcc7c287219d46060c7c546f3838e021413d86f31d6e034c12382310e9e20b43b182a08de70b6c0d281c7010a017413d83150de51c767ee87199dca060c80b471580c2038c022861b0e2a3f9c7cd922501c609ec387872110561d8480d80dd10be489a38ac7150e323e1238dc04501c60184912471985b606940e3804501c609ec7e2871b10361c647fa471b810a038c3a8809704611c6602e80610e4610d48fc8f2c8e2b071c042827b062a08d43a8881b0e4601140718061244a011407180610e1e3e8c7c5818123f23c62387c1a100ba0b6c947461b8c363f7237dc05b23fd186e02280e300c248947cb80f100b60684836831501c609ec8ff86ac87330e6430d4445806600c40fb918702490ec604183b0873311141cc907320da) (q (ReplayFast.packedGroup 6 0x1c6c0a382668e371c6c7e28f2d02923e147fa8c7b18b91c6e38d87608f13051c030882d0ec11b662a0856087230e4c1c8866e8d4f021414083150db1099e0738504814f099c05386a71c6e035c80d46a7814e1a9c04b471d86da408a387c74707a1029e13380a701b6035c81740a784ce02b404b80a71bf61c3c3c48ffe8e1f1c7475b80d52005029e13380970e1e029a3a2c4a909851c3e1b6902301be432a053c097015a099c38787451c8e029c0668c7f089231e23a2c78d1c0e037c735470f815a099c0538097038e1d843ca8315046a1d4491a870f18ca324c63d874498f3071c63c81c71ca2379c18a870f257608d263ccef92516090c1188751217631e47d14c939baa06047034c659f16060478c47959ed6060481447238c4e1b92133c2671fce02b43ca8097042241443b587228f2b099c04b8e370d4f427c7f3878d18ca3d5a133c0ad012e099c353878919260db43ca4c998eda0b4264bc0630362032a649c21106da1dac83046a784ce1a9c0568219201132461b786d2991f1a3c2a086e89913106c03887498e1a1c863da849c8d4f099c05682190422025c3a486a7012e02b4133821104321d2413f81c7062a08d43a892350e1e1d843908c890f2a1bce02986f299133b6c0c19010990f06cc0a247498ed6419a353c7491e01099e056809704ce1a9c3c44c5d83163ada3c6c0e718b11e261b68ff48d4f1e2407380e50d4d1e263c4836d1c8d1e263c4878d012231723c4c789190e11243b04c8783620a3c13f81c700ba31ec8118197190d1e263c48ef918bb1d8462cc04718b91e261b68c8904fe071c62c824304621d4491a87891f4532260cb819f1f15321e030808501124a2c065824308e249fa133c09704ce039c07286a71bf5099e056809704ce3ffc6fd8fc50e3a3adc6438f85031611247964c878e3a3adc7e28c8703163cb2643c2db0e3a3adc7e2819b190e3f5428181631fe9321e13f81c7049208c43a8923502611c767e2827f038e4a2c12182310ea248d438e8f8518f63fd238ec05d05b610d4796871d1fe9099e0568c7f04cd32162898808990705842814c7f812209fc0e381830ec2381c8148315046a1d4491a870f08923e2a63dc06102c220b2133c097015a09fc0e3808500ba099c6408c7b1ca2371418a8089046a1d44929923525b21c3c2388de700c6032c0d98e6d08ee39aa63dc27f038e31fc63d8f0098ff320413f81c7010a017494582430462494c96c8c7f205206047b590bb0e3b018438e4c7f80c2022423880cb038e09fc945824304621d4491a870f190606cc63f844908ee3dd40c0903299071dac7c982131f651c760b1882c84cf02b413f81c7012e1c747288dc51c0e0c5462c8181046a099c6ea8751065248d44db870f1bce057c723471d852209fc0e3805d19061c747834c83854a4a2a640c1a1032e40a263fd0db205e1c3c0c08faf08923dca63dc761062a112411a8ea30ea231e691a870e98b34a2c04e8e07009a316238ec0851e023c3418a81a108f21b6238cc56d0b1902b638e8097015a389c3b59045043e4252056cfdd0e32025c7ee9017015a41fa636c34d019531ae0da875a98d312a43bd4c5586fa0f7a056c061105a058c0c08f52812f025c05690b098a7015c1e847998b420fd23adc29d22a11ab60ad90cc815b02b462a8097812e1d6c04b80ad0d5a314c3cc4c57856a0c62629c21703063c2a356cfc518ae406a056cfdd015a41b204bc0970d5a41cc6298e3e8deb457c37a4c53843242e2356c09718a61ab2632c1812035318e931882e98a7319404b8c5298bf1b3c31c409798c6011407180971fce406c90c816318bd1bee9599268812f0114071827718ca071c6348fc52432051c0b181611e5a025c7c280ed0462066437d4c6998ca315c10b8c2502c606047bb4c65815a3f72631cff1184a058c80e81811ebd317e0c08f5698bb058c90c4c5b89aa379a62cc1811ba9315e05682172069315610b90ce98a7085410b8e6e989314ac3694c47a2ae07da621c48f18830e1c1fa4c3d8df21da261dc68f0dc930e60d88c3781ee051261ac19f0f1303c493447258ada44ba136c48f019509a613686cf04d103ce8ad858c815b02b480b80f30e491cae3e5850881e71cac80b808901c6309483f814701ba065c13b808502c23e5c02d80f1240203cc0da909308ee423a392c7251c4d1d1e1c6838b0cdd1c96110909487cf1a3c2a086e485fb0b3417081c18eea1da2056c0ad03820bf47f8909b216a071c140831505aa0f9a282c04724310bf617e8725038209e417e81c70a0a494c3b187471f8a3adc068824705411d1e0e080ad05aa071c13c82fd0a0a1d4c978874718561d260c190288e8f30ac7804505846214141238eb68e2b1d1c8af81328a0b08d41188315048e3c0217ec1c1015a0b5417e8505216a3fc484d8e3f05020c540e382350ea248d410890b120b2013c80e81811ebe194c7cf86f381ee057c08e4653829e30a2282c2fd03821414329461b8d2e0c1a282c1c105fa02b428281c704f20b5410a8dfb088b0c541f3cc2b046a494c3c44305a46a04ca17ec2fd203a3fc40c08f5f184a058c85842fd8e92070438a821721c108ce17e86610609070605682d51fba422c8369073062a0a040e08ee5048e08cc3a992f118550d0e078813283833f7484581a120da0a0418a9073015a) (ReplayFast.packedGroup 6 0x22c6a3cdc9059e3c8c6a2c773043249f26a1cf2b03163aca6a0c18103063a2a69fc1871d9d34f677a8183204134ee14981d1040d34e668391f7025534d61468d289a6346cc3e2825105a534b62ff822b105e498c18c4d2b83ae07643374d298392081a693c5ab07c534962a8853a9a37346c88485552061346e2a88557206508e6145825b039608e241ec83d10393466896869e9a13018c6844d178ade1632689c44f089a3a32687cca922290d161a283de9a173a540a98e7a9a13019c26e4d05891e1b92681c053024533fe3f2883099fb036c2398cee99f3023414a80ca99eb0a64102470781da03c473e46f18de21c1a677c05b2401339e02b803485530aa41998613013209ba671c4830b4a0f82670c0c9016e081c00e807892c7121c4b14cdb833248cc0984cbb86920afc1924cb18676445488f91aa9927027c13749778a4e15a24b9c56d0b11049e29384c28243049c00d812092df19a42cb431d8d7e1e1c18e4963871e0fd24a7c73b032124ee3f388009247182431c43d98c121b4a1e7c3cf003e0f623a8c7510d1225ca486c2b30ee60b323d0c7bf1061156e29885130ab51d46486881f0ea225dc96387a10bba258a486c7a112c61ffc4b788458bf61c7241dc7b90fd6161c32484b68f4332ec422881f0f9a336c4a7883b1962243449186090ce61e8436949238106021c670893b078e248a3d0c845103e1dfc671875112ee1abc3d08c930f89338e28c893a9963149442288210ea225dc3578cb11011338604180870cca132449d89238e36248a66dc845103e1f343a889770106021c66d8ca31275336e289893a91e70f1c264484599b623cc3a889770cf221144a784f30d41337e34b84e499bb1a5c1804cdb908a253c65d875112ee19e435084e9124633661e08cd78952131a66ac3c1099521162b486cd10761f4c422875112ee19e431885670c2a14bc36e4cd190261ff42fb4ccf8cd216642cb805707160f42666c527199712a426247578fea1d5a65dccbb127533261e3859c998b0cbc8e54cbb8a32042c041808119760642661c781232a4aba660c6750da532ee49d810b0106021c39b8cbb0e6532f634b813d060132ee3e591950a1e32e632682ce996f0e6c2614cb58d2e04f426f4cb18bfa25ba655c3c12305329e2bb8034994b1b3c3184ca38a621432650c083010e1c6c25187cf0f7612e264dc6790d41320641084b90c7e1a82466c5770aea00d23a8c75112751e86041808506621e823a8c751129e15044664c7f854a474a466c8cd0fa21ff43a8894f18fe14a44868c3b010a1854898896e98ff1d442b2894e98f70cc4369471b8a2a1c6a619c629019523363a8894f0a8220ec2b048a781b21e0a442c117032121763fe88129077020c04385110a4e326a3a8cc7b0d7a1d4441d87850fa6020439c8083031e06ec42e87810ef2465436886bb18fe0cd41a78355119a229c64082b9110a0aac1bc830f12e630cc166867d2385326e49d871b124531fe63d86bd0d1e020c04386e90a5e326a41dc75118f61af43478083010e20ec374852f18fe1ccc3e58c9b8a1a24ea63fc6d10d7a020c040819106ea045c491852b121a181415588848ea331ec3a88c7f12c51d463a88673190245a44424c81990231ea649c885190317fc4b74c7f8bf625ba63dc51f12de1ac43478087010a1afc41787870fea17d430a883b0dcd31e635f863b0d41319641782b524c60c7a615cca90d3920ee0418085066a0c741a788cc905b0aac31a47a1919a1e2615a831e8ea317e43c487510fea25bc358882e8f2b072c11d471d810e021438e47898bf2021c04080850a3a2434309860f110a25bc4b1856f0bee201c3af877d83c6095a3a9cca90d411d4604380850c12258c4b7871d8ade17da38dc4a30a1d1bbe00d81ee8d5b1b3c36884648d4f16bc3fc864e8c5f014404f46198bd64bfc1c491488a6b014c0fa453380b620ec8b08132888b19cc0fa43b1807a0ffc1f083458c3201c2151c045013d06e60d580ff239502b634786e6814f057c0a24097834a0b6c095406b812e029c03580ad1c6e14cc80d40ad9fce406c0a38061105a1e82035c0a7015a01ac05680a7028e025c0dc8dfb1f8a0184068882d1d6d06e605680a7012e0a8c0dc8e47015a033438d80a683731e340dc8e0685471e2464942678c5e1b4a056c0a704ce02b47e2815b200902b613380ad014e025c1a282a3076225fc356902287630d1438e814f06da3e8a1a2c2a3190211141d881b30ea6071c02e86a7068a056c882847722110ec664083b10dde14d22ddc5b50b7619ba29ac1c704fe0c5411a8751246a1e547c54445828e14d407b814505aa1d4c13f81c708891d4e814815b21b914d629a86ef82b6053c7d845359f16054c81843b1a052053c7d442a384fe071c02e82a2868b40bc23b903285470d141b682a2868b3d940aa9022854731940a38c810efa0c5435382a3046a06cc3a992f1068a1bbc0778155076214d481946ef8dde3dca3becf6b02aa40a2151c063062a1a9c11a84710ea64bc461582d5028a00a400d877d01ca032c151809c98cb31947c581551e3131960a5814f1e7d316e2be866e8f2b03c416d81328ddf11dc7ba4267815a025c1338e071bf6391c73586ef06da3942377c197038e0174353847708ea39b472f86ef18b5099e04b8267014d1c6e0a3850484cf))))) (q (q (q (ReplayFast.packedGroup 6 0x364e2b7822b1b2310c42fb4d8f8972363616787c18ee61f026c3cead049e3f826b9c089011a022c7548fcf048e3f420decd73037a078440c4d73837a22c405d802b011635cc10281e11a8935ce1218d2d803200ac0f741bd916202ec00c802b111e0ccc0de833b130e08146b981f50c2234b46c34d738112023404582710c2225ac0f38d459f9a0b6c7bf4d3d85b637741088f7e8f0b362c16d8f111efa062c74e41bd86660224046881903ba079c138861112d5034605c8089005202340a28d4501a235cc69e81bd06da0c3c4a28175103207740f08269111d06f605d80b91a8a03446b98d3d06ce1a3c35588b1128a0ae428c817506361e143e981bd0c7e1a0c28589750a5e188437241bd9a8a35cc06886ab11620ae40de89449a7b00a405c81451b1a02240458d3d1fe536360af86f09b1702240458fbb1e46062c7554d739a8a02e4014814501a2350c0ba8335114a22c419d89870d1e35cc3734c638d6a318c18f4d878666022400c808d005645a46bec44504e135ce30a88b1057202ec044808d00563084106897512fa15c46b98d7d111e0ccc6c2c60d04dd35f62ff822b063e17cc3fe87829ae7023404582ab1ae607fc7eb4d73911e351e115897c9a872514452c30f0d550c7640987ef0b0d03466be8d45017200a4068831d066a144436881451a860ad44528d851ae60cec4488d471b0136160ba8d6c9ae71ad44348d710d7e1e1c18f8d47845635ca452c335011a022c3478c21114a21a445488ad113a175c11581751fdd229601580bb0d1e0cd4610820d011a229418a81751a8e24f2452c02b01761a3c19a8c21041a22944b8808b0bae07fc7ef48a5817200a434783350dd21354647814506e622940b0842b1b0208ac6c1c87f09e621c26c0c089011a022c7568fbd03163c926bfc7fd0be535f669680d09af7023c04590051f8a155c8014d73915a0cec4c14d6d92920cec44e4d5f8ae619ba6adc019005607d242ec85d0be5351e2eb81ff20dd35066bc869e9a5b1b443668089011a488a18ec0d10a221b446a286b5005202e40a281291a82057c1bc82ab1a5a05d46b988ad10d235c418e4d2d8d6a22744a0887b057234b26a0cd4501a2351c6a04d5982ea25026a0c2b50a2204a435a87c50d7e1ddc3c3831b02ea350444e431d84560c726a8c6b50f89351e6a280d10da21b340948089011a354415c867d1a8e09bc171877723661dfc166831b063205d4125887a9a8f03446a28d471aa204a41b682b9011e02246a08d7d0eee05d43b0877f0632179c4a04d518da21b34044808d1ae2488c4344d47805202e40a286f11a871b449604d418cfa0b8a423c6b51a5906f60948d6c81a302e46a281290176034466581bd113a0ae4423833506ce1b646af892f8cfa35ea423c89d19961bc419d8949191e357c4528089011a0c5477681871eb11bc604486f11a823cf40c38ec68de3022404586f0837b15a40de46fd8dfa210a378cd431f81070619a8d58837b03446658d45037a356c0ba88a4837b02e40148ccb028a051c09480bb011200ac0458d7f02c208140ba88a5037a246c27681171cfa37240e08f1f006e033c03883391b1506f60ba88a5011619f415c8ccb025235cc19a833b1aa2211c497868f0dd213542798d47011e022403f808d011604540868d811d4e3adc7558dbd1d5a3ad40de86f09b03023c03f808d0116062c7de8fc51bda3eec7e180cf0de301c40e383810de12296044808b114a3cc26a8c4e9237a35426bfc1751afb02240458fbf1d62062c7944d7b85c61a846bcc701105135ce33e82b91adb05d418d86fd0f01354628980890116128c27484b9114b3f240c58eba81a302e40148d45028a04a405d810b02be034419a83670db235b46b784a90986354435a81c1114214640ba84f3056a0c6c44b8787077a0f0435f88990c0222926b7c029003204926b6c10b03822272068c029017205140af810b1a8a1ad409480191ade034444e82b9066621ec09284a90986070419d8d59059e25243b98c8f1266147c27986bf11d6181430183bd07822e32068cd4502ea03440858d6c81a300a405c814502ba057c6a2814701a135c62ff88ac81a3022c6ac80d11bee107c7fd4d6f805202e496081449adb1ad428c8d6b856a45626b2c029003219d409247118a62142a068c08f011202340458fbf1fea3ac47f18df708a60344126803700e21c4440d41c18cfa0ae416781c105c5357e48c84e91265357649384e912a9356e44d84e911413566046808b1ff2428418a90bc8dff1bfc25c4d4f8316060475c4d4b8fee210a6a2c0b91a8a02ec6a583671a9e21bc6abc33305560de26aac7a1096d353e6a98d4f1189354e2a085669a9f1aac46d8d510486006401584f309d2353c45a88bb0c120f040f7859e9aa302240458ff91dfa060c8124d4f9196090c0448019005613cc27488b5117612a43bd88b7012a07dc0f48ed69a9b146435f4d4b9a8a352c00c802b06e60ccc43781ef03c2403a6a5c089003200ac0458373066621bc0f781e11dae060c7e94d45805202e40a28d45061e236a6a2c8930cfa0acc01480b9028a057c0b080bb0056022c1028d4b1a9a35140c38ded1f7608647e54d459b960b3c6a28f369a9b02246df8ec104323b426a5c0891a9606040c182cf1b7635147414d4b8112022c6a5818b1d5636f410c8ebc9a97) (ReplayFast.packedGroup 6 0x22740ba808d01160ce47f1409381a206f437d809304aa0cdc49985270aba18146c08da28abb149c2ae8d811d3d157635a86bf0ee64abc08581691ba90cde05d8089011a00ac045851902ea0ae435a8fe31d623e0c12686bf0f0e0c6c16d82051fb5095637d81bd04aa15743bd83370a4a36044814337845617fc15c83368ef708ac2ff82b9011202342918c631dd2060c80c455d8df606f412a80890116360448980951ab23ac212ac1bd0df6024c2ae85290ef60ae411585ff0a221ad442386bf18c60cd43af82551b2d1dee37d8093037a157429489131ab221a22aec511126605d44aa82b90bfe36ca0e0c6051b45024e37d86b5037a0344046808b0a3e21fc0498d7111361afc39d889d02ea12a40e08feb067308ac45641c18a3e13dc2798849112e1dec44c80950322042c0b4409390fe1bec0de80d10a3e1ad404986030d7e1e1c15c854f0672356418d81c109e6330219cc6b50c0620bc3fa82b9045615bc4238c630be60cd40ba8615015a35b219bcc6302ea246212ac33f012a0a7c12a40938cfa147c2a786b5011e022403f808d0116253c41887c50fca207c89d86a109e6330415c851f0456211c7f18f991dd2427c19c83370126060c901847308fa1572660c0890116357447b84a91ab21dec6fd8eb0929f023c04485f90c0a17fc6d18967124e14ac1e3846c90ff1bec0de851f09d221fc3df84b30d6a02240148019022e049425c863f0d423a24698881e90ff1ad44138831222a35c243dcf3b1e52060c7444869811e02240458eb11fea113c7fb46fb837a02ec015887b040a21a406880bb0172023c046808b02ea3f8c7fa8f831fb607fc16d88871fe60d9c3108ffd0bda222a378c81f23664aba1b4c6fb037d06f66d780d10d1206f44a78e6b1b0a21a415c80bb015e0064015808b040a35946b7887f06d207bc378810b18b20b3c3b4887b24c605d418d8d451a7a3f6410d8df090ff0ae435a808f003200ac0458cc119aa21fc43c86750da621ec0ba8d810c1221d444581f308623f747ea820f1fe121fe43f852310f605d415c86b50d7e1e1c40b831b11220cd46474d818c16360266ac08f011217e46d3846b10e9330633e851f19aa17e4660887909d23aca66ac54f0cfa1f148ac881f02161a8434f84e91b06177443c8cd5110535be33e86b50d9a14446b788790a5621ec43a81751b4e1f1435f881f0f0e1a7c40b85d7112218cc31088869adf0064015808b096635bc43d81ef02ea045c6c58f27041e3c82759c1171d5f0b3c753c77310521a826b2c0bb005608146c2886906da0dbc6b28ea69b4f17f44454d658bf2023c044808d01161bc46b28d6f0da614ac43d887502ea17f46d3845300d53a9e6c280bb06da00ac102886905721ad4378810b10f614648ac4ea3a32a0b3a74fc5250a3224123c2c0890032023401581f504e11bc665986f1062a1e1274ec5891cdb1fbc3b74e6b929e21bc6c2c333011202341558d849ccf0acc08782ce98df0acc167494f8d1206f46d780d1017600ac4a78893040a36d46378e3f918a147c71f881f0f8a1ac446b4e3f8cfa445488b869f09d222d42eb88bb119e381e254822d8d2608b26dac5ff11ad31be6378d6f117636d44608e3f048600640158e070da614a445b809503de0784044808b1d523a040c08ebe9c7f0064015844503c2045c63a4db584860064015836903de1bc40f081171e2a0b6c7a44c6f8486022400c802b0cea149c4608e070da60da41b781ef03c231bc6da8d81116e025474f82db1da5381e121808f0112006401586090c16235c46581f3116e078c6ffc09508623b6a6fdc0951225375608788549b8346549524d739e6a060c740494f929e00ac121801903de31bc05d802b040a02240468d731baa3704770818320253706044808d042237040c18dfe9bab02bc62c8cb29ae702340458fd704263fba637c08d011631bc7e74c51867620da4a7cc5101a202ec0158205045635cc1b6894e9b4f3a7475582db1d65253e28886b5115a35643c2810b1ade14ac4898605012a253c35f47858112022c3c286f09ae708ac62886d10d9a02ec0158205048602e41ba83671b4e37546b98811115a362c0ff89710c4218ca6fbc76d2549314606882431b5e006401581ef18a2369c0f08c6e9b4f08ac6ac4d9782ea24126c3c81f23664a92628cd871b2e08ac1218089003200ac0458c510c16182448981f31b4e259a6cbcd87017600ac1028243011e0224046808b1d5a3e047eb8fe71a5a3f3c1278fe106da31447f2860b1fd20b6c22788989b0f0224046808b06de37dc6cb8d871bab02240458249048a3aba6cbc36902ea365c6ea8cb29bef0da41b78243003200ac0f78d7302ea31bc6cb8dd5862a1bc26daced9048e415a6cbc243003200ac0f7836f06d202ec10280af18b2365c44e4db38456318a6c0c08f011211aa67dc56f0b1132ce0468d811966060c0c38f3899673604044808d1d0a06047614c6f8112023476a81832019314600c808d00561b4c6b2844518a225040f0822b19f53146044808b02ea3144637818b196536be05d80b9011e1adc1b3803e9b4f02540f18ea89903146c274883110121efc6404da38bfe244a6cec4310be1365e04681e11ae6365c18a90431c26085482b4d97a09e3e4416d903c9b2b128c25c4853821e045c42941bd81a2236c0de81751289)) (q (ReplayFast.packedGroup 6 0x41b4304896503d2095c3ae87a908ba0e6c1d38745124941ce04180850f1141be2488297019533462b88cd0a0db183444450678cc20c9282cc10b05a524460e482048e3b182438e860b12151c76305860d0bf20204042887303d2244412b87570e39415e15f82fea0ab0d5475c504f8ba6078c3018972a08b0a341055043805e006c0fa503d8d9a182c66583cea06b072410450338cd61722818d1f700e140a60249288a04712440da86e30a9939ae0e38e6aa043014c0924fc9a19e435c2f690a29d770e9c68b4d3f9d7634fc7e4501d8a4e13124ecc51913b1406e34a85730b85374e6e9916e901b374c739880d1ced3b2608b8b4c9ba73b246e9475b80c2038c3ad50198836155c24e42a381c60a8a80bc04701ee057408f50138a3246e2808c66f0e8e403e2bd8034a01b0d9c804c32f22d52c2e0e88b0a875b010c20785830759401600f811c814f03dc17480a69fff1a4c2e14ffd851a081a7fcc27b01c2450212ec25d1fef014404e4ff58c02161a7f9c56d0b9e1a7c40f87eb102a1aec2c34ff18a5613227f4c515094612da7f3c36d0c713f9636e911f0d413f8e0858ccc99ff33fc2af4fe183de16727dec18b1dcd172e7de85ca9d77062c0c08eba9f0b018c03384dd018602fc7c2854c9fbf06647e1c0ed24d1172e7e185ca9c0b035c0df45cb8b96018403380bf004638140bc8df89c0b018403381811c093f7633484c89fb314ac2654fd78d2613927eac77305a53f3634f8fc1a36a0b3a7dec06700c23b248b78fbd080239ca764c4091d913ef6033806122de39da764c405081644322e5c3f70b963b247e08fcd080a0ffc2048fd51f7a43c27eac5691d913f4630181e905a63f3e736858e9f9b3f047e1c0671ba53f0676485cb07ee019c0308fc31cc639842068fc11ca93f0e03083f71f8639c41fc8fc11cb53f0e03083f708020fec7e08e58907b20f49634fc18ad23ef60138017098214a41e84fb38952049a7d8c6850d493e460308f910f493e7e0a88199037d3e5e92d8c6e9f23030c0328061004e4bfc793c07510d53c463488f109b2b14546ca4ea79d4e4aba764cec91f221a244ab8f9f129a17547934ec99d92172a79fc641059d3c9e7c8868912ae3e1479f895d0d2e4b1c44f8dd7903e46cc6374dd39ba6106c20e91009ba743f420f90fe8b97375c03380610b96374a6ebcdd7080a3c9a7c1cf971295375e0308f831bad3ebe3cd924722be492c00492689f53491c1f24f9b8ade17ec2c44f919f363e427d1c5730b31390e334865d09c138b67218e2c9f233e44033806122de39ca7cfc6931e7d3e6e7c88f9b1f3e107c03390fc9f3f019c87f4f9b8812102c7c8910c9edf46cc16945cb9ee2107c7b745c78b9619742e34f998a56332a764c023002e049275aceb51f86061c7644eb58316060475a43d98ce60f6278dc14f1e3523ce254852b11e53e5e3498efc9f2719e436e4f919f26107420d8f911f2d336e16d828519b53e5e03391009f273e4403380611f26155c7024f939f2201840338e629f231014201840100c239da794c68d1e513e2e0cf92029f0b1a3c79f4ded903e37268d982cc9b7f079c95246f18de21a8a6decdbd1b9636ec0c18dc89b7b36f46df81871bd936f60c581811b793e0e03380611bb6100c6e94f818c12165a7bfc5130dc13df60fa8f778c221b4a1d8c37d07613dae033806309c13d9661e82cc9c83083c1088e409ea739b41664f49818602fc2a64f3f80ce018c79ec4a909c13cee44f81ff12993ce672581511bc91c5638a82009c87083c7214f2b81da33ba794c06700ca18842e54f2788163de2707c2171c1d3c9608792ae9e3f0d3c78cc32f06e9373e7b18dcf04323d3a78ac7c1255d3c46032806306be0afc1834f0d8d0a1aa2780c2150422415277ec06700ca3bd62b985c89de301940318355046535f63658d7c9dd31c2c3cd840507be001c0384ee5848208ec15f8ee186620c9a76cc37d07f60f7a76bc04501c601da767d15d07e93b2e24783f49d8f0a649804ec3816e02d4371862c9d7b0e242214eb98d221b9a75bd1c104093ace28381768687067c1a14ea1803a0472735c27f040138fe02a842b07a537ee0d281329bab038c03c480b84621d54405861c9b6b204c3fe85f09b671ff43e84daf8fea1da265dc32f1975368e21785f09b2f043c08b89dc9b270194103802b0195363e28c86b3057205d48cd4d8b8d720cbc3694d838c421a343724d718cf61a726b7c4a90d2e19ba6b6c04700f535962b785869abb1a5c26f4d598c7e19046c74d478d220d543744d458ae6165a22fc605012a204c3d3845e9a7b1a5c26d4d31876a0f1401a438380360e0a66ac05101493306835907f0bda4222631c57318430fbc2e448939b0a024a437c6870d51095640491950599024e049825511b6224c4378db501a238fc049825511b6224c05d802b040a06f443780d10172022419b88b7012a3a8477f8ee30bae177416d88cf11963bd43048367067318843184093837a1aac19c8093037a223c19b8917012a351c044808d1dd10ce619c82b9012609544ad897d128a144c44785ff045625140ba8c62929f0cd4481c68d1841226619a86e690ff0cec4234869812a095a424c1751fc51dee2fe8d928df715b4381455d8056081219cc093116209560de86aa812706f437d809304a90cde2948d8084ab) (q (ReplayFast.packedGroup 6 0x192c6e443958c823d4a013c0270bd6122c4168027088e00cc2f583950062031c8ba832f02f24afc96bc66109b54b4e0dd818ca5a31cdc39d91950d7e191c16752cf8c12167a966ce6d12e52436301890ca5571ae495552cb851a18ca486c1e912194b2634a857b0cdd4b165f2851317f14b0e28f851917b94b0658583248b9b19a432f85cca57f45ac193829504754af62938564a5771b3431852b58cea182c2958d8aa56712542ac52b18bfe299a2e6c2030b994ab620c8413080e439a955c2bf1add469e4049195234e31ba954c10b18dd3a8e3a988090c823a8a953c6091a894a8e2bb81eb0b314a861cd810b24be21aa94fc5250a3e2e6294ec51f0a4a2e4a8d3c10b09893f863048fe0a15718243185067a15608ea1cbc609234d009e9409067004e45d4047929709164bfc0198031072e4a7419780c506960a5c0bc8328a53b182c316823b197618e41578c23253a19842e4529d865e032c94dc23b25330d3419252978c1618c294ac809232a4a4e0f082cc905b1834416528f8a32147c5d751a7a34e111a946c2bf065934662fd8d191ac949b630187c4a0cf0d3c83386eb2502122c2f55067865e0d3c3759067091618a493692fea503182c85e527fa2b63592855c577215549c63b99270a4fb08142e4527b8bfe20c293cc6170cfe1b7293ac4a31aa949ce0f1912ea4e31904166526f8226451a936c033047549ae017823aa47b148c91e504b83fe412a8f7d25923dd499e330866b0b8515862948560a493207c9244d8d9b1a12f2932c2b30d061be2653c59f0b320f2c6535261a1b617c292fce6d05a5496696b8638a4af4b8c31c4d5f8d2e357a6f6cded222949560908c74a4a30784169524f85a60b3c32686410976160c34f524d8d0a1b92906c67b2419492633c85dd0d3d491630a829f0c6d490e15982cc9fab3f5435f524190261ff491d523f865e42d291ed22717f548ce2fd92329fc300cc00f8fe0a47715c430b85f0a46f0a7c31a486983d221a2486c90d0d7d2e7e19782bf06920c9a528cb9f0c0618045284b9f94fa18145cf52338bfe17f4526522f99da08ea895d12b04ad48b604a88310f5211727f0c39707123f82913c4e923f52e06291851f0a4a2e02912c04f013d487673682d08fe31fc43f987730f7e4874168522389d2451a6b8c5cf1ae1487632684baa42b17f42fd8ba09e8f46d434e4f339e663d1c0c18e9aa41f079c4b9520d8b9e1a7a905c7710ee61efc35f86450975480e1af92018d221ba28ffccb9097547ee08b91468f431e8425e51479ab2451a8fcc423009610aa8f7c48b0c59419e83386e8a3db1ac42b785fb23d7456c2c44ded856637b26dac6b10ade17ec6da51e78ae64786349866e98f71ae463d48f98d6e23e28efc0b725fd477695782cf05662a62890d1210d41475e8da86a299ff06ec67f51d3a39a2d8c27c89f0a39b13cc27b89c291f31a3c33747898b9623e2061c1750f11009e01380c2a39312bc01a51bf822646fa8e3c13d09b9470e33e869e8187030c97f51bd872e4bfa8dcc6930b99205635885710cf6205489d4d6b8d6a35aa8d6c7bf0fe146a695791b5258d469e1cb83890b2d466e0ec81cb0b31463697f918b891618c284dd09b108546262588034a30713a42768b66a2fb19a432e84daa2ef31bc8d486dea2df0efc6a2516d8602458e0d5915181fe05e28a3c6a11f23207c8d987b91f21450e3e084b8a28307741cd859ca27b1abc849513b903e1a7a79fc7c51012207c8ca8f3f0d3d44ce2b99132a26b1e8425d51338d0e170a898d19505a5448e3b482cca2433dbc40f4dd3896219ba406cdd31019446e2e385c305f2442633484e499bf12c40a08cdea1bf12c408450dd8a6220f286dc6150c61433632886d2a17b0aac31c50bb89d212f285ac6710da542c63c491a7254942ae0e5859c9baf375c88a4fc18566045c7e09114a14b0f2c850c1ed0b39427e1df8426a137208496350958fee2002849c7c5103e4b1a848c5d517e9423e27384e916e1422e27384e916f541b633c912ea0a3207c34e503d822e0b4a472c5cb11c940660e88293048133b6145863899d333a42a8855719d93e4665c84b898cb1ad46324ee98d5e19e43a94da599521a8a6cccd9919d333a42aa8da488bf149422f4cb18d0232c276dc60920793b5606d90189d8f122c97f4d7d8d8e35f275dc0db1dd1349623b8d248a67069c2994eb38bf63aea3adc0890eb537560d18eb29adf19d46b74d278906349a651c5131945345e3058638985b037c6164ca1835e05e212ec0e504b921ae2fd8d1690c306c4763481b8a2a328221ac05b08691cbe067881a81831ae401280c10482008c05f91cd245a018c030872f0e2e03c40338861004e030c97f886b08f63e44032874f04f21adc0cf803f24be49ac1b34da78c0a369a668c0451ba922060d78a908e3b414438e8081010e1834304888103e23b6a440c6090c1a220238ec71d20a20204042860d0c1207c44408ed48ebb0324221471d8c1a2c2c3ae871d089641b4064829708860e3c668506d96161c74225823b0066110c245848719a31ac42fc8087010a171c6688750a0a3422c83680b50c1a1c742258609010e0214052801d009e08ec4409050a1171c74225906d016e110c00f860d014941b638e844b0c1a028a440c1e703c222023aec71d0d9a17e40438081010a) (ReplayFast.packedGroup 6 0x111c01f519ba33609029fcc62504814fde5e6861717a14fd62bb9330a6af1a5c9ab5099a0d239dc1089098854b09c413982a504814fce0f781c9237531961158c64a7e308ac1295287a0ca3bfc12490a2a13b01e40b3505384564f3c6d7cdaf0be53c6e1e3846e966b1ad43588b34960f18142ff8b069de7022c046916a9ddb38f431b4edd811e3c6a127c1b5064d091e123909d1de6092482d4247848e09141278eec848f3b7412390528f4b4a1c3d253ef84560c629f6c5d716c94d7e33581cd26bd4f460d580ff02891bbe01786ee9e370e2401a4de99bd22bdc2768b0e9bd313a49e84dd99bd23d0c78d8dd8a7d707fc5de53e9a4d24f9e00483849f1b0aac1394de99c1237a40aa8f8c9c1305240a58e08a7cb38f431a4295855609ac1ba829504814f6697f803ea6334c6427993d8a7c7078482653e1827a46ec66e93df8532081a9eec29d0c594f6e24683f4a79b4f3454653d995422a942748aaca7af1a549ead3c30cdd4f4e30282589e03175c5bc420f841e38447809040a7a313cc57953cf83c24a92174c2e909c14f3660d822b166d4f2e201841d1c89374e34b8dd2a79328ec2748a36a78f2ba43a953c385824f0a9e2ca4314ee139c5304e3d816a02dc316420f841e38f29e1c2c300694d6e14d8206a62f4c5c4df84f716954c5e27884e91381447e33c911e9fcb19e47f2455f8a3a12542af44ef89de4c5c9ad8bc088b317f422c420f8436083c70f50b39c9a42cc10a9086a77b34c4990c69709620b0c3374c07980e4ef499053c1a04615340d9861aa3771a5c8dd53bf827a08ca98ed31d158d301e5bf8bd509ce301a9dec4ed09d22daa71ed0711e0238f2421c05502451de63bc8842a77703ec07e866ea7674ecc83882191c794ee62eb894ca76f361c96353b583fe2ffa272c543028613929d9c2170442387a84dd09b1f25453e2a1856698db0d2c636443fa29e186421f9154a7634ec427684f113154ec651b84f9131d4ebe9d784ed09e2271a9d7cb5109f2278265bc67d196d4eb6251851526a94eae34985c4990f138464384daa75310ac8fc9218a5c307a497053a783d22a12830d0610b0643029d2c56f0be14e8e1af8c8ea7431a542e2539f8d5e1ac45e95399874e4e629cec5411b054e6e1a78c8ea6ab4d544175399874a2d129cbc5450dd54c161b0930506494e562b885f2a43b07a490e886aa72746441bc4db38be236cc28652fd8d62145c97e4395872a16229c8c6930cde403e2bc900ea71f182c1de8464a71b058426e538b876e13229c4c64d0a1549ce30193889ecb15bc2fd9272996f07a43018f65094207a415982cd0ede1fbc65b858c9ea70e6c7a9886aa71307a49bd88088dcb14bc372537b8fce465416982cd0216192c9bd84c899f717ec67d4c4780ae311a939c5dd24e54e1e15986810fed4e161f78422a707182c23753818c0617ec544532f8f964cba896c6030bf6297a67dc69d225a33ea9bfc7c109754df69aa8768987b30f4168472b8e561fa2960c2bf2582415a7b2c2b31ec94dee1cd858ca6f3182c85a53778ade17ca736c1e71cd949fe358927ea6eb1d7c3f94e6da48639b467d53738d661ac4535537183d24dbe7a98cfaa6db1acc3588be29aff204c2b78d7ea6d707fc2d753698e364d9e6d985f084db019c136425583d20952919d19525dd29469198a50a6cb18e42818426a2b71ac48ad8eb2a6c7137c270848d0a994d8614d8eb6a6bf165c9aec05703dd4c0e35c9302a4f71ac493d511f8d42447c36f535b89ea2d4a926c6150a5e49329acc4890bd54d5e257866ea6ab1f2c28553539a62165a186c30d0d51473e02b91cf07a14d46585934f85d60c9236ec7c510821b72983c34f260d4d3635786b118354d2e2448442a69315cc99c46e58c2a1b929a3c6270c6130863498c20a68b0a6c102534387de10aa9a0c2b322b14cfe0e59308a4df13c4937533d8ae6166a99dc30919794ce61f78ffea66f14bc37453358c123e8a999c1dd266318242cc47bd8d1e4c023d3c28b06e91166251843109ce0e8424a84b708b21e9c3de51418ad645028c2d1850d412e165c286050bfa297a5c2cb850bfe291a997c4a310054cb609e861aa657007401983d09abf19cc6af5329967214745a54c7998f21dcc16686470c821d4a388c4a30e212e5e5cb85fd0bfe292a5cbcb970c0a29d2992c5d7264913be2779316a64f13a427684f113814c962f08b4ea64719f433d8ac289df13ac2778b68a6432f0c2798b54a63f2f0c27b89e4a63b2b742738aaca6370acc33e82e0a6332afc2768aa4a62f27dc4e484e713c521362e5884ca177146c85d5315a61e0c92574c6790cfa19ec5745313811602341945311895223e2987c2c5058e00d267ec08719f94c1e1948327011a1984983530d866a1ba2985c6b30d622fba63cc82918f14c26145823aa60f0d3c8cc8329260b0a5c3735303864a30743375301869e1ba297ec82f0f96449297dc3c71d794be633c8eaea5eb19cc35c82c50aee19ba5d5cbab0bfa17fc52a4bab951618145d54cb99972142a979d2f30bfa17fc52952f3951218145d4516f8c1e45ba978d15703dd4bbe0f09242a4eb1acc93a52eda5a2064a808c68d20214bae35c8035058a4042974c10f05a54b9e1c48446a5cb05c45cf52e38cf219f45764ea39d4618ec3238eaea5c34b1c96ed12f103e)))) (q (q (ReplayFast.packedGroup 6 0x19d43638657125224845e4891d0bae17845e28b4d29225252494c6550ca219c433a86c70cae174c2ee85df179a24a44968b5307de525627085c309b606cc24886250196524e31c80e7085552463398675169a0fbc5e2548f8d2a0c1a6d9c5fd0862145c6d9548d856a522e115831ea913079c9db536b8d064daaa43d449208a18ca191c32311024c0aa42c52322b1520e0f18f9aa0ef4eec01a48998c2a2262828c1e90729412682484ed20ed20ee41d9050a1db10c422390ec846f08dc19549e785ea08124d2d42913e2279c33489a507360ce4366860b13a20e9c83b49f582ea20624d2cfb113ee27d4481942913e217746b287ef104a26927dfcfbf1995269634f867d06aa26924f3c9e71f6227da4f3cd83285227c419c860b13a227d4a4189c10bb6279aa41c6210d1a52061f785c2a8ff0d54481547d83ce0e524f3c9c1074614bc68c863f2272279aa3dc6110b31504e29583c7098541de26189daa0bb504c01a504989da12a44ed4e2d8d1e152c3744d79867619f42eb894b1af24b1a127c1af049d252e0ff894a9c3341247168e18a093412410a821120b94126824821b20ed4b8633c860325c151e61aa8376a8ef12a4a3ac697027a1382a39c5311f2550260229408a8e34f641c4803e996b12a465a472b8a2a128c2b783a71fea10c4395546d999a149c7dfc05509850c6619d82b906313ac6a368fbf1d6151be307859ea8db062c7584eab831606047554fef810a020c7f74cf583920be467a53f78336037c38f50fb852e090284bc61527ee1b9c5ea508d845205c418a832916293cde29187c49e633cc484685a5212d3cc62d485a721f53b167628e829e473a5479881831e853b1679181831e6d3ac676281811d613efe0c38fbea8d7079c0f08a1aa5e30124978546992d607a4447487990f207a4490455d8aba032a7d2c03b00e13ce679c815b029e3e92a33c20b040e0bcc8e05465805e0472a31d3bb0239399673285071cbd51862448ebc952b34ac54a545f82f61c5aa2ec70b0f8e13eaa2dc38108f60f8201bc03700e1516604a899aa8ab006ca2a545785720c6aa2ac03107a5514e0a48e88a8a301240fa81ef0c22165a0e8c1d105260812a27c0f711a60512a26c911009202d490c5173808e45caa25c047024546ae5fa8bc509d2302a2acc48508f2156239ec60d0e791bd617291ab00b61bd2a24c29b04154b7609e816c872b4b7431e8394a5bb4b7434f47258cf61c92a23c1170a46451a24cc4730931511627b9120a8871a2452985d70bba17845278a4d146a4a261f786930ae64a9c99a83c525121722a20c57907e217228d5c2e105ca06949344d4b9a9646aaa1ec66d0cc2137a4c9d43d132613a44c7543f94c229dc275899aa87b13dc2788a58a8772c8c19d8ad6a87314ac237543786a60ddaa1ac4b109c150ce292913c90af15bc3f787fd10ae162264ec33319394ee602b8edca33b467428553378b56169c86346fd8d021bf440752f9981e18045d45031889a0eb27c1c1a71f853cee2408ed89e5311d476c4f2588f60e041ef4f11834e04ca77ec4b507553bc630691689dcf0cd499b4c9381ae10d401c903098a3146c911495d856a4be24abc11718dd254e15a831a929b13dc8d1494b85720b82483c3c11f0123b629584c29187018c0308023002e227e0928166897b148c25e487d8cd6197418140a181421a244ab46ff8dfe1a7242bd37703ba08a413540a1913e253433d93b92276227c4a680b1002e1ffc050860d05560ccc4168d170c2a241c4a985710bfa17cc1148c928143230c8d987eb0b9623b444f93b9129a02c4033806500c2005c43e904f1296427c48380a110ae3cec04a8ee691871fac44f894d27722574461894b209e21f4684852f213624c630a882c9187227c3ff85cb11da019c030909f120e25744a689530ae2185c2fe85f1086224c244fc89f0bba3e0a44fc06700ca171c794861512ba254c9638837103e0cd43ff8ef1113e3144461832f0d26019403385c70c2a172477e866b12960c9411493769de3019c03280630d2a4c74335830690af3bc4788830911863c9442b54318c120f046a24ee5852e34ac77253a58b7e4d6a75dc4751d753f7e0a48fdea71f17ec9d253778bf64dda951c52b271d4a3e291928ea14b184c8524d658bf63592664c60f19911d6e0da875aa46318449514b358d5e2cd266dc05d19b53ebe02d923088d3016c7d7446788d21b34233542f882200f40384345829e3aec202915f105600440018344a85b145c404542b8a4e1b62a14c6090671509e08b92aea72746449c986cf0c69509602a83d0a027404ca11d197255d4c163738297260a5086194810502f1507e15a91a3821e3aba619c627186512e628c84a3022212e48d1901286b30d641ab80caa4af495c3185183a3062d442798bbe9ecf3d9c725814b1f495076298880ea83732ec1a4825b06e95066025807a88db0224047846ca82f050427093db09bd50560a08302a8274f0c6e954118cda3372a07c3f30c463ffaa06c29b0c65502e32f86610211502607180a0a80f15d41dd8596a80b167c2cc857507a149d628a927490b3216427984f7109d216642c84f911e1500e34b84e0a80319ac32e8300a7ff16f433753fd894612ea994d3290a36148459e531d8d2a172298cd31926394fe69fc826ea7ab1a5425693d4a7f7) (q (ReplayFast.packedGroup 6 0x67c0478e270daa101c1fb8f25189e1e6a203c437080e38a221bcfb111f505de0478e27070211ec0458df1005a00640bb872d0e62491c29c84368f3b022c6f8819f011e389c1c0847b005a0064283853d0fb21f5c92386d7086f0f7c21b83f707fa112c1e98e228d0f1a3c33080bb0056083405c808d011640341968687115a25c44c188d70b520cec710468781a202ec015820d017a023431686870f3a1e8c2d488a912f20cec46747a39c3617b4717479d9c6617b47294687817600ac106808f1ca2379c7138f3105b622a221ec0bb017202340458df91bde10f43308695201910f6343843d025244246f780bb005617244f385c91bde37e472f842b0d5225ac2ef88fa887b10f4343c6871bf202f405c854d0d121a4c79e83370f391a1e6fc80bd017200b4267854d0d12251434383370f3a130c71f8cca8f3b24b44b581bd005a00641eb891708520e9c47d84071cb51a1e29485270d0e25f221ecdef011e0234045843d1be638dc6f18e3b0a0e1e8a21ec43d1bf237bc05d80b9011a022c3ce8d43201a19b496b4d43811e0bb4723479d9bf237bc0de879d0f4702e401487a31a8605123d1c69505da1aa44a2479d870211ec2d080bb01720234015808b0d260f943ce91f10f464034335927c8f470b5417c8e6b1be2141c715443d837a37ac0478de70702022c6ee84810a0e16843d1843d086e112c4688e648f4712047d487a29bdf1a246f74e13a48e0f82706ce15112537be6fc898712d60064046802b0116393c94688db03ea079c7098def062a3832727c96b003200ac4588e1511b607d419d81e71c253856046808b1c2937e66fc89029c63023404583310651385619783289bf337e4786897d011e02347188e470c4217b47274df98c4202ec01592210b8d1a1e496896b011e00b400c891707ae0e9c2188e56837b38540de86870c4237e2343c68712f9397e05d80b9011a022c175900c9bf3023471a808f1cbe39a42f6897c8d0f023c72f8df9066e39920dec6870d5246c434380bb011a00ac04582050b9219ac80481bc9fbb174c4b54e65922e10c44a24df9817a02e42a6808b1bf2023c73289449c4b39a42d38e249c2b02ec00c802b040e389410981f51c2939b60468e35011e397c73485ed12fa44cc4b84ca78c1e329a6d8c60f0b2d367e29583c71fba33226cdc6b10bfa14943e24d898bf639b26bec6bd1a671774a3e4b178a32147c58b4ac98c220f3485049f584e2039404f42b78aee07ac664410d856e043416749f38a3e1f1212cc60304b24dd42c649e1869e0d5444949df8cb21b2c015808d003202247798d7d012524a61f584e0923b18041ca491b81da04ba3fdc4d508491f2623a83e28e4b19f492d92428dfb079c0f08a708597045c16545b18c960b32165c2cb02161c940b38063123a19cc32886710cea195c3e485b10ff61bf409e949d158e2b0409d84db03ce14bc48d8335107a2b241a78abd13ea2a4a48dc6750ce62b040f38671158e1944365837512521b9c56492c7103e1fac7cd8ac48dfb0b2c085872502ce24743e485b10ff6246c32b865109b614bc33886750ce62f240f3813b05660b54a4e80630252277c19a86fd17aa0d3c5db89f51629277e32b865109b614bc338867505aa195432c86cb06ea24a43738bd50dfa529419281d12372425c5e681ff1a6524a6339849118fe07c4686855719a5246e15982cb02161c940b3891d025219f434f881f103a46cc3ba82e3066a490c64e81e10ce619d449447fb80c604a433986550ca21b2c33886750cae246c5e08bbb027604f426d8abf056619f46a082e505c607ec9f5833523720dd42488c7f0e0333a452c45b18f920b2c085872502ce018c094891d0ce61b2c338867507b6277c09d813d293a27845e08bbb157e19f415985b107e635041718335232516c65de93eb0ada16c417287010ff5278667885531b61277e165810b0e4a13540b347c98596042c39281670d92158c2a784d50e4a0b2c0a3891d19e231146c4803901ae1024a2e80708e4b045c48e8cf129261f243928557123a367a3e4c91d19e234541658147123a277c1fb8d6702c232b47ef87290f9213ec2ab8d9e93bf19cc02481f5039607c436586c719a2231c137492983ce296a165c10f05951c96339867503ce2eea165c2cb0ce219d42c5c11713c50b2e48e89f3022e19d40f386c905960e6c2c589df125226fc27994932091162e33a87250bf62782165c67503ce162c4ef867b0596193492e458b8cea24a44df84f313b6162c4f286791a3227824f9c6730cea365a4d2c9a513e532a6654920c99d3180c828458b8d921b62165c56d0cf61a7c7f9881f05961fac2c54587a3ea161a672cce919ca154c2ab8d9a9f8706947e154b181b650baa57c6c90a86158a93fc5fb24fd52b661983e68e471524391508f9792423c5fc54a989da52a2a55cb63211e2d327b5c6c70c6249647b586510cae454c065848f09b552a62798bbaa94f18547c954a58ce219d45638bd506762c52a51cbbd09ee277aa50c1e913fd527e27484f113e5527632c86cb29353dae32886571ed5526e77980d0a9331b1c3189497891e10aaa49c6c90ad124a6328865507de170c32b84db092213840d985c90d8e1894a498928a92b044c50254918c4a18ca48ec117123924a603186750196157409e8852923b19cc32a86510ce2) (ReplayFast.packedGroup 6 0xacc8ca82d303ba4cd42cf862d073612ec45d835f1135230601088531182451c49348c1803200a4091885310cf1ea465985e71d451ea6047808901161d847964687821e3a8a2f7c85b09e22482236c52b078e11b222ec6b30d6a23020bbc1771212144c48241778a2e147449940ef804217742eb8883266a221a010c68900422512016c52f1a8d0086344897d0d12008443380ef12b606ec0168431122e219c4ad81bb0052006408e810f1f321a1c7a1402d811e0224014801901163f1408e876080431a244be8021005a1a242f786d10d9a05dc48b80ef12b6251428985fd0862261c66b839b078225ac2b792610bfa02240468801100a1f9c3d4886b08ba077404a8271111d261e010802d0d1217bc36886cd128a03bc4ad808f0056130421681631af605d446d8ef30cd6165ca28906112d500b634480210bde05dc48b894501de256c0478089005a022c47d849512fa10c480191051e0e104c0c390ed09823dca2f7c0ef0d1205dc48b894512b6023c2f7852f12fa10c468d89868bdf1a2401080ef02ee245c4be895b128a144c4a284310bfa1acc417883122721fd43d484a10c92130c2f8839b0c2a117431880950c1a223a17ec3c10e8905de010852b1b01008634480ef004224b40bb85ef05fa008405e802d13ce1a2401088b107de25ac2e9897493cf360c1fa42fd92fa256c28d808f122e17f461d861505fa25d42b88945094610c44c185f110021eec4c3851b011e02242a88f0908aa12da4c3d1050aa640ba17ec91712b6251428d845905f917be344817712fa1ac435b80ef12b624b428d8021005a00ac29785ef12ea134c2668571128a128c4c389e7122e10c44c185090b461f3c3fb82b10c621b1c3048c5a93cf03bc344895b125a146c2f7894509464a5c4c3c689004200b44a2897d12ea15c400c802b00523b3c29786151306245c4588fdc930710c42fe93670a1122c60478089077e119a2f7c17728521a244be80ef12b600842f7896b125a023c0168019011a0fbc47d83d509ce0e9487b90a70bda43ba2f7c62102ef1a24077897d12b6261c49680bd017225142a68531094605dc89c891682ef24b425185310d5e023c045860b1306279c0bb88db02ea401c2f393ac82ef1abc496808f00520064046808b02ee0ca48b5812511620cd415881170d02352c2f78f7493cf02240148019011a022c7f68eef030e04947ad49838946023c04486d1227211ac48b48ad85023eba22dc21904423d3a077c689066e245c22d80ee8f470cbc779445b8a2e2512077c0ef1b0a223c19b891712fa00841f788fb128a10c42fe809524f61ea422d840f08b91aa61aa8c8e85fb0fbc47d40ef85fa25d42e980ef12d636143d142fd817a25144ba85d3066e25f44b589170ae217f4218860924ae18c41af942b0c2a236c496817526d103be05e80bb0c7218dc36686d90c590086077802105f915766b98f2084d33afc7dc81871e6900868d88893004202e405e80af017646c42ae8019011a00ac0458e15069e403433086a906da09a40f786a58432088410f903e84d3022400c808d005609a435281f485fb03bc10f8219115a236c0458b9f1c2a0d3c4588335130e0acc34082fc915b25f4077821f0442361444788a98bfe4fc46e087588fb3491c7924177857e3bca077c177236203ba195c08d01160afc19547d7830e3b02077c0ef12ea25f401580bb040e05dc0578019011a022c5cf8d8511b6223c11587d724320c244478019011a00ac0f793e281df03bc398d3350032160e0158d8503dd05de07781770e62224c0158e151846160a398c17701de1cc43d147d79c6a16a470d47a380320234015808b0c123834449836b22d61e760f7866b0b311cc60bb8731011a022c4498e31069e0cac1b6879d0cc21aa44ba47319b0a02bc00c92191c1a1f5c449417781de1cc43d1817711261a94057801924321f5e015801903de02ec10680bd069e22949ee88b112fa223c4c3897503c2185c82541778e62224c1a781768d4b022404686110d4905de3d1873101de02f4044808b27ba1e747368177042e370c6fa81831c011e8e39880ef017600ac1028583817602e4046808b1dea160c346900c8e631cc4077479d817602f4316802b041a38942d481768e6302240468e15012618440fbc33304dd03be07781f68d4b0cc413741f78d1225ac2e98975017a02ec05c8021015e0234045855d0b8e18840fb85838cc240ca0f9ce810b063a32077c0ef03e61a2c0578019061a48620f9c1f301dd1a1e275892c83e725ac0578019011a00ac045921912fa2e7c6c2830911b607cc44781e3087b08ac8264437830e0b421afc08d01160d7c94640ef81de10f421b91b112e910de07785d3236225aa0dece0f1c1503be21e81bd0d0e03bc0bb85a90d4a25d2203c0bb017a18b20bbc0bb017a18b40bb41f7a01a38320bbc0bb005608340478e27011a07da077c0bb00560834047808d01de05dc71381f78f4638bc2d2897082ef16a40bb40ef81de16a4344897482ef3ec44ba40ef817600ac106808b1be202e401484071bc205140bb80ef1b9a057c70f4177817600ac10684071bc20344189808b1be2023c71381f70dc638ac28381a302ed07de05d802b041a101c6f080d1003238c40fb8e0b0d4a51a2203c0bb0056083436a879d1c561b8c0468e1b011637c471083150502))) (q (ReplayFast.packedGroup 6 0x39fa69cce111d01341e39492df07c530fe74a80b3018a051c3298dbb1cfe48640a8801d1cf63a2461f8e8305e2081261fc6531b76051c0598e951cfe054473d81ab1cfa0a1402e808300fa0fdc0ca8e9301be327a329ce7f068f056c74a423981b63a4a0dbc00d1d0a0f942d08d3a817f36ec06b80c5017e3a6c0db821f1d02244469a8c3f05aa1684747840b068e3a5c0d78e7d0ca61ca48af92df0e1601c400388231d2506de0db8dba817f36ec05f81b784423a1a05fcdbb01ae06dc73e81af1d2e121411c8195018a02fc05c8059189a312c10f8e811d12072448883471a6a0b5417982e71d1e16e4337810719ce3a346838d3927ce1c1261fc0c50b7e34a21a3c0d709020d1474941b7847236ec0db8e8f0906389c1a341b7825205c40db8c4d189630fc11c8dbb1a7e0d1e0788083032a03141a342399b760a0c144827d1d0a3a2c74382391c4938ae16a8204847347f41ae82389bb716fc6ed8e991b76389e0e48e25843e3a026edc1c9053200ac00e921900f2389474783ed1d32325c0b4836d1bb538962bd83db1ffd388e0d28dea923339ec14682071232039c03c9219028e0a3410382d51d2a39fc7498e2107de3a3a710c0df1176387646587b50e51246673d804b1d120c24073807d1d2639fc74c8e95084616fc74d84791231349610f8e811d120bc48fe471588ea1ebc9238ed8801f3494749400b834a016c16d800924961d9c93b800f04010026004800b0e2934762d083f707de3a3c02f8d1c9c3706640cd8e7b05f23a2a70cce99016e02cc05a80af1c2236ec6f88dce9c23087c74c47659d2611d423b87651d1d383e8fb92f69c1732247444e0385323134625802f020a380c3378dd30d260832701c02f053216dc6bd820c993f11dc64f4e019d1222ac7404df98c7237d636685689be71ebc3d5923527d137c603080e7019537be0cd827b070937ae04282812495339e3a38ce69bcf3a241788e7a9bc70f846f0c5a91d3137761b68e889bb73a046e7c21d1d0d37360738e87043a3a626e1c0e1093937062008e949b030bc4744480b8506202a6bdc2eb1d1135ce10b8e989ac308bc74c4d4b9a361eba6a1c0211d3134fe23c8e928ecb135474b422f84fa038423a805f0806085c10e8e891d063a044558e7f1d16066c3b28ce306f600341c08ff9045e3a442aa844b26963a5a3b2c765043a3a047448e7f042e3a0c4558e8b0336038413e82a1048611d402f9247249602145858e848ecb169420184750eca346e92383e299bb36ec2048e9499871b8c9ee4cb388ea3a4a644c36d1d15320e74c82131d02320c7444c7d82c23a2262ec5ab06fa120c1f249db9986254a1ffc3ff1cb6101487843ff87f20ffc73849558d622552277c4ef262e4c9c27c84f313b5316e301860114a9313e27884f7177521ee758887a987f133426991c09877409470181531f11307e0a9815902b63c4a4f3c47710cd264e4c9943e930f4f0c66e4971828635724b3c10f022e263a4aac6b30d6a2c7249bc9371ee61144749493788aa113474849279c5a18b2490c03303aa4cc41eb491981be155c20c849d0f621d0c7cf4909a46a3f7a42dc85b1ac12416023812491eb19cc16e48cb88ea155c200849c9183007c1fa48ad810a22b245dc1990261126622684990bda226e3d686d70871220e02a812490f301340924499889a1262434c6db168d219e06d8c8890b70b2c63e4855987e0b2c60f4853849e009a427ccef08d200441ef479d8f3a419484382111c991e763ce8219042638423ced041043e387a3b0d3b321651a969af81f088b7373c22d8ddb042a3d5222dc45b042e37320dece190ec21a940de47619c32087410f82131c391cbe30088688d17180451a430d8d160c32389c0e7087b012c03c432b881e43f2126c8f51162243a077c5fd25f900861268d850656182438980930612008400c808d005607bc99a80ef12e2233c0f0843c8e270064015879d0f4500862eb80208bab12a48f0432b804217742ea86b3049a0064046802b03ea259c6c2888303c20cac465809304560c24826432b92ce361444185ff0f460cac15892948bab00a400c8713024a0084397871302161d84482832b12821ac42fe85d50f5307747ea45d58c12008499a859f127a0f042ea47618042023c23692a3126e176c475471380421c4c397c5dd126d1c4e01087130e5e333466c893309e623aa397c0890116114a389c94106561c4c48c45d58baa23aa389c1171241181e08b948488db183c23645ef8456023c044808d011602547758ead086205d446b44539a7e3c8a126c24d0657147c28c8e9f066e24ca126c021011e00a400c832b023a17bc12687610c1611b4951885b0bb6213a126c019065600a408e8ccd021e00841958019005204742f787a9196602bc044885312aa06ec7518e7f049a114c42a86070e261cbc90c8dca90ab0064015857f0b0207d479a4853821e219c01047a980423e643b084f7199a24cc4aa843112111d8642a88510862218a2f7c08f0112022c3b087a918ba3f12195c0190052048c4c38853004232cc3d488c10bde249c35885e70f8a20c48ac8809103e1efc15a82b3232a493c45d889b05a60cac43c49879182008400c80290246214c4908927924e13c443149218f5232cc30480bd0176022404586b10bda179c4188f3322b220243df864d056a) (q (ReplayFast.packedGroup 6 0x457c000870b0151315669f8e9b0b7e081a3cbc02f1c5517b613c80eb005e1d9c1f0c2d5041103fe16190de801f003c07f8e9b05363a0c00d80b505223a1c10a8c7d1b7508d662a8dba81ff08d40078c5d1d0e0a34741805d01fe39f41f0808304f21e5c96c8c83047236ea11ac0ff1cfa003c62e8e87051e3a2c1458e85062a0a3474181c7019209e40189253046a17b46ea4c5d9c6e003c05a801b18f91b6e6b08e9287c303fc73e81971cfd04067008e82801f003c74583e11d0635cc6ee8e86801f03fc73e810101d600bc19a800f18ba487c707849109161b6c74b4e0f87c23a0c0148e019a4e3a626f1c47b1bab4bfc7484d27812e085c10c8e871be236ea36dce911baa0c5436d4cdd99663a3a62ec86101fe39f40d083e11d06017404182790eca03d2007c00f10c3336c74946db84823a12007ce9b01fe39f40d083e11d06017404182790f2e03d492587db248e04dc0078e8f18ba349c74683f728323372007c0ff1cfa068426a8e971d2a1b6c0074797820203fc24284831d2e45ec747424184823b8411d43e19b020f822e0c5b90b8219ba315c02f040d0f86017820484f309e413a802f040a09e41f08e9b05121c821f0c27904ea03ac0178de3091e12442458e931d1e3a5c74883e1041a0b546e0862b1cf63c448b08f248c5700bc13c827507c208346268c4b01fe040c17d82f91d163b9470743e19bc6123c747848b1d220e042488e971d2609e405580eb0062006c0118029189a312c2d08e9908060f843cb92170c560c4c9878dd50e5a041c73e462b9bc618ac2d0848b1d22124474b848f1d1e09e413a80eb005e025c1208e8505023a2c1b3886105aa14ce2998e7a9bc709e413a8023005200bc04b80cb1bc6090474282811d1638647004de3805209d401182790062006c0178c4d18964c3c25882070e5b16dc9ff42879dc22c2c196427984ea008c014802f012e3a0c13c827f1d0e3a141438c7f04750a1e741827f1d0a09d40178241050e3a6c2458e91091e3a3c1c084911d2e3a4c13f8e85050a3a2c05580eb06260c8473e8dd50e5a491c6e08de29c770db474347499b76106c2a88e371d0e3a6466d87491f4a3a0410c8d351d051d2623b8cdb0e9138de6dd822184423a624f3c55113cd226e23c8e91126e350c2f6837f1135173616085cd2591383e1408e84904706940a788231c1e38d666d80a9815201c2411c1a500b6336c0008007000600ec0958e810e5248d469a92df0b42208c74785bf1d3638ce23c8289249538c61f092471c5f1ebc6164e27a5be3a340ca8f291d1d06561fb855719b606526a1ccdb1d2224dc2398496993f123c04b82911a8637c2493c0d702b601c2329c5a107c511a623483de875b3a64329838f1d220e1c746837b1d26119c49b84731d26103c66d8e7f1d2a155c59e84970f5e1e4c1d68e81118e37e2329c48d1cfe4f6c26a8e951cf6194c74185bf1d363a6401087071d2611e44934707812e09d413e8706924f066402d8cdb0aae10646f9849c8e0f37c474346539d32084c10b8e81118e3a1a05fce2f1cfd025e7138dbb012e0fdc74980b31d2a10f42068e8c8153107474c40979d2a02fc7418e93015211dc74b81b51d1606cc73d8e7f035e1c1c3298e8f08e63a4466d855702a2025c39487b5032b38cc24f40a99d26065473f80a91d1606c40d681b51cf61c1c74b8e2f24d21ca43da8c2c81533a4c66d8927015239fc05f8e8300ba06541428e311cf606cc64f8e969c6302fc7418e9319b60a140054e2f82a23a52054ce9319b602fc7418083015239f40d581ad1cf6002c7454cdb81be39fa493c5a10ca63a3c74980bf1d06031c0628e271b7639fc66d84211d323a3474a85a70aae3a6c4938e311c5d38ce22584409c63194c747838f1d8d38be74980bf1d0601740ca80c51d2224dc1bf84970f5e1eac3c98385206209fc13c8e811d0a3a1c0e5825b0475336e73f86531d1e3a4c05f8e83018e02cc1fa8963003e0e1c748846700ee021c6898147027639ec66d8e8b035a06d473e8e970a0e2cea713c0bf1c4b3a0c62ac2191d31249e0418e7d035a249a329ce250ca530fe1fc8c548ca73a4c3298e7b1cfe06cc74b85551d2a159c61f840102762702712ce930ca639ec0d58e7d0106065405f8e8300ba39fc06f81b11d160a140d98e9707ee327a61fc6531cf606cc74b81b1187e3a2a70ec7af0939194e74a8e7f1d26037c70e8151017e3a0c45d865305b63a2a708c6cd0c71376e06e8e7e8ca706540d881ad0ca639ea390cd7b1d15194e3839268817f02cc06286531cf61c8405f8ddb040a007463ecc7d2431376e3298de68e43194c73d80b3018a051c3908dbb243200746c082048e43194c73d80c51d1234e417889108ca71c847088dbb0ca602fa390c0b3018a081400e81c90e42051c90c8d391b751c860e88e85010a0314102801d0416016c05980bf00f239fc1fb8e250b7e376c74d8e951d263a2c141847901be155c39093f69c4b0314102801d016602fc03c83f71cfe07447428085041616840ca8e8f1d26037c23a83e3109e1e6c140915f1d1649a40d687069c233844059820305aa04a473f8e9912323a1c10e8e8100920c2c90c81f5028e15cc74a945108423a3c7108e929c2302cc06282070416007490c83091d1102fe74c8dbb018a087c7408e8912220bc41758e7b017e) (ReplayFast.packedGroup 6 0x327c7438e99053604ce10b8e8281eb3a640108061000203d42d085a70b4a3a0c7478d3b1d0a3a4c66d847902fe3a0402481c91a5200d405a837b070e0e3c0998e8d1d220fdc24c417f9b9a3a6407a85a10b4a3a3c74985a71d0634ec74280211cfe025c09983f708423a3474a85571136121c96a8dce826701e467088c081eb3a4c74a80f51d1e3a642018cdb090639fc6a588ca81eb3a6407a80b7090e3a4c74892451d0e04cc1f688c7087a3a342338d13267a07cc2078b3e8267185407a8e93248a39fc2468e970aaa121c09990db0c1a18243058a7317ea2e545fe81e30ade24dc12c4133a576159207ace990042018400080f51d0e085c10e8e831d0201240e48035070e0e4ca2840f59d3200843838e7f00c2025c073861f1be24b54742828f1d0602140e38c831d16017473d819b05b63a4c1008cdb24ee38ca006c4750332054420080f5001a213a07ac151080203d2083c48b052237c207fce7f0aae3a5207ac19908d102fe73f847509223a5c6e085551b8502a60058c54801f053c6f3400ba08a39fc74980099d120b5417882eb1cf6208c74540058076249c73f400180620004747800508e2378a002c0091d2e002c43080011d1e003c73d827901d6006c0148097000a3a1c7498e7f03320d146dd8df101ce122490c8e91028e021c6774005800a008e6b98e828017001474180011d1e003c73d827910c2008c74d85ab00163a2c14780fe80470014741800f1cf609e4075829d052e3a2c74281a505b605fa002ce7f000a008c1498e85010a09e41468e871bb6003c73d805b05323a2c0d2924b246a03ac00d8cef1056051c6dd8d1d00f5008e002828d1d0e376c0078e7b05323a2c0d282931d0a02142f64005800a39f40838105001e39ec13c80eb005e3134625886101523a6c3968023041a0b543b381a51c063a2a054ce9300023a3c0078e7b01d600bc0548dbb080a18ac2d083e30f36457c10282d51bf61c82054c0011d1e003c01782051d3224641178e86801300bc0048e8301520a6471580091d0602a40078e7b034e001473e827901d621843b380851d0a0c8480c40a99d16000474780eb001e39ec0548f110e524b7c91a80091d06069c02d827910c21d9c6f581b68153002474182d5001e000429780051cfa041c0178fd70411002643080011d1e002474d85ab1ae63a1c0078e7b04f2002c70540098046002473f40238062021c7638e90801335cc7438861001e39ec0d3827901d633bc3b380f528a500160008e8f001e39ec02d82790106067c0028e8304423a1c0548ddb0b42002474b84811f161c7c0a392df07c60f941fb837d1d1a0854a0c8dba801300047478cb3017e3a6c0ca8e8b0dc600a41108e870266008c04b800f02e200c400d800905aa0d9c98790de8013020c0078e7b033e08847438ddb0011065611081951d0d088605f8e9b001e39ec04180011d1e09e40148097052221841108df11b7639fc749814f08ea3e2a110c0bf1d36003c73d819f01060004747805b04f211c4245871f1d223a4c96f828a815302fc74d800f1cf6067c04180011d1e016c13c8e871bb6088438f92df0152122c7488e9305170e046e083de8153003c73d8097017e3a6c74381330152001474182db1d16330c74b80290046032c6ed819f04f2020c02d82210e3e1f7c0188e3d0daa14f42838dd48443003c73d80051d0602a416d8e8b1d0e04cc05f8e9b00023a3c0118029012e11c424080cb1d863a5a054c0011d1e32cc7438ddb015106566ed80051d06003c73d883f00023372099cddb017e3a6c0028e83001e39ec0008e8f0062032414e8e8b05b6378c05440ff8db63a1a05fc861000a3a0c05f8d731d0d02fe0078e7b000a3a0c05f8e8901eb0b6c64440bf800202fc7474005805e001407a8ddb1ffa3a1a07ac171000a03d401783e1015103d60008e8f001e00bc2418e9b053603fc10640bf890602a60078e7b0106067c004c0eb04f21d9a002c0011d1e32cc007800102e2001414d88611cf6067c041805b04f203d48af879706850016a0592670b8619a4084400180123a0c0078e7b00020b6c7458e891c76001410a8dba801300146dd800105aa00bc6118c54800b00241f78005001e00c400d83ad00f202dc8b284b109bd0016007800480133a4c0078e7b0516003c0048dbb1a1639ec13c80eb19fa45d474840098062002474a83f507ee003c73d80eb084202fc73f8e8d0332155c93487290f6a06546a14009801e39ec13c80eb08e212342438e971d223a4c0d3808719b633bc002c0bf1cf500060078e7b04f203ac0008471091a121c74b8e911d26069c0438cdb0ecd0006749803101520fd42d0800f1cf609e466d80091d2e3a541828dbb044204cc685841b1d0e1c9c8af800123e21c2c7418071000a0802182c3ad02a239fa004ccdb006202a41fa85a10962003c73d827901d6313462581a708ee1d9c04180091cfa3a0c08285c0815302a46dd83051d06000462ac2211d0d00060178001051a3152182c235015302a439487b507ee108473f8e931d1a3a542ab8e271a8502a60078e7b01520a2e0cc8e7e8267003c73d80eb1a1604ba054c00f1cf603ac0994001801e39ec02d827901d60004147828b1d163a140d28085060a21849254001801e39ec13c80eb004600a404b80cb1be203347498dbb1cfe053c0cc812b1f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21043bf87cd27120c6a11ac489046911a697f8466886f057c4bf8e2d02890fb607e91c887cb013404f43e18bba2dca1d8c6050c02299a1d6cb8f0c0a29b21c9c4e918550e16024807a86fb1ad43a94367836a240a1a3c52b26f10d163059126860b17ec6bf42db8c1a42f214ec3a71fe908e6321912e844309b411c867b17b20884481428b8d6e12a466594770986046c08c83f127864042110c26d047219ec5ec829d051617e433e826d159608e41b289330142088433b860314ca1c8c63f8634853b09b411c867b17b234cc145d42917ad09b611c822107cd08e611086790c8218f45ef823917ce17740f382cd0ede1fbc2c48601252e2e4212cc57907e2170a0b5c053009205aa11cc26d0cf2096433e8ad50cf62fb42b986731292251c33b85c307e60fbc5b085e10472434c13c92a6847319e433d8bed07de2d841f983f1129219f456a89470cee13b411c8bb900ae09e425493c31ad21702136c6790cf64cd45f642598cf219ec5f68573275508e6276823909522ee211cc4ed024e2ee2110c67904422f7c33c86150cf62fb4312862317e2096499a92a700ae07742b98673129219f456a89470c8219dc31e823904da0b343b787fd04f23bd4a2093c3051600d40f58a6f0bfe17cc1158b210d724aac975870f099a1582145d13f1ba509e61738203115651c413c426d8c120fbc31c8ef526860bc46f8854309b908e633c867b17da2fc412c9335254e015c2b98673129219f456a89470cee08e434d85e116c20fbc1da8ef51ac64f5c9e182030962339a11cc6790cf62fb45f88259266a4a9c02b85730ce6252433e8ad5128e19dc6b48239040616fc13682799ba6339a136c66d057e0b0c17a84e5164243ec8e590bf21460c547fd42398cf2252433d8bed0cfa2b544a386771dea51049e1823884b319e45f385fb0c8217740f3936e847319e433d8bed07de2d8433e8ad5237627bc27c90d284431884110423587124bfa117cb0b291d088633d8bd917d219ec33e8acf0a82480c58d8c8f06ca0cd4a158bb3127224f432094ad0a46211c53482ad043b183431c421780624012106d49f29450806367837082b30cbc1b941539ece054c78b81591bc9054e0a9814d1ba107f6155837083e70ffc2088e62837f019400741b79e7230ea0bfc2b50bf607a4a46822b086e1df2099c2b32345041e25494128203181491640ff8c0a0254292912a81eb0ef47ec40b18c221672054c65d0cbe32aa038c76d25dd00ee1158318804717745fd40098d664eb2002c66b0cba0bfa001c0f902f100060008003016e02d40578e93020232cc74780231b7611e474d85bf0151000600080711d0635ec0118dbb23b234e2000c0231b7638940048e8700023a2c0118dbb23fa3a0401d8003000a39ec73f814f1d260694066805903a23a146f587091c69002600080231b76086c10a80091d0207247414097816a0812004c003016a008c6dd8215040a3a0a000c0011d06008c6dd8e9300123152007c1c919cd002601180091b75000600180051cf607ec74580cd0002025c34b883f060e39f415f91ca800b008c6dd8e7f068e00140388e828017155429d40059b02003c0118dbb000a3a0c0058693016100160018e7f01ea3a3c26a8e97033a3a4c23b8e950aae008c6dd841b0ace0014066805901fe04cc1f78aa511de041a099cad90ea2041e0fe838481ff3a4c07a8e8f1d2a135474b80230b421d2207ac00524223a4c0118dbb080a11d46f083e2816300149088003001e3a4c05a80231b763134625800b0b423adc2688e8f0eca3182002ce950006008c6dd800f00e23a0c00586930e0a39fc74980cd016202bc0008c4d1896106c0ad8005285e3a0474691fd03920bdc6734071804608d2007c003004603a2001c003004638da001ce8700063a62004c0091cfd000e0118dbb0006168407a80030042025c2d385a91d363a3c148826c8007008c6dd800300ca086474140038042008c6dd8001012e313462580030432087c0388e831d023a2496a91fd03920bcc455847105ce08e46738e8d082e03fc74783b1001e39fa07fce8d1d163a6c246848707da3a5c3768467126e21a207ac00b1d0502fe8e082068007008404b82910196000c038c0231b76086410f8e831a6a3a02001c0211d26008c6dd848b1d22123c7478d3725be1c342488e97083a336c05f8e830b7a000c6928d0b00e1000e0118dbb000231346258003007a00ec7468e8123fa072467382d505ee14ca05fc023043236ea011c09700c23a6401080f51d36041c07f80231d0e0a4431180ca80473a4c07f81070b4204cc74780f51d363a640108061012e11d420180230536032c24580bf1d221ebc1c08e1281ff041c74c80e71d0e3a4c0998e8f080611d42d080ff1a96370a083ce99004205fc7418107016a02dc693410782663a3c74c817f1d0616a407a8e9b004239fc030809700463a1c14881071d26032c7488475080612441c08e311d2d0656025921882ff03d474d8e99004239fc0308097053651249ad8d291c3600747408dcd0196486403c814707ee39fc07a8e9b1d26124474b855519b611c424e87b10e8606fa099ce9901ea3a6c64f8e87026608747404133832a3a6407a8e9b193e3a1c0bf80b51a5204ca0cace9901ea3a6c64f8e870b7e04ca0bfc0f51d36123c74c802100c2025c06580f51d36) (ReplayFast.packedGroup 6 0x124066c1c903ea0efc97340ab819a1d9c13d80ab005200c407e82e702560a4c0b190d08527368407e82c30392012490c80b5052634a2173c04911ea0724030814702a248648698dad016a14d44088d2905e6184468e412b815603e4066827b0ece10841fb81c9009204ac80081831e0a038c1f283bf03e904ae075819905aa04ac39492df01be03e40e484750ca634ec7f783fe815701840e493b904f61d9c16a80cd08420fdc02482e72432051c704808b017634a42d080ab21fe441c23d8c28815702ac03f808b009248640a38c5904f61d9c16a80cd0842037c17d90c6815702ec69485a10112022c0249219028e09ec3b382d5019a10841fb80ab18f630a61f1879b22be22ec614900a98f73c140c1900085f7066423a800d1f5e03c480542e78092072403082fa84f701240e4806104f60b9c22480f705f702bc70442e79f421e347d342939abe07d213dc76704f60a4c7d588ab1f4d0a4e02488f500c20be422480f705ee0bec6bb80af001d09ee3b3804911ea018419a827b089203dc17b82fb015e02dca38800e84f7033413d819b01ba1d9c210804911ea07240308caf1f6a3eb423a805f1f4e0a4c29a8c591a520bcc1738573015e4eec0074293809202d4149921908923e740a38ddd010a481a3b3c4210392018481a8c7b223208b2066c0cd02c6409a066c421205a40dc23a8cf3009223d40e480610a06513490c8c25203e0b5405780b5019a3b4469480811c1203ac16180f701f203f47c78fcb0e5a067c81d827d0ecd382669881f49bf737ec7004e039eda3dec7bc8f711ec609ec0064e0180920b726fdd01b0842351268ecfa30ae6347259bc6af0d6a2cda118c1c704fe08c26f8c523022e3f526f3c48b1d7937968a693aa9bc702348374d879b0e1a72624c6751891378619783249bbb3edc2ab8fb49a4f349c8a64ddb89da13a451d4097812e01e26eac061008e41da6e9c525167d012e02583d6836306c41b94dd1a2c230d26e7c5291b9b18e423580e51b8d344e3088d13246234c26e3c46b1fee11926e1cdc31742181453f4dc38c0618045294dc1a70229fc2ff8c0e9b77079c6c0cdbf1aff174c96642638d9e4cd413186389af71b442b44d73a82619a4664472782ea1c9ca138553265e1da23e0c7c11b2912e60dd84eb09710ba61c382e890071dfc3e6831b0c9a200a6b4c10b1995241625489049a4b19f47e645498d1e0e1c2a483f4920b130ca3b8d25196903ee09e8169120a00bc25880fb045a4f82692c38727b521a62548ccb28ee327c1c384c283ab12a4665874510d20ecc6928c9f278607548dd4105820a47a40d68cbc9ac719ec2eb869e975f05d45d74d61821e26c26a5c53108e1350e2a189709a7f05446e34d139a26165a69cc031003e0492482c13d02d2241496e4d25a64235bc08e8d25278534de1108fcc9a4f4f6c7214d25870e51da68ed3bb126d1c9e0ba81170e4d344e46681ed0b3d342e91893529a0b05d49be92ae99fb148c0ba84a3233a515a238c1750a3211c265cc0bb278632e2549c117152506a6041850708fa06a2670d181110532e634b921b130d11fe23f8766831b14640c687370e6646543e58cb899bb3c546ca458b821e162a5e9cc0512722f4a393d4230e4d336e08b810f13592c464ab8b10850b51542644281850a0a048354cc38f820b42659d23d179532ae08b8caa8a9315246824cab867645da082c10502f9327e08c811b00691c7e98991988cff19fc38f443781ee10da006c0df001922ee0a888ba9197037c46545d58cea1752644c5dd2911321e3579386910b148c4424c3f88ea30fa136c54f04d909663498258990714ac9c54c7d82ba45ca01bc0cf006d1cf6155873c98f70574a274c618d26510262ec14d1f053156184943692ff18344bf47238d1e1c8a626c4a928d9312e331865b29010d861b09304852b183414a42a586660a9261dc5fb26dd2ece24893c0972318048ad4b1b8666506a567c5ff26e11df6301877c94d30534704497f86663e324a5c5290ad12526197930688b3145422c47118a2a1c424a3c2c1259124e62919226926f014c8d743ff8412081c16a82751f5d0dae1b586d283e707cc1ff840908020fec72c41f383e624dc20a840d1cc124de873841b1ca907ce0f990e8907714741d384e9107524ce341894a9233081c69a85770b3123be157892291830abc31c489b8bae07fc113486982360f0c26341db8406076a430c51902ea4d52427c3ef0d2612a426d46ff82221bfa41fc61318f520ae3398f76904719ec34f4797878e4a9a3b2c49124ad1d263e28841294e18da1bbc5470a8a4644371837683e707cc87e41fd866607f225ec11709791c9e08b852303191c8634984e08e3f15c430b85ae8e0f0efc7c047058dde4082376c4e101ee321a36dc2b505a102fe1808303053202fa14ec56d05390e3629891a4814f12a466584c300aa0f4c018838d07120e1c26d84e10366057c9418145014e00fc6b7465f86920afc65e46438cfa33aa0b5c13d23a205ac9e193f28c574efc8e2935a8b13204c35f87ef0ee6162230fc60303d21fac8d985898b6216222f9c679288917b627b8c9a8b7b0e6c085921c8b57185c9ca45a78a3a4aca2d2c309237515f633582c3058234c47c0453d842e15f48c78ea08a770d647168c328a670efca3744e58b9e19ec92e4471a36e)) (q (ReplayFast.packedGroup 6 0x177425185870d1e16da2c3c3a70c0212745ba856d0cf6161c1f182b916ce1aa4555432b96b22d3428b8b6f0be22db4310890320aa0cd455382b9105a0caa2f8c4310bfa128c5b8849d0ae219ec2f8861520aa2a9c15c864f0ffa17dc115882d147917c621885fd0a2e12744c185f10a5e20046a387f705722a9a2e5c77b148516e69ce8b66853710c414d43e795f22bfc57a8af3074e14843008afd086249d41f38db4862f1fdc29782b91a8e2a82182c56f093a15743818615062e0c122dbc431074e1cac372829a87cf18541f34579866a0c6a1f3c3e71bd1157624e839307ce2cf229dc8a5138514d633d8cea8a072d4c9cc8b70897b045c5a9449d8d661ac45ae43d78d6644da099c3b711d9028610193a0802f1a2400b4067856601960858fcc804b182c624401787ae1e2425e83d7002e23942789446802f12f42e583d7004a225400b80a100c713dc030c67d0265005e2938025097a051c03280610622005c3ce402587ae12f4012806700c612a4a0140258b9623942788697004a22cc24e8503191e23f433c81131d4d140e2e5835511fa19e48df88e8893b1a5c033806500c634242708f490cda127225ec3d7109a230c4bb8f84818317f46ce402580ca018c15f8349060d005e00b802503de0ccc0608017004a11147be449d86aa0c1a241c47507bd11e62fe8cea886b1acca1643ff856634921fcc2b30d6645621f1c60110750f5e03380610855086e10d8e2887a71fa43f992630ebe1dcc0bf43898712302c2ef8b76871317642e98b7086cb19ac33086670cda17249b0926686572dbc4238a3c859f482c16786470c9a44d217dc675277612fc49b42f38d1e152427042e78aee07242cc42dd86ca38b216bc53b06b202b214dcd6512764e3a149c04700f109ee100863284f3511c5e3426986a60dca0fbc1f70ab9061e134818703063d02134c00103023b32131c6c70c6107de134818b03023aa2097cbe50a622fe207ec095000102ae04b8ccb1f321b347d183d2812f0f541e8860f1f45003e0308049039223d40078079012e02bc05a80b71a521a5407e85b901560e1c9e18279025d07d61fe832a829b43d488083f9221904d625e8117198503f60308049039223d4007809700f202bc05a8d2901fa16dc463928503ea02ac0a686950b2a07bc66881f70e1e0afc09a41f780c201240e488f5001e025c03c80af016a34a407e85b7118e4a140fa80ab077241720a6c3bb27a904d613193f881fb01240078079016a34a40e480fd012d04be8ea80cc82571a5c2708e430cca19b4066d35720b9003e00781c9015607240664103993e131a064c22d095e4622055c04903ea15cca28400f8192012490c80b51a52072409580490192486405a8d29015601840e48021289a040c2818695250a23d4990800e825715cc0fa410385863822064c1c9019203367fe935b0c6d032602481c900c202ac01080cd0192108407e8e011a6216dc47a93210cca1c8207ec1c9203607d2064c421019a072403080c8819b02ac01084210392012403080cd040a40d414d812b05b903360fa81351a61032688c8720815701240e481f5019202ac06680fd011602240818f1d1f0e061c7524103809202bc90c829b027a244207ec3b501920a6c48881c926b616dc07e80cd009223d40308d31025e33d4081803f27ad04be698935b0b6e32bc99040c9809223d40e48061025e0a4c10393df01760324a3881f50b264ef2097c1c9206a108402481f50257164c7ff40fd8392012407e812f040a03240fa8389025504be1c481c900920a4c10380c903ea04ae1df844281fb379c1df8e0081db11e424e40cd815610841fb81c9019a03b40e891fd040a51348ec90350536051c81685a100b604bc23a812b07c6491c0a68f5d1ec603f47b6414d9f8640aa097cf7921c6443c7e184831a0d03b6055842107ee01240e482d501da3de488690ff029a246c0fa8729076a0efc96f8f25220e379c80d875d040d03b616a842107ee0724024806101da3ff469d820727be4d6c05d80b5019248640a381f5076a0efc698844301d604bc88190b72152436423c80e1034a22b2097c12f08ea016c394923525be3c9485690b921c203f60708e2281db0fdc2d080fd01da04ae39492df0f9103b616a80cd01563d1481c80ed029a04ba07ec0cd084240b2066c0ab08420fdc07e827b05aa033469d85a1025610d439492df03ee062c782825f251507de2d087c882573dec7b884751a0e22ea066c3f7084203f413d82d5025202ac0e48049025634a42d08293019a140c0a381f502d20ed41df88ab0c46110c0fb8f7b1c423dc20fbc0df033203b40fb40cd819a40a20fbc43522c20b5a066c3f7084203f413d812b1a52168416a80df033204a405580491c0216540fb9219028e05a44558e0301da10d439492df019a0b5e3e490a921b243e423988ac83ef038c0fb42999dfe062c7b442938d2a02ac2108049203637ec2e182d70d9a184c3348579098a0f5a095c3f7084203f413d82d501be06640558049016a09d414d8299051a48647018147019a04ac076910b220242bc872847b115909ee06f819900b607240e8820523b240d413a829b0b4204ac88090af21ca444c23a80851a3638ca095c0df0332016c2ab800d2152440c042847924123e7a07ec3f7084243fc0558f791fbe1ca496f8f25220e) (q (ReplayFast.packedGroup 6 0x49b42fd82310a6e1f7c3aa48e5a366255c5a648e391a2237464d881f2366255c57948dd91a219f400a849d16022dcc471897716d6147c46e85fb16f9238e00a867d16aa238c60386a111be207a471c01516aa0ae45b9849d12962d1c300860691bf46cc4ab48dd8bba33aa319c6cd0c65215e2fd885691a300545578aa719122a3a466c5311efd23060ba85191181230e08b8fcc918320bc931881691672a84278899e8dc31a043e286e10eee210429782e105c61b7c0fd812910c318546f2475f8a4614645a446eb9a5608fa143c2bf036606bc143830684cf458c18340159f62005433a826716e21bac1a789030ebe25245bd8687155a0e246c44687869e0cbc3488d470d0e41523afc267002a1bac95a8b4516e222ec5af8aad16f60acc21881e705370b343b787fd053620b2375c26710c10c6e157863484cf005433a831b065e0d3c16d82670d22351c82a8b9f0d0f0c8c65d42678636005495a832f11660d3c48182db04ce1a1c3c7849d1012208490688ad0ebd1a1e00a831b256a0b6c133878f065e22cc1a7849d147a20248ca86870fda0a169778aa684cf4ad433a85271292099c548817900060a12133c34f065e1adc2a386eb04ce0dd23afc49d19522aa218dc31b0ebe0af418d875f0d6e00541998025073922ee1aa8c9c915b12744868a3e8ebf34cc18dc31b0ebe1f9e51e85ff16dd1d7e35b8015063617e419988ac86372be424e875f16c60c6c51e851f105e498c5ac8175291a2dba343cb630a3e270c3f3868686370ad400a8675093a0ccc1558ef116b214440ba882f24c60c6c19a837490c32dc400a86b70ebe22ec2fc86030c02290c4308b4491772bfc24e8b690a3e1afc3b98dbe916717e400a86b718920e7400a85f90d6e22b66248b3f0bfa2dba44ac51f19d522061cd810b19ad21a60ba8b5890c30ccc624484d8bae2db241dc22b26ed20c62b78cb68fdb0c241b947e98fd21fd49bb47e796e247345b147d38a3e2a923e8c51f15ed1f2628c8af48f1f149428f8b3c8f130ad4567477b8ef61e24227844d1ded1e2686084551df11dee77d90cb08a2430a3b3c35501260d623afd42b00290b1e0d782c68ebb151c3818374802b0054395c34f1c2a0cbc3918e2d094e0dd2381c2af0e051c3e15782d78e460b5a381c4a70b6e4e5a163c88102f20b1c98142fb81ca028a00bc01705f51bee00b8de28257005c09540cd802e0332081c0170205032600b80c88d4f005c43441d5802e0752346c017193d1a2e00b8d128d07005c65c4677802e342a0b5c01702d50dde00b83768517005c145457d802e15f21f6c01707d919b600b900e8cc3005c9c842d7802e0b5a329c01719cd193e00b89868bef005c9eb45f1802e23322e5c01726290d6600b83588b73005c9c945b7802e30ca2d7c0171db9168e00b8c6c8b0f005c9e1455d802e4c3a284c017194d139600b8d30897b005c67c44b9802e31fa256c01718d5129e00b91908903005c8a940cb802e032a01ac01700690f9e00b84ac87c7183419c43a98c0607a46f8439f8c061a2a1cec6010bf62d0a195c61322d10a6e30a938e805b355431f8752802b0054305802d23620ce414d8b4d15422d3c2e98d8916a10a6e1958015005a46c414d83a886570e74579429b8c160ce414d8aa316b6174c6c48b5c85370a6c1cf84a3093a0cac5b281170e4e33721d4cb591d920a6c66e872716c50e7e55284b9114a267a1cec02d002a182c24e8af915ea0ce42518afb073a46c4547439d83ce15b4159926522450cae2b682b90d0607fc2e98d8f249a1a9a016c2db005a2d245798b4d16a628dc0ba81e9056a139440c894f169d00b600b80150c1600b4391839d09d223ec195439d802e0a6c391860b11e20cae46082d6857737a457f402d85b612741cf928f005a2d645af8a390c0620244108d7116b6188482a9115154500b616d832b05760b6c195839f251e128c1ce82bd00590e7e14d801485772dc452184bd03d20aea1cecec919b90cae57c8aff14460c5e3018d32805b127418b802d10c10c5e24e880910c220842978d711b062aa45ba856f07390c1604e801f22a90af630185fb14810aee3e086da853714a436c41c38d1e4c3200acfb10029010e4688b6c802b070c59c8b3b09462cfc578849d002a360c2978b430bf6218200acb450946145459f88df11ba12745a0856d0b9e19ec5a185fb23da49fc418882f0df615741828043073e1f4c3c782bd0576185400a850f0b5a4b7c79241c387ce0cac0e186211206415419a829b16ba2d245518521057220b44238a388537240c19a862120aa145c18b8b5115420ae414d43178a2e360c297862109460c5c5bd84310a121f4441687fd0b950c5e2ee8316873b0ae433e87f6862f188482a868d0b6e2aac33e83e30b71070e19581c316922d7c5ad85cf0cf60f8c6a98b5683870cac28b858716a22d4c5a785cf0cf6070c82a8aa1057202b419a829b908e20b451b41c396a215bc21888e311ce180430a829b271e0e741d488010fce1fb44b985ad0b5e070c18b84a7002a4b7c1ef848102ea36ca18bc517093a0c5c4c14587893a128c2c38b7b16ee15bc2f885f70c2a168c82a882d155a290c15c90950ef517de2b784310a2e12744c1938f0a5e20046a38aad05721a0c3fb45f18ade128c1d3849d1aca16dc3f486770d221be415c8aac8b0f) (ReplayFast.packedGroup 6 0x18dc157836d094e012c05081d50b730fac9d441d58d9a1b0402580a1004207542dc45bf8bae30322dcc04b01f6028229ec5d71739109e213804b20aa18c430580a1166a1b3436085f904c616e4265c6971996132c29e94628b73012c0114427994a1fb21c1c5dd25390bd62eb8bf483a71bf42ee92a51645008e5c080a71dd2008a053c5d7041902862ee85e11099012e0258309014e0d4c39686230c621b342b4804b0612029c1a9872d07e6029c050804b06120d4c39686230c62182c5c085f9066a51fc1c183e1107214bc34a911a827335ec1b940a78d2a012c18480a1014e0abc153802105ea032c09c837328020c0411986c50d96074c1c88d391baa05b21c8c13902d10e0e466804a85eb012c18484268143012c18480a10166031c1a9813906e616e4119941128021b142df8169023624bc03c816c814319d402583090d2a0084390872d0c46282c31883830236046433685c50142170c17a83910d191cb601084a718be0de2390c04b0612008405384a7084f188c652837287071b3466540a798be0dc2025c0a70242012a053c977014e0b6c11740a7814e012c090860b0c62188c31c82af07660d4c16d80210a560e0c1dbd1e308dd0e0e29586750d2a015425f83b728e2161c648872d05fd029ea3f8b3505b629441c183e10cf2029c47186a11042178447a40a787061a544218353028612a433a947f05b629440638b350096042c010821727b21c8405386cd0a2218c48ac82b10b75029e2548fbf014e193a1c1c04b1086234c1f78749084e0e0c3fb48438096210c09049738c460fcc2e148438096210ca3f89730a9a085c2548d6d004202dc1f984811c7e1b342614973809612a4a3f869500424d8c26d814107e604742538e111f7d23d699488089087012c3a481208fef210ca2584268e930fbc254934318fa1c821d9c021094e5244065404b8096182c16d8639055e0ecc2948565087e182c1828dce8767012c30592590c720abc01086310c46032c1a98615076651fc34a874907c2238c7f2852f028650f426e85bf060d1d26025860b0c720abc095c3ef2751012e16d822f00960b6c52883b328fe1a640108b350ace14bc257812b0a7e150c1f084a70e9116e60108ca504d216e2025c04b05b629441d9947f17024e141f088e31dd1008e47d8023022e3202025c3b3079e04ac02544af8a4614948b8404b87660f3ca3f804b07de4ea41e1c0b3016e1532025c3b3079e1a541f7934309b612bc02543b38766335a117c2bf069208ba1d9c2db078608d41d9860b0a5637321d9c3c307660b6c528852f28fe0f843578ccb1db614443fb863087870ecc34a80210952136c4b88edb07e6258a1d9ccd700420ecc1e18587109e25cc4bb9023189623d24b9c3bd28c200841d983c30b0e00fc47ac3ef0baa23d4721422f973e32ec8b1822e92c7129c31c44c58cea19bc36184c4929f3c9c3d249378dfa07da497c6750042108c8fc83b30bed23f61e188fd0859246e33a83e70bed132e1e1842d008e132a47ec047098d23ee2ee8bca91eb0fbc010814123f219b2478ca511dd10d6e17f830306b6325a138c33304e10bde3638638825700841f7842b0846524c8fc894b00960e0c90c803318c212bc073812b250a0bdc33048e78a560f2426284c3076e1a321e4c52b09560f9c34683c909950e76473839d16dd23a633484cd0b850f862f083e091cf0e742fe8b3e91cb16fc39081432521238e34c85e10bba52aa46fc6790a2614c48c248dd8cd2134498e48d1876600d2466c3ef0d2e04f41168309238e390ca0890230b8523066a3849120a921a63b5845290c30afc1a4916d173d20f635a926c9017050409548038a3234120acc34902b11fde3e2861510823e4a3efc20326391f461aa87ec8f931abc3588c108eab1ac459646ff86a6032a370c3ef28ed047e07c811e8dbf148c2928b388bcb4bbc51e458189e21bfa29bc49d0dc10df600a806b16fe2ab457f837d16d22d7c242c33b283a14c40ba8803108110ee5b8849d0c0e17ec5bd437d95fe00545bf8b7112ee2d4c5af82b90d0212740ba84a3102e1e043fb856f16f501ae46888dd00d60df4644843a88e30ccc012443b86762d8c6a58b5886fb127457c8af70fa224345118af5034e0aee29882b30cfa5074466883d108216046e4406b91a2237403582bb06fa0cec95e852f0bba20f21bec33b16b211c429792bc85772be43e49249093a1f142fd8afc846350740d3c335193901ae46e88d100d6069c11894ab038e0ae419d867d057610ec3bb881f10820b8c170920d101e1b7c09481fb06fa2d3a15dc2b9067619f427482bb0eee207c42082e305c2483440786df025207ec5b2837d8a5e218215dd1b3284d08c60d3823105760df45a4443b9aa217ec5a8437d8676127423888c10a5e18042b08b388577237c9244231969a21a440b8781232a255a0d3caf915e60aec291894b15e218042ee913c80d72374468867d1936207c40e877f0eea238c19d82b91962447c49782e1102e0c640b88175034e14dc03581c78a46147c5a5406b838e08a40fd8129090a14bc33e849d06fa49b430085fb0462202c3aa85a10a7210ec035896309b914de3bf8319093a2d3479b85e516dd069e64d881f0efe0c6440b8175057220743ba867d06760b84658911f090a24bc0d3854f11ca19f424e875f06fa)))) (q (q (ReplayFast.packedGroup 6 0x453c253492f87c20ac433c8eaf0bba17847644429885224bc257421fa0c6087c725492f865e378419380f906ea0a9c11d801d024912be01186990bc201aa214c2b1021619e435786990852252c52884af22b110a64718eae821310a477a40238212008c010891b85ba1c8c1b188ef0195234e25884da86c70d8c3148eb883a70eec0e948bd878e36c241cc61122cd19de35786b1182d170e30886768acb164c06641d38ae60f3448d4109804604242b2802103a61a2c2e180230c1215946a28695266a1bcc9a145c38c1212c40a08d5d0b7314fc92b41d3804604242b2883911a6031c2dc830903a5159608480230b86182431886390a4e0abc45e88d30922159245ec6090c4622f41d948f58bae2d02478cb750bfe28fa472c4db023922f62548d428c331ac43e28d9b0bfe510a2e1c2db0046042430486190b86239401988bc91cb008c30481090c32170c66786311d96495c29f8d3c917b007c0f794048c334cd48e893350c1218e43b586970ae625cc0df86191b9d213645e84de8e4306d42a641098e42042442685b9816e16e246ec20726b64b2a426c023109a234e3049256919b0f0443448bd836a4d8a390c023109a04241848609004215f4390484d8046042416d88398c1235141e293350d2a07bc1738c628eab3c9c49146f38842003c77a4653972e13a45c24509813a1dac77644e38e0e197433186690a6645bc304867305b618c492b92f1091e427a26dc697282d13165b29227169d06fe3048f8118a616620dbd22504dd04260df80230c121d5408481b709b60bb464e84c50cd2138c3798593098d138e01181411099136e01182ff0e5a008c304850909c60084a038f81079a09ee2c38d6e836f008c0df875505fe04240db82db0c12142426d84c50cd619742bb827b05f2194c377879c8ca7008c2bb865d0cd6198c30486730042213432988cc898b18247c08599079a4d7c377811d0d2e12a426241b78c1214240db4109804618243aa850902121a6427788bd10721824339852d1922248a41cc10905b620e4995935d021220e49958023037e1d5417f88d30c1214242cc866b0cba09ec17c879c9073008c0df81090eaa182428486730b2e4b3c335865d0aee09ec41c869909de22f4296836b0ec1234e30485090242054a466c0230c12213416d935f0b2e15dc13d8335069217842eb8b6516b6352c57d4755837e008c30482db0ea921a6a0380210b2e19a42bb8102909b00842cf8599079a17c23aac3090e420f4633583d08a130e14a0c859e85ff175c2f089c484f70bfc103935b054e09ea180c3c712de504a0e7c3b91f0104260e786990046041c27781bf0c120484180884d0a121a5c304867300421cb47c083b90796161c3aa8108909b0db449143018046041c30481210d3213bc16d83010a130504284916310d2248a421c4692316119a284c0210b3e0ee428443018d2e1cb418083d1a6be1662180c30307a20c0241cd3df26b634d413d47f78042501c1e388f30b2e1fb62bb868c839f008c0df81ce8eab0b9c183472d8aea349a084c587006a0334258817b02111c869f082e7237517de146946689b7178478041cf839e0f2c1dc8309027a182401085870c9e46ec1e8c2e727bd073e184860928de165c0e782598cd64f820dfc69900464a9c99a80570ae61a543048673004225cc0df8259280e12a42fb947106a6258a12cc69507a2333c630825907e2239426d41bf8d2a15cc4b992a7266a015c1e383b90e4213bc0df8385117906fe01092a7266a015c1dc85870ce615cc34a86091abe4c840df88dd06063f9ca4747218042161c1848cbd06a61cb2313c5470dd1109e94b860b084e373a30dccd5281210b22f6c5fd086249022e1d2970c1647bc6e744578bb64242214c00f0851109e30a8da286ef2f846044297a31e4c82127c9f109d227720eac4b90c7106ae2ee872109ee0bd2025c5d72355008e01181d5009604e624885668097012c011813903aa0afc1978297049e159a011c1ab004604e45cf804b052e12442478cdf02f10a5e16d8cbb052e2e7c01084a705ee1a1c3164023809604e465d8d3b06ee20b431b8631054e0abc366860b0476007401780a3023a332c01141ab809604e41a48cbb1a760afc5cf81ab0c35008e02590550b7e1abc4168139197634ec1bb81210bba1c8417a853d1b2e008c2f680010c0a207c22b8a5b0f7242ea1bbc2bf06924cb21b7c5251705074e2b4872d0ace124495d41398272074c025897706aa170c09c81d306a60c2439685670922109a09cc1d312ee074c02581390042109c2e18d4706ee1d741b78c5e8b870b6c4a585bf0bba1c8429e85c309e2175c5e245c38a4a19e43578c9b0ea6207c30291b314b6509c51645bf8bba16fa09cc3090271109e0e981d59bea18c20e9c1d300960b6c1aa8335084e075430a87ed014e17742e144cb8d6a1d520e9c1d30096028421381d509960b6c3f644cb8cea008435b862705ba129c31c86cd09951fb602580a118d2109c2ee85bf0a7a1c8417a84f70a3a23c2390c5d713f5074e0ea802103a6189c16e84a718be0dd20e9c04b05b6109c05381d50c2a17746cb85bf1936207c40e91b3223a074ca39851f24462ec2315ca5b127229c2213c30903aa109c1a9872d091e12448e345c3a23e16fa213c1d500960c2431541d5884e0d4c010863104c6) (q (ReplayFast.packedGroup 6 0x9e613c80a7004215a46bd86cd0ace18c417ac6e30eb909e6016853714a20bd428f804b04f20bfa29bc0a71a2e008438745098bfe2e92262c4e51f010dde5e584f11401029e01680a70ad21b34077c5670eca18c2053c0a700c60d94077802d0b7d03be053802d00c631a40778365920e0f0466c857710224b3a077c38301de0ddc1cd85d706c90dde52886af101246549548cd686cb1abc2ee853d14f60ddc08040ef94a21314077836485ff294417f44e38d624e7c2748c04849f2f3c2748c00814f093c053832f0d7200b4031804b07b2138c296442b95b213a4561424f805a093c2158b811756008c9e385d70ced10ae031860b1a2e495c31885bf091614da127c023005a2ba41278b811dd2175c30c424f814e0cbc016860b24b2495c3188491091e185488f83350e3e458c26e404f809e14220e3cc4f049d029e01681c70096182405380630ea6495c31883eb09224e34215475380c6071c016804b09c6186c30492570c620fac248842b09ba405c0dc887a8097177434c804a838f00b40e387528c3301ac30c8ba48ea72e0459a802315d21a8440f87c517022e149138b9685eb177417a41c7805a018c3058d170c62495c15786150916371c28881c70a6f14cc1df876b08cd071e2df8537038d1a6e52a851d14f119b609d822c8cc3147c2928ab48beb17d450d85fb143917d62ff860315c10ece2ff8c10838f008c2628365038e17fc2ee83b28a6f19f401186a1223e207419d911d0bba50eca398b18876f19242c643b395ca2b5c2748ee8863f44b452d85ff178d00b603192890059084e2918525156104ae3498c62805b00b428880630bba04ac2b4929c825731a44a5851f0a462eea016c02d14a204ac2ee8063129631a4538922714b504ae03185ff0c06252c6348bf7244e2f1a016c02d0256510c1b2867d00c6177418f8a7d1b360acc40487770c0e465452d924304260b940948e06825700b409583658046177450d402d805a1774038831f8d6a1ac418f8b2d069e240a13cc67d0bba1d4c3588278805b00b426280ef8d6220248ca80230bba51ac55b80ff059a4a94114864d05622a641978acd22d605c407742ff804651ac63c402d805a04ae0318d17055e04ac3058339063e1f144208063252e188c68b82af076618544a58d0f05fe14ac1de83b701e90bfe0f883ef268604ec11684dd23f24a2c258852f035e04947c9893709d223ea016c4c50c160ce418f8063252e1854011882f0fea00b495a92a3085e0bfa18fc5dd0f9100b64a58023038e00b427485dd15ad071e01185dd158100b626286b110121eec01684c50d6220bc3fa860b00c64a5c3118d17055e0ecc30a802306ca071c18f44c580461774570436588ce4a2c9a1431f885e0bfc197885285ff36d42fa822b1531071e03180230cb20fbc1b2406b8c0a17f454140638bc212740e3806b098a183429b8063063e23d4292869b0bfa0bfc293866085ff149418f82b30cfa4fb4336894d05fd1a6e03585d716e919b618f9407246212740108809232a21a492183cd03ba00d42e3947a80c718343fb866d05fe0c7c03193ec8cc320248d391950cd24ccc92144c58bae178424e81c700d6008c5548b75147e23c415984c50c1219845a0852522b2043c4e28b5b10d210c41cd81008cc3008c03581c70bc22dd433084c5947e2aa424e8b6d098a144441843018c1a0c02336c609078e345c8a4876b259d18663508619103d198608381c68b8f04dc39641c780d64c942eb85e1038e1274035802315522dd4159894b0c0e17f45a041c78bc201ac0e345c58a46045c6c6453780d60282262caa9115a2db2016c39b0059071e0e385d709890c7e01185d7155101ae16d806a837f05d418f406b837e01aa09ac135146a17f452041358bfe18145a1406b8a6e04d401185e10d3201ac95a84b7093a17746e9876d0bba179229bc0230bc2177455344b7857a1f9a257c6131891102e9e58e49081643121b8c68d199506fe09a92a7079a4cd401086090ae619d401186930952248c4b991fd118e4bec9af86ef0eaa1982016c1bf0059087e0908000837f191425b4135843e4cd40ee94290c1219cc01185e105b604d45aa8aa116a228dc0df9243154106fe2ff849d0ed21dcc93186bf007614446c58af2826b087c99a92a700ae0dc42f0821f266a4a9c02b94290ae6008c8e881ef037e07249d58615026a1a6c274894b16d62a946558af6826b087c99a92a70bc212740ee839b004637b409a44598bfe31921b8c609065e1bbc96d935f106637841a68178826b04d42918370826b04d454d437188b217fc1b84459826a283a1b8c371026b0ad409a437195261e820dbc1b704d5087e10f80150bb60dc427684f3273a2eea1b8c21f002a176c0118339273a17e43058b8126da343c5608ae115ae2adc22c8acc843f0b6c1b8821e87c346cc977437187c20cd41b844298cda17121b8c02306e21784471894b14a217745a68aa7167e0acc290853686e3008c2f08c9b103e46cc2ee85e5154d087e0f883e108521abc011821f0bc2238c9d793b11166252c2ff86df056645644868d96843f008c34c8311095e0cbc1b882af00fa087a214c3e108521a640118021125e1784035832f1bc20dd40e882af054e171c11d80cb003a04ec84e45c78c460fcc2e3492f8d2600843358973095e0cbc49788e306ea) (ReplayFast.packedGroup 6 0xe4c28e802d26e6190a030c1c300c225dc5cb8135266a00b433e869d103e46cc92181df03ca1af4159881d0eea209c3f288250e960a7c2af8873149e07fc44d8e67021a4c6c172806d07ba0a240d2855919dd157e99a9045005a19f434e881f236631bc17d855f0bfa2a0c0ff8fbc838700b450c8977038618142ff8ab8943319f437acf4725dd01864bb802d266a018437a8661943229d431d867b0cfa19845e34a758d3e207c8d992ef252619843238cea8deb018437a802d149629d41c9c3930d66292253ac6f51496147401680610dea4dcc6d24a4b805a1a8c40f89771496366c53a46f580c225dc01681c28b6719ec33e8ad883871a8c8da8be880c3018409a897709e62e5a08ac4f30269018609a802d0d46207c8d98c11266a18244bb8b97038621cc5278a130cf60acc7cb924300c2043408a81df25720f760ff881d0eea20943fc85b307ba1bd20e1c02d0d46209c3f293350bfa12542d3852f15062874351881d0eea29ac0ff88df2636070c5d54c118c0a17fc9778ab89813496c9774a19943213cc24e878f0c86284250cca191496149432186b314c92fa60f092ef0cc231e25f0c5f126612f660f08dfe858f0b1c0564bc78c862b642798aa8978b366c40f4ba583c21c925aac957142129f62748a7c969734ec9a74677814638f45a544f18cee2d5427889ca974704d42768b84933322cc4cc4b9da6120db419248f18c02180c50947678ece2c1c4784b919af2284a106c20d1b492e0e05c80af017602f46c99219037914d653a85fb14e1083629a820c96fb27b421889d68fd31fa47cd42b98572522a5bac61501592d965b28da496e7485497c4b65885633aa5aec1e323d52d3e08588f296970bec31a44c58be21312319c609268e11a22dbc5b7094e18ca474c51f11d12d1e28f8c028a0714945d343a18742140a5a1ca61012a2e1a5a0d1e9035a06bc37443ed806a0fb407b84de967b11bc026809d08ca02dc8de4b0198b62c0259dc63d23d52ce6291851914ad10ae33d867d08552cb630086be96032e8c3028a8095fb0ec45c64af595ea076495f8adf00052bd68b5929900052bce30583bd28712bc628f89f695bf031494d4a4796f62d142188b5e8dbb52aca54908e83eb1abc36e414d829a4ab456f90f3080243aa0a6c1f5029921d643a86010c06291a1cfc39f167e181451e41f583ea43c420190e895bf10341fd90fe93eb27d413543a195be0e845e4487594b618145c141c18382369c43a43a187420e945d04adf87460e945c34a95911e08ac46d4a918a32147c5c54327a7a230e419344e38d5e138a53ec4f113f128e6574869e946b011c8a24a2589a20c0a1eac3d5081d2796621880c91ef1b0c360803f28e22792475c8eb09bd102e2ff8c2a87ab102c1ea475f89da1d7c47b4a23812a4f4a0fbc1f71b79282e1c3916493e3141c737440f93e2103c20f8413083239624f8c40f13e210542068e7293e3397420d90f291ef44f433b48eb818e30da20ec03107a9105e26186cd0b3910460b48ed6881f107420b840f082239da20bce71082e443230cc6090aee16720fbc1f704221862470c52722cd22d687d882c883b43d4878841d1cb5086e153836d0476378210ac21b1c82385c10a905a843741d410d904690e301541ea45ef91ee238445a88710bde23aa4f2c46f0bd5102e1c3880c84b7096c99f4405881610124ecc60f1891101672690d1080a431a4d2c22b0a35263686490890b52435a4c3c17505b11d7e4ec84f90ebd09ee2f8827a9307149452349738a4614645d8496f8a322f623f1c9a513f1157e279855f0fc6445a080c39b0201258e28c8aca823311b46cf8cc90232046c2f8494d8216336249bc5fb0bfa2ada497c11714bd248632484ba915b19f4456491999a2387a486c5ff1b4923ee2b8861726d51e16306878491eb147467548f18bfa2892474c51917ad238e9778a62856f11b415b83c98792504a461c5250c8521063588840916717fc2fe898c915b0acc46148698bfa44f242ec1e7248517562b985d490a7455401343938a3e3692196c5ff07250906120832c908317fc4f94767960e28ba396c30928f10d762b9872c8637182c18d428786ba0a1a1c4c69311d103b61a78766814302841c440e181c203b211cc63b0471002e23b800a8f4307243d04833802a2dca0e7c575039d0c8e2558c8286430c84191451b8d622172145c6750515126623984988203149408043938a360e4a418c05b1be51fde19a908c86c303141b0429586660a523f3c28d123108e635d82388faf03746f7400b833a002a3d0c01d12411dde28b89828ebb47cc54a47558d6a37da3a3c74727891d4e2908b908b974c4c2e54747a792376c2798a588e1f183c2cc409b8136015423744bf8cde1d1c25f94248cef13b427c89e48c8b2cd46d24581805a1ad431d86450d622c4c2c089b68b4714945d1438382564d149a443658b460dca17fc525156d09e65e3893917ed00b616d802c83570f0496740a78cfa19ec56f4063866618340db402d84f2029ca158063005a029c13c836518d2008417f81ab0c360b5c074c2af00e603a217fc063005a09e463486770706294468782fe8cef1acc358936d0b9e2fa230ccec51d561f5c7dd453d9c5a16dc0564279814e09e4010853791de0b5a234c533077e1c1c68b876b0aea11a21b7c52306dd))) (q (ReplayFast.packedGroup 6 0x147450d86af14a2190a07dc0fb03be000467481e704722c0451088c314a9077e07d800103b72b945d28a8081f725dc00092c7103e46cc0ef81db01f635f489e41dfa58e207c35781df1afa49b20efd2c7103e46cc1b7913d10ea18144ab8ab683b7296c4ab8a1a83af4a743e241c3a5de2ada0bec4f30b4d040e963881f236634cc07dc85d11e103be68a8d2f0422311205fc141017d01862548102800b198c2ce4001800206ac077800512460db4030834906a200b430481df0556466c0be40ef80c20014000892306da03ea002c00103564cd4077800100c2070c135852d0d6e19cc30488ef259e0b5c00283c519222e0a0e1c0ef038609ec2718b81005a077c4bf86530419070e0778b8100c20a540eb85731f4651ec2fc822f0b02070a0ebc29500c200b40ed81df27ea0d8c4bf823b03ad076e14a80ef17020184016933103be4fd4002866b12fe076c10d838a852b03bc5c0802d04f63e8c6d585f91b4909ee030826b86120016304933127ea237400240ef81de01820bec121250e05f2100c6170ae22692077c6a901dd0716155892281df182499a80ee82fb259c7b440d3861203ea000c061013e23046a390550d220d5435b86730c124cd40698001055e4b3c99887e7087a15243358c1d000a20341838cbb192217bc0d985b680034cd40be8061013e1adc000802d0d3204540e2820110b20e2c123821312aa144414a41c5a66a13bc18481c482fb0184354809f813e0aac0be426789e609ea109c4a90776136c13b417d813e182499a82a702fa031c316863082fb0184109800104d6099c99a82470a221b0c0be8b350d2e12a442c8115005a4d8c0a08277052b335c0858f3e84f713e44fc4277879a0eec13d426b84ce01841099335061224142d986d104d1099e109806104ce149c99a824684cf4cd430d4213800200b45d182670403018409e81d386ba4cc204fc06103a64cd404f41d384020004030821304d621640be84a903a6091c368827706f1074e2b981d3082d09de34b84a9266a091c368837506a60bb49b1417d8d2e1ae415f832f02fa17542af426b84260184100838b199a31347d98277023a00a40e9421380c2080462a89770b65045608a8b9684030804308833304d6018410993f51169084e19982e884031a64030800104b2084c5c0918309de1d1c6f48309027a0ad41ae8847066a08042cc421380c200045d1802d0426099e278913d0ebe1b7a109cd7b0425096615f834919762e7c585869704cd000699a800083cb04f40f28a3502d905f635c82bf065e0d24960865d1add00060be8001005a1824157807d0fce42620edc645175619e48eb81da847f0c2432f417d80c200040be83090c1208fc18482af087a2414260816e84672c2c0fbd163046505f600082ab02f9075e09090af20d23c3c7bd824912cd05f6030800102fa07dc12c812103ae0bec30493f5054e1674103887d0372114a12cc1f702fa0184304823fa7ea09642ce41f783ae05f4030859b0cba00041b686630ce619a42fb866b060e06e4184812105f6114a0edc3dd0a7905f68c0932b19c2075c00082af054e10f410382fb02fa07da0ebc00100c232ec984932b0c31000699a800083a750642b986730f4a074c0eb82c103b5075e34a81f9161608fc21986eb03ae1734268948e813f0e4c308833304e60a5400e93e5013d0006030800105de0cfc1bc86d1048d0cfe177800100c20cfc0308c55000216cc30dc52712090cfe1aa833f120916ce2548697027a4d8a2afc2bf06922e7c5a5826685df0184184800105de157c1aa837485df0184184800105de157e3688061048f12a46658fbf048d0bbe1ba80610abe00041a982ed05de12a49b1455f80c20c2413b80008a7b1d9ca0f899887bb4f3c3b34277999a31342548247842e2392069c39301a50006030838b0002034e9fa8294800301841c58001038a51e49fa823f0c12034a0e2d3f527c219ac99840018c12018418493f5047e000466a859e81a719dc000c121005a091c4b380011e9a3d647b081c504ee034c150876324a61bc46394393869232721c5c32f05d30d241ba421386120de2104d35b0c69079609e816882730e2c174406d8bfa2d92030c061005a4cd409c932300da084c5588ac50d6211e2036c393266a018409c9323005a01b4604898280db0184304933527ea082409c8b85005a44f4036860911de4d1c0f2406d8cee2e24531806d179d04e609c839392fe077e477862f259d069654f85fd155504e61c984e909da01840d28213005a1a641ee913d0a7a23bc09c861b11420b5c0ef453da632354c55743dd82722e5a1c9c061034a084c8fd42e5822e35647c8869c838700b46d24139a66a182431c933111de496431882db0cba04e431680ed1c1a070a0f2c0ed1c1a14f20efd13d14f22e6c04a81e11dbd070e3138702834b00b4456410d822e4dfc4ab406d83fe078404a8ed280c306ac030406781ce09ca030c061066625dc0168699266a25fc39e82ab19a20744107831100da0dd419a8067021a13cc54f8aa915562f146b1410d956a16cc56d8bc50d3d019e33e82b30d3e20743ba82e30252019c0b3406d80c225fc39e82ab19a2074410a406192ee0184016933500da13cc09a866080db4cd40308977005a2e5c3304061805a070c0308a130d46207c6cd8a1c80c300b40e180611496) (q (ReplayFast.packedGroup 6 0x30644ba8e3d27ba12b42458dc7047a14a45f591e917fe14c47f644bb866a0764598873d03ba206411ec17517d507e660a81d9166208a411e833503f2315c3c08783105a46543fe8615255e4ddc08585a311e6302a11ec60b19da076464e823c83b31a5c0ec4253832202543f041d9997608a460a82bf06920cbc69d84bb06121f9c64e8375150a0a7c5ce85ff04a607643ac92ab232a2f34a4a82d28fcf07843f0cc9d15091f46339859d0d8219ba3c5cd97004e162a3a7c1171691103e4f2840e8b5f045c563442f8072219a1fec01d28c90ece0c18efe873307c468a833d83ce0c560f08a7e85b30ecc5404075803e00cc3e88075101e253c00f8031006610bc2d789eb10be0ff40964075803e1f440c2801f0fa21ae4019880f0e9e01d43f687e080eb007c3e880330fce203c3a786630cb64a141b6833d1e4e01d41cc878b22ea27ac18a85c90b520aac16c822b147d203e3608c23281a08123f6c1fb18c11f9e00f87d102591f8654781ff15f51f4635b86b919a201e405b91db11ed1ede35f927119d51de634082e10ef2203a2f6c4eb0bd90cfe3dc91b31e6e148c19f47638bfe414a3afc10f0376404a396c5ff045636bc957472180464b82387c70f00011c66016906c8e23078445447038bfa48ea0f6c1ed03d600d2106c65d0cd60834a00470196ee2dfc30b8b7a8de3078452d41c38046070a375cbeb03fe2b4a36fc02d21251aa67658630852b145c14a469b83d21c6234ac1dd0ea9194e33986528d0f266c11589b88d07077426bc67d24861dcc41484d3805a1a7a267c4cf09ae455a266c4d3099a455a33bc473089a30ba330cdd9183e198453481571bbd198660f8d3f1b9501f6306807c883b006c20e407d984a019c03e465f95be05e495f46538c1e449a327c05900be3912322cd730001190e6cf80008c4f496c169461ba942266a30cca9512f917de010808f011a3f244be45ef878a0ed42f784e4830f061c7e381871a9e3cba05fc6970b0e02fc01a45ef8282157c341820687cf19a456483e68bdb156c3f08d948abf1a5c2af4469894e1cb2093c6ef0be103f61e081268147266c4eb81210b16028c07e43eb8c120efc299936507d611a21e5c1ab19b21bbc4d343c98c12241c66c94070fd90ef61e485771179080608b83bd0f6e3652066c5ff0401015e2cb859900ae03321dcc3b90796161a2e6c1171795171e2b485671af637e495d8373055e12b2069c97701a516de8cb81928b4f045c5e845a3822e2f322cdc11714c116160f391ec8b0312a44a386a68abf0b0ca0a4323842e0c8a29ec1430c9d119629584648a6b149454844f1827a41541aa91c5277e50449d2947489c7184c16e872303a9136e634852b1209132e06280c70c5912ee1a49056895729f498f44998cb64332244c1f101f510ae3018b5c877b05d438843659ad20ffa013c02d004d0aee1de82ba866f0cbc1a793130d720d14328930105ea1b9a013c027043717ec6994027804e0e2c1b28613043614ac33a916915da4b8c6b48f9684370d94013833717a610ac10d881e88571a8c34f83e30855086e1c591b310ba086a19bc02703fa0cda1b2cce903fa287219bcd5315d90aee1999129024d075e199861303ad086e1998adb12722b1495a84af1536261c5684027804e20b430a81a7106d009e963881f23660e2c01383370afe086c97083dd227a17ec2fa853514d60cec15d4337a56a0cdc963881f0d5e3cdc3e2851f0e010cde2bf85f512ae44b210dd2c7103e1abc9708a2f145617ec4f940278716182c29483370932185418d86351b8e009c6448488804f009c6c5836522aa1964019821a89134b1c40f86790d5e122428c926d227a17ec517448994523d9458e4365804e0cbc244836489330e2c84d852f0ac110ce28f896287bb146428f8a64872700c40bc438b805a0e2c07d81dd072a17ec3928ab8871700b41bbc0fb03ba24721b7c3a709750cfe08b82d30b0a47fa190c10b02ea06420f2c48d0e41034e06981e50ad21b441bc42fb9e7e18ec3238fcc85df00c44694133895604ca176d175007e1adc24682e9a27e1c8214ac6b10bd906a6254884c8347068c0d4427b86fe1262031c2ab00c509ae2b985c684731a1c5cf420d8bee0c1a07dc02d01f507f60f3872483bf13b417241038cea4c4207dc2db0002040c07d800103fa077c106947f253a29442658ceb0d7e190433d8773252629ea106cd4720aa1a441978cbb173e1f4419086750242365c64541df83fa03ec3958001253a077c33e8ab7143651ac54c86050ea9077e0008a51253a33ac53a81de83fb354c07d41df8d6a28b207dc2db01f5076e184834903f9075e15592b910ad070e11c8b3b19d503ee07d80010207294469940fb8002040c54080fb03c22c042d181c303ae076c5fd8c7909e613dc41986e11401076e00080fb0206168c4bb81c283af000407d81030b462a045808023181a19ec34f8ceb103e191c8d992928387008c5e582e506ee13b40698832820703ec000810300464b1c40f91b30d5e070c52881d703c23f8c16941c3a58e207c8d986790d5e0dbc675887503c240f2081c023149a2944a1940fb805a000407d81c302062c040f38ce904721a6c2c44103800203ec08181c383b64b1c40f91b303be070c52641dfa58e207c8d986790d5e077c30288f50dfa490c56b41df94e2) (ReplayFast.packedGroup 6 0xde01e89268023001c008800d1f65004601b8ee301aa00447ca40d582520f6c006907b000e055c26e854300063f6c22a9080806f4204841800d20f60fec003854f08ea110406a8715092d003684080db20fa420c0ab80e308ea10040ad87af0f561c24075907f035a3b8c01b8e1f08923e5480a8199001906b623083e482b7036c83e908311964052075d08308021f6206dc0552106001c2a7815701c603ac06d8e1f084201dc441815d09663e5484083e909f61f0c8a792290006056a06dd08101b63b8c075875902ae420c20d80370e1a1ed406780070a9e125c23b9085194206b206dd08302ae42041288e1f01b6106c1c587af0e123e94820876b0ec1094602a80e3084201e2075c15701c603ac07b80f91f2a3f6c0cf82511dc6097c93487290f6a0e2c21e8e1e8717420407183e52106001c2a780db0836047a12fc421210e0e2c9d9425181f206b63c18fda823f112c23087bb092d004607b88788017112c22882a31dc5001e84090830a0a002c83d9083210209441fb815701c640540038421089241f47ca8475033200343d588ca801b484491483df002249a2003d081202a0034842800b20f60154841825107ee387c0038ee3099a05b40d985ec800f037c0ab80e3011248ac1f2844b08c241fc0438473092e1ebc3d687090dae249c7d28007208210e43b5825f198241c4256857920f1003680a852f001641ec02a825107ee00340ab81ad1f2a16f408f84dd1fb610842118c348b7b14bc0b6842109b91336006811f0b7906b684090830aa209441fb80e30892387c616819d02ae1ec43a18e048017420c840825107ee055c07184cd210a154423b901500163e542248e1f29621c343da8441185d002e0ce80df08ee15440ab8635001606b47ed8c350e521ed42e741ad82ae03e42208179092e06b43d7883120f248d41a081308c6b037c3ed87b10b9f110424b44cda02a0e6c12880e3099a3e5422487fa899b13347ed84fd81f23282266d08108820944841855701be0fdc24fc157186a1ca43da849e88ab374461f444181c6112c22a83e51dc5108e70f815722be1c2c01b8ee30ec20e2e3b5879c84a3042c00686ab210634841c58d570e8e038c382922b20820944771438b89de4a3c8ac9341056246ec98c4293806e21e4771400d82ae4204841838b001a0fa4149842302da2702211d0810a0a420a149c38b01c60a4a1f4c0e3081a106c83d8e1f00aa01e2006d08321021c4c8419081001a41f4259815709aa42142a884fb0f2238bc80a400da10642041f484a92106420420083db07163e5426e84e10a5e1a5c34790150aae00345b58aa506820acc3bc43e98a0a420c8408401071612cc0ab89c109f605743e38ebb1c3d0e2e1fb9083210212cc0ab80e3210e00842118c690d560f94771844107d21a3426687c70e1600dc70f84210e8a40543668557119a0e2a266c1571a3e348c27d84fd0aa203ec2669084888342040718c6907ca3b8c06a83f7210612cc0ab907d08ea40542ab84fb0f2238721c5c2a308821dec5cc8b9300460e2a211cc6908460f04843908101c61aac9d480e30c5e3b8c0ab83ef0c6a274c4eb85cf13a9108e841908102ae41ec211844120fe11344e885058aae40520adcc351fb5055e80a814701c6056c70f81571f2a05242828f5082af056c70f80e32106055c2248f50809b047402681831dc5038e3628ee301ca038c3b0457980b21f5c2bc47bb88e641fa3c4c4d51f29038e0718ee30d8b1b1480a478383064052362c0b303161b123b6c5b72029056e0ad90828eb3112c31ac44f0c691c4e20c90868d8b17b47a84635888241fa201c403210d107e20f90868bdb060c0018fda8b7b060c7ed45b783163d422d1c2e7268915e63d58ed48a7b323464586d286c70d8c065403b807648cc3c042738c220594339946f06660aac369846304e5140e05c853c82cb198c8528611039e51ec2cb83bf02ca09be3b5892282cb1b1428180790e2602d40b2826e8a07463401fc03f129e22ac0c241d985b6076221ac1bb0bd908f60d3895283b32a1421a823d174e4ad459881d901222bcc2818c0b182a02843c44503847a2e9c0ec80910c1610d42958f1a83b310d411e8ba703b2041c60541d9886a08f45d392b516622a140ec8ae717d605d460a822b0572229c3be44bb8a3e043c73381bb0b6d08f611e86b1182908f65428605047a2ffc28f876d150a07649778ae68917043c0dd92ec886b2a1460a85ff0d6208f45ff81d90b462b9c28f9340847b2a140ec8ae7056608f46058603274e30543588435182a08f46058a8503b22b9c1598ccd0b7a3eca21acbcd0b46148c64c425385a21fc43b8858d0f7e248211ec60917d6252c5d3823d16624e6c60c8a850c0a146433981d915ce362c2938bcd0b4610d425182b3232a1eec64382d122824ff211eca85012a07645738175047a149c5e6888524661cda11ec1d915ce1b642b18c190a5e0cec67e8977179907e6302880883b3076459881f9174e08f454286050a061ad43b6823d150a07649e78b30847b08f41848d56847b076459882b503f2140c5d38a05021e4abc3b4877124c61ce411e857904a50d4e28c875483f307645988c1503f22a1411581e1047a42c20fccc9d06a60d540fc8c1503b22cc430584bb150a08ac245863506da2fac8f4884889172cc460a8a850456))))) (q (q (q (ReplayFast.packedGroup 6 0x498ca1493ef177a0cd402dc57116ea1d8a02cc72b161d01465df91b1157e4bbc3b4926300a22ebc15c40518d0a19c41218b0f065e4c041a782c7129101161f0881e808307844ca4011808a004400386890256008c0ec85a90082002c0c2800f0ce6086472280510bde10b2028c697039a28948ab4045808a04f4008800b0ec2003c020855f0d160f2c681876b00930a6481340458022010434b857d06050106008800705aa002c045808d00fe022404780211dfe393485190cf1ff6033c13f8041008a3e9c86b819f01e211fa020c13d07ee002c008812b0082001c0468021214609fc72680891dfe033c0458ffb011e433c02e8689008a00dc2fb8fc909aa218c86990d509ee068a022c08f0042433c04690a301123bfc05e80bb003200ac0058185002204ac00781dd0c5a22c41af90d103de113c199882b122622dc28885e70ea901060478021219e022477f824d089e4342008c00f00160fdc0e480110b420fbc1c182d50c9e0104045808d0112023c0108eff1c9a428c86790c71ff6033ca2d847b0f36491c8af83431f4e0be485f81a11bd5010633980110ae6003c0e483830016061499084e5254d004600790351a5202ec0e485ef1f02003c0e48d350b220822007d3350022002c304800e80234cc42bb92cf076a182499a85330002002c3448723088623740de801105ba129c01ec08d011200844be8917128a0d7c13884310c3242b2008d3310cd623bc01e82d6801f18c4a4b92568017003c967933108420f14721800b0be204dc90c80e71245002e00792cf2662108472186090a660004344808d0052022401082710016223c0b09286801f01242c190ab0c120044007812b009219cc2f885c31f021c1c483842111de248c16b9219008201142e382d70996120426e844900a24814296836a80a30dcc662940910f5011630481610eca1372020c30902d500f63d18892807300a4017880a806f4cdc4c6401185b61bba006ccdb05a5002e2cf8599078a065405785f0800f405407180691dc6003483d8007089618ba003c0071ea200440c08fdb2102037c06d907f001611f40ce8087000e3d440ab91631e563e52008c0691dc6003483d805100220224005852f000e038c68f8d2304ea00dc7ca8039008200f4844827d050641c412e906a8083420483e840301b641fc1c092470906420201ec3871886123c34985b5019613443378971027e02ac2ae81cd059100e600590810aaa037c06d907f0f5e452a01bc0071ea2002c840855501be036c83f847d093624243d7400d802201a4771800b2102155406d907f02ae003448c4011801642042aa80df01b641fc23e80071ea20fdc008907b00820dfc22684970f5e1e4c77e90828023004483e806904be3b8a008c3f700d23b8c00590810aaa037c06d907f01c60e0401b907b0906491c008403781b641fc1c0800b2102155406f847d089a125c3d79247090500463d780f88017036c83f800b08e64202005d0830016107c70f815b01d5002e005908901c241e40cd9083210a036c83f8087000e3d4407180111c3e00e406b8037050200f437d4011801642240709079210a001c7a880e3024a016402282810df606bc0084059a10a017c83e805b0f110116842800b2112124407090790336036c83f8087000e3d4407192b70dee01a47718089008a060404e8fdb048606bc0658291054241c201bc059006d002e0759083210a002c20f8e1f01aa4202005c0e120f20a240cd908301b641fc04380071ea2002c70f80590072035c01bd1e5124d002e005907b01c241e41449083210a001c01b907d00be420406d907f010e038c06f855727ee1ed407cc11f0c5d00de21084d50821002e005805b1f2a001c7a8818122c63f6a005c0db20fe021c84180e120f2066c14480371c3e001c7a8800b01f2056e1fb8cd08017420c07090790016049606f90808017036c83f808703360a2401b8e1f06fe001c7a884b50082492c3c9800b075500de02c841501ae479401b40e1a106001c7a881572102155c070842f1c3d0386841908101c642140348ee3011212b484480d501be155c070907d01b641fc1c0908719c6491c3d788ca81c3038c04484ad211206d406d907f091a049406584bd04ea0a3c835907101c21ecc13d87dd20f618741c384210f310356841800707ee100476b80d520f9049606d80e30eb606d425e8cc081f3062c77140eb80d23b8a06dc0db1fb6001c7a881812029036e07580f91dc6420406d80452106154423b808f000e3d440ab80e30546112c230907b008212d42068125092e1ebc92392350f261e4479d8c5d07560ebc280907d1f2a0dec0138487037213642c3835a824b420406f901481f3001c3b640eba10a3284018915481b7420c0038f511c3e00e40ab89e72101035626a816880d3001c2db404d9246231c998403d800e3d440d79015002306047ed400da96236e433b4007801a001c0088fb3007a3e5407b800d20f6420c80b8e1f082a0352008c03d1f2a003483d9083000e153c0ab870b0f8e3ecc80b8e1f082a13fc006803d1f2a001c008907d1f66135407b90210ac203ea01ec03d000e003480a908101be41ec220804d01f23f6c2a7849e809b003483d90830826421a01ec129001a001c01e8fdb009a387c0238fb30249013680a806902da013206ac157052500f627e8567000d) (q (ReplayFast.packedGroup 6 0x6be301869a835b14841b741a98cea23820d3c57b0fbd069628a93fc83470f0410941a18cd62bd20cecfb303510436291810c8213042499e4199822e128c0ba88031dce276a0cac10f0a3e4b4a03ac07527f5062e005803a80cb00b4032405983c244c2021c03b00861a244cf800b154a2abc55682db021e28440f085f2808700ec557800b154a225c4528aad0fa624e455083bd093a069436f403b808628f40ca91b1154e4bbc0ce849d0ee246543df8809032a00ec57c832f03322d3402186b90bf20e7c02c8ec916b22d8c0c58d94832b010c0ce8199106612745b88679032a1dcc41486a10dba252c1cf86be832b065455380430bc906560ce8043096e06520cfc023258d06760cc8523169906664bb8043147a00ec57c92b5073e2cfc24e8b630a3a1afc3b98285032b20cc24e91b10dbe2dc2021c03b15f21ae4419860d06620654553868103322dc4338923f0a22010c5a688e1068e2d645b1839d0a6224c40fa404380762be40cc8b710c1a1ae45b78195154e0cc441989570ede1ff40ce8b6300b22cfc5ac84310e06010a0cec195154e06645b889570ee21efc08b818b1b2a2d620ccc83300762be401692c7103e46cc5b78195154e366c6378b3f256a3b220cac03b15f2076c8d889c316de2dc40ca86bd073a49bc95a8b4c832b00ec57c88330cf2008c34f881f06621ae46cd913d167e00944b9403b83320ad44198195254a1da43ba803b23622a9c340833b05c207ec0ce830f070a07c44e188350556043c22d419d833206549528769106646c45538775067621bc4998b6c807706640ca92a50ed2498c8d88833154e0c64114873d147a00ec5b74195832a20cc8d88aa706760774155897f0e7a334411481d118ae083c3c0830f232a399c4e14199862620cc5b8837d00464edc8d481dd021603ec7cc8ec8832b078451e403b807620ca0c5c4eb0a75056e9da8adc81eb361c03140d3a51e077c02240c18ae20302057c5fd1b21027e41d889927dd018e057809f0d122ca40698b2300c650c40224063813e1a2459480d316464a9c2b980af22de018c25983830f423082069c063152e17740fe409f80c62c9434480d280c7027c07a80450046018c0ad8b2319d20664515881f07c62cac357833e82b7018c01180f5251e02bc8b794290315018e0118b250cf61a7c40f87eb01ea0114057815b03ba018c29981e71645018e582800100c5056e011869f103e46cc07a903d008903d68d88b2901ea056c59181950333008c6748a2b241a4b1c59283e31655056e05791b11652008ca1881ab164a077433d862681eb02bc46280f516460f246b040f5a3622ca4011810b015e03d41bb8b04815f027c057928f008a37a48fd40af815e1a24594815b03ba0784000803f1456198c238415b8d122ca457b85e102b60664592867b0d3a207c8d982d3021602bc3448b2915ee17840ad8199164a19ec34e881f164e23cc6cd8b0483331a2459480af15ee178458b94290f2e062e5958b0510d22c9a0adc09f15ee13e44d8815b152e02bc083816d8d0600020adc0af020e00040ee84a90ce623140118697027a51dc1ae815b0d8635bc8ab9321056209dc16680610ee60fc441488231649056e65a869709521a9c7df8905005e0b040e4828b176610a2057c8c51646056c0578b29004e05b44d8818b1bd2239c29582c1120a04f4a3b8cb50516080c0f2948e83172c8c0578b2915ee176c351881f0332062c591419982b6042c08b8f990089065640f818b83ce3dba0b6c0af16522bdc27c8b23004e176c0f3816d145622ec595867919f62c9a0b6d2e10c3e2cac40f947f0d3a19ec59240af964646c4057415b95ee2c8c582815b152e0e8c30085df03ce3f3c42e415b82b62ca457b8b23160a0e8c30085df03ce163c3f9877305a6043c18689b082b72c1459186011a65034e59485d7152e034c5d28a2a81a72ca454b81ff0cfa175c6a081a7263502be013809f8d122ca2031c29d164500fe6648000803314a441f401796fa2822005c5670a82002c30480d326b200642dc8693254e15cc99a854301a61824240863901ce00fc9a191cf199a501c00b40198a7e150c30481d48017034c9ac86890a82002c057808d00c60062005c6090c62002c9a184068033022400c802b03de027c4a2891712fa2f6444741578a8a151c25340d38a521b6406940d595864bbc52e40d38ac214a4304867302ae4cd406986d309321994331866702ca1f4411a80d481a715840ab93350a520ccc06a860902b6034c182415b8ac2182421f41578ac21824137843e827f1b44a108324824b15c43b1411f927a243c46785170ea903e62ba859c81e314940fc40eba8b2275a071c34d1e3103867fd83b3204d037e33991e681b7072c9174037806e001a06bc33d1a0101060f3804081ab182c2358dc701a703949f240cf8a460b9205dc58b043d02ae339883880ff0c240694069805a346202fc46f013a477c232403fa54e4cd42b9865b007e1bcc026405d8cd2164c26440598a5242d2028c175102d011602282db14b1011694780451776180c0f180511782070c0134051808a2eec301805117861abc94791b100e22afa022c68900a22f0c9478bc1008a008c89e85ff177d01165e08abf008a1a0c99a404597822afc5de80451ac501465df8051178200b40f08059056a4a9461d87691776) (ReplayFast.packedGroup 6 0x207c3bf87cd0ffe044c042818f004d02160418085126a087c4b292b51216449432480ae831f044c01682130ffe1dfc422818f0c3e2c6c44442138ffe1f343bf8213043e21140c7421fa0e62322106c7cd0efe020c043821f20e6083210fc77f20e622e2109c1130106021c35c832f0426211449f80fb0e3600944924213865e1ae40898083010e24d438d891f004a03ea040c21305b6044c3048217043e020406d8000810319cc3048d8b0226085c10f802d010e0204785860908c633b4833421f822600b404380852159085e7f08852817f32ec12d80bf0f29084e40f82db0efe41cc436800b00c6210446a420d8e3622fa0c7d07311a905de7cd893b1089059638d891e82271a240898177041a25ec0898845100e20143c38165111a41cc0c788d912561ae40d4420d92f61b04367871d0a4614944958915095e2764446816512d1063e04180810e7222120bbc00b12d105960408085108a1d5c3be4113810e020c3448943022624ac38d87d50e760204442411382ca1a244a185130106021c0408177130a044c0c787330f96498c28690730d1e14bc98088d88227059434489430a2605dc4c286750106021c04281130a1e1434250852f0aa61a3c16d87bd0dd22d043ae8fea82271a240bb8985022621943e787d5232a1e1c83988d9069e08fc45792ef193a22320bbc1650d12250c28986b30106021c65187d50f961e1c83988d9105e25ec2fe92b51229044e0b286891286044c0bb892a8227044c275881a82ef05943448943010219d40bb898505b612ec3af88af047223620bbc083010e328c3ea873b03290596344895882830c24278411f92062ff205fc34b1e31026e1a886fe812f137450584de80ef172c1c98328806b00d42ae823680ab015401440678a56026a02bc18523aa01e2014c029023900c676b806700ed00a604b81410d2e12c411684df00ae048433a83c102821a5ca1a8029250a0a5a014c4b1028200c400d8029005e0bb499080bf06da083204bc057028200c400d8029005e1a5c04b887128aa50d41f682ed02821a5c1618675286a12c429582470b820c1c2dd801b00f6467c25882c30abe06142e040978ce6015c00d8141058600c4014802f0d2e04841e3943507da0d7417684be80af00c4014802f0d1a015c8c0841d012e006c014802f023e0594377405789620504161801b005200bc34b84df125205dc109855f265a410c22285950b26015c47c82e884270504014802f0036032416193df267505de1848176812f00c400d809705dd05de16181410062006c01780290d1a1a5ca1a93e107de025a08fc67307721592061c5ff0a35023e007891a807b0084047400f9b0a46c41aa803d08da0084304800f1a5a1664335933b011f13bc061403d811e18243188621236200f2047cd85038100f61af845d042605dc047811f0d2a00f208fc17708ba008400081dd19d619ec08f421382ee0d7c01088cf11b6235c45b867b08f1003e48d8d851a5a003a084c6bf22b21dcc15a82d303c228c2008c6970ce60fbc084812b269200e40d3801109ca0bac17880b909ba240c948420f8ada174c21541c7804e071a104c6af00e1079610481e4837f08a40df4209842e04841fa93db095223aa0f2c1e50241080e29081e703fb18041d3825283d71444261928e82671ac43db405f8a5604cc47983c70c1e046c02f41e589521bb20c1c6bf01e605b63b985b082bf4a9403141399f6e434c0af8f7a81870224787808b2016060c81c40578b2e19cc990869700ae04e401a40658d12003606189b300ca26ec4dc89b7001a002c03140c3937200b40b680c303ca26e20b6c377135501964dc80651366079c0b641e5935e146417d810b1f32336a0f1c72305ba0d8a0b6c02d072a030e2fd89b680cb26e4032816d00020774410919501860b344ce864103bf008c34f416d9042030c4ce80230d3e1a8c33d89b5020e45bc4d684ed0399030e33e80c280cb26e40ef816d0016018c4ce82b30cfa019449c89ac80cb0194479416d83be26740b689b883bf26bc42586b30016018c28981df09c6262440485ff136d077e00580630a261acc4d581f911762622061c82109a501f62b6885d03ce174c74e400d805a07942fe81df001a03ec0fe89aa801b077c0f285fb03c621043bf91b3005a07ac00689b3254a077439e8229018627a2006c1e50bf600b40f191b31082077c0f5854f02ca00b434c833313b201f40ee93b7001901f6199816513b20aac299873d00fa13bc80c821483d726544c492a523520774085864312cd077e0f581e50bf617e40f188410f721a642a782db132a077c101898f1326259c6ca420386460f1c429846483d71ae40f285fd0bf6078c8d9802d116603ec4e9885103ba07ac96389390e4a0b3440e89cd13420ac488e83e71abe275430b9473139d07f60ee93b683cb00b435886791129078e33c802d2275077e4208990839b07344e341db8e4e08020e6c689039907562fd86de839b2724016849d039a272c35b80152852002c4e289c10cf624e444a89bf0bfe17f44c584711379073601692c70cf2207c0e689c1001600ec2fd856f03ce1c620e6cd9b137a00b424e8939112a21044df85fb13160c0401d41c983d2180c3aa41c383ba042c32141bda0b223ca0d7d25f035d06d63e08c6e8297052c6494039803600e2088c1110869))) (q (ReplayFast.packedGroup 6 0xc5c522416597f60c5c53c413992c213cc4804039895219d442783ef045a069c01c8143027202f42a64139895223f446893848193008c35181df0cf64b1c34c8c070956093c09e83ef045a069c8e38389252202e48fc80c88267252c005848882430c240b5864482330b6c58541138cea455c62391a1098d03fe3db863b0c8e497200bc68f065e1ef44a4834f06c2152c0bc926b002d020604093f680533334626802881db431c7268409027103ae1d381e70c02080c325864d0b1a46b40d640e5865e1a9419240e198262fe42428b2e8187180c2c440bb86ce360a04ec011013a02cc05d868917ca183453681e90c162e3c5f780c30c1a29b40f48bef0d9a332c950874481871d4c5db40bb802202740598015268e1a245f28339017625dc634929f0c720764985829f018607645f785fb03ce174c05787f30e9a1dcc11192a50dd62c7c34882872405030e4a284b9041e29b205dcd53067207645f785fb26164a3c40987ef015d02ce16d800f801602cc29b800f012502ce304934711de03b470a82d6813b012405981c50092354c5ab80bb0c8a027205dc04928522d6c33d867303ba135c5518023047201da059c049005a354c31980fb0a6a077416d80b31282070409940b38a6e01266a98015005a012401388bb062e0f742c28a6a80932f5c49c8bb118d200b407d81dd0a6a2e345f1936d009102ae52b8939022e34da052cbdb12722ed203bc69f103e46cc03b82d3169e028a03bc69f103e46cc95280771619028e016869f103e46cc9528b1d1b362c0a04ecb490e9e3142023c18904ad0046008868917e5004616d8a6f00220c5c5f34011808e2d8404e802d00ee2ee44a6809d005a1c9456a804716c20b4c3b988290d3e19ec136801117d9027616d81e114dd01de08b893905a6088492d40498bfa1eda023c0470d122fcc2f086a3103e1fac0248be703ce3e6c5f840498d122fcc2f080470d46207c8d9804900ee0774921407780921a245f985e1008e1a8c40f91b30002033c7338bb9023227ba024c68917e617840238049019e19145dc40498d122fcc02381dd00ee27bc0248bed0cf6043c89040778d122fcc2f080470d46207c8d981dd254a2c8411f8ad480932b542b9868917e6178402386a3103e46cc38781dd254a2c8402492ab177101263448bf30bc2033c023c68917e613b42f084f317722f7c6668fb302160e6c0238fd105b629ba023c00b17cd000e66880470166012400180e0808f01e4023804999a20122033c1e7181d01965fa81ff15ad00c65e48be5036a2b8a00dc00b16e5005e8f48179003601da006c2db001a27dc00b89d70a3a2824358899b03f2465401882290d0e32ec97789a88063005c4eb8a090d62078407f4017806200345048017141a4ad403289ff0f2e2bc40ec85710c2e0c044cd86870185019650485fb00624ad403282b5001a1ac457888130d7e03643b9878702fe266c1998755055607744f681bf0f3d005e018852b0cea0cac4cd8a090c164ad4032806713fe186c1e98f9b06720764634801680cf0c8c39192ff230d00c65048031133617fc2c5800d251e1ac435f877324a100c6018858b001a4a3c4f18a090d62019c0ee82d30ee21dcc3df86bf0bf627fc1f584ef1b2a27b2033c58b001a4a3c50486b100ce27fc2fd86bf0ee6079c169406784e600c650489d70bfa162c006928f0d621ea450489d70bfa162c006928f13c60b3c4eb89e307360e9c96789fe802f17440e6400d82ca003400b8031133603ac033858b0242028c05d80b5016e029407285eb003a3d7c7a5823b048a3d5a033c0311336003400b89d714121ac40808fb28063003400b89ed02ca00c430685270cea06a46c5817b00ca05d438b8cc70546111c01982a4806300c400589fe8063278c00689d7013a2822006c52902ca044c018800d0d720cbc32989ff00ce20fc257812102ed019e5048031001a1ae4197865313fe15bc2fd81130c360b4c3b787fd084d00c60898031133625dc4f18523141217fc6b54031822614a43098031024205944f6817500ce02ac8b389ff02ef079c63a406782f631c2018c6130666044c0b282bb095e05ec4f6817518e21c5c033803082cb063c10681650c26162c0cf867502ee00320cfc2b5031e0ccc0b29129041a042c504800b13fe07742c58f531fe105960ee819f0fe61dcc0b2819f0fe61dcc106818f03ba1ae42c581a904c232ec92189a8841b0774106925f033d0836106800d0d72063c1998a09001627fc2fd81dd0d6212bc4f185231fa908360c781dd0db61dbc3f79281033f002c4ff8a0903ba21ac1cd89d71d663ecc4f1418f801607c20bbcd8b0a4e162a0b2d2a500c9044e0858ccd0b1502be2e9920e813b079c3a94087813a1ab40728374810b17fc2d540838016023a040c1130102020c0168087010a470c4514087822600b40578081004e05dc0cf8087130102be0418113015e009c451867d0102134a057c1e70109021ea3f8086810b044c040819f0046020c4b6947f015d020e0408113010600b499a80ae8107020408980830102044c0058d630ea215cc042895f222e23fc99c8c210c4a00444884085822619e404240af8d3e19ec3a84087a41a1d42042c4d30225020ea148d630ea10206040881f0f9a044c04180870426021410680af004e059449a40af99760d2412d8f18810b) (q (ReplayFast.packedGroup 6 0xb5414f86730ce219d4012836d06120bc40178d7519e232b40cd8033001a04c401c9235104a1d043a58223044e079c702893913b900ce36486cb0d8e053c0a48c450f1a14f2017c021004a0bc418486730ce2008c00682ab03e20cf46698c95029e0524613878d18e900960108d6700460aac339867103e2035a010c673055607c433880211ace3404016833c80430abc4ef82a70caa001ca0780cb0ce219d432b8311295e19b400a8021005a01246d440218ce60aac0f88671067a0084686801508323442010c6730ce20e62003c6730556001c04680890042356c0198d151a92319c00f8249080e222c44888870c2e36da003c025000e039c7b54025800e039c16b80c70d8e495a003c671005e19cc15581f10cea001c006833d184e334c0aa9254800f0aac012802f000e19cc0f880231a2a0aac012802f000e008c6228023004a084469740078ce219cc0f88311186234041088006805f009415586730ce207c401780a101dd00be36485690ce60aac0f8802f13be0abc16b80250ca2195ca4c84a70276137c29782630c2a00ec07786730cea16fc0258fe4807719cc0f88671067a309c67b82191a2900ce15586730ce200846ad94691a2900be32c85a5004b009414686510cae3ff4073801d005601e48bc820b027a4714494809a804b34d414682ab0ce6194433a86570416081c16a801d005e00cc01282f109be13849ed83f70076048c33088550082334c64a814b18e900ee33a802505e2227a012c67510b64b7409140158d120054012803b031612740138039103e1f142fd833f12ee2d4201dc015008635f401d40438016009616d80ad0076033c9478015004a00e440f91b30f1e03a40214025815a00ec0678015005a009433e869f103e46cc07640f58e4a070c1ff40eda51e1e3c95488f2819f005416d80ad007612740678039103e46cc3e2813501da17fc51d8939020e28da076c03b16ce290449c8b5101d307840de40cf802a00ec01680250cfa1a7c40f91b325de2d549218c6f038628da056c015093a009c01c8821015a202416d82bc815b35f400a40438a3e28ea012c01f008500560568015173e05c41a48b5f02b2458c18481cd021e00945b481bb031a14bc298920116fd00960568015197608a45bd8349057e002c9d181190076523c0f3870101421fa200acaad056602b400a8331019e00ec35c81e701d22d4c0128b7b148e0a6a074c0cf155a0acc21d4015819e00ec5218603155a2d7c24e8015168a145c0384015819e00ec5218b7b0ade07a455682b3002a2dfc34080ad16be127495a8b530946045c61e40cf955a0b6c5218b5f00162da4289849d16f617fc03840ad815a0b6c52140ad95fe2d7c056800b16d2144c0ba845916f502b65af803b0c0607a41a940a7814e007c347868917de06643958b32814f007c3448bd081332c4454940938d7603fa024c4ed0091023e4ca85ff13f9021e59c8ce912e501ee88591110a0e402a00fc2db003d00fe307803f0a56190c1e38b3c80cb13b4067401f801e354c39586d5003e0fdc04e86b300ca00e445d881f236601ec28987c51272021c18f406580ca354c0cf802d0e56009c053808f004e1a640e3878b0d3a207c8d991dc80cb0194047c2db010f023c00f40659aa600b439586d5003e0fdc04e86b3251e019401c88bb103e46cc03d87c5063e13a4067407b8dfa057a032c06501f6354c056819f003e082c395802711261b541fb809d0d661a3c39182d7031e0abc07480730c2a026410a928f005a1a648d5807b09d20c7c5b2407b94e22fdc092806280cb354c056819f04161cac4498027014e00b40ee921303e2410c81082d7055220b42968c9d1de21b8c03d82cb19ca019463b407b9b3203d200fc2db00f6007c19b8488803f01ec00f8093010e15142a38157034e317c17a408780f61584244407b833e007c0138087014e005403d86a1104217840768027159a17d40b240ed803e009c00a819f010e01ec39281dd01f60ffc08589391f321bc203dc027014e115c03d4087802a1a6435b91d30dba13cc34784a908ae044c07d88ed1f321524179810b025210dc0ae80ec80f729c437a8ad6803f0d544608023033e12240a6801f00f60e3c620808708cd01ee00f801503520c24191807b07a9053600a819f1182008c1fa81a9061206fca0c814c837f0054460819f07ea20320d4c0030809069e2538636833f0ce43058621105a12220c7c6e706360d620c2c02d251e259c48682de80eb06141b68074831300e451c417f89e6139c5db417799a225fa0b5c60500e103fe01180fe82cb1acc64240c383d2030a09ccc0314ee22a403141338be21662090cd870ece3692056c3570c5202b208fc0cf14bd032601c881f00461f1489e86b30021023e6348488809313cc022403985b604cc01186a303be19ec320863f0c7618f401c83551a8e4154a3f808f0a5e18540648049023e13dc0a081df0cf619040118a0313f60b6c5678996823f047c5fa85fb0eee2b3c5ca8a7312de075c40940c980720b74a3f88c103be19ec01186a3258e13cc27c895108d21f8a01cc0230d464b1c064816505b600e409c812104ce073427b8b6a8073059406480230d46077c33d92c707ee00e460084f7140e2de44bc83c882cb032416d80230d46077c33d92c702ca13cc0b58039150e0c5c606416b8076) (ReplayFast.packedGroup 6 0x184c294805e8113058c6b6408783e6109400a408583d206ba003c007099d0206003858080f3001c1a24077800e4eea034c0071921017e003916680a3001c6c5404f800e455a025c0070da5011e003866e808b3f549a0946a805f0adc02f4021a3fa0b9c0e8820503de02d419981b68007006416d802d000600540058049005e4a9c1cd80210d4500be00c82db000600540058049005a007c574869d01a6511c40f91b301aa00bc5628841142900be41287f9103e46cc016801f03fe238c6eb92ef0cfe24ba010c8270fca207488e881f0f9a1ee48d98821009200447f4804502ca00842ff929305662b12010c01f142a21dc53180211bad000e00c82db0c120f440018573005a013409685d480070064304940705b6003c00a86450d5200bc001830b0b2607ca001c0190c120b6c007864501b6501c354802d03ba2ba40058015117a18e414f800301ca2cd429a812109e6018c08a913d14f21c44602400386da000c869402f855e4f92001c019002a000c20240218a2614c4a0e947311be156c0be83410ab2020429c81811946142c2f184a5087100660138015005e0064024804700962b040108c508097005400f8027005e00646598049008e25cc00885310f92343c7f285f921b500664a58018805f00644a580190a560054665810b0022009c00f92b5005e13cc0318bfb287605d44ed402fa56a042c013801f1bae2b944ae8a98803312240138015003200bc07d81dd009613cc26b8ad6809703ec0ee801f004e012c6f68ae4809703ec0ee80271936207c8d9924315ae2adc24a88df0021011e0138ad71f820112017c01f004e006400a802f0a56012c0238ae480970054025801109e6326c40e911d126251ca025c015003200bc295802715ae011e2f08364805f00bc2f080d2805f012400f8027196624e456080111936207488e823080330ccc013801f005a006457282b30cfa1c947e681dd0216173401780fa803300b41998027008e0064894801100964b1c1ff881f23661dfc028810b203a0262025c007008e184c008852922ce0064013802d153205d4a2f93b703ba05da023c027003e1f2401680fb03ba1c9457082ff126e1eda001c015005a002c024864506160e1405b801f0952000c0b0816319ae0f0c04b404387760f342c3404189ea005201fc6010d5e03cc0b68b2c807b180c12a403b874a005200bc2db042e461a008c03f0082005c01e803b0072208400f80110d5e0b6c53280f117161c845eb881f2366008c0198015279e034c95a80628083002c025804105b600f401d801f002219e400b8023008e03240438fb3073601a40218a668097001c02586b9065e0d12025c2db002e00f401d8039103e46cc00f80110cf203ec0ee82cd01460ac41978cbb03961bbc32f404185b600f401d8017003e00440058040808700e440f91b30e424f3c58c404194d61c845f14019800e006201fc54f007a00ec00f8011002e0104064928f0a6a0b6c95a83dd007e1c844744041807a00ec00f8011002e00e440f86bd0082010c16d803f008e2c74535883d17c5011e35e86af03aa4ac201fc03d0076007c0088679002e008c03b81dd007e03ea021c54f007a00ec05285ff05b624e452b4041802e1a5c15f8349173e0cbc4309163060e0b6c9a8403da362005a01dc2db000e005c536803b03b200f465d823917de08a40088159010a07841848801001a4654974403d807607645368017163e00f45f280830016004496180cd17dd00f601d81d914da180c0f48d80807729b400b822f163e00ec0058be50c0607a4952876f0ed203649318bef04565234023875480772c7c961803b03922f9201dcb1f266a07745f785ff0ea900be894901c802f005c344803b005e2b4c5f28bb7056600f45ee80410566027435786070bf62fba020c17f074a171201ec68915a60acc5db811705b629b430181e905a21dbc3b887ef0f7e00f44a58b8e807b0e9c1db81ac805f00ec00b801f004e1f245668bb1056624e43038bd712960b6c017403b802e00ec0138acd00862f5c016801f00221c94963804103ba207c07d873d0efe4ad4114803c808700ec00b8027159a00b439281dd129603ea020ca67003e004433c87c90e4a4b1c44a881f005e092c3bf92b5007b0c6458c403b802e1a245f282db0d122b4c1598a6d03d200ec7d98f5317dd00ee3448a6d15a64b0c0f4860324861dbc3f7803d0daa02742ef948317dd005e344803b15a60acc16d800b14da4b0c0208017001e4ad40088b1f10fe2fba00bc0410d120b6c5368bb7002e4d3456982b30c0e17fc5f74017976e045c16d8a6d128a1a3ca148bef002e076458f85710e46063c30a872c80831a2400592c315a60b6c53683ad001e00f69a680708077007c008803d01f6077416d804109ae002c29a889d1596285c559803b09e613dc00a83c91345010600582db01f6077400f80110cf21abc0168725157a2b2c50b832d15a100f600f80110cf21abc16d800b00660054016803d05661c9407a81e1015500f601684331596285c56884f3081500ee3028ee880671824299916f077e073c0278842805f2bf41d88603149100961d380f2800f001c17b4021822e2b02003c021004a19440178143027a001c36486550ce219d461085c907e613542b1803d094d00be0128021000e194432c830306da523a012c02103f6)))) (q (q (ReplayFast.packedGroup 6 0x498c15a809e80470ad4159802c801f0b6c05d80d3003215c4011805b18d2003c0508001019e02fc74e80ee80b7016c01780650d1e0664008405b8176034c011860b03c217fc02d802d024a22a430a923680b702ec069807d001e0002011c0bb01a603b4018806d05b601ac977876f0ed21fbc3ba904f1266000419a805b004503b605980ed05b6033a076c0010c0202ec0698d7f0002217407640ef9b1203b6952802c8177188431b890313c202ec39184a681d710c400840e9892a0052073c6230c610026004852b00ce00e4242802680130124036848500610006000800881cb000409c40e1800216ba006c0010019035e000810881ab00040ad40d380020762067c001067903360008b42819300042cd40c780020e8205fc0011b8102de0008b36815f00046e140ad8002162a055c0010fed029e00093cc814b00049a640a380024bca04ec0012585026e0008916813300044ad4093800224b2047c00109fd01e60008b8680db000455d406b8002294a033c001158d01960008a6080bf000453b405d80022a3202cc001111d01260008bac808f0004577403980022f52018c001161100be0008a30805b000454e402780022c5200fc001143d006616d801100022a24011800903d2007c59992a50ee6370400c934d1a99008e0058001003e009c5e88c0300322ccc0118c1a804f0004013801f12fa00b400583c918060054083800115122ccc00c934d17524bcc04a84950d7e117c39d839b19ae0c84008402d800214940178ba8804f000400f8b330002003400580a51805008e0ed8010803f000400f8c0300160004004801f18060cbc35c8079175225dc0008bd10b4e03aa00fc01f19762e7c1a48b0b00460c240fb40238002007c5cf817115120034087819500b21cda00fc001003e2f4457582b300324d3401192f30c0d008e000801f17a2169c575801915124d3400883a9036a0024019908a803f000457580010a9e2d1c00c8a89269a01c495a92f2803302cc000806700121adc05380190e562ccc952876f0ed21fbc93180af03b251fc4818aeb066a515c0ba8010803300046e0847116e5000e35c82bf008d000600880010a32008c00c801f020e017a000c2db0032008c0018c6900020f04013889319ae0f047c08053024d009e19780190046000c6348001078218247c083d1034200c2011c019004615cc01c860900064ce42d1812a8047008c00f803900320b6c0134023803e012459a803900464a3c01682db00ba019403585ff16c901ae9478b3515d200b40358b0716c901ae0168ceb175618146bc8ab880cb2cd40168065151628746bc8a2e80cb062441287f9251e01940368b9114a9019651988fb141d0176016805d149e2a1c035943280bb2cd4947802d16ca01ac284404985b6008c01c8019003e1824013852d00a100e600c8039103e46cc011928f003e01949e781e101260b4c16d8039103e4a3c02f8033002a012402e818519762e7c1a483090465019600c82db0072207c8d98023251e007c016869900be00cc00a8747023e1ac4032805d254a0ad40ee9335284e00e440e911d104a1fe45318a5d0cf215c493c8617102a16b429784a107b634f2032c019003e0b6c01980150072207c39a8023005a2e7c0b881590612034c49c8195131d017602e87c480bf0b6c01c881f236600040ee80bf254a2cd43b387c480bb00b40328a270bfe2c4a018c6ef0aee0174368865e8047002c00cc2db0912008c04b803105b6007c634805f0031008e04b803105b6007c016913d14a214ac0118d6905b6294401692c7103e46cc169894b0df9008e0088a5118d2006400a852b005a4b1c41387e50046153c86e8099066a023ca3b8ccb09b616cc1f8811b0612140a04bc5190021017e01c882100461f2416c88088063007c02f82db006200b49478023227a32ca02fc2db00be008c31585ff04f1017e4a58a508063252c24440278066000a011c2db004e00e440f80230c3e086c0138039103e46cc2bf848903ce4a947b78a2f256a24ba00dd3590925002600d8bc9022e148c01880090145006e4bb801a8063006c4bb801b015a002459780c718262f240088175012e0cec03f8ae28037006c006800901562cba00dc01b06121a5c5fc8009165e031c6098011020a076c0ba8cbf179212a416d8113062a3f4a00dc0c700122b8c07080108013031c60986af00220024006851900362fe408880b7013a2f2200dc2db0012003419786b914fe01e45d0825915c6399c3b780d900360a7c18a8a2280370024006810f14fe1ae4197807917420254008851904b22b8c73387710e72064c3b487750566031c609868106ea0cd4171815112ee00c2004c23f15c600440638c130d5e1464004801b14fe3704038401b847e2b8c15986b9018e304c357805f00364564303810b199a2f22004c0110a32031c6098bf9013604bc5e482db0011031e607896b0192031c59740c985ae0abc78f40c7802214640ba845905b629fa05bc10f26824b4457192e525a502b64ff8011015a2cbc2fc8b73016b14a402840ad821e4abc0ba876924c6252c11e8dc281572fe4052c75f0021028e6b58b2e81370b6c04d409da56a2dca04dcc13258a1abc53f823f256a2b8c6e18070813313d41c640098946303c6e0800902ca0f5c0b88b9f15c61a040fa85e9190d025e08b89da80bf) (q (ReplayFast.packedGroup 6 0x352003c09701c2007c033800d00da004425180090c06000401993192286001a004c00f008e1abc0048808801b003c02386af003e07e4004d195000f004c1694005822e01e2001c6890036000c00280bb0001001616d800303e21a2400182db019e006c83280050a56182c7cc80890e7e01a431c40058d12000c16d800f0002006c04b8005005a030a002c097000249fc00c4003800a335c1e6800500361a240018ccb001a001c349801b000a333430494071996007436184a9009e005a003c0051996006c6668609280e0f340018689001a00742c9804d02ce006c0028ccd0c12501c1e68ccb00061a24479800d003a1b0c00781370276001c041801102f21824a0386a901a6164c02681dd0da20f3400784b3017a45740f6863922fe0a7c06080e5072e0064004807b01e603ac00a90f8800f001c8ae854c803b1824007933526621aa42bb826b06ba45f48ae813b0a990036304800d266a506418894870f3900362c9804d001a0b6c18886d102a61bbc0d88144802f48e431c400592461a2400d8107003a1d14002859500a2164c0268053000600841dd8075004601a406986a9013e00da002c0050036074a002c003000a00a408d8017003a1a2400c802b0aee00fa015c003000a00a409d80f702f21a2400c801d0006001401487450776046c0ae8097002e1ae407b810b003612a401f802b058a4bd401a810301be136466a80a301a60044223804100861ac40184043886202547848dc5002a3c0a020c68900ba0a54035403f8d621d141dd868906e2023404d80110862040402c8611066627d2014c0f727a230e461b80c507fa04741e682410cd6167405886cf0e3d005e00b8005800a1b3c00180d101ee04cc00286cf079a167a002c0050006034407b83cd17c10016304801d000a012a00ec01b000612a436686d109820074014841701f219ac32e85770ae600fc068868d03c900fe00183271de60182014c01d01ee130436886cd0006014c2cb866b293617c200ec01b06ba0072011c00309521a4c2ea807700b5007626086cd0b2d006e3448003095231a416d800f003603f41e08cd905fa241c0d5860903d6042c36880a90cd615d42bb81dd00a6036c05180a5003a06742e58022803b03dca4d84c48037003c254801b045a213c0d9801d199a332c36680e70a9900763a4801b8d12003c069800318d20b6c0578001019e025c03e86af03062204022401383c2007a001c689002632d4a3b848d061201fc0a080030e8a1b44134854c8007004c0a0800300fe32d4a3b848d061204f41e083cd02d2130401f80b90a99004e00182db001a00741e083c7077650640148041008600440bd8717088e004c00d87a48083003c045808d0e62026404d8407173e034c074806f0081010e00184a90086357c0d1402980520076001860909520b6c34b8003003a01542ce857319ae0074001811d03560bba002c6c10009015637781ef023a013c36184c8803b000c02a8003079a0b6c00e881119ad01561e692ce8083006473a8e390c2e029a001c68905b6033c001852b05b602bc00080110d6614447ea88810305000e66580030e8a0c3402a403f80ae0202001cccb0006003c05b809705b600042549273012e042c01780bf1ad5000e00082db0952000c2b58097007e3ecc1cd80110d66252c05780a0807f0b6c04b80011996042c007804118d21d141cd80550dc2034c042805d00d6079c01f4041801e0b6c04b84a9000615ac35c8001199601cc02c805f00ba0204357800d00aa0104047809119fe0c7404380e9288502462fc8050811f0b6c000802d256a01aa043c48b01224e0a039c00f012e0004254860303d24dec0394027822e009a03ec07d008d008e0118c9880e7029440440639fc61a2405685691fc6042c0638689022e024c071808702ce01cc2b380630a7e032a043c56705b6031c07d8161010e023a031c0111fc61a2407780e1022e009c0ba82db01ea206419d806281f7038c4a5810b02d205bc151915110f503be4a5810b061208fc0b4816f03720a8c75840e38216038c184839081c73f8c344811701c6009c35a894b012e0b6c07740e38d123f8c08b894b00f208fc07180e1053e0b6c03280f525de099451140cb81960cbc1a587a7027d023e0d981470216153c26a813702f2114c6de81871d6a023c3e38eba810f252c085928b19aa059c2b384d5010d031e7f180fb0d12002c16d8001019e03240f886030176252c1e780c70b1e417c3f983090ee6490c07040fb9fc61a2405640f583c20192079ce7913e237f2078c0971fa9030e03580490d5e030a077c06700ca05ac03c40038d2e000a047c3f7011d0056204801481db105400a406f80de0052060c5d9002902ee2ef80148167104c00a409d89ce0052019c00f0065020e0079256810302044824063801e00e201ec2db014500c69a0806c805b0e8c00a400f8e56003c8d8803100221acc395800f0d2202ec6a980d3003202cc00085fb01060274031802f0a2600f4417864d0fea345c01680c10dca44e204ec019016600042fd80bb1b76034a041c21d00631cac00780830e56003c8d880ed013900b6035802d006103b6395800f055a0ccc3c281e2813b000405d8d530032033c04e91ed0002174c06940a1819e03ca04fc40f0029016e02782c8801f1a24007402d83d24a943b787690ffa) (ReplayFast.packedGroup 3 0x432003c6b3015e000404b800303d2001c32582b3004a019a003c00103d2018c2a78097000607f4168803900ce03343b787690ee21a0406c87750e721cbc511819303220a7c0cb80dd015605cc1bc82e30622051c1b44005801200f400480030d7209641978007001e025c009801507b200640528001019e3f543a98004802b0024001852c8027019410480388013000c12c800700120044009809707f1004e359809700e20322004c00300120034064400980060024032800d8bfe0062004c011000609640038c6f00061dbc3b8874b0f7e06946ca8009006602fa004c39b00761d1c04e80b301da00040f08225254e))) (q (ReplayFast.packedGroup 2 0x601e8007000217ec00c400785b600440028007001a00ba003c0070066002c006806500be1d1c1004007801e003402e4005800a001c30580b4800f00140058001001e0964001832f00c60044359800700da01e40248c6f0566128c34087690df215bc00c4007801600040078003000e019400f84a3074e) (q (ReplayFast.packedGroup 1 0x14005928f0002035a004c2db0192002c0f0800880170034007806300160b6c06780b7000203c2006c2db0009002694780010eaa009a003c005016d) (ReplayFast.packedGroup 0 0x1a2400182db000a002400782db000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37705 : (runProg 6 (evenMask 217) (s37705,get4 s37705 0) p37705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37705 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R Z7381 u116 116),(R u1 Z4 1)⟩,⟨Z943,Z4893,Z943,Z943⟩,⟨Z1823,Z5846,Z1823,Z1823⟩,⟨(R u62 Z2789 62),(R Z6782 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5302,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6144,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4512,(R (R Z7828 u108 108) u116 116),(R u65 Z427 65)⟩,⟨Z1390,Z5531,Z1390,Z1390⟩,⟨Z2268,(R Z6362 u28 28),Z2268,Z2268⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z653 14),(R Z4719 u117 117),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1672 1),Z5710,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2573,Z6628,Z2573,Z2573⟩,⟨Z3593,Z7176,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R (R Z7444 u28 28) u80 80),(R u65 Z24 65)⟩,⟨(R u20 Z989 20),Z5221,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1848,Z5964,Z1848,Z1848⟩,⟨(R u120 Z2856 120),Z6809,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z296,Z4344,(R (R Z7648 u28 28) u108 108),Z296⟩,⟨(R (R Z1206 u32 32) u56 56),Z5444,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6907 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4568,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1487,(R Z5565 u109 109),Z1487,Z1487⟩,⟨(R u62 Z2365 62),(R Z6411 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,Z7054,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),Z4802,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨Z2613,(R (R Z6684 u104 104) u116 116),Z2613,Z2613⟩,⟨Z3663,(R Z7246 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),(R Z5254 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1919 u109 109),(R Z6016 u108 108),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2941 57),(R Z6835 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4392 u109 109),(R Z7742 u28 28),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,⟨(R u126 Z3197 126),(R Z6933 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4636 u109 109) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1571,Z5658,Z1571,Z1571⟩,⟨(R u107 Z2433 107),Z6472,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3471,(R (R Z7077 u80 80) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z811,Z4842,Z811,Z811⟩,⟨Z1752,Z5772,Z1752,Z1752⟩,⟨Z2659,Z6719,Z2659,Z2659⟩,⟨Z3715,(R Z7298 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4035 u117 117),(R Z7525 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,Z5275,Z1109,Z1109⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z6864 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4472,(R Z7785 u116 116),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z5495 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6324 u80 80),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3234 u64 64),Z6959,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z580,Z4672,Z580,Z580⟩,⟨Z1594,(R Z5686 u109 109),Z1594,Z1594⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z6554 u28 28) u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3545,(R Z7124 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4864 u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1788,(R Z5823 u109 109),Z1788,Z1788⟩,⟨(R u20 Z2686 20),Z6751,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3759,Z7332,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R Z7386 u116 116),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z4899 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R Z5853 u117 117),Z1827,Z1827⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6789 u80 80) u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4239 u117 117),(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5308 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z6160,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z436,Z4528,(R Z7837 u108 108),Z436⟩,⟨(R u96 Z1426 96),Z5540,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2316,Z6376,Z2316,Z2316⟩,⟨Z3353,(R Z7023 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z661 14),Z4770,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1692 65),Z5716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u58 58),(R Z6646 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3608,(R (R Z7192 u28 28) u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7455 u80 80),(R u65 Z28 65)⟩,⟨Z1023,(R Z5227 u109 109),Z1023,Z1023⟩,⟨(R (R Z1868 u108 108) u116 116),Z5976,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2860 120),(R Z6814 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4352,(R Z7671 u116 116),(R u7 Z309 7)⟩,⟨(R u96 Z1222 96),Z5449,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6220 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6918,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1497,Z5570,Z1497,Z1497⟩,⟨(R u126 Z2388 126),Z6428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R Z7058 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4811,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,(R Z5748 u117 117),Z1731,Z1731⟩,⟨Z2623,(R (R Z6694 u108 108) u116 116),Z2623,Z2623⟩,⟨Z3677,Z7259,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R Z7499 u116 116),(R u65 Z64 65)⟩,⟨Z1082,(R Z5260 u109 109),Z1082,Z1082⟩,⟨(R (R Z1923 u109 109) u117 117),Z6028,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),Z5472,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2187,(R Z6276 u104 104),Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6939 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z547,(R Z4648 u109 109),Z547,Z547⟩,⟨(R u96 Z1580 96),(R Z5664 u109 109),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u107 Z2444 107),(R Z6486 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z7082,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4847,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6732,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3732,(R (R Z7303 u80 80) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,Z4196,(R (R Z7562 u108 108) u116 116),Z141⟩,⟨Z1123,(R Z5287 u109 109),Z1123,Z1123⟩,⟨(R Z1973 u104 104),(R Z6096 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2961 121),Z6868,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4482 u109 109),(R Z7799 u108 108),(R (R Z386 u80 80) u104 104)⟩,⟨Z1370,Z5502,Z1370,Z1370⟩,⟨Z2254,(R (R Z6334 u80 80) u108 108),Z2254,Z2254⟩,⟨(R Z3260 u128 128),(R Z6972 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4687,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u96 Z1633 96),Z5691,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R Z6564 u28 28) u116 116),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3563,(R (R Z7135 u28 28) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z882 26),(R Z4877 u109 109),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u107 Z1793 107),(R (R Z5828 u109 109) u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2731,(R Z6760 u108 108),Z2731,Z2731⟩,⟨Z3775,(R Z7338 u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7405 u80 80),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),Z5210,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1831,(R Z5859 u117 117),Z1831,Z1831⟩,⟨(R u126 Z2816 126),(R Z6796 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,Z4252,(R Z7619 u108 108),Z247⟩,⟨(R u71 Z1165 71),Z5420,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3057 121),Z6895,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4539 u117 117),(R (R Z7849 u108 108) u116 116),(R u14 Z453 14)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5545,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2348,(R Z6386 u108 108),Z2348,Z2348⟩,⟨Z3375,Z7037,Z3375,Z3375⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4776 u109 109),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1700 65),(R Z5731 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2593,(R Z6660 u108 108),Z2593,Z2593⟩,⟨Z3620,Z7203,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R (R Z7475 u80 80) u108 108),(R u65 Z32 65)⟩,⟨Z1046,Z5233,Z1046,Z1046⟩,⟨Z1879,(R Z5990 u28 28),Z1879,Z1879⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6819 u28 28),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4364,(R Z7691 u28 28),(R u71 Z319 71)⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6232,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4622 u109 109),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1535 126),Z5579,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,(R Z6444 u116 116),Z2404,Z2404⟩,⟨Z3449,(R Z7064 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),Z4819,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R Z5762 u109 109),Z1739,Z1739⟩,⟨Z2637,(R Z6702 u116 116),Z2637,Z2637⟩,⟨Z3692,(R Z7279 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,Z7506,(R u65 Z68 65)⟩,⟨Z1095,(R Z5264 u117 117),Z1095,Z1095⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6850,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4405 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5484 u109 109) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2230 107),Z6292,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3209 126),(R (R Z6944 u80 80) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z553,Z4656,Z553,Z553⟩,⟨(R u96 Z1584 96),(R Z5668 u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2459,Z6512,Z2459,Z2459⟩,⟨Z3521,(R Z7097 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),Z4852,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z5784 u117 117),Z1760,Z1760⟩,⟨Z2669,(R Z6738 u28 28),Z2669,Z2669⟩,⟨Z3738,Z7309,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z163,Z4208,(R Z7578 u28 28),Z163⟩,⟨Z1127,Z5292,Z1127,Z1127⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6874 u104 104) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4488,(R (R Z7808 u104 104) u108 108),(R u1 Z398 1)⟩,⟨Z1375,Z5521,Z1375,Z1375⟩,⟨Z2258,(R (R Z6342 u80 80) u116 116),Z2258,Z2258⟩,⟨Z3319,Z6986,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4696 u117 117),Z599,Z599⟩,⟨(R (R u96 Z1654 96) u128 128),Z5696,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6588 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7156 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4883,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R (R Z5834 u109 109) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2740,Z6766,Z2740,Z2740⟩,⟨Z3782,Z7347,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R (R Z7424 u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),Z5215,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1835,Z5868,Z1835,Z1835⟩,⟨Z2837,(R Z6804 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z289,Z4328,(R (R Z7628 u108 108) u116 116),Z289⟩,⟨(R u71 Z1172 71),Z5425,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z6184,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z6899 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z470,(R Z4560 u109 109),Z470,Z470⟩,⟨(R Z1469 u30 30),(R Z5560 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6400,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3385,Z7047,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R Z4780 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,⟨(R Z2608 u116 116),(R (R Z6674 u104 104) u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3645,(R Z7228 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R (R (R Z7484 u80 80) u108 108) u116 116),(R u1 Z37 1)⟩,⟨Z1070,(R Z5250 u109 109),Z1070,Z1070⟩,⟨Z1894,Z6004,Z1894,Z1894⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6824 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4383,(R Z7721 u116 116),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5460 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u58 58),Z6244,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6927 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z525,(R Z4630 u109 109),Z525,Z525⟩,⟨Z1565,Z5653,Z1565,Z1565⟩,⟨Z2425,(R Z6456 u28 28),Z2425,Z2425⟩,⟨Z3456,(R Z7070 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z769 14),Z4824,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1744,(R Z5767 u109 109),Z1744,Z1744⟩,⟨Z2655,(R Z6712 u116 116),Z2655,Z2655⟩,⟨Z3708,(R Z7293 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4024,Z7516,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),Z5270,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1945,Z6056,Z1945,Z1945⟩,⟨(R u121 Z2953 121),(R Z6858 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4415,(R Z7780 u116 116),(R u7 Z340 7)⟩,⟨Z1353,Z5489,Z1353,Z1353⟩,⟨(R u107 Z2235 107),(R Z6304 u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3230,Z6950,Z3230,Z3230⟩⟩,⟨⟨Z561,Z4667,Z561,Z561⟩,⟨(R u96 Z1589 96),(R Z5681 u109 109),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2475 u64 64),(R Z6536 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3530,(R Z7114 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z856 65),(R Z4860 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5818 u109 109),Z1764,Z1764⟩,⟨(R u20 Z2676 20),(R Z6744 u108 108),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3753,Z7321,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4216,(R Z7588 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),Z5297,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6120,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z6881 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R Z7821 u116 116),(R u65 Z418 65)⟩,⟨Z1384,Z5526,Z1384,Z1384⟩,⟨Z2262,Z6352,Z2262,Z2262⟩,⟨Z3327,(R Z6995 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4708,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5701,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u121 Z2547 121),Z6600,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R (R Z7165 u104 104) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4888,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨Z2772,Z6772,Z2772,Z2772⟩,⟨Z3789,(R (R Z7358 u28 28) u108 108),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z7383 u104 104),(R u1 Z5 1)⟩,⟨Z958,(R Z4894 u117 117),Z958,Z958⟩,⟨Z1824,(R Z5848 u117 117),Z1824,Z1824⟩,⟨(R u62 Z2790 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4232,(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5303 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6148,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4516,(R Z7832 u116 116),(R u65 Z428 65)⟩,⟨Z1391,(R Z5534 u109 109),Z1391,Z1391⟩,⟨Z2299,(R Z6364 u28 28),Z2299,Z2299⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z654 14),(R Z4720 u117 117),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1677 1),Z5711,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,Z6632,Z2576,Z2576⟩,⟨Z3594,(R Z7178 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R (R Z7447 u28 28) u80 80),(R u65 Z25 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5223,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5968,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u120 Z2857 120),Z6810,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4347,(R (R Z7650 u28 28) u116 116),(R Z297 u78 78)⟩,⟨(R u96 Z1210 96),(R Z5446 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2089 57),Z6208,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6911,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4571,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1490,Z5566,Z1490,Z1490⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6412 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3425,Z7055,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R Z4805 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5742,Z1724,Z1724⟩,⟨Z2618,(R Z6688 u104 104),Z2618,Z2618⟩,⟨Z3665,(R Z7251 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7492,(R u1 Z45 1)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨(R Z1920 u117 117),Z6020,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2942 57),(R Z6837 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4394,(R (R Z7743 u28 28) u104 104),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),Z6264,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3198 126),(R Z6934 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4643 u109 109),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1574 u32 32),(R Z5659 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2434 107),(R Z6476 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,(R (R Z7078 u80 80) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4843,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z5773,Z1753,Z1753⟩,⟨(R Z2660 u116 116),Z6720,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3725,(R Z7300 u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4036 u117 117),(R (R Z7527 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,Z5276,Z1113,Z1113⟩,⟨Z1968,(R Z6084 u104 104),Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R Z6865 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4473,(R (R Z7789 u104 104) u116 116),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),Z5497,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6328 u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3257,(R Z6961 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z586,Z4675,Z586,Z586⟩,⟨Z1597,Z5687,Z1597,Z1597⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z6556 u28 28) u108 108),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3546,(R Z7126 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u20 Z877 20),Z4866,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1790 u43 43),(R (R Z5824 u109 109) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2722,Z6752,Z2722,Z2722⟩,⟨Z3760,(R Z7333 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R (R Z7393 u108 108) u116 116),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z4900 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6793,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u117 117),Z7599,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5309 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z6162 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z6892,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4531,(R (R Z7838 u108 108) u116 116),Z440⟩,⟨(R u96 Z1427 96),Z5541,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2318,Z6380,Z2318,Z2318⟩,⟨Z3355,(R Z7025 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z663 14),Z4772,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1694 65),(R Z5725 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),(R Z6648 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3609,(R Z7196 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R (R Z7459 u80 80) u116 116),(R u65 Z29 65)⟩,⟨Z1032,Z5228,Z1032,Z1032⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5980,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2868,Z6815,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),(R Z4354 u117 117),(R Z7674 u108 108),(R u7 Z316 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5450 u117 117),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u121 Z2117 121),Z6224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6919,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z514,Z4583,Z514,Z514⟩,⟨Z1498,Z5571,Z1498,Z1498⟩,⟨(R u126 Z2391 126),(R Z6432 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,Z7059,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4815,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5749 u117 117),Z1734,Z1734⟩,⟨Z2632,(R (R Z6695 u108 108) u116 116),Z2632,Z2632⟩,⟨Z3689,(R Z7263 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,Z7500,(R u65 Z65 65)⟩,⟨Z1083,Z5261,Z1083,Z1083⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4400,(R (R Z7754 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R u26 Z1296 26),(R Z5481 u109 109),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2188 u108 108),(R Z6280 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3206 126),(R Z6940 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z548,Z4650,Z548,Z548⟩,⟨(R u96 Z1581 96),Z5665,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u107 Z2446 107),(R Z6488 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3512,Z7089,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z843 65),Z4848,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5778,Z1757,Z1757⟩,⟨(R Z2664 u116 116),(R Z6733 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3733,(R (R Z7305 u80 80) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4197,(R Z7568 u28 28),(R u20 Z158 20)⟩,⟨Z1124,(R (R Z5288 u109 109) u117 117),Z1124,Z1124⟩,⟨(R Z1974 u104 104),Z6100,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2962 121),(R Z6869 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4484 u109 109),(R Z7801 u116 116),Z387⟩,⟨Z1372,(R Z5504 u117 117),Z1372,Z1372⟩,⟨Z2255,(R (R Z6336 u80 80) u108 108),Z2255,Z2255⟩,⟨(R Z3261 u128 128),Z6976,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z596 u108 108),Z4688,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 Z1634 96),Z5692,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2507,Z6576,Z2507,Z2507⟩,⟨Z3564,Z7139,Z3564,Z3564⟩⟩,⟨⟨Z897,(R (R Z4879 u109 109) u117 117),Z897,Z897⟩,⟨(R u107 Z1796 107),(R Z5830 u109 109),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2732,Z6761,Z2732,Z2732⟩,⟨Z3776,(R Z7339 u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R Z7411 u80 80),(R u1 Z17 1)⟩,⟨(R u20 Z974 20),Z5211,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1832,Z5862,Z1832,Z1832⟩,⟨(R u126 Z2818 126),Z6797,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u14 Z261 14),Z4316,Z7620,(R u14 Z261 14)⟩,⟨(R u71 Z1167 71),Z5421,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2024 u104 104),(R Z6176 u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6896 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4540 u117 117),(R (R Z7851 u108 108) u116 116),(R u26 Z456 26)⟩,⟨Z1447,(R Z5547 u117 117),Z1447,Z1447⟩,⟨(R u62 Z2351 62),Z6392,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R Z7038 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4777,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u65 Z1701 65),Z5732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6664,Z2596,Z2596⟩,⟨Z3635,Z7209,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7476 u80 80),(R u65 Z33 65)⟩,⟨Z1047,Z5234,Z1047,Z1047⟩,⟨Z1885,(R Z5992 u28 28),Z1885,Z1885⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6820,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4374,(R (R Z7695 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5456 u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2136,(R Z6234 u80 80),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6923,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4624 u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5582 u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2409,Z6446,Z2409,Z2409⟩,⟨Z3451,Z7067,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),Z4820,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R Z5763 u109 109),Z1740,Z1740⟩,⟨Z2638,(R Z6704 u116 116),Z2638,Z2638⟩,⟨Z3694,(R Z7281 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R Z7508 u108 108),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),Z5266,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1934,Z6040,Z1934,Z1934⟩,⟨(R u121 Z2950 121),Z6855,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4406 u117 117),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5486 u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),(R Z6294 u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6946,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z555,(R Z4658 u117 117),Z555,Z555⟩,⟨(R u96 Z1585 96),Z5670,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2461,(R Z6516 u104 104),Z2461,Z2461⟩,⟨Z3522,Z7101,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),Z4853,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5785 u117 117),Z1761,Z1761⟩,⟨(R u20 Z2670 20),Z6741,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3739,(R Z7310 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z185,Z4211,Z7582,Z185⟩,⟨Z1128,Z5293,Z1128,Z1128⟩,⟨(R u7 Z1981 7),(R Z6112 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6876 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4495,(R (R Z7810 u104 104) u116 116),(R u1 Z404 1)⟩,⟨Z1376,Z5522,Z1376,Z1376⟩,⟨Z2259,(R (R Z6344 u80 80) u116 116),Z2259,Z2259⟩,⟨Z3322,(R Z6988 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z606 14),Z4703,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5697,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7158 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z913 u84 84),Z4884,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1808 107),(R Z5837 u109 109),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2741,Z6767,Z2741,Z2741⟩,⟨Z3783,(R Z7353 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7428 u80 80),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),Z5216,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1836,(R Z5871 u117 117),Z1836,Z1836⟩,⟨Z2839,Z6806,Z2839,Z2839⟩⟩,⟨⟨Z292,Z4332,Z7637,Z292⟩,⟨(R u71 Z1174 71),(R Z5427 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),Z6188,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3079,Z6900,Z3079,Z3079⟩⟩,⟨⟨Z481,Z4564,Z481,Z481⟩,⟨(R Z1470 u30 30),(R Z5561 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2360 62),Z6404,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z7049 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z4782,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R Z2610 u116 116),(R Z6678 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R (R Z7488 u80 80) u116 116),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),Z5251,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1895,Z6008,Z1895,Z1895⟩,⟨(R u57 Z2938 57),Z6826,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4384,(R Z7735 u28 28),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),Z5462,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u58 58),Z6248,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3181 62),(R Z6928 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4631 u109 109),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1566,(R Z5655 u109 109),Z1566,Z1566⟩,⟨(R Z2426 u43 43),Z6460,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,(R (R Z7072 u28 28) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z771 14),Z4825,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1746,Z5768,Z1746,Z1746⟩,⟨Z2656,Z6713,Z2656,Z2656⟩,⟨Z3710,(R Z7294 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4028,(R Z7518 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z1948,(R Z6064 u28 28),Z1948,Z1948⟩,⟨(R u121 Z2954 121),(R Z6859 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4416,(R Z7782 u104 104),(R u7 Z341 7)⟩,⟨Z1358,(R Z5490 u117 117),Z1358,Z1358⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6308 u80 80),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3231,Z6953,Z3231,Z3231⟩⟩,⟨⟨Z564,Z4668,Z564,Z564⟩,⟨Z1590,(R Z5682 u109 109),Z1590,Z1590⟩,⟨(R Z2477 u64 64),(R Z6544 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,Z7115,Z3531,Z3531⟩⟩,⟨⟨Z859,Z4861,Z859,Z859⟩,⟨Z1765,(R (R Z5819 u109 109) u117 117),Z1765,Z1765⟩,⟨Z2680,(R Z6746 u116 116),Z2680,Z2680⟩,⟨Z3754,(R Z7322 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4224 u109 109),(R Z7589 u28 28),(R Z191 u84 84)⟩,⟨(R u7 Z1137 7),Z5298,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6124,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6884,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4508,Z7822,(R u65 Z421 65)⟩,⟨Z1387,Z5527,Z1387,Z1387⟩,⟨(R Z2264 u43 43),Z6354,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3328,(R (R Z6996 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4715 u117 117),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1659,(R Z5703 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6604,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R (R Z7168 u108 108) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z917,Z4889,Z917,Z917⟩,⟨Z1820,Z5842,Z1820,Z1820⟩,⟨(R u62 Z2777 62),Z6773,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3792,(R (R Z7360 u28 28) u116 116),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R Z7384 u108 108),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),Z4896,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R Z5849 u117 117),Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R Z6786 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4235,(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6152 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z6889,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4524 u109 109),(R (R Z7833 u104 104) u108 108),(R u65 Z430 65)⟩,⟨Z1392,Z5535,Z1392,Z1392⟩,⟨Z2308,Z6368,Z2308,Z2308⟩,⟨Z3351,(R Z7020 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z656 14),Z4731,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u1 Z1678 1),(R Z5713 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2579,(R Z6636 u104 104),Z2579,Z2579⟩,⟨Z3595,Z7182,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R (R (R Z7449 u28 28) u80 80) u108 108),(R u65 Z26 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5224,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5972 u80 80),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2858 120),Z6811,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4348,Z7654,(R Z298 u78 78)⟩,⟨(R u120 Z1212 120),Z5447,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2100 57),Z6212,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6915 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4575 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1495,Z5567,Z1495,Z1495⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6416,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3427,Z7056,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4806,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5743 u117 117),Z1726,Z1726⟩,⟨Z2619,(R Z6690 u108 108),Z2619,Z2619⟩,⟨Z3670,(R (R Z7253 u28 28) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,Z7495,(R u65 Z62 65)⟩,⟨Z1077,Z5257,Z1077,Z1077⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6022 u116 116),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2943 57),(R Z6841 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4396,(R (R Z7749 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5469 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u108 108),Z6268,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3199 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z540,(R Z4644 u109 109),Z540,Z540⟩,⟨(R Z1577 u32 32),Z5661,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2435,(R Z6480 u108 108),Z2435,Z2435⟩,⟨Z3501,(R (R Z7080 u80 80) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),Z4844,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z5774,Z1754,Z1754⟩,⟨(R Z2661 u116 116),Z6725,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3727,(R Z7301 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4043,(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5285 u109 109),Z1114,Z1114⟩,⟨(R Z1971 u104 104),Z6092,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2959 121),Z6866,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4474,(R (R Z7792 u108 108) u116 116),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5498,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2241 107),(R (R Z6330 u80 80) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3258 u128 128),Z6965,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4679 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1598,Z5688,Z1598,Z1598⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6560 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3547,(R Z7131 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z4867,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1791 u43 43),(R Z5826 u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2723,(R Z6754 u28 28),Z2723,Z2723⟩,⟨Z3762,Z7334,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z7399 u80 80),(R u1 Z14 1)⟩,⟨Z969,Z4903,Z969,Z969⟩,⟨Z1829,Z5856,Z1829,Z1829⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6794,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,Z7612,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5312,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z6164 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),Z6893,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4535,(R (R (R Z7844 u104 104) u108 108) u116 116),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1430,(R Z5543 u109 109),Z1430,Z1430⟩,⟨Z2319,(R Z6382 u104 104),Z2319,Z2319⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4773,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1695 65),(R Z5726 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u58 58),Z6652,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3610,(R (R Z7198 u80 80) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R (R Z7472 u80 80) u116 116),(R u65 Z30 65)⟩,⟨Z1038,Z5229,Z1038,Z1038⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5984,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R Z2877 u117 117),(R Z6816 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R Z7676 u116 116),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),Z5452,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),(R Z6226 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3124,Z6920,Z3124,Z3124⟩⟩,⟨⟨(R Z515 u43 43),Z4584,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1499,(R Z5573 u117 117),Z1499,Z1499⟩,⟨(R (R Z2396 u78 78) u109 109),Z6440,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3445,Z7062,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4816,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,⟨Z2634,(R (R Z6696 u108 108) u116 116),Z2634,Z2634⟩,⟨Z3690,(R Z7276 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R Z7502 u28 28),(R u65 Z66 65)⟩,⟨Z1086,Z5262,Z1086,Z1086⟩,⟨Z1925,Z6032,Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4403,(R (R Z7755 u28 28) u108 108),Z334⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5482 u109 109),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z6284,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),(R (R Z6941 u80 80) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨(R u96 Z1582 96),Z5666,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2451 u109 109),Z6492,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3515,(R Z7091 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z845 65),Z4849,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5781,Z1758,Z1758⟩,⟨Z2665,Z6735,Z2665,Z2665⟩,⟨Z3735,Z7307,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4199,Z7572,(R u20 Z160 20)⟩,⟨Z1125,(R Z5290 u109 109),Z1125,Z1125⟩,⟨Z1975,Z6104,Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6871,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R Z7803 u104 104),(R u1 Z389 1)⟩,⟨Z1373,(R Z5505 u117 117),Z1373,Z1373⟩,⟨Z2256,(R Z6338 u80 80),Z2256,Z2256⟩,⟨Z3263,(R Z6978 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4691,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u96 Z1637 96),Z5693,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2509 57),Z6580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z7143 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z909,(R Z4881 u109 109),Z909,Z909⟩,⟨Z1797,(R Z5831 u109 109),Z1797,Z1797⟩,⟨Z2735,(R Z6764 u80 80),Z2735,Z2735⟩,⟨Z3778,Z7340,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R (R Z7413 u28 28) u80 80),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),Z5212,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1833,(R Z5864 u117 117),Z1833,Z1833⟩,⟨Z2825,Z6799,Z2825,Z2825⟩⟩,⟨⟨(R u14 Z267 14),Z4322,(R Z7621 u116 116),(R u14 Z267 14)⟩,⟨(R u71 Z1169 71),(R Z5423 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6178,Z2041,Z2041⟩,⟨(R u121 Z3059 121),(R Z6897 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4547,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1461,Z5549,Z1461,Z1461⟩,⟨(R u62 Z2354 62),(R Z6394 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z7039,Z3382,Z3382⟩⟩,⟨⟨Z705,Z4778,Z705,Z705⟩,⟨(R u65 Z1703 65),Z5733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z6668 u116 116),Z2605,Z2605⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R (R Z7477 u80 80) u116 116),(R u65 Z34 65)⟩,⟨Z1049,Z5247,Z1049,Z1049⟩,⟨Z1888,Z5996,Z1888,Z1888⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6822,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4376,Z7699,(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5457,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2151,(R Z6236 u80 80),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6925,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z522,(R Z4627 u109 109),Z522,Z522⟩,⟨Z1553,(R Z5583 u117 117),Z1553,Z1553⟩,⟨Z2415,Z6448,Z2415,Z2415⟩,⟨Z3452,(R Z7068 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),Z4821,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R (R Z5764 u109 109) u117 117),Z1741,Z1741⟩,⟨Z2651,Z6708,Z2651,Z2651⟩,⟨Z3696,(R (R Z7285 u104 104) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4020 u109 109),(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨(R Z1100 u30 30),Z5267,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1937,(R Z6044 u80 80),Z1937,Z1937⟩,⟨(R u121 Z2951 121),Z6856,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4407 u117 117),(R (R Z7766 u28 28) u116 116),(R u7 Z338 7)⟩,⟨Z1341,(R Z5487 u109 109),Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R Z6296 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,Z6947,Z3211,Z3211⟩⟩,⟨⟨Z557,(R Z4660 u117 117),Z557,Z557⟩,⟨(R u96 Z1586 96),Z5671,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2463,Z6524,Z2463,Z2463⟩,⟨Z3525,(R Z7105 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),Z4854,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5788,Z1762,Z1762⟩,⟨Z2674,Z6742,Z2674,Z2674⟩,⟨Z3741,Z7314,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4212,(R Z7584 u108 108),(R Z188 u84 84)⟩,⟨Z1129,(R Z5294 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6114,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6877 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4496,(R (R Z7813 u108 108) u116 116),(R u1 Z405 1)⟩,⟨Z1378,(R Z5524 u109 109),Z1378,Z1378⟩,⟨Z2260,(R Z6348 u80 80),Z2260,Z2260⟩,⟨Z3323,(R Z6992 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z609 14),Z4704,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5698 u117 117),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6594 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4885 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z5838,Z1814,Z1814⟩,⟨Z2743,Z6768,Z2743,Z2743⟩,⟨Z3784,(R Z7356 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7438 u80 80),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R Z5218 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R Z2848 u56 56),Z6807,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4340 u109 109),(R Z7639 u108 108),(R Z294 u78 78)⟩,⟨(R u71 Z1175 71),Z5429,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z6192,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6901,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4566,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),(R (R Z5562 u109 109) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2362 62),Z6408,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z7051 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z4799,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1718,Z5738,Z1718,Z1718⟩,⟨Z2611,(R Z6680 u104 104),Z2611,Z2611⟩,⟨Z3649,(R Z7236 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7489,(R u1 Z39 1)⟩,⟨(R Z1073 u117 117),Z5252,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1897,(R Z6012 u104 104),Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z6829 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4390 u109 109),(R (R Z7737 u28 28) u108 108),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),(R Z5465 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u58 58),Z6252,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 Z3191 62),(R Z6930 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4632 u109 109),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1568,Z5656,Z1568,Z1568⟩,⟨(R Z2427 u43 43),Z6464,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3469,(R Z7073 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z773 14),Z4838,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1749,Z5769,Z1749,Z1749⟩,⟨Z2657,Z6715,Z2657,Z2657⟩,⟨Z3712,(R Z7295 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4031,(R Z7520 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨Z1949,Z6068,Z1949,Z1949⟩,⟨(R u121 Z2955 121),(R Z6861 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4469,(R Z7783 u108 108),(R u7 Z342 7)⟩,⟨Z1359,Z5492,Z1359,Z1359⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z6312 u28 28) u80 80),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R Z3232 u64 64),(R Z6955 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z574,Z4670,Z574,Z574⟩,⟨Z1591,(R (R Z5683 u109 109) u117 117),Z1591,Z1591⟩,⟨(R Z2478 u64 64),(R Z6548 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3533,(R Z7116 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z864,Z4862,Z864,Z864⟩,⟨Z1768,(R Z5821 u109 109),Z1768,Z1768⟩,⟨(R u20 Z2681 20),Z6748,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3756,Z7326,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4226,(R Z7590 u28 28),(R Z192 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5299 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z6130 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6885,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4510,(R (R Z7823 u104 104) u108 108),(R u65 Z422 65)⟩,⟨Z1388,(R Z5528 u117 117),Z1388,Z1388⟩,⟨(R Z2266 u43 43),Z6356,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3333,(R (R Z6997 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4716 u117 117),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5704 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R Z6612 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R Z7173 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z922 20),(R Z4890 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1821,(R Z5843 u117 117),Z1821,Z1821⟩,⟨(R u62 Z2780 62),(R Z6777 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3801,(R Z7361 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,Z7385,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),Z4897,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,Z5852,Z1826,Z1826⟩,⟨(R Z2795 u56 56),(R Z6787 u80 80),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4236,(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5306,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z6156 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z6890,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4526,(R (R Z7835 u104 104) u116 116),(R u65 Z431 65)⟩,⟨Z1393,(R Z5538 u117 117),Z1393,Z1393⟩,⟨Z2310,Z6372,Z2310,Z2310⟩,⟨Z3352,(R Z7022 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z657 14),Z4732,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u58 58),Z6644,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3596,(R Z7186 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z27 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z5225,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5974,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2859 120),Z6812,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4351,(R Z7663 u108 108),(R u7 Z305 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5448,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u57 Z2102 57),(R Z6216 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6917 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4576 u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1496,(R Z5568 u117 117),Z1496,Z1496⟩,⟨(R u126 Z2386 126),Z6424,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z7057,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R Z4809 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨Z2620,(R Z6692 u108 108),Z2620,Z2620⟩,⟨Z3675,(R (R Z7255 u28 28) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R Z7497 u108 108),(R u65 Z63 65)⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6024 u116 116),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2944 57),(R Z6842 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4397,(R (R Z7752 u28 28) u116 116),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z5471,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u108 108),Z6272,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3204 126),(R Z6937 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z546,(R Z4646 u109 109),Z546,Z546⟩,⟨Z1579,Z5662,Z1579,Z1579⟩,⟨Z2437,Z6484,Z2437,Z2437⟩,⟨Z3503,(R Z7081 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R Z4845 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5775 u117 117),Z1755,Z1755⟩,⟨(R Z2662 u116 116),Z6731,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3729,(R (R Z7302 u80 80) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4044,(R Z7555 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R Z5286 u109 109),Z1116,Z1116⟩,⟨(R Z1972 u104 104),(R Z6094 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2960 121),(R Z6867 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4475,(R Z7798 u104 104),(R u71 Z366 71)⟩,⟨Z1369,Z5501,Z1369,Z1369⟩,⟨Z2253,(R (R Z6332 u80 80) u104 104),Z2253,Z2253⟩,⟨(R Z3259 u128 128),(R Z6969 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4680 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1605,(R Z5689 u117 117),Z1605,Z1605⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3550,(R (R Z7133 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4876 u109 109),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1792,(R Z5827 u109 109),Z1792,Z1792⟩,⟨Z2729,Z6758,Z2729,Z2729⟩,⟨Z3763,Z7337,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R (R Z7401 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z5208,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1830,(R Z5858 u117 117),Z1830,Z1830⟩,⟨(R u126 Z2815 126),Z6795,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R Z7618 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5419,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6168,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6894,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4536,(R (R Z7848 u104 104) u116 116),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u96 Z1439 96),Z5544,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2320,(R Z6384 u104 104),Z2320,Z2320⟩,⟨Z3372,(R (R Z7032 u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4774,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5730 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u58 58),(R Z6656 u104 104),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3613,(R (R Z7200 u80 80) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R (R Z7474 u80 80) u104 104),(R u65 Z31 65)⟩,⟨Z1044,(R Z5231 u117 117),Z1044,Z1044⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u120 Z2908 120),Z6817,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4363,(R (R Z7683 u108 108) u116 116),(R u71 Z318 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5453,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6228 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6921,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),Z4588,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5575,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2401,(R Z6442 u116 116),Z2401,Z2401⟩,⟨Z3446,(R Z7063 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R Z4818 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,(R Z5761 u109 109),Z1738,Z1738⟩,⟨Z2635,(R Z6700 u108 108),Z2635,Z2635⟩,⟨Z3691,(R Z7278 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4004,Z7503,(R u65 Z67 65)⟩,⟨Z1088,Z5263,Z1088,Z1088⟩,⟨Z1928,Z6036,Z1928,Z1928⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6847 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z4404,(R (R Z7757 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5483 u109 109),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),(R Z6288 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3208 126),(R (R Z6942 u80 80) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,Z4655,Z551,Z551⟩,⟨(R u96 Z1583 96),Z5667,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,Z6500,Z2454,Z2454⟩,⟨Z3519,Z7096,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R Z4851 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5782,Z1759,Z1759⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3737,Z7308,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4200,(R Z7576 u116 116),(R u20 Z161 20)⟩,⟨Z1126,(R Z5291 u109 109),Z1126,Z1126⟩,⟨(R Z1976 u104 104),Z6106,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2964 121),(R Z6872 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4487,(R Z7804 u108 108),(R u1 Z392 1)⟩,⟨Z1374,Z5508,Z1374,Z1374⟩,⟨Z2257,(R Z6340 u80 80),Z2257,Z2257⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4695 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u96 Z1643 96),(R Z5694 u117 117),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 Z2512 57),(R Z6584 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z7154 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4882 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),(R (R Z5833 u109 109) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2738,Z6765,Z2738,Z2738⟩,⟨Z3780,(R Z7341 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R Z7417 u80 80),(R u65 Z19 65)⟩,⟨(R u20 Z977 20),(R Z5214 u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1834,(R Z5865 u117 117),Z1834,Z1834⟩,⟨Z2836,(R Z6802 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z270,Z4324,Z7622,Z270⟩,⟨(R u71 Z1171 71),Z5424,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z6180,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6898,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4548,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1464,(R Z5559 u109 109),Z1464,Z1464⟩,⟨(R u62 Z2356 62),(R Z6396 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7043 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4779,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5734 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),Z6672,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3644,Z7221,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z1054,Z5248,Z1054,Z1054⟩,⟨Z1893,Z6000,Z1893,Z1893⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6823,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4380,(R Z7716 u116 116),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5458,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2157 u58 58),Z6240,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6926,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4628 u109 109),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1564,Z5586,Z1564,Z1564⟩,⟨(R Z2423 u43 43),Z6452,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3454,(R Z7069 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z754 u80 80),(R Z4822 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1743,(R Z5766 u109 109),Z1743,Z1743⟩,⟨Z2652,(R Z6710 u116 116),Z2652,Z2652⟩,⟨Z3707,(R (R Z7288 u108 108) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,Z7513,(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R Z5269 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4408 u117 117),(R (R Z7768 u28 28) u116 116),(R u7 Z339 7)⟩,⟨Z1352,Z5488,Z1352,Z1352⟩,⟨(R u107 Z2234 107),(R Z6300 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3228,(R Z6949 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z559,Z4666,Z559,Z559⟩,⟨(R u96 Z1588 96),(R Z5680 u109 109),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2472,(R Z6528 u116 116),Z2472,Z2472⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),Z4857,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5817 u109 109),Z1763,Z1763⟩,⟨(R u20 Z2675 20),(R Z6743 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3752,Z7320,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z189,Z4213,(R Z7586 u116 116),Z189⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6118,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R (R Z6879 u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4500 u117 117),(R Z7814 u108 108),(R u65 Z415 65)⟩,⟨Z1381,Z5525,Z1381,Z1381⟩,⟨Z2261,Z6350,Z2261,Z2261⟩,⟨Z3326,(R Z6993 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z625,Z4707,Z625,Z625⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5700,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6596 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z7161 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z915 u90 90),Z4887,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,(R Z5839 u117 117),Z1818,Z1818⟩,⟨Z2744,(R Z6769 u28 28),Z2744,Z2744⟩,⟨Z3787,(R (R Z7357 u28 28) u104 104),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R (R Z7442 u80 80) u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z986 20),Z5220,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1838,Z5958,Z1838,Z1838⟩,⟨(R Z2850 u56 56),(R Z6808 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4342,(R Z7646 u28 28),(R Z295 u78 78)⟩,⟨Z1182,Z5443,Z1182,Z1182⟩,⟨(R Z2056 u56 56),(R Z6196 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6903,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4567,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1472 u30 30),(R Z5564 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6410 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3390,(R Z7053 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4801,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z5739 u117 117),Z1720,Z1720⟩,⟨(R Z2612 u116 116),(R (R Z6682 u104 104) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7490,(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),Z5253,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1898,(R Z6014 u108 108),Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z6833,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4391 u109 109),(R (R Z7739 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z5466,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,(R Z6256 u28 28),Z2171,Z2171⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6932 u80 80),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4635 u109 109) u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1569,Z5657,Z1569,Z1569⟩,⟨(R u107 Z2432 107),Z6468,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3470,(R Z7076 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z783 u32 32),Z4839,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1750,(R Z5770 u117 117),Z1750,Z1750⟩,⟨Z2658,(R Z6716 u80 80),Z2658,Z2658⟩,⟨Z3713,(R (R Z7297 u28 28) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4033 u117 117),(R Z7523 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5273 u117 117),Z1108,Z1108⟩,⟨Z1950,Z6076,Z1950,Z1950⟩,⟨(R u121 Z2956 121),Z6863,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4471,Z7784,(R u7 Z343 7)⟩,⟨Z1360,Z5494,Z1360,Z1360⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6316 u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3233 u64 64),(R Z6957 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z575,Z4671,Z575,Z575⟩,⟨Z1592,(R Z5685 u109 109),Z1592,Z1592⟩,⟨(R Z2480 u64 64),(R (R Z6552 u28 28) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,Z7122,Z3534,Z3534⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z4863,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1787 u43 43),(R Z5822 u109 109),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u20 Z2682 20),(R Z6749 u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3757,(R Z7330 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z194,Z4228,(R Z7591 u28 28),Z194⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6136,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z6886 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4511,(R (R Z7825 u104 104) u116 116),(R u65 Z424 65)⟩,⟨Z1389,Z5530,Z1389,Z1389⟩,⟨(R Z2267 u43 43),Z6360,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3337,(R (R Z6999 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z651 u109 109),(R Z4718 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),Z5707,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6620,Z2560,Z2560⟩,⟨Z3591,Z7174,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z926 20),Z4892,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1822,Z5845,Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R Z6781 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,Z7364,Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37705 ok37705)
