import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30765 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136349911810059) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 12886310952) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069898670224) (lf 1053965465221365856) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007219) (lf 6051207677487115059220) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 136347495596043) (lf 1138699) (lf 1138699)) (node (lf 1450159) (lf 981884785868357686) (lf 1450159) (lf 1450159)) (node (lf 122610379350171) (lf 134702523777060) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 7231916392896497319958) (lf 3195149) (lf 3195149))) (node (node (lf 14027202705) (lf 123156845821976) (lf 14027202705) (lf 14027202705)) (node (lf 1400987) (lf 1144014369366573110) (lf 1400987) (lf 1400987)) (node (lf 6913040483) (lf 7231790284410349322248) (lf 6913040483) (lf 6913040483)) (node (lf 3424585) (lf 7231889378995314442276) (lf 3424585) (lf 3424585))) (node (node (lf 88521223348365) (lf 131951865233448) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436383241) (lf 6711574604) (lf 5436383241) (lf 5436383241)) (node (lf 1062978719843958954) (lf 7453367386077380771848) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3449251) (lf 891820490707484740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 11543347211) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 119859653066792) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531272257522516036) (lf 1117024657037197412) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130791) (lf 7231862348601457147924) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 1144037459110920203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607919) (lf 123156845822028) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690034719) (lf 1103500667773452336) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 131954281152536) (lf 1220629) (lf 1220629)) (node (lf 12953526449) (lf 9150639002936354357302) (lf 12953526449) (lf 12953526449)) (node (lf 195719848296484) (lf 7969669054559328321544) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473749) (lf 7674737337554715590692) (lf 3473749) (lf 3473749))) (node (node (lf 10805829787) (lf 100066027929654) (lf 10805829787) (lf 10805829787)) (node (lf 129207314768067) (lf 126450683117644) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735787) (lf 1044953869933281288) (lf 140203907735787) (lf 140203907735787)) (node (lf 123154362793995) (lf 7674737355146901635140) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 4630683653) (lf 1035927979182309430) (lf 4630683653) (lf 4630683653)) (node (lf 1342130965958639626) (lf 119852807913512) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14161600663) (lf 1103490769484300296) (lf 14161600663) (lf 14161600663)) (node (lf 1121531563521933496) (lf 882806691967041556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433745) (lf 1117024657037197323) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 119858310971482) (lf 1466515) (lf 1466515)) (node (lf 14967070927) (lf 134705745264708) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 6493992592248802672672) (lf 3260711) (lf 3260711))) (node (node (lf 10256632912558071889926) (lf 131948912214040) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161600707) (lf 128655746220116) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 6272631650169745866760) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473761) (lf 127555698212902) (lf 3473761) (lf 3473761))) (node (node (lf 1297089471455625232) (lf 126454307012684) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436465227) (lf 1117012562409111636) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762365821102) (lf 8191020978444014092300) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 9060384792) (lf 7969930297422576746566) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 581639) (lf 119852807847947) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1080987063388209192) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973385241) (lf 1103489670912180246) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 7969930269934786052116) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 139648446742552) (lf 5435957261) (lf 5435957261)) (node (lf 12416639143) (lf 1144040760733057126) (lf 12416639143) (lf 12416639143)) (node (lf 123710025212121) (lf 1103512765488545886) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 936849888300892192) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 136347495727128) (lf 1269787) (lf 1269787)) (node (lf 13222035588) (lf 1144037463540351072) (lf 13222035588) (lf 13222035588)) (node (lf 61030076604459) (lf 1044928581165465608) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 7674737340853250474026) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 123155772112992) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 1117024657037197396) (lf 16040714443) (lf 16040714443)) (node (lf 132507057660081) (lf 7231862344203410636812) (lf 132507057660081) (lf 132507057660081)) (lf 136347495104523)))) (node (node (node (node (lf 548875) (lf 12885229579) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 123156845821992) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 8855473106447699329120) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 7231799298206673846292) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 119853479051275) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 12886310988) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 891813891356016662) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 136350985551896) (lf 1812111379) (lf 1812111379)) (node (lf 1581215) (lf 1080963973643927606) (lf 1581215) (lf 1581215)) (node (lf 7181492323) (lf 8191020976244990836744) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7969786163542802956324) (lf 3195211) (lf 3195211))) (node (node (lf 720662262378037388) (lf 12886311068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477224662940811272) (lf 136347495596108) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16175177901) (lf 1044942874816839688) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 999906881764573252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 123156845821963) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 128655746220072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089207) (lf 6494001592850987663380) (lf 2089207) (lf 2089207))) (node (node (lf 774704907278172292) (lf 136348770959460) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607889) (lf 131952938975308) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913153249393756454942) (lf 134703329247300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 8191291199919214952470) (lf 3195163) (lf 3195163))) (node (node (lf 5704425477) (lf 119852807847960) (lf 5704425477) (lf 5704425477)) (node (lf 106115221553312) (lf 119859653066828) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407277777123) (lf 1044919785072312328) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 1044949473765752868) (lf 3391835) (lf 3391835))) (node (node (lf 10671579287) (lf 12886179916) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173196812426) (lf 139646433263692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203907735759) (lf 5682263784414951669772) (lf 140203907735759) (lf 140203907735759)) (node (lf 10470121496) (lf 7674755369545411149892) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 13221568645) (lf 12886040660) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 128649974677544) (lf 129204227498147) (lf 129204227498147)) (node (lf 16577519767) (lf 1103503963624030216) (lf 16577519767) (lf 16577519767)) (node (lf 2007261) (lf 127555698065428) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 11544002584) (lf 1695883) (lf 1695883)) (node (lf 169328146415636) (lf 123156845854816) (lf 169328146415636) (lf 169328146415636)) (node (lf 140202699612319) (lf 1103503967784779846) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408169) (lf 828753601639006240) (lf 3408169) (lf 3408169))) (node (node (lf 819742003734659206) (lf 119853479051288) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8338874188302428700867) (lf 1008926176184107098) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 7674584199774221926408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 7969876236634862157862) (lf 3391845) (lf 3391845))) (node (node (lf 106113677893777) (lf 139648446742604) (lf 106113677893777) (lf 106113677893777)) (node (lf 5302214727) (lf 1053965465221333076) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 6124994649384040972300) (lf 62129856716849) (lf 62129856716849)) (node (lf 123154362794008) (lf 8781623065464292442182) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1630343) (lf 128649974611979) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 131948912345128) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769369) (lf 1103503964563554326) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 5637472280) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 1144050656337707128) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025179297) (lf 7231754255613330292744) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359031) (lf 8191237162221244547104) (lf 3359031) (lf 3359031))) (node (node (lf 120407194837147) (lf 1117024657037197336) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 136352327729252) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 7674638242969750470664) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408241) (lf 936849889374634032) (lf 3408241) (lf 3408241))) (node (node (lf 11208532131) (lf 126454307012708) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 8634085152666482901082) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 7453250294686092181516) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 11544002571)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 136350985551912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 828750302298767380) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 1117012562409111563) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 12886311012) (lf 1450033) (lf 1450033)) (node (lf 990912328639266970) (lf 1103503965637296166) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 1071957876451164182) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 1116992771199516696) (lf 12013707411) (lf 12013707411)) (node (lf 17114341559) (lf 8634085132875273601078) (lf 17114341559) (lf 17114341559)) (node (lf 15504007331) (lf 6051207670890045292552) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 936849888569327652) (lf 3391821) (lf 3391821))) (node (node (lf 990879889489035404) (lf 11544002660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829040083011) (lf 1053962166686400588) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574827) (lf 1044943974328483848) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408255) (lf 972886383511928902) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 131952938975243) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 5637767208) (lf 22542605918217) (lf 22542605918217)) (node (lf 14967054535) (lf 9372063014101892137072) (lf 14967054535) (lf 14967054535)) (node (lf 2023607) (lf 7674593213570546450452) (lf 2023607) (lf 2023607))) (node (node (lf 385031) (lf 1053968763756265483) (lf 385031) (lf 385031)) (node (lf 1080969475564880016) (lf 123156845822036) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123710025195727) (lf 134705074077790) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7453250302382673575962) (lf 3178785) (lf 3178785))) (node (node (lf 10470203538) (lf 131948912148504) (lf 10470203538) (lf 10470203538)) (node (lf 5033746499) (lf 128655746220108) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 828750301493461000) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162463) (lf 7969786164642314584102) (lf 3162463) (lf 3162463))) (node (node (lf 14966579351) (lf 12886179940) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1117021358502264908) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994799) (lf 6272559594774731063308) (lf 131407411994799) (lf 131407411994799)) (node (lf 11542921227) (lf 8191291225207982391364) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 11074183301) (lf 12885721099) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1008926169741606952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108004269683425430) (lf 1103466580496564236) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1720444884563640414) (lf 7674728321559367811092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433759) (lf 10469670936) (lf 1433759) (lf 1433759)) (node (lf 1396146124410372118) (lf 1144037462198173792) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332690018385) (lf 134705745313866) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 7231889376796291186720) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768329) (lf 123152013983768) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412128323) (lf 1080983770222166106) (lf 46734412128323) (lf 46734412128323)) (node (lf 136355549880550) (lf 7231871349203642138632) (lf 136355549880550) (lf 136355549880550)) (node (lf 3539301) (lf 7969885243834116915238) (lf 3539301) (lf 3539301))) (node (node (lf 864779649745649808) (lf 126454307012692) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731143) (lf 128649974808660) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107241) (lf 7453160222693544607756) (lf 132507192107241) (lf 132507192107241)) (lf 9060515864))) (node (node (node (lf 2751668233) (lf 119852807913483) (lf 2751668233) (lf 2751668233)) (node (lf 3288719403) (lf 1080992560946429992) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 1103473178908606496) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 128649974317080) (lf 10805715085) (lf 10805715085)) (node (lf 12886417590) (lf 1053947878135644214) (lf 12886417590) (lf 12886417590)) (node (lf 123709890896033) (lf 7969624018563054534664) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 1044943975939096608) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 100066027552808) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 1117019164310962278) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900137643) (lf 891813890416492552) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359091) (lf 7674728336952530599984) (lf 3359091) (lf 3359091))) (node (node (lf 11476983971) (lf 139648446742628) (lf 11476983971) (lf 11476983971)) (node (lf 7584096337) (lf 1080983764853358682) (lf 7584096337) (lf 7584096337)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899)) (lf 10469670923)))) (node (node (node (node (lf 1335429) (lf 131948911853575) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1080963973643681832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933972369477) (lf 1144040757645852772) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800679) (lf 1044923084412551188) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321394720901) (lf 1053965465221333003) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369155862660497424) (lf 136352328155256) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101304989) (lf 1103512761998884906) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 7969876227838769135638) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 123158187999256) (lf 14161207443) (lf 14161207443)) (node (lf 2089135) (lf 1080963973644058678) (lf 2089135) (lf 2089135)) (node (lf 195719848542276) (lf 828744803935240200) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 7305793448880598712356) (lf 3342673) (lf 3342673))) (node (node (lf 6375612447) (lf 139649520730238) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385788735498) (lf 1053965465221333068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574799) (lf 7969930263337716285448) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539327) (lf 972891881070067792) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630585349) (lf 139649520558206) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 128649974612008) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14564253847) (lf 1103473177297993736) (lf 14564253847) (lf 14564253847)) (node (lf 206716307161176) (lf 7305703368091958116372) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 1117019160754192486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 131952938975316) (lf 1499315) (lf 1499315)) (node (lf 17114603743) (lf 1103492972534120516) (lf 17114603743) (lf 17114603743)) (node (lf 3359011) (lf 7674728324857902694426) (lf 3359011) (lf 3359011))) (node (node (lf 1237015) (lf 123151745450008) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 119859653066836) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 7969714090555602108424) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342687) (lf 909828290939273254) (lf 3342687) (lf 3342687))) (node (node (lf 1297054836638023696) (lf 136352328024184) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1495239061920104460) (lf 1144050653250650188) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773452463) (lf 7305577262904345001996) (lf 140203773452463) (lf 140203773452463)) (node (lf 12886040600) (lf 1044953873959813188) (lf 12886040600) (lf 12886040600)))) (node (node (node (lf 1105927) (lf 136352327729163) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1117012562409111592) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288981) (lf 1103490770289606676) (lf 6510288981) (lf 6510288981)) (node (lf 17114783983) (lf 7674737328758622568468) (lf 17114783983) (lf 17114783983))) (node (node (lf 1187857) (lf 126454307012632) (lf 1187857) (lf 1187857)) (node (lf 1396180759362191382) (lf 136350985551972) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1585320401457315920) (lf 1103503968992739416) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 7674638256163890004000) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233365) (lf 1144037459110920216) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042086981) (lf 1035951072483262560) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549880550) (lf 1044926382142177288) (lf 136355549880550) (lf 136355549880550)) (node (lf 3441003) (lf 828759099868315690) (lf 3441003) (lf 3441003))) (node (node (lf 1008911880453062800) (lf 139648446742612) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14966989007) (lf 1117019159478976596) (lf 14966989007) (lf 14966989007)) (node (lf 132507192074417) (lf 6272613637970259607564) (lf 132507192074417) (lf 132507192074417)) (lf 126450682494987))) (node (node (node (lf 79174032212100) (lf 6711574539) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 1144046255204073512) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224209946) (lf 1103490771094913056) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 12886310936) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 1008906378532192310) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714698912) (lf 6051198663690790535176) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260743) (lf 7231871364596804927524) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682651) (lf 119857237147688) (lf 121506840682651) (lf 121506840682651)) (node (lf 5973352519) (lf 1117024661869101168) (lf 5973352519) (lf 5973352519)) (node (lf 129207851638955) (lf 999900281473581064) (lf 129207851638955) (lf 129207851638955)) (node (lf 3252619) (lf 7674737344151785357360) (lf 3252619) (lf 3252619))) (node (node (lf 8338730055520019054755) (lf 1144042958682570858) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132506252353681) (lf 9150639022727563657306) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 7305793435686459179020) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 10469801995))))) (node (node (node (node (node (lf 286725) (lf 136349911965816) (lf 286725) (lf 286725)) (node (lf 11544076450) (lf 11543347240) (lf 11544076450) (lf 11544076450)) (node (lf 1080987069898670224) (lf 1080987063388242016) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023651) (lf 6124994653782087483412) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 139646433132555) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1008906383632629814) (lf 16040468655) (lf 16040468655)) (node (lf 121510733373595) (lf 1103489671851704356) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 7674638250666331865110) (lf 3244301) (lf 3244301))) (node (node (lf 7674638256168252833928) (lf 11543543832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11946770586) (lf 1008906378532257846) (lf 11946770586) (lf 11946770586)) (node (lf 7181475939) (lf 7305577260705321746440) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 7969759141945038684196) (lf 3457353) (lf 3457353))) (node (node (lf 121506840682645) (lf 136349911810088) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973254153) (lf 126450682986572) (lf 5973254153) (lf 5973254153)) (node (lf 1071985919098699946) (lf 7674728314962298044424) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3473785) (lf 909834889216999492) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204363) (lf 11543830612) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 123158187999272) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531272257522515988) (lf 1144046255204073572) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2040055) (lf 7674584206371291693076) (lf 2040055) (lf 2040055))) (node (node (lf 702640716170477700) (lf 126450683117579) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106114751766673) (lf 11543543884) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701903) (lf 1103503966308384816) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 1044943975268007958) (lf 3293463) (lf 3293463))) (node (node (lf 1677893651) (lf 136352327729176) (lf 1677893651) (lf 1677893651)) (node (lf 12953526433) (lf 9371999931821271629878) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 1044917586049024008) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7969885242734605287460) (lf 3490133) (lf 3490133))) (node (node (lf 10805829783) (lf 1080963976596946998) (lf 10805829783) (lf 10805829783)) (node (lf 981897982089117834) (lf 128649974808652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192090831) (lf 8781623031379431981064) (lf 132507192090831) (lf 132507192090831)) (node (lf 10469179399) (lf 7969885260326791331908) (lf 10469179399) (lf 10469179399)))) (node (node (node (lf 9463472261) (lf 1116992771199516683) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 123151745450024) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577716423) (lf 1103492968507588616) (lf 16577716423) (lf 16577716423)) (node (lf 1121531563521802424) (lf 891813891221798932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695889) (lf 1144050653250650123) (lf 1695889) (lf 1695889)) (node (lf 417829) (lf 1053962171115716698) (lf 417829) (lf 417829)) (node (lf 17114587355) (lf 1103512763743715396) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 7305649331493499338784) (lf 3309863) (lf 3309863))) (node (node (lf 10256632915856673923078) (lf 136347495596056) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15235342531) (lf 131954281152596) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 828752500516749320) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 1071957877524906022) (lf 3490145) (lf 3490145))) (node (node (lf 106113677910173) (lf 128653330301004) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436465223) (lf 1144034160575987796) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 1044916486805815308) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 9328820248) (lf 1044949476047454278) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 1122439) (lf 9060515916) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1117015860944044072) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865689) (lf 1103490770423824406) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 8191291198819703324692) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 11543052312) (lf 2214731785) (lf 2214731785)) (node (lf 12416639127) (lf 1117021361992040554) (lf 12416639127) (lf 12416639127)) (node (lf 123710025212113) (lf 134706148212846) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 1071957877122252832) (lf 3473717) (lf 3473717))) (node (node (lf 1270031589404983306) (lf 139646433263640) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13222035588) (lf 126456722931812) (lf 13222035588) (lf 13222035588)) (node (lf 58830516477995) (lf 828759097586614280) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 1044943976610185258) (lf 3309935) (lf 3309935))) (node (node (lf 3422871587) (lf 1053965468576858208) (lf 3422871587) (lf 3422871587)) (node (lf 14966972615) (lf 1144046255204073556) (lf 14966972615) (lf 14966972615)) (node (lf 132506789224625) (lf 828753600296828940) (lf 132506789224625) (lf 132506789224625)) (lf 136348770959384)))) (node (node (node (node (lf 286739) (lf 5100601355) (lf 286739) (lf 286739)) (node (lf 11544076420) (lf 11543543848) (lf 11544076420) (lf 11544076420)) (node (lf 5704933443) (lf 9150621011627589025888) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 119856096378970) (lf 1155211) (lf 1155211)) (node (lf 1433767) (lf 12886310996) (lf 1433767) (lf 1433767)) (node (lf 999920078253867210) (lf 134702523793446) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 139649520484376) (lf 1812127763) (lf 1812127763)) (node (lf 2089153) (lf 1144014369366638646) (lf 2089153) (lf 2089153)) (node (lf 7181459491) (lf 1044916486537379848) (lf 7181459491) (lf 7181459491)) (node (lf 3244363) (lf 1044931881579446308) (lf 3244363) (lf 3244363))) (node (node (lf 990879889489084564) (lf 11544002636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477229061658427400) (lf 139646433132620) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 131957302050988) (lf 8781532959386884407304) (lf 131957302050988) (lf 131957302050988)) (node (lf 3416479) (lf 127556503666756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 11543543819) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 131954281152552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14967054547) (lf 9372063008604333998182) (lf 14967054547) (lf 14967054547)) (node (lf 17114783927) (lf 828753600833699860) (lf 17114783927) (lf 17114783927))) (node (node (lf 385041) (lf 139646433263623) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 136350985551948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913288357932668928030) (lf 134703463465030) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244315) (lf 1044949472826228758) (lf 3244315) (lf 3244315))) (node (node (lf 10182981044251920580612) (lf 123151745384472) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 123158187999308) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 6051252706886319079432) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 6494019617145101828134) (lf 3440987) (lf 3440987))) (node (node (lf 1302683) (lf 12886179924) (lf 1302683) (lf 1302683)) (node (lf 8634058124478159274122) (lf 1080990361923141708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735727) (lf 5903624713299868942348) (lf 140203907735727) (lf 140203907735727)) (node (lf 9060024344) (lf 7969903274725300846660) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 10000375941) (lf 119859653066763) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 131948912214056) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568621060294) (lf 134705744773128) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1941725) (lf 1071957876316946452) (lf 1941725) (lf 1941725))) (node (node (lf 1302663) (lf 100066027552792) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 1035951071141085280) (lf 1499191) (lf 1499191)) (node (lf 17114587343) (lf 134705745281094) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 7231871362397781671968) (lf 3457321) (lf 3457321))) (node (node (lf 18143619768341) (lf 1080983764853276696) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 119859653148762) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7969732104954111623176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 8191237165519779430438) (lf 3424613) (lf 3424613))) (node (node (lf 123705863938193) (lf 119857237147732) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989323) (lf 1080987063388209236) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713616) (lf 6272568601973985820684) (lf 202317723713616) (lf 202317723713616)) (node (lf 123151744958475) (lf 1044949476315889738) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 1122313) (lf 136347495530507) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 136347495727144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901657) (lf 134705744887830) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 7969714098252183502870) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 119852807553048) (lf 5436088337) (lf 5436088337)) (node (lf 16577388695) (lf 105565330767926) (lf 16577388695) (lf 16577388695)) (node (lf 123710025113761) (lf 7305541231908302716936) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 1044942876427452448) (lf 3408183) (lf 3408183))) (node (node (lf 10537361555) (lf 1144046255204073496) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 139650862661732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630361895557480490) (lf 7969786148149640167432) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441009) (lf 972878686393663536) (lf 3441009) (lf 3441009))) (node (node (lf 11476967587) (lf 128653330301028) (lf 11476967587) (lf 11476967587)) (node (lf 6510223437) (lf 9150593986731289870426) (lf 6510223437) (lf 6510223437)) (node (lf 1085497268139327664) (lf 7674611223571009454092) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 12886179851)))) (node (node (node (node (lf 1106053) (lf 123154631229480) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 139649520484392) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728659) (lf 9372026976508780085344) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7231844334202947633172) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 1144034160575987723) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 126456723505254) (lf 62125695639569) (lf 62125695639569)) (node (lf 999919527894007962) (lf 134705745018918) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 12885524504) (lf 14161191059) (lf 14161191059)) (node (lf 1499311) (lf 8855446061760190873654) (lf 1499311) (lf 1499311)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 999900283352629284) (lf 3440973) (lf 3440973))) (node (node (lf 1302559) (lf 126455381196902) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 1117012562409111628) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 8781541966586139164680) (lf 62129856929871) (lf 62129856929871)) (node (lf 3441023) (lf 127556637884486) (lf 3441023) (lf 3441023)))) (node (node (node (lf 872488965) (lf 136350985674872) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 119852807847976) (lf 26940786663433) (lf 26940786663433)) (node (lf 16577716441) (lf 1103463281693196296) (lf 16577716441) (lf 16577716441)) (node (lf 2039929) (lf 7969741118750436147220) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 1080990361923141643) (lf 385055) (lf 385055)) (node (lf 1080969475564863632) (lf 11543543892) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 140202833862875) (lf 16443572408) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 7674611231267590848538) (lf 3211553) (lf 3211553))) (node (node (lf 10000416900) (lf 136347495530520) (lf 10000416900) (lf 10000416900)) (node (lf 5570617411) (lf 131954281152588) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 7231844327605877866504) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211615) (lf 1044931881713664038) (lf 3211615) (lf 3211615))) (node (node (lf 1826975) (lf 126456723374182) (lf 1826975) (lf 1826975)) (node (lf 44535388872717) (lf 1144042956669141068) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 6493920523659648335884) (lf 140203773485263) (lf 140203773485263)) (node (lf 100064618266648) (lf 1044949475913236548) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 13221666949) (lf 126456722931723) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 119853479051304) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568620961942) (lf 1103472078591655956) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 210015244697710) (lf 7969876226739257507860) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1695903) (lf 119857237147672) (lf 1695903) (lf 1695903)) (node (lf 1396180759362289702) (lf 126455380754532) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690018337) (lf 1103512764146368586) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 7305676353091263610912) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233367) (lf 1053965465221333016) (lf 48930482233367) (lf 48930482233367)) (node (lf 5704884293) (lf 1117012567241195610) (lf 5704884293) (lf 5704884293)) (node (lf 136355549880550) (lf 7305658325498614562824) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424615) (lf 1044943976341749798) (lf 3424615) (lf 3424615))) (node (node (lf 1008894837821505680) (lf 128653330301012) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449862223) (lf 131948912345172) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107217) (lf 7674521151578461880332) (lf 132507192107217) (lf 132507192107217)) (lf 6711083019))) (node (node (node (lf 79790579942186610048679940) (lf 123154362794068) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 1117021358502264872) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 1103478676466827296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 131948911853592) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 1080969475899916342) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 1044912088490803208) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 8191291205416773091360) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 12886179880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5436399685) (lf 1144040762075234406) (lf 5436399685) (lf 5436399685)) (node (lf 131407411962059) (lf 909828288926007304) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391859) (lf 7969876242132420296752) (lf 3391859) (lf 3391859))) (node (node (lf 12013854883) (lf 1053968767111741542) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192721) (lf 1117012562409193562) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091)) (lf 10470121556)))) (node (node (node (node (lf 1597573) (lf 131950724382760) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1144014369366392872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972369429) (lf 1080992560946430052) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 6125057704176870785044) (lf 8523800631) (lf 8523800631))) (node (node (lf 95117487743109) (lf 1117015861950873696) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124826914795094032) (lf 139650863038590) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123160135155868) (lf 134702523875376) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162391) (lf 1044942875756363798) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 12885721112) (lf 12013756563) (lf 12013756563)) (node (lf 2089119) (lf 1116992771199893558) (lf 2089119) (lf 2089119)) (node (lf 195719848542244) (lf 7231799291609604079624) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375445) (lf 7674728330355460833316) (lf 3375445) (lf 3375445))) (node (node (lf 2080595991) (lf 100066027733046) (lf 2080595991) (lf 2080595991)) (node (lf 120410416439491) (lf 1080987063388209228) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 8191291192222633558024) (lf 69826438324327) (lf 69826438324327)) (node (lf 9059893259) (lf 999913478834339920) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1409392645) (lf 139649520484363) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 131948912148520) (lf 1400875) (lf 1400875)) (node (lf 16577667223) (lf 1103478674856214536) (lf 16577667223) (lf 16577667223)) (node (lf 25233924184) (lf 7674638249566820237332) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187979) (lf 1144040757645852683) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 136350985551956) (lf 12282388643) (lf 12282388643)) (node (lf 15101321375) (lf 1103496271069052996) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 1044942876024799258) (lf 3162407) (lf 3162407))) (node (node (lf 30238650343447) (lf 6711574552) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161584323) (lf 123158187999316) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 8191075019440519381000) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 936849888703545382) (lf 3375457) (lf 3375457))) (node (node (lf 10625756950164884619280) (lf 139650862907518) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1495237412451287052) (lf 119853479051348) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9372026984762366017742) (lf 7453151215494289850380) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 9060319256) (lf 8781623064364780814404) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 73735) (lf 139650862661643) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 1144034160575987752) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 134705744871444) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783967) (lf 8191246162823429537812) (lf 17114783967) (lf 17114783967))) (node (node (lf 1140957193) (lf 128653330300952) (lf 1140957193) (lf 1140957193)) (node (lf 12416639155) (lf 139649520484452) (lf 12416639155) (lf 12416639155)) (node (lf 1585320401457315872) (lf 134705745428568) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 7969786161343779700768) (lf 3211569) (lf 3211569))) (node (node (lf 48929945329673) (lf 126450683117592) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505150469) (lf 1053965470992777312) (lf 55530505150469) (lf 55530505150469)) (node (lf 16644964585) (lf 828755799051681800) (lf 16644964585) (lf 16644964585)) (node (lf 3457387) (lf 127555698245674) (lf 3457387) (lf 3457387))) (node (node (lf 1335331) (lf 119857237229658) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 1080992560946430036) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 7231844329804901122060) (lf 132507191877809) (lf 132507191877809)) (lf 128649974185995))) (node (node (node (lf 9195012228) (lf 126450682986507) (lf 9195012228) (lf 9195012228)) (node (lf 7449468967) (lf 105565331488822) (lf 7449468967) (lf 7449468967)) (node (lf 1558295504352788506) (lf 1103500666699710496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 7305658333195195957270) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 11543347224) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 1053942375476985910) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976446263456) (lf 6124985639985762959368) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293511) (lf 7969741127546529169444) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 123155772080168) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436399625) (lf 1144050657679884408) (lf 5436399625) (lf 5436399625)) (node (lf 1071986469458690250) (lf 127555697967112) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375481) (lf 7969885249331675054128) (lf 3375481) (lf 3375481))) (node (node (lf 1351717) (lf 1117024659453182064) (lf 1351717) (lf 1351717)) (node (lf 131956429430990) (lf 9150666044325327929434) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023669) (lf 7969876222341210996748) (lf 2023669) (lf 2023669)) (lf 10470121572))))) (node (node (node (node (node (lf 155659) (lf 11543052295) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 11543412776) (lf 94569074278532) (lf 94569074278532)) (node (lf 131956429430928) (lf 1117015860944076896) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023635) (lf 6493929535256949604372) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 139647305891924) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1116992774689718326) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 1103490771363348516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 7969786155846221561878) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 128654404042776) (lf 1204243) (lf 1204243)) (node (lf 1581239) (lf 100062269702198) (lf 1581239) (lf 1581239)) (node (lf 6778806339) (lf 7674512142180183867400) (lf 6778806339) (lf 6778806339)) (node (lf 3490121) (lf 828759099465662500) (lf 3490121) (lf 3490121))) (node (node (lf 121506840682637) (lf 139648446742568) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973352457) (lf 128649974677580) (lf 5973352457) (lf 5973352457)) (node (lf 16175177963) (lf 7969876220142187741192) (lf 16175177963) (lf 16175177963)) (node (lf 3506553) (lf 936856486981271620) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335435) (lf 11543412747) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 12885721128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12544182333624451366932) (lf 1144050653250650212) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 7969732111551181389844) (lf 16712130743) (lf 16712130743))) (node (node (lf 774698310208405636) (lf 128649974808587) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607917) (lf 126455380754508) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701855) (lf 134705745100848) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 7674755344256643710998) (lf 3326231) (lf 3326231))) (node (node (lf 5704425491) (lf 139650862661656) (lf 5704425491) (lf 5704425491)) (node (lf 12953460897) (lf 9150666024534118629430) (lf 12953460897) (lf 12953460897)) (node (lf 61029808136231) (lf 828747002958528520) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 1044943976207532068) (lf 3539285) (lf 3539285))) (node (node (lf 1319071) (lf 1116992773615976502) (lf 1319071) (lf 1319071)) (node (lf 1053955576127045770) (lf 131948912345164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090799) (lf 1044957168468213768) (lf 132507192090799) (lf 132507192090799)) (node (lf 10470088728) (lf 1044943978355015748) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 10000343173) (lf 12885524491) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 6711574568) (lf 11745468587) (lf 11745468587)) (node (lf 14966907031) (lf 1103496267042521096) (lf 14966907031) (lf 14966907031)) (node (lf 1121530463204868280) (lf 936849887495585812) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1302667) (lf 1144050654123114616) (lf 1302667) (lf 1302667)) (node (lf 417813) (lf 1117012565899018330) (lf 417813) (lf 417813)) (node (lf 14967070879) (lf 1103496271203270726) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 7969732118148251156512) (lf 3326247) (lf 3326247))) (node (node (lf 10256632915856606773254) (lf 139646433132568) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 136352327729236) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 7231862342004387381256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954589) (lf 131951865233484) (lf 123705863954589) (lf 123705863954589)) (node (lf 6376005711) (lf 123152013983828) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 8781316788803793485836) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 119855827861528) (lf 8781587036667273412678) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 1237127) (lf 6711509003) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1144037459110920232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120967257) (lf 1103496267982045206) (lf 8120967257) (lf 8120967257)) (node (lf 3227907) (lf 1044949472692011028) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 12885229592) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 1144042959756312682) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025212065) (lf 5460866824533992112136) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506485) (lf 7305793446681575456800) (lf 3506485) (lf 3506485))) (node (node (lf 10404368998033136959498) (lf 1117019159478976536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13222035588) (lf 128655746220132) (lf 13222035588) (lf 13222035588)) (node (lf 1630363545429098570) (lf 7231916385199915925512) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342703) (lf 882806693846089776) (lf 3342703) (lf 3342703))) (node (node (lf 6644097059) (lf 1117015863360159840) (lf 6644097059) (lf 6644097059)) (node (lf 16040714439) (lf 1144050653250650196) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919587536) (lf 7453232280287582666764) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 139647037456408)))) (node (node (node (node (lf 548883) (lf 9060384808) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 128654404042792) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 8855491120846208843872) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 1044917586854330388) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 1035947767908483083) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 119859653738586) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867162) (lf 1103489671985922086) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 972878684648833046) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 100060658843672) (lf 10134659219) (lf 10134659219)) (node (lf 12953510063) (lf 8265123229802647207990) (lf 12953510063) (lf 12953510063)) (node (lf 15772475619) (lf 8781316786604770230280) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 882806693040783396) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489084556) (lf 11544002644) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1477229061658411016) (lf 1008926169741606988) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 1071964475802632260) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597603) (lf 126455380754443) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 136352327729192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564352199) (lf 9150666053121420951658) (lf 14564352199) (lf 14564352199)) (node (lf 2023655) (lf 7231871355800711905300) (lf 2023655) (lf 2023655))) (node (node (lf 647185) (lf 139646433263627) (lf 647185) (lf 647185)) (node (lf 1080969475564880044) (lf 139649520484428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12913288357382577569822) (lf 134704134553680) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277083) (lf 6272613645666841002010) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 6711509016) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 12885721164) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643239) (lf 6125039683181291503624) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473755) (lf 828755801064947750) (lf 3473755) (lf 3473755))) (node (node (lf 14966579355) (lf 119859653607514) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 1117019159478976588) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485287) (lf 6051198665889813790732) (lf 140203773485287) (lf 140203773485287)) (node (lf 2684551179) (lf 1044946177378304068) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 11074117765) (lf 123158187999243) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 136347495596072) (lf 15772016811) (lf 15772016811)) (node (lf 999917878626533526) (lf 1103512759717183496) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16376496348) (lf 7305793440084505690132) (lf 16376496348) (lf 16376496348))) (node (node (lf 1433735) (lf 12886179864) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 1053965469650600032) (lf 30239992635415) (lf 30239992635415)) (node (lf 9371954918371161129118) (lf 1103512763877933126) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522857) (lf 7305658338692754096160) (lf 3522857) (lf 3522857))) (node (node (lf 13745439023113) (lf 1117012562409111576) (lf 13745439023113) (lf 13745439023113)) (node (lf 5704818755) (lf 1035947773948379226) (lf 5704818755) (lf 5704818755)) (node (lf 9076870067985174806694) (lf 1044925282630533128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 1044942876830105638) (lf 3457381) (lf 3457381))) (node (node (lf 123708011454621) (lf 123155772080212) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449731147) (lf 1117015860944044116) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713584) (lf 6493929530858903093260) (lf 202317723713584) (lf 202317723713584)) (node (lf 123154631229464) (lf 1044953874765119568) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 2751537157) (lf 136348770959436) (lf 2751537157) (lf 2751537157)) (node (lf 1062946280693858444) (lf 139646433263656) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711950553) (lf 1103475377529241626) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 1044923084546768918) (lf 3482023) (lf 3482023))) (node (node (lf 5436219409) (lf 123151745089560) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 981890284097585206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890961617) (lf 7453115184498247565320) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 7674737335355692335136) (lf 3424567) (lf 3424567))) (node (node (lf 120407060603027) (lf 1144050653250650136) (lf 120407060603027) (lf 120407060603027)) (node (lf 15503777987) (lf 1053968769527660646) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164155175485482) (lf 1044931879700398088) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457393) (lf 1071957878195994672) (lf 3457393) (lf 3457393))) (node (node (lf 12013838499) (lf 131951865233508) (lf 12013838499) (lf 12013838499)) (node (lf 7583965261) (lf 1035947767908565082) (lf 7583965261) (lf 7583965261)) (node (lf 974947) (lf 8191120057635816423436) (lf 974947) (lf 974947)) (lf 10469605387)))) (node (node (node (node (lf 1138821) (lf 126453166161960) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 105565330522152) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569923) (lf 9372063005305799114848) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7305631310497920057364) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206973497100812292) (lf 1035951068658057312) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1369121227842846736) (lf 128655746760810) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101305051) (lf 1103512761730449446) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 7453367393773962166294) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 12885590040) (lf 10403111059) (lf 10403111059)) (node (lf 1499295) (lf 9371954895824997842998) (lf 1499295) (lf 1499295)) (node (lf 15772442787) (lf 6272568599774962565128) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 127555698196516) (lf 3457357) (lf 3457357))) (node (node (lf 2214846491) (lf 128654404452458) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 123152013983820) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929839) (lf 7674755336560062316552) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473791) (lf 1071965575314260038) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409359877) (lf 136350985551883) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 123151745384488) (lf 26940786647049) (lf 26940786647049)) (node (lf 14967054487) (lf 1103464381204840456) (lf 14967054487) (lf 14967054487)) (node (lf 206716307161176) (lf 1044926382947483668) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647199) (lf 1117019160485757030) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 126455380754516) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 134706147819630) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 8191120065332397817882) (lf 3244321) (lf 3244321))) (node (node (lf 85771907383428) (lf 139646433067032) (lf 85771907383428) (lf 85771907383428)) (node (lf 6644359235) (lf 136352327729228) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 7305631303900850290696) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277151) (lf 882806693175001126) (lf 3277151) (lf 3277151))) (node (node (lf 1318945) (lf 128655746629738) (lf 1318945) (lf 1318945)) (node (lf 1495239061920104516) (lf 1117024657037197388) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773485231) (lf 828743704692031500) (lf 140203773485231) (lf 140203773485231)) (node (lf 12885098503) (lf 8781587035567761784900) (lf 12885098503) (lf 12885098503)))) (node (node (node (lf 13221798021) (lf 128655746220043) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 1053962166686400552) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568218308758) (lf 134702523645972) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 210015244697694) (lf 8191237155624174780436) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1695919) (lf 123155772080152) (lf 1695919) (lf 1695919)) (node (lf 1396180759362289686) (lf 128654404042852) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332689952801) (lf 1103500669920936016) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 7231916398394055458848) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346057) (lf 1080987063388209176) (lf 48929945346057) (lf 48929945346057)) (node (lf 6778626117) (lf 1144034165005467738) (lf 6778626117) (lf 6778626117)) (node (lf 16108036326) (lf 7674593206973476683784) (lf 16108036326) (lf 16108036326)) (node (lf 3359083) (lf 7969930279830390702118) (lf 3359083) (lf 3359083))) (node (node (lf 1008911880453079196) (lf 131951865233492) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14027448523) (lf 136347495727188) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107185) (lf 6272586616372495335436) (lf 132507192107185) (lf 132507192107185)) (lf 9328951320))) (node (node (node (lf 79174032212100) (lf 123154631229524) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 1144042956669141032) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275530) (lf 134702523744288) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 7969732112650693017622) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 136347495235608) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 1144019870683217974) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764496) (lf 5534689829625983565832) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211591) (lf 1044949473497317408) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 10469605416) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973270597) (lf 1117021363334217834) (lf 5973270597) (lf 5973270597)) (node (lf 131407411962027) (lf 936849886690279432) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424627) (lf 8191237171017337569328) (lf 3424627) (lf 3424627))) (node (node (lf 15235080355) (lf 1117019161895043174) (lf 15235080355) (lf 15235080355)) (node (lf 101553901350691461298487312) (lf 1144034160576069722) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811059) (lf 936849886958714892) (lf 811059) (lf 811059)) (lf 119857237147659)))) (node (node (node (node (lf 1204359) (lf 136348502523944) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 12885524520) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 46734814781461) (lf 1117021358502264932) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 1117015860944044043) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 11543412812) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1103489672657010736) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7674737329858134196246) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 126456722931736) (lf 14161240211) (lf 14161240211)) (node (lf 17114259631) (lf 1144014369366769718) (lf 17114259631) (lf 17114259631)) (node (lf 1603336999258325028) (lf 7305586267904576503816) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 7969876235535350530084) (lf 3391829) (lf 3391829))) (node (node (lf 6375596059) (lf 100066027798582) (lf 6375596059) (lf 6375596059)) (node (lf 129206509461699) (lf 1117015860944044108) (lf 129206509461699) (lf 129206509461699)) (node (lf 110620845065368920025317422) (lf 1044949471886704648) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 10470121479) (lf 127557845844056) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 2483134469) (lf 105565330522123) (lf 2483134469) (lf 2483134469)) (node (lf 1342097980609806346) (lf 136347495530536) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14967005383) (lf 134702523547656) (lf 14967005383) (lf 14967005383)) (node (lf 136904835801273) (lf 7969786154746709934100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187975) (lf 1080992560946429963) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 139649520484436) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862863) (lf 1103500669115629636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 1044949473094664218) (lf 3211559) (lf 3211559))) (node (node (lf 84022336846697872777953286) (lf 126450682986520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 12885721172) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 1044923083607244808) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 972878685722574886) (lf 3408225) (lf 3408225))) (node (node (lf 1297089471455674384) (lf 10469670988) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1495239061920055308) (lf 1053962166686400596) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762366017710) (lf 7674512144379207122956) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 5100470283) (lf 1044957172494745668) (lf 5100470283) (lf 5100470283)))) (node (node (node (lf 188423) (lf 9060384844) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 123152013983784) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332377) (lf 1103478675795738646) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114718431) (lf 1044943975133790228) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214731789) (lf 131951865233432) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1053968768185483366) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457250336) (lf 1103512765085892696) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 882806692772347936) (lf 3244337) (lf 3244337))) (node (node (lf 48930482233353) (lf 128649974808600) (lf 48930482233353) (lf 48930482233353)) (node (lf 1614018) (lf 1080987068757049440) (lf 1614018) (lf 1614018)) (node (lf 1925227) (lf 7231889363602151653384) (lf 1925227) (lf 1925227)) (node (lf 3506539) (lf 7305793452179133595690) (lf 3506539) (lf 3506539))) (node (node (lf 2617548835) (lf 1053962170041974874) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 1117021358502264916) (lf 13893198023) (lf 13893198023)) (node (lf 132507057856721) (lf 7305631306099873546252) (lf 132507057856721) (lf 132507057856721)) (lf 131950455947288))) (node (node (node (lf 9664798854) (lf 128649974677511) (lf 9664798854) (lf 9664798854)) (node (lf 11879702699) (lf 100067101474870) (lf 11879702699) (lf 11879702699)) (node (lf 122610379350227) (lf 1103503965234642976) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 7969741119849947774998) (lf 3293449) (lf 3293449))) (node (node (lf 11879587985) (lf 11543412760) (lf 11879587985) (lf 11879587985)) (node (lf 1466539) (lf 1080963973643862070) (lf 1466539) (lf 1466539)) (node (lf 1013430876934635680) (lf 6493920521460625080328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3342663) (lf 1044926384021225508) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230805) (lf 10469802024) (lf 121506572230805) (lf 121506572230805)) (node (lf 5973270537) (lf 119852807913548) (lf 5973270537) (lf 5973270537)) (node (lf 1071986469458690218) (lf 1071957875511640072) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408249) (lf 1044943977012838448) (lf 3408249) (lf 3408249))) (node (node (lf 6778331173) (lf 1144050655263965304) (lf 6778331173) (lf 6778331173)) (node (lf 123159329751184) (lf 9372026973210245202010) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007267) (lf 7674737324360576057356) (lf 2007267) (lf 2007267)) (lf 126454307012619))))) (node (node (node (node (node (lf 286731) (lf 12886007848) (lf 286731) (lf 286731)) (node (lf 11074289796) (lf 119858310889512) (lf 11074289796) (lf 11074289796)) (node (lf 1728595) (lf 1144037459110953056) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 1008926169741606923) (lf 352267) (lf 352267)) (node (lf 1433771) (lf 1144014372453990454) (lf 1433771) (lf 1433771)) (node (lf 122610245001371) (lf 134705745002532) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 882806692101259286) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 131952938975256) (lf 1543675923) (lf 1543675923)) (node (lf 1581231) (lf 1053942375477051446) (lf 1581231) (lf 1581231)) (node (lf 6778806307) (lf 7969660047360073564168) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 7231916400593078714404) (lf 3162443) (lf 3162443))) (node (node (lf 121506572181645) (lf 100067102130230) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477229061658427460) (lf 131948912214092) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 15906726061) (lf 8191237149027105013768) (lf 15906726061) (lf 15906726061)) (node (lf 3187075) (lf 972885284000301124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 119858310889483) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 126456722931752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531270608053633044) (lf 9150639029324633423974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 1044925283435839508) (lf 17114783975) (lf 17114783975))) (node (node (lf 774704907479523466) (lf 131948912345099) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 132503030833297) (lf 128654404042828) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451359) (lf 1103512762401538096) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522841) (lf 7969930271034297679894) (lf 3522841) (lf 3522841))) (node (node (lf 5704458261) (lf 5637767192) (lf 5704458261) (lf 5704458261)) (node (lf 106115288670369) (lf 12885590092) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 7674539163777948139528) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 7969930278730879074340) (lf 3359067) (lf 3359067))) (node (node (lf 14966595743) (lf 1144014371380248630) (lf 14966595743) (lf 14966595743)) (node (lf 1053962173398212746) (lf 136347495727180) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735783) (lf 5534689831825006821388) (lf 140203907735783) (lf 140203907735783)) (node (lf 10469179403) (lf 8781541999571487998020) (lf 10469179403) (lf 10469179403)))) (node (node (node (lf 11074084997) (lf 12885590027) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 126450682986536) (lf 11611234467) (lf 11611234467)) (node (lf 16577716375) (lf 1103500665089097736) (lf 16577716375) (lf 16577716375)) (node (lf 2007277) (lf 999900282278887444) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 10469310488) (lf 1433739) (lf 1433739)) (node (lf 303125) (lf 1144034163663290458) (lf 303125) (lf 303125)) (node (lf 140202699612367) (lf 1103500669249847366) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375401) (lf 6494001599448057430048) (lf 3375401) (lf 3375401))) (node (node (lf 12282159251) (lf 1008926169741606936) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 139650862661716) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 7305649318299359805448) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 7674728331454972461094) (lf 3375461) (lf 3375461))) (node (node (lf 123708011454623) (lf 136349911810124) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449747535) (lf 1035951066443415636) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 6051207673089068548108) (lf 1974385) (lf 1974385)) (node (lf 119852807421963) (lf 1044953874094030918) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 1368199) (lf 126450682920971) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 128649974808616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288921) (lf 1103500666028621846) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 828750302432985110) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 5100601368) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 1117024660526923888) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025179345) (lf 828739306377019400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 7674728328156437577760) (lf 3522869) (lf 3522869))) (node (node (lf 10671595675) (lf 1117021358502264856) (lf 10671595675) (lf 10671595675)) (node (lf 1613956) (lf 131954281152612) (lf 1613956) (lf 1613956)) (node (lf 1630363545429098538) (lf 7305703361494888349704) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375473) (lf 891813893100847152) (lf 3375473) (lf 3375473))) (node (node (lf 87650737709102135901454371) (lf 1144037461124431968) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16040845519) (lf 1008926170010091610) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919587504) (lf 1044926382410612748) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 10469310471)))) (node (node (node (node (lf 548899) (lf 9328820264) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 131952938975272) (lf 30239321546787) (lf 30239321546787)) (node (lf 1794259) (lf 9371999954911015813216) (lf 1794259) (lf 1794259)) (node (lf 1108019663920054450) (lf 6051252713483388846100) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1400971) (lf 1053962166686400523) (lf 1400971) (lf 1400971)) (node (lf 1958063) (lf 123158188621920) (lf 1958063) (lf 1958063)) (node (lf 999920078253801626) (lf 1103490771497566246) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 100061195714584) (lf 10403094675) (lf 10403094675)) (node (lf 12953510047) (lf 981884781036519478) (lf 12953510047) (lf 12953510047)) (node (lf 15504007363) (lf 5903633718300100444168) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 891813892295540772) (lf 3375437) (lf 3375437))) (node (node (lf 990878240020267148) (lf 119858311430234) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 119853479051340) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7969885227341442498568) (lf 62129856929895) (lf 62129856929895)) (node (lf 3383707) (lf 936857586492899398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 128654404042763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 139650862661672) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564352151) (lf 9372063010803357253738) (lf 14564352151) (lf 14564352151)) (node (lf 16577781943) (lf 7305658332095684329492) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 139647305891940) (lf 385035) (lf 385035)) (node (lf 1080961229026328720) (lf 119858310889556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101321435) (lf 134704671424600) (lf 15101321435) (lf 15101321435)) (node (lf 3326235) (lf 828753601236353050) (lf 3326235) (lf 3326235))) (node (node (lf 85771907383428) (lf 128649974611992) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 126456722931788) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 6493974564656153624584) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490139) (lf 828759099599880230) (lf 3490139) (lf 3490139))) (node (node (lf 1302679) (lf 123158188490848) (lf 1302679) (lf 1302679)) (node (lf 44535388921869) (lf 1080992560946430028) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 6124985642184786214924) (lf 131407411994831) (lf 131407411994831)) (node (lf 9328459800) (lf 7969930296323065118788) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 13221601413) (lf 12885721095) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 139646433132584) (lf 15771984035) (lf 15771984035)) (node (lf 1108007568621060246) (lf 1103463281961631756) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2089087) (lf 7453367392674450538516) (lf 2089087) (lf 2089087))) (node (node (lf 1695879) (lf 10469605400) (lf 1695879) (lf 1695879)) (node (lf 65424633159703) (lf 1117015864433901664) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 1103500669518282826) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7969741125347505913888) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346069) (lf 1144034160575987736) (lf 48929945346069) (lf 48929945346069)) (node (lf 6778560579) (lf 1053962172457893978) (lf 6778560579) (lf 6778560579)) (node (lf 136905372803303) (lf 828753600028393480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506533) (lf 7674737338654227218470) (lf 3506533) (lf 3506533))) (node (node (lf 123708011454609) (lf 10469802068) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989319) (lf 1144037459110920276) (lf 6375989319) (lf 6375989319)) (node (lf 202317723467824) (lf 7231799293808627335180) (lf 202317723467824) (lf 202317723467824)) (node (lf 6711083015) (lf 1044957173300052048) (lf 6711083015) (lf 6711083015)))) (node (node (node (lf 2751602697) (lf 139646433067019) (lf 2751602697) (lf 2751602697)) (node (lf 1433647) (lf 1117019159478976552) (lf 1433647) (lf 1433647)) (node (lf 16644833497) (lf 1103492969715548186) (lf 16644833497) (lf 16644833497)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795))) (node (node (lf 9731940489) (lf 6711214104) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 105565330898998) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890961569) (lf 7674476113383164837896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522871) (lf 7969885240535582031904) (lf 3522871) (lf 3522871))) (node (node (lf 14698127515) (lf 11544002600) (lf 14698127515) (lf 14698127515)) (node (lf 15503843527) (lf 1080990367291932774) (lf 15503843527) (lf 15503843527)) (node (lf 131407546245347) (lf 882806691161735176) (lf 131407546245347) (lf 131407546245347)) (node (lf 3482023) (lf 7305793455477668479024) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 136349911810148) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192781) (lf 1053962166686482522) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 1044931879968833548) (lf 974931) (lf 974931)) (lf 10470088788)))) (node (node (node (node (lf 1204357) (lf 128652189450280) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 100061195714600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569875) (lf 1117019159478976612) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7969714097152671875092) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797105876965343236) (lf 1035951066443415563) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 131954281644144) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832853149) (lf 1103478677137915946) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 7674728322658879438870) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 119859653066776) (lf 12013723795) (lf 12013723795)) (node (lf 2089143) (lf 1053942375477182518) (lf 2089143) (lf 2089143)) (node (lf 1053968771877191842) (lf 6493929528659879837704) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3490125) (lf 1071957877390688292) (lf 3490125) (lf 3490125))) (node (node (lf 2214846487) (lf 136350985846904) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 1035951066443415628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 1044946173351772168) (lf 69826572574823) (lf 69826572574823)) (node (lf 3506559) (lf 936859785516154954) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483101701) (lf 136350985707640) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 6711509032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16577667271) (lf 1103469878763061256) (lf 16577667271) (lf 16577667271)) (node (lf 25233924214) (lf 7231916391796985692180) (lf 25233924214) (lf 25233924214))) (node (node (lf 647215) (lf 1117019159478976523) (lf 647215) (lf 647215)) (node (lf 450611) (lf 128654404042836) (lf 450611) (lf 450611)) (node (lf 15101321423) (lf 1103490773510832196) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 882806692369694746) (lf 3277089) (lf 3277089))) (node (node (lf 10470203524) (lf 119852807913496) (lf 10470203524) (lf 10470203524)) (node (lf 13356277955) (lf 139650862661708) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7674566185375712411656) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163))) (node (node (lf 53328528744465) (lf 131954281513072) (lf 53328528744465) (lf 53328528744465)) (node (lf 12248998395249496195084) (lf 1144046255204073548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773452495) (lf 7231790286609372577804) (lf 140203773452495) (lf 140203773452495)) (node (lf 12886007832) (lf 8191327254005001420868) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 7231862348606289805445) (lf 131954281152523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1080983764853276712) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 1103489670777962516) (lf 1777753) (lf 1777753)) (node (lf 210015244632158) (lf 1044942875622146068) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 7600842271574581133446) (lf 10469802008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 131952938975332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287299617) (lf 134705745363024) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326251) (lf 7305703374689027883040) (lf 3326251) (lf 3326251))) (node (node (lf 18143619751945) (lf 1117015860944044056) (lf 18143619751945) (lf 18143619751945)) (node (lf 6778691653) (lf 123158188032096) (lf 6778691653) (lf 6778691653)) (node (lf 16644907238) (lf 7969741112153366380552) (lf 16644907238) (lf 16644907238)) (node (lf 3391851) (lf 1044949473899970598) (lf 3391851) (lf 3391851))) (node (node (lf 1008911880453079184) (lf 136349911810132) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027448519) (lf 139646433263700) (lf 14027448519) (lf 14027448519)) (node (lf 132507192074449) (lf 7453178237092054122508) (lf 132507192074449) (lf 132507192074449)) (lf 126452897726488))) (node (node (node (lf 79174032212100) (lf 9060515924) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1117024657037197352) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275482) (lf 1103489671583268896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 6272640665065582018582) (lf 3211529) (lf 3211529))) (node (node (lf 10805715081) (lf 139646432772120) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 100061195894838) (lf 16644513974) (lf 16644513974)) (node (lf 1013431976714764448) (lf 5903624711100845686792) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 10469670952) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294601) (lf 1144042961098489962) (lf 4765294601) (lf 4765294601)) (node (lf 131407411765419) (lf 972878683709308936) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506547) (lf 1044942877501194288) (lf 3506547) (lf 3506547))) (node (node (lf 15235113123) (lf 1117021360918298730) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353743) (lf 9150621008329054142554) (lf 132506252353743) (lf 132506252353743)) (node (lf 679987) (lf 127555697999884) (lf 679987) (lf 679987)) (lf 123155772080139)))) (node (node (node (node (lf 1335431) (lf 12886310923) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 12885590056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 1144042956669141092) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 828752501322055700) (lf 17114800375) (lf 17114800375))) (node (node (lf 95118293049477) (lf 1117015862219309152) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 119858310889548) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701915) (lf 1103490772168654896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7969885235038023893014) (lf 3227927) (lf 3227927))) (node (node (lf 7748434236364146507923) (lf 128655746220056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019870683611294) (lf 9150620988537844842550) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1603336999258325028) (lf 7674521149379438624776) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 1044942876695887908) (lf 3424597) (lf 3424597))) (node (node (lf 6375596055) (lf 1008906382558887990) (lf 6375596055) (lf 6375596055)) (node (lf 129207314800843) (lf 1144037459110920268) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090855) (lf 8781587002582412951560) (lf 132507192090855) (lf 132507192090855)) (node (lf 9060319243) (lf 7453376426261984362564) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 4630618117) (lf 100062269456395) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 139646433067048) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14967005335) (lf 1103489669972656136) (lf 14967005335) (lf 14967005335)) (node (lf 1121531563521933528) (lf 1044931880505704468) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302673) (lf 1117021358502264843) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 1008926174841929818) (lf 1466531) (lf 1466531)) (node (lf 140202833862815) (lf 1103503967650562116) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 6125057710773940551712) (lf 3227943) (lf 3227943))) (node (node (lf 10256524826167014998022) (lf 128649974677528) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624729795) (lf 126456722931796) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 6125057697579801018376) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 999900283486847014) (lf 3440993) (lf 3440993))) (node (node (lf 10625756950164884619280) (lf 10469802060) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1695823) (lf 1080983764853276756) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 7969660049559096819724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 9328754712) (lf 7674755370644922777670) (lf 9328754712) (lf 9328754712)))) (node (node (node (lf 319495) (lf 5637767179) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1053965465221333032) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120901717) (lf 134702523662358) (lf 8120901717) (lf 8120901717)) (node (lf 140204243271902) (lf 7674755343157132083220) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3288473613) (lf 136349911810072) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1117019162968784998) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401054597152) (lf 134705745477726) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309873) (lf 891813892027105312) (lf 3309873) (lf 3309873))) (node (node (lf 10330573015638421438472) (lf 131948912345112) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13222035588) (lf 1117015865776078944) (lf 13222035588) (lf 13222035588)) (node (lf 61030076801099) (lf 7969759126551875895304) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244399) (lf 7969876238833885413418) (lf 3244399) (lf 3244399))) (node (node (lf 2885984291) (lf 1117012564825276506) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 1144042956669141076) (lf 14966972619) (lf 14966972619)) (node (lf 132507057856689) (lf 828752500785184780) (lf 132507057856689) (lf 132507057856689)) (lf 136348502523928))) (node (node (node (lf 9664798852) (lf 128649974677515) (lf 9664798852) (lf 9664798852)) (node (lf 11879702695) (lf 100067101540406) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 134705744969760) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 828759098526138390) (lf 3178765) (lf 3178765))) (node (node (lf 14027071633) (lf 119858310889496) (lf 14027071633) (lf 14027071633)) (node (lf 1466523) (lf 1116992771199696950) (lf 1466523) (lf 1466523)) (node (lf 1859683) (lf 828743704423596040) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 828755800930730020) (lf 3408201) (lf 3408201))) (node (node (lf 121506572230797) (lf 128653330300968) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973352517) (lf 123151745450060) (lf 5973352517) (lf 5973352517)) (node (lf 1071986469458493610) (lf 7305793433487435923464) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424633) (lf 1044949474571059248) (lf 3424633) (lf 3424633))) (node (node (lf 6778298373) (lf 100067101294632) (lf 6778298373) (lf 6778298373)) (node (lf 131955422773392) (lf 9372063002007264231514) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007251) (lf 5903633724897170210836) (lf 2007251) (lf 2007251)) (lf 128653330300939))))))
set_option maxRecDepth 524288 in
private def p30765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431e03390c6a177069485d43a381220e8a054c08b0151029604580a49fb7019c7ed422580ce08921d2c09107490ea604883a88453019c114422780ce089a115c0670455094604782508c7f184431f437180d20dc20a4c0650291029e04580a68c83184432046438c22190a7eac08d1fa905ce0468172a06f188481b473180921cc2116c0670459447614790bea19f433c039511b834641d60329074a23302140848162a22f144c01750ab81ca42aa88ac5850bd5444e07880a38116028a367c0650346052211fc6cf047d44462798402a21f1334886c40f0921442e2c38268a21303fc1ff470d8de21c32883c08301be00f404a413d820e052c09e5105811a06b4879510383fa3f82880c1a301ad0d960168364a1ff07a410350fd85121712348c04700ed02e634880b8a0af010c0319056a1f7011c39850f9864e0bc287bc0471ff901f605f80cb00f943d608083d701ad43ce08090f187b2035a03ac01f003201d2877c0f921db018c03e407f809201fa875c32703ad421684280b8a1d3040487250e78dea1c263c48708a1cb023c13e80d6874f02441d350e3854e035a843c0b9210e04fa1d5c0910755438606182b0a1bf175c2a446958d2a02e2849c05b02a204fa345c68b0171082e105821885eb18f417a47738f161dcc2fc50738bc60ac236ec05b046200dc03946c38cf21b72351c15101c608cc139805b0d461cdc36182170016000c83946a380b619f43519092a10b421410e50dd8bc60aba86dc69f0d5541ee00880b920f6198a36ac7370da943660f58268a1af043483346fd8de21bf286ac3210bb20ac280fc181203d427684e80b8a1a7013412b90d183d60802346c68d0171433e85981b8a0df07a483750cd8c660bda865c6790d054176033905c9ff71024210423d810e08f238cc063008a3fea344c7190de21a22864c6d50e6e1a1a335c66b0e31236e46d812713a5431e13f82248d971dbc36550538812118c829466f8cde1c8a82ec27f20b9431623682f6a187184c31b50198f221ca63c587288eff1e043bf46938d2602e238ec78b0e391b3e36790190529028607880a08f1b1e3c3c6904ea183005481150bf87b6035a85ec3e70999419e03281af20cd42ee19180f703a142e63c386cea16f011c81150b580c603ec03e46bf8ef21afa859c6b50cf31de433c50ab80be08cc855407b80c6011403d50b180ba02e48438144a15f03fc27981d6a15b011439850ab806a01ca340c7890d01418e8318296a1533f5c3a350a78a3641b62fc906d0e8d425e043805f03c2425c11f86bd0da31e243685085a10a1afa852c1cd0651428e02f9096a143065484fc0b9012e427634587870cfd426e0218045031d19ae05c866b0d291a3e34780b88def1de437b50998d861cdc37d509783c2086284ac33106d5424e0398001027942460238ff8a11f011403a508d81220f5406b508ba10e02e236fc6df01711a7e3bc869ea11323cc2c888f6a10f1a7c842c7790d1d1b7e348900f027919a633486de8143022c0c080a08d371e1c34d508380ba00dc071815120c301cc05c90610ce941be145806705c20892356c7610d591aee83786baa103066c09e507f85160bb283ec7870d751aa63c486a8a0f71e2434650798d6206ea83bc0e9037202e483086b0a0eb04340a446a18d421d843605073827a01cc838c69b20df1e1c33a46978f121a5a836c78f0ee141ae33486c2a0d31e443abc78b0ead419e171814884171b0c05c86690d25080e10180190415419614a906381721b64830c7870d15028602580a0a0bf019c145905d83d2089282dc067051607a4113476d8f2a1734336c66d0ed919ce30986730ca541660248076a0af03bc03c4fd981f20aba377c6131fb119c633886eea0ab07cc0fa860ea0a7108c828c7230c7219be33787848ce719cc3c6504f8c261952826c77d0dc31e2c37046738ce61dec31c504b8c4a18441778642a06f184481b50498c2618e2823c71f0845411630d86548dd31e3c374504389b2410638e878b0e7940fe2048422a07b0adc10982d28eeb1dd42fc471f8f021c7a102c051040940ee38d87278f1e1c9a81cc7270f1e1dea81bc54f0c7d40d60e684fc85430aa415080d6a06700a40158516a0631944817c5cb0f1a1e3c3b3502d8c6a101626c877f0f021cfa1fdc3fb01861012815c01700560d7a814c1ed03d60c0a813c303011e07ac1438250a04b111421e811ea047018c03d4ff3867e3fca810c09107ba0cfc1d5501f821a04b280ec52b0c1d406e35d90198f0e1b6280bc0c301a6074a80ac3791b21404e034862d06e1404637c900f8ec21a82806c371201714ac29a860ea0130324067802ea00f07b40f7860e889b18b4226806907ba0dc2802c63d08dd400e1f380d6a003180c304844e8e6303dc7fc41d98f0e1cc20eac1d9017e0752322c6110c893ffe308861f0c853ff60318ffb81f201e27fcc06300f13fde07e832705613fd614185c29fe702441ee83a288a7114c302844c9fe313c43264fef89c619327f6c1a703a613943264fe381220ce47f14feb87ae3fa6034833706e13f9e1ec84cc9fcb018c1eb837080ef018c07d80769fc70f541d14fe18c6e146c7efc77d0e931e2c3a44fdd872611ea7edc53f04593f6631b86530ef63f5e3c7878c9fab04740b94fd388ca18ea7e8c6170c7108b60f882850459) (ReplayFast.packedGroup 6 0x421a853c055040d422e287862f0c1d22ee06180c10cba170203ac0d5018601d411348b787ba473a459c1972116050a458c72f0f2e1cb43aa85910aca22362f6865085670bfc8ae42ad85660304156487b8652455427e48678a02146a416c501214d1ff63a18796826f103c2464131826e005c098436786ce1ff23ecc5910ca50d9e1b3882d111a21ec22b91d9024e1f62416d1e9116e125c308882d0c99214e143831e905b46e4459885311760224043882d0b0e22c44338569238b1d7438b91c4a373125c8f488b70c2246e28fcc5850c9947de07a8400a39f0cfc1b851c18b1215528d4c5191ebf1c443ac48a38b0e193244bc05306c10d9e44b835d86ba006c1b3489790f6225c1ab88a2912f21ec8d48897105a11648e091e9116e184404180871bf63d7c12d864ca36b01541b351a990f647048f488b70c22193443d91c1011202148da91a5111a020c433835307761c3c39c91a9095e461c27a84f707aa44228dac87b23821cb43aa88531176022404391f7116615a48da91cea3ef47a445b8611235219328e7d1e9225a22da8e0d1cf23ee47043fe51f78112020c396871510ce0fac1a983b6a3eb1c541dd51ef893e136a8f4d1ef0efa47a28f9c71d0e9247c628c85f3084147be45187070112020c433887b06b20eea8f6c16f031d47ae8ef8568a3d3214c45d86130c72117c43d51e7893a413a8f2c24b0605478e22b84f48ad316442b451e18c0219328efc7390e1d477639e84d8a3b7127c23c51d9810a02248d291d78812411e823872aa3ab1df431c51d3892e47460b7848ca39f225c24c87fca1c70a7c87151cd8bf619322d5c5ab0b52035c8e483f909f1472e2d580d6a393072c0e280d6a37346e432651c38eba1c5c8e151c7a33e13e28e2c0890106470e1f683b8a38302140448497111a469443d51bf849615f28dec3eb077146ee15285e8a373162441651b78112020c8d848538616214a8dac8b10b0e20b28d9c089010e469a8d8c3ef077146be39591ad8efe18e28d5c3d907f2035a8d4c089010e161445188b1234f140c2b551a5881211ea8d1c05f0df61bdc835868f000e08628d0c089079a1a2a8cfc08b01e2035a8a3c017040106e60dc91470129467602882068deb1a0437a5011834e03fc878477180ba1dc48088144a33714342bd519981be0ec401f8786a32f12640c85195a32a3dec1c18f6ea32b0ddc8c9c37d1ee54646140832120e5463e02180a29fab1304207848a890b12147ea512981860304894850d0b81463604a91470375462e07c807ea31306a40a45187881e1254257848aa11f09dc0f0908ea26f038401f9136a30b0abc06a83fea22f13b4326453d8a2a445a29cc5390a7a183a28bc5170c1d460e045818ea30312e427a42e985be0ba48bfc3430682183a8bec4f307f545ee1eb8370a2f3098405251778e961cac23a51758b52197a8b9d029040d45b6079916c8d77077436e86bb042d41ce0809072a2e30f14345516f89d6075a8b6c25d009a02928b5c1b1029145a62e3859ca0f31a6c83c51678b0a45962d0857ea203019488051638bc219328b0c0d507f9457e2799004a2bb0c7c8adc2b9060545662c4826aa2af0c2406b5155850206cc87951538366400a8a8c5c30b82453e2868580a29b01541af511d835e019488e514b8a460dc28a4c1bb012e451e34086b286770cec1b1513f87ce44fa801c28f2005451634c8682a28716142c05141a16606ea89fc65d225144f634f813ea27700cc06d908ea27303a401d908ea26f0ecc04b513586c244ce0168206a2630f5c1fe512f8bba1932840d0810c9944b6308864ca2571a2c83c5129851e170a893c41f0255449609f9123a1b6059211fc0e504e2021c11f512184c6193288fc2cb05e1444e19182f0a1eb18a432f50a18b0e099a84fc65d051e0c7a84bc72708e9425607a80a4a1270cdc1b1508f812a4324121508581fe074a19ec1850c990cee19e833b0c1d42060268263014941c603990712101420e31484b90cbd40560228ff8a01b1d0c26c478f81fe0ff23c5c40906a610823c4c04b0302444a3c3c083213d082e02f820a8f03017c842477981ba42823bbc06920191dd60cb9082889b113422747718796425209ec197027901e603480788edf01a487a4765832e424a351c1970d451d8e13b90968ec30e1480a407380b601ca0b1c08502c5085e02f82168483021c1204165810a059204ac08301290e5e044839686d701841b5421b80be086a10fc05f043d086602f8218843b017c10e414580ba051209fc05d027d050602e8140828701740a1439581120e5204bc083012d1d6e1f783b48487021c121439981120e623a9c065211d1d2e3c087748e8b1e043a947018f021c02376c7810dd91c463c0874a8e0f1e2c38846658ef2199234cc7790d311a2e3c3868a8cc31e1c33046f38f0e1c1a373c6f30dcd1b3637986cc8d4f1bcc35347438e8a1d0a397c7450e5d1c8e3a287228e2f1d1438b47058e8a1c123aac76f0eb51c563b787148e071dbc381474d8ede1d32333c78f0ccd079e3c781e68e731e3c3aa46f18de21d9239bc6f10e711cd639b87628d731d8439a46b78ec21ada331c7890cc517e63bb85f88ccf1dc42fc41e78d72079a008c6670021199633280108cc7198c00846618cc20042867c0e300b6433a840c10b00ba420288cc1952231)) (q (ReplayFast.packedGroup 6 0x19c1bd88731ea21f7481b87b290e701a4032837b1d3e054477747dd8f920fc43ee42158dba19d410a868a901b081c7914807845e08c46b547d1a61e2034403931b0f56188c03187d11b3218fc03380631aae0334009801f20e635ac103822f1a951f463d58013003e1f4411882330c7e21cc1038f2690e70334009801f20e6081c7844807a61e032c05e81d7101a03340318013003e081c99988731d8a4cdc6cc8807045e36848398d6aa66f08c44034ec580ca018c73a8d4b02a23b1299ac23302b6387268bcd17029e33f2999c013003a4cd40999332a66b019c03280631aae39f40a88ecea61f2034033806500c60074009930f266a355c73e87d1029a04cc71947d18f56019c009801f040e1f440fe8efaa66b0074009813326364cce033806500c64ccc689815b1c054cce033806302aa053c67d530fa61e4c86439931b8f9211643e0487388c2119c439530fa6362034031930f1b3201940318d2105de007400981331a0e4c843d9814b064634e2990c0cf017a4c82987c80d00ca007400993131d4e04cc730814d261d4c8681b84028f671eac99087b29c23381c7088cff00ca018c733c14b1a3138460328e0700c634c2703ce1102a2055c7034e119c2205347335331843e1a840a2532f803a4cb600981329d1f05347454e479af23a3c0a68e46a657188c32053298c4a1902806d00d0ca94c9e328900da01a1e5a992c22f1ad94c7624b816f0315203698d863d263a4c4c3d5801d0026203409981271cc94c8e3d5863d003a004c0a8814d02660c8c70c531da63618f4009801f2626081c98e532184261f5a3f7c7ef0f494c7e24b864ca63b019c0318d9d1eae08c4794531b80d2018c010801306c64c4c98ccf8f262f35d498ac3771f094c4e0679311817a0ff2782c23304623c12987c7c90fa24c1c3e0530d80d2018c6b882311e1d4c2e1198f66a3bb1dcc8ee53098026007c1035307a576477294bc0cf017a4a5a982c48307454c0e7fc801904494c06139820a83f3182430681f8a5ff125c0c852fd83ba4bee13d8218a5f3012481152f7a0120dc297ac3e506e14bce2868582a5e314dc92152ef81a6030c0eb52ed8186030432e85c4a5d7415411252e988e60592973c19b02160512972c05d033e1a4a971c411068e183a892c19b0216052c89246d780c21494044856103c21d8c12186d70da21bc434682930b394b861f08573068e0e9296fc7550e594b7646b8127139d1fbe09387eea5b7019c113802501ad4b663be87490a314b5e2d392d58c4e197a969c6310c1d4b462aa863ea59f0d5c21487210e4a1d34373851f259b17d416452cb86ae4b262818518a58f126427c52c5881e122c45b8454a5870d5428c504da5861d3428d85ed0bea18dc82682c8a5871b8c3c182c90be218da960c1a523d122c624f88b10be617bc95fc56520d21942458c49f11624ab295ec1fd05921b8c372874d0e46146c2f98422a577116495cc35723e510762f9841d0a3d4ade3b485cea56b192c0c6818b00960292959c5010a320ed4958c7170e9d4abe318844aa353140c8d48564a55b127c23a52ab8a061d1c39c8564a29f0244047914ea5530a442e64f959f1a35f41bb8f94a54f353c79a83771e6d4a962aa8640a5473cb479c85611e854a860fd851a8ed71c443b5529f8dc20b2294ec49703194a6e1f685ca9ba702440468497091d373e94d8dd3075a373a94dc3af07623a5a94cc6210c814a5e2eb8402a52b0094112529388da190a948cfd70ca545962c29164a51f17e4946c72308414a2e0458023002a0234944c133031d4a1e39185f8a50b16042c185850b854a0e2c68652a4eb125493a528181160054047802524c549fe3a686e2a4fb022c04782a524c149ee3258268a4e7022c04692729083185c30a8840a4f312540e94f2b846a3caa93bc5030a3549d6048808d0966123a939c499039a0632938c3930ac949be1c984748fe7117481f47a98f52049c3f9526d872615aa935c6e70e4949a60458023002a02340998188a4cf192c0c65265806601ca294c5290c1d498e103826aa4c31624134525f8e9a146292ec0c701760ac292dc015004a081a92cc091011a495e20784c309254596048808f22c9495612f82aea4a712e427b5251893e11da927c091011a4432321c6230c8549363a58792a4970a140f88226a49309fc9215247948a0d5451841f78c1e07dc1815245810e09c4349524383d2089a873c3c906620dac8738398a483017c0ee8660a47f03f419382aaa47b0f34198923b8a4a0daa91cc10b210d48de04483cb0d1548d630c8652a46703f4918c1a501ad48be0d380d6a45b3e1c1c08f98a457178c914c3d707fd1e363c6877aa44f102423b52258a42488e7ef8636a443104422183430c1d48260329208a43f103c8e8521d8a06147a19dc0550675486e8f480d7011a0c0a431c35306ae218a90cc3af075a36da906d20d05f1485e1aa83931f5148562e692138cda1e0a906c623034a4832908cdbf02aa369a907c3a30b0548360eb846d24170bc4321520980d2114a903c3e50cbd0b6607f80f11b790b4616885f105b14816191911e9cdf077c737520388e60e52900c6f10dad47fe0288132a3fb078404a90c9047947ee0cd810b02c5432e8658094a24f010489351e9811e0a1c06b51cf820e042c6d451b9814a1624200508780ba) (ReplayFast.packedGroup 6 0x16142c485d1268a09447df8fc5047e3d82050ce091d3e4db40f2806900ca3e047268cb71d26067c9bf8fa101ce0f147d2863d2702109477284ef0c9a37e403480671e8a20747b7823304e602847cf8559043137e603480671e8a007c0f081dd1eba3c64102c2590409028603480671e8a09cc02c86bf20d61a3c92280831eba37e412d80a09f3f01a40338f45019a007c2ef85850b1217449a28f6f04a23e9c7cf8f5d03c208fe2b0823e884b01a47d083c500ca3a4c0a88424a70301a47d080651d264d4444a84d502a21f229bfd3131d3e382403480651d264db42798ee502a20fa47c084571f4a0e1c31e87030fbe4d563c1863a884b067c22b84cf08da1f7c3e0863b0efa1c74212840d0812384e09f84a90e6e1a92704d37f06f60ddc74f936d03ca4cbc1e780cf017a019c032805926aa39447048e2d26260ffc0cf84f309da178c72a8e131c6e36dc0a8808326d14dfe1bb8e9f265e395a335c66b07e94df634a937b8e6e12a29bcc1dd042d4dde0bb80a2a6eb01a403286090c0611529b9c60d26e3181c22a536f86fa0dd46b7466f8cde10829b6c1e526d71274904536981ca08cc13993678d16421c33a800100e53e467c8837d06f63e627c8cf91070a3e3a7e3cfa507063f1a9b2ccc7070632da9b1c37706fa3ee29b0c37d06f63f329aec5e307fd4d6e0f0820aa6b30df41bb837b2687008400983611f5d428e13b90a28d7708c435d50eb9d3e360a86ac78d21853dd603480631cb736441ba8d889cab004c84a8e398b1219326cac22f260121de30f863e8daf0f0c03188771aba09dc2ad85d1268a177c6c58d810dae359243bc0cd003e21dc1288d0d8b0a156a43bc5890ab5218e6ca83b119dd2176431885d06aa21da684c0cf017a226e2ee83fe83cb4cbc0f248959dca0dec77348119f6213cc77447b3a3223dd22a5d1410db90cd61188f1086673f0c1c28fc683cb0794034833326b23962199c06903ca316472d80cf017a0ccc2a584e30669152e2a581e50666018c0348d0300ce38bc06780bd0806178c4088e38866701a472e41e583ca152c19993130f65204611988108f670dec9ad80671c6208c4408433383ca0ddc1be837b066510ce06780bd066b44bc1ff43338042004c199835f1ca90cce010801306660d7c72843338042004c273835f1ca5079603181e50f6611b41998d0683cb018c684854b00c60794199c3751d3e34020f2c0631a0e10ac21981e509ce4d720f2c06319fe226c9898d0526860f0c199833503ca1e86291855683cb1e840f28894866b032c05e806301d603b467b90eb19f90cce032806319ea032c05e8197269233da0f2c06319fe07940338cfb00ca33d4619805926c20b3c68682b50a510796031806719f6033405e827b04e6343486a8cfc83c707940f18666859f1a3c37b836b001a0cd419990b1059e4d7a9b0c52504f61a3c37b836b001a0cd419990b1059e0b349afc6350cce1dea9aecd0526b33a7c990454b899e152a365c6e30d9608da9a0c6090c061142992d3251ab1152e2a5931326814d363828784a68321cc3d9806326824d346cc53578c9a20762ef855a8a971ecc237854a8ef302143bc454b90e64d5c1be840526ae0df49ac88730f66033c05e8067003e152c2018f55233a3c9c118881c8a974d5c1be854b26b221cc3d98067003e467440e935d046208d47aa85e31e614d7677d8f270466178c78453578f664d342a588730f66033c05e806900ce3f047a884030bc64d5c7bd454b90e6152c03493131f85152e1be87b308de033c05e887307fa3f322a3c54b0c06151a9acc873019e02f4034935907fa39629abc23326ad4d66439837d26264d649add3091c454d660338e3104621ecc9abc81d080b101431d53558042004c1b18c56a6a736ac0cb8da6a6973a1c0a88edca6831ecc2374f939f160ddc7c95315a62a3e3a99bcf3504663d92439c7b300d2018c9a088731ae20e142378f9090e74d2c1c287b3266e4d442378872a6a3032c05e93489c2b01a40328e69029a38529a7c6130ca14d2e3d9934b269b119423387dea697018c9a080690f6611bc6c745598a4615629a4c32303ad4d063d98e9f26814d16067802110194d06031837306f60de42378d84a473066c91c533f8f0a06d43a184daa28b025c8a2812a901b16141d247d184f609cc6be85d91ac51ece3e887b3101a18f403480630042004c99f8d7106c64c3a99fc0630042004c1bd837306c635ba406c80d0fa24d0499f534380c6342a9a0c0cb017a075c031801d002604cc9a19341268a052c6855347a08210a29a2c06500c6348a9a1c06900ca0dec75181511de14d060318d3c901b203499fc7c9266e1f4299ec5010a314cee1528328a6730e04749533787d61eea999c0631add4c86034932126470dec1c08e4ca64301a4031931b9a060dcc6804e1180ca018c708480d901a4c6c3d987d10c7a0084009836300d2018c6b783731ae14c6e3e8880d0f6618f4010801306c601a4987c37b07023e02762c62505de1902406c7b30fa24cac406837b00c60dcc6c48e9f8042004c1b1480d80d2018c6c8806900ca01c49918ea28fbb049c21447b380c64c843e880690c8620343ee904b06461eca406c0cb017a01a40338013003e075c74f837b10e63d443d5823110193a7e03480630fbb00840098d8f06e60d8c6c247b380d2))) (q (q (ReplayFast.packedGroup 6 0x1eac352900f0dfa1edc698879b032e1f4426784e71cba35e23e8c06300ca34640cb801f1af6019c6a780cf017a01a402c8403252e1f442f18f951ac60f4407480b88f6f007c0318d6f065a4dbc6bb8d7b00ce353c03484f3252e3e541e8923a8f57018c09e801f1d3e4dbc6bb80cf017a0d34031813d0142019468c81071a62065c09f413d827a01bc3d5413d803e0dec033813d0f6e3cec36e93091e211ede050813d003e0ddc1be80cf019a02f403480671d3e3e4c7c38ca91e6a1b748558f0d1eca43742f1825f222e100a09ec069027a3a7c7c9413d9d3e04f23cfc1970daf041c09f467d833e04fa09ec6750d36007c1bd837706fa02840328f871f0a3a1c083813d09e61d9476e413d803e0ddc0338f3506f63e1433e8669019e02f4034806308064a5c2e385e31f2a3d9413a8233052d007e06780bd00d21b5c00f813d0f3e3a7c987834d1f1d1e7e36b8069027a007c7c893130d2f13ac904413d9d3e007c36b8069027a3f1c212812a827b007c191801f0dae028409e8697029a1eda34bc06900ca4ce474e413d819e02f444d813c89c707343f7413da62613c4034813d0c990d3627983fc827b457c9b2412b9f4a0e047e1401f8dae01a400f8edf02563b5c0348ef11d3e464477283811dd904ae050801f0dae01a40328e69020e048470a80671d9a42ac33a86770d2e1a04072803500b204ac74f8ee506a60d3404b8d091bba3b4c8698ec30f3e490200fc6d700d20194271801f027a065c74e8381190904f636b80a102ae01a40338065027a3d3c74e8f790f4b041c68e413d8dae02840ab80e300d2019c1c0887303761ad433c813d215635a209ec0691d3e3dba00fc6d701c6028401a8069024202f403380650f4a007c439813d19563cdc7448c63032e08fc24c919721024c3209ec01f10e61b5c1c080a102ae038c02c8d35032e0c840dd86b50d3e447c09e4873899e21ca6b4c02100260d7c7a24d3580d20194642c02100260d7c749401f89c61b5c05080691f1e0c8403480cd017a0ac47e1806700d23d3c2ec8fc504f6007a3d2c6d70142055c3d2401f80ca01a474e80671e9e055c07180350026007c64286dd1e42080412e82531bfa47f47b04c85820e321268ed0ab190b19d434d876498c7138c36b80a102ae01a47c788730f91138e642819700ca01a40cc8ea118c61b5c050815702424c4c2718e4d03221e92642c0cf017a0ff436b80a11a3a1ad469a867902ae01a40338065190a39ec69bc107227932160ab80e3019e02f436e8c850f4a12647044c8580d2004c00f8207190934d636b80a102ae04848cb87a49a3b133c36b80a102ae33ae07181ba8daf01a403180a100ca31046b88d1d020e33ac6c786d71a6a052c0cb813f0d3e1ad469b8d691b1a13b475180dd1ca93a8e267806300d2019468e8197029606ea6b4c4cf00c601a40328d1d032e041c0a5813f0d3e1ad407581ba9a6f018c03480651a3a02846b886d71a6a065c083814b027e1a7c35a93131b1a03ac0dd887389aa21ca684c08703c2198a677c0dd012d1b5e9a8806900c633ac6c784f30dae33bc0e682fa99df032c05e832303a133ae03180690042004c675841f06be35fa675c06300d2019468e814f0f811a6634c86aa8daf18f474f8c5881c300ec06e91448143038498980a11d3e01a403186d71ae235bc1b98d748daf3a7c05086d718b1323e03480631a6634dc1b98d3498b301a40318d910f0f36241b98d9c8daf4db40709004840b0dcc6aa41e599de0dcc674412f9aca0dcc6b440e181423a7c9b681e5019a01a4032806300b2081462c8ea3191e04bc36b8d7f1a6a347468184f30c9a067c6c68789078a33ac6c8803f01c20ecc7ae8d6704e61e1a36bc12f191e01940318d091a3634cc0cf84f30c9a360c23686d71b1134260318d0909e634f40978c8f086534261968373079e04bc64784cf019e033403180591a1237e469b8d9d033e19343c48cef1eba35a47a986fd0e6e0dac25585230a4a193c6cf85d10b853d762ef8ff69ea7020c13980df0d293a8e62c80a11d3e4db403480631ae235bc698837309e635d272ec06300d235c41e780cf019a1bf439b836b0956148c292864f0ab235f2219c49d086613e272acceb1c9b033c05e8e099caa0ffa62cc1e5093a06d49b68e9f014204bc7048063265e3164685412f803a004c2768499025e3422704c0a1191e19326fcc06500c6346c1b98d1e9a13018c9908d04991f018c00e8013026630ca62cc64b1a1213e261cd2130b9515662eb85c2841301940318c351a360dcc68f8d2309da10ca102c0a11d3e4db4034806700c6354c6a883731aaa3564276806300ce30e421940a1a6da01a40338e0901420e041028f371c5e3d3c6478f530c7a082421942059c124db410285591bf213b4034932f18b219326fcc0cf2622156605083811c1201a49978e58847f05448a0807284130074009812f093211ba102c0a107023824034801f0ab237e411f81e103ba08246848f61040a3c82104c0690026007c7b18f2504b208226fcc0691cb2342472e455981420e0474f80cf017a01a498a889b1f2508fe05083811c124db40348065047e3a8c7e184251de2054406680bd00d21eac11982311efa3c942f09254847f4db405083811c1201a431e881d1a123de4119823f0ab510962799312847f0334034801f0bba) (ReplayFast.packedGroup 6 0x46dc1dc882907d21f6c27e81cd0fa51ec62b885870fd21274432808501121f4c3ff870f0e2a1c9c3a08479104e05bc41288651132202c684883b10520fbc26c845d0f6120ee32581cd09fa063407a92b48fff219444c85871016022404183bb06b220922b8c5710fd11f6e432880b0fb621fa3f4c7e90b0e207a3f4c86510a915c6432880b0ae220a48db870f0e4e1fa441d8c8f06161ffa647c64b243d20ee32580850112161c43f91a5243e223a3ffc085011220ec8ed88268fd321943e9c7ff0b0e1fa22b8c8650c961f4c27a84f701fe073464781310ffe161c0538571024e1e9a2b8c0890106021c6d885711b751f4e432880b191e34243e947db88ae022404183ed06a60ee4389871f0852049c3ed47d388ae022404183ed06a60ee4389871f0852049c3e94899913220aa684c45710160224041835907761c4c388871f23e1323e43f8587104922662c388a4905322642c3882890cb21946478089010e46cc2b488ac991f47144054c858efe18da432c80b0112020c0438865238615aa631c1cd258d2196281830b10a120860f4822490172194410858710d246cc28187590e22202c62cc1fd0a3522d68d9875d0e2e0d541dd489b8a064b0a44ac27f045521ce0148017040d217616e8228903b07a41144811a2fe45ea3f7c60d05d91f96191920c8f8b0f9c0d9865d099904d602881348f830d6490e412b86f604aa3b0c30304a6409a199c3331b3a1d846d04333a6c20cca2ddc0330b751ece03180ef20051eae077918e8f4b262c4c8835913191e6e564835915611e1e12990d08ddb14440174697865e0eb41ca466f8a624bd22dec577074916ee06d90cb00e5156607b90ec89c30f7c24384cc88670454833442592de07f44c842cf8556162415842cd82f249e40b9420981fa07440eb82ab0562078e24c8e38827b06bc18f412f8b7603542de40cb8496099a050c5970ca61e4c376874505a617d429340598c2a140496c8636803f149497d401380b2004c00f806501420df41bb8e9f1d31028603280631a420dd474f8d1a80b3004c050801f26260162050c013003e02840658377025e13b403280cf017a193474f889b1d3504be0328e9f18c1032e009801f1d3e0822050c01f0026016674f80651bf20ddc1bd8e968027007c03480cb1d3e004c1bb837b00b20b34050889509d220440cf812e81430b34065813d003e004c1bb837b1d3e01647d9863d03c6019c7a380a1029a065c3d2812f1ee23ec440e84e10c990b36065813d003e004c1bb837b1d3e01648028fb280b3032c2128058840b13cc0f2c61108dd016606780bd07fa0284009814d0f36007c1bb8e9f019604f403384cf09ce01640cb80e3025e3d2c3d2866e825f133c0508013029a007c1bb80cb08ae041c1e7867d0d4a11b43e087370fbe1564254405980ce01647748ecb1dd6067c1e7869726d23b52009ce9f0196028409e801f00c61eac0a587c500260fa427984e709da34ec61b84328027028400f813d01963a7c3d5814b0f8a01a40328c8f09d2004c066c5ff0bf61152009c063003e3a7c06580a1027a1eac0a587c5191e13a40098d8706e6366a009c0a1003e04f40658e9f0f56052c3e28c8f09de316432680130c621fbc0e682f48027007c1e7819f01421eac0a58e9f191e081462c813d01961f142678787019a018c02c8f5d025e09cc00981e50106037c7a987370956193c1668d0d0fc90b3600f8e9f040a067c0508107079e04f406587ab02961f1485882cd191e13a49ba80630f0e115c034806700b21ecc2a68525059e22d23f2c0cf019a17442e0401398b202f40318013014a096c2c4826310ba15446c18d5d1a8a148c07680870fad10ce21987e48f8b11bc3c3c0630c7a1e1c1f487e48f573a7c065813d003e1eac23780630c7a4c4c3c347ab81961eac23687de8f573a7c06584570142041c00f87c10c761df438e87ab06e60f0c7fd84cf00c61f142578d87033e384a3d5c0cb08ae18ec3c18703071a1eac3e047e580c636742128d3c8faf07746ca47d18c7a156a3e4c48702e5138e0cb84e28f7708f436a9244837303740dc47b39b3e0dcc6c5420580ce018c1028d508d2f18f42f1855a8cdf065c08390790cfa1ecc7de4663810602246f245598c76102433741e39d3e32ea065c01f01960dec1be83772686156405080cb029a007c1bb803506fa041c03380590d2e1e6c9b587bb097212bc3e087e50f8a1024210871b0e4e11d423b83c90662066c09f869d0d4a1aa433186fd06d618640f191191d9d1eee00f837d06ee3a7c7db46978d2e156606780bd07fa15623dbc1b509bd15660659359003d032e00f80cb06ea0de403190eb0142032c00f814f1d3e0194034845306ea033c066806700c63dd46a887c108b2117c3e487df09721edc3eb85250ab2362a3dbc0cf017a153c1ff40cb80c6032c74f87c11b0a1eae1a987ba89c703a484340cb80c6007c05080cb017a052c69c8e9f1b0a0dcc6cc84e30d2e075a271c4e3262504f60508063027a1eac3db814d029e35da3dbc7ab003e01940318d1906fa3a323d5c0a1024204f47088063003e01943d58d1906f6109474747ab814204f40a68e9f00c60284090813d1c22007c9998373084a35d209ec063027a1eac6ba801f06e63a7c6b747ab80c6019409e8d1900ce353c00f8e9f26de35ec6b78d77065a)) (q (ReplayFast.packedGroup 6 0x1fa632587e90f61463628086151fc11226244860e8d4f03440e8415f8e4a1a9c0af51338e224b2a74fc61f0cbd008601091330616262424b8e9f104945063a692c8a26744cc2b88021228226328c4c3e90b1a17a28a0d1330ae200848a089949d3b266474e8992a2830084899857121ba450486e898b1322265c4cc912d1312120c18291890606261c3c8860b0c36194c2c6859b1d9e264a8a0c571131626444cc87a50c2601644c991890efa450431c51898e92447a2b8c4970ae1395606a80c31ca945e6284859b0ac9457e08082aa90171c4428c47e98fd2202c23c915ea267008489990d31319457e0b79288a267008411d838f21a626548698991234e1d64388898b223f10943e04e55855627ca3f4c02900561fa24f1c04d0145008604890d313c63954896848306060afc15c911f22663a8c1d280210036438c1038266a26745e4899831ea23f02fc06983a50036028c9314e559caa434c4f191331355409e0fe8a2c9cab434c72a830b136a278c86991791caa0c6c813830b25ae0e3c4dc89af1366116c28486150c721df43ab85650b1a43d2813c091092a3a7c1d2802101ae438c1fc91c704d1395672a90d313c644cc4da4e55a23e434c4f1913322be43744dd89b9135226bc69d85fb1362140c1ac90271ca9447e4f19133223d45e606080d5053e0e94134801b014544ce15289f304ce09a41d2804d2265457e3068489060544f62fb8426a23f434c4da90d31372434c22d89b1137626a42818ec586b2395628c8fdf2091382639184289a77125432649f387aa39524f4c1fd10cd278e86989e313d2274c11d90d3071e140c8d38759137a1c4496149e393d2447c18582a5048e091411d90d3071e34ec8968495060a382476289c313c627cc686c3eb1a193b168d387590eba1d5438887170f2a44f44e4899b1382186c2cd86529a7727a488f830b054a08ec86e90d3071e34ec4e1835913ee27e4309805913e645046f2c6390efa1c7421482c7083b18e43be87490e3a10742104d3ba34e1d643ae87110e2e44f43bf89c71392184c31c8463119d27a686989eb21a6273c88f830b054a091c122823b21a60e3c69d83051c1227c44d089e90c36166c6f2856c9c1343747044d3ba23e0c2c11d90dd21a60e3c4df89ef13e2184c76289e9228234ea762c6130ada1d643bf845f0c7138262a786211c123b128a2c3d50749450622b840f1f2944f61ac87c1077607ec049826c9c1317ac1f092e1044a382269dc3531a7544e61ac8058a23f434c4d5823b21a60e3c4da90eb936226a48d387590e221f040fe89729d9f153c76750df8572422a86ec33f07ba0e922b5c56b1361434e24b8dfd82de37f2868c17322b9432e9b88302a15718a4307509f88ca11ac4a8508181a60c7a81cc7590e224b22813c4570895400e15b82c89f6f10247db4ff7824e414a7e3c2fb19013f160158fbf803604ca7dbc6390efa1c743948423234a04840b0818e9f6317b431a4fa581fe06327cfd0e30bd13e56316844a9f2711b4311844a9f231c8c3a74f79a35e3b2a7bac6090c06112a7b2c1a9022a05ca7b1c5f708453d8607f8402990b32143ac4f5d8efa18ea7a9d03b084d3d3e8eb8eca9e971d5c776c7690b953ba631e8d309daf18642cb86509d8b3b1476b4ee58a063162293c8670b9a08bc2934ed7844a151a769c10105613b3e31085429d9b049c4704ddd868a00ac308862308aa4b8c15c81488ad7140c2b587591bba26e2765c409255939a620492ad0c2639a2761c02f05823ac6209860e9d47187c8ba4ea18812469481d84209d3f47348ba4e9d8b361bba74cc3571d2747cc3be4e8f824e2332746c49f21a93a269168d769cf7006c1034e69a07218da72ec727234939561f085e89c9b116c2144e15854609b2709c0d103ad38463c686388adb14242cd856c9c13437c87e4dfd891a17fc32646738b2219ca6fcc5690b2237963aa87950ca537763bf90c29b2b165c91a4d878342035a459c05d1165235609388d49ad3184c7f04d5d86ae487269dd1d50e3a1d5c21085f30ad508fe071823e9a6b03748c645bd87c216f268ec0e9012934361aa92b28ee3067c3b84d0984e244e2095c3e902551ece04587b2859b068416640cb8b0e032a677c03d012d323e13f9302917b4d8c7e348b18b2222c245ac19d25d12266080922a90cb0a04919485d8202437241dc03b01291f4e24b87d2906307cc42e478780aa1e1a34bc3c10d2d13860d684e08f9306b43e4482f807633ba414c1b3213d209e24b921e89bb04548c4448581ea45e2054c1ad0909029e2c4858508f202a406180a7014a1ec400d83a8815316242c28479074e0e943d8801b015111e626e880b01490ee61dc84790b0a161c4184825874e0e941a291d09017006400d87e984a203541d247db8c96197c3028301091911ee0428089010e1c9c39c91b30ad622242f9847a8fa705bc24747b18c9615c60b7848d0c1a0c0a26ec0c10186094401683a488f30ee423c880b0112020c26e88b51055137640580890106162445a88a688f322f42c4882e8773202c32580850112021c4328571093a1fa43d887db08f2223c1dc87150e821f4c417816f095e20a41f784dd036a063412d809d013e3ac475983df23711ffe1f784d88773219404487e91016192c04183b88fb72194405864b0112020c39687150773) (ReplayFast.packedGroup 6 0xe4c4584b5598724122591c1611fb92b8690a90c295bb16443774ad38c26185c5914acb83fa282255ac1fd14212a96181828704a110761f584d880432a1c30b910314250046008841d156e0084008841d074e0f841ea858923762d02427cabd156a45e43ac8711109d27de2cd917920d248d220ec021074e107406989dd875240846ee484f95663b94502441d883a0c2c008802120420e9c1d483d507c200b41a3884f0ada2aea427c3d507c20c1406a838f13ba15b455e884f1569277631689dc8adb16248dd441d883a00442b68b47168a184c2819103143d263e0fe8c80909f184c64291788ccf488c964456d80222cf22b5c35720d9129e946874e88f707f450040118022107601083a70c5245d2053c3591d410046010902107520d1420e8f93004200443258589014e10741d383d509ea115c06a83a9005a094400d83450056034c810838f08f6129c631830502e6052486544a7a1a204cc0c78161151a3a841ac8a8888f700840088589083a11ec56c8ac10c263fdc481447b874e0f54253441d8022162401083a707520d1c1f09021071e1074767847b15aa2a9c5668d0d15b911ee010801107520d1c1d383e120421074767858906720f541c7847b109e140c2b6447b8b120ea41a383a707c24084767838f15a62b6a20ec021002216241c7898f071e00840088589014e0e9c1d480d50c9611ec06986470ad627dc18291c70c262a942048e690a062a845418359056e199c20e871b084d2a9655f845b0c262a7c5408359056e18e420e877d0e3a39324fbc3452272437c18f49dd844a15322b5d14115b111ee1c78a9b060a2b1c5688ae91332116c54386171f6d0046010801120420e9c1d480d31bb90046008847b004227742b54995824e108a2b5c56b1d46318c4ca49dd8042004423d856b154a2774010856b159627dc6318b74959700843098ff70ad60e9c1f091bb123d27764ee8c63169d2a964fc8c6316ed11ee008802108f60e3c4c7cae515862b347348ae288f7008400883a707aa0f848dd838f169e2d6c5bb8e6916e900460088021204211ec4c783a9068a3e4a4c7d021071e0e9c1d480d507aa0f8472a802d068e0ce47678305044e263c2818ad30adb15b41ac85190e8e1d3c39c871722f20ed41f58aca8adb2a7c2b68aa495a72b445708d0d1559263e5aa884f909e263c569856d8b3618642b687910ca52d566038ba914da306458e835307d6084c7a3447b80221844010838f0c9a0e9c1d480d501a60f541f0802b237611ec24c90d1047643aa23dd021071e0e9c1d483d507c20d1c19c91bb1d9e11ec5aa850317420d6428c87470e9e1ce438b9179076a0fac5ac4ba196522e847658b2a974344cc3954b55909e263c5ab8ecb0e5a1d548bc8b62931f2f9c7da8bec909f2e3c5ca8ba1093e18642b68791204d11ee59b8b6116d634345b9401180423de42b5847b002115ae1ea83a6802340841c783a70752035406180d307c227cc016802b06560d1c12884a700222a646318996802315ac0088305218e318c0b983030c0e153474e40118022115c27a849921a115ae1558c63131d129e4cc92c7039a2a6a23dcf7900422d541c783a70752035406983d507c200ac19591bb08f62d4c2048b69166a26e488f849923c511ee762801108ae13d424c90d1047615aa008c4090c2641248d6877d0ef61cac38e847b08ea469421184a70252049416281630ee61ab42858503109e0042762cec508ae13d424c89aca38735c49878f8e96ab00841d383d507c246ec5bd8b5508122cdc5b5845f223d44e61c791c316a644e45af51c3871e470c5a48613159615b43edc77d218515b628484090e521d5c3b991a50fb615b28e1ce69151944e6765849f0e5e1e5c5b890278b3618643284fb58b360d4c1f58fb49ef300841c78f79204e44e48e18ad9238f2b1420489870a061cbc1828a85056e186c2fc51c3871e184c8a091c31cd2471a8e6c2b726bd471e28191c5a20628228e1cabf08b646be30991918c721df43a492caa31f0d648f95141958239a45645139958e2ba42048adb15a22ab422d911f86b241b68a087210841409e7bc8021071e2a6c5468a8f1cd22a627bcc0211ef20a944f983a69ef30084836838f1ef22d7c5b48b531d961cac3888b35204e1f027bcc6131ef22d247fb89189ef3184c22d8f791d8b2d2c2818ec5165141b6010838f16f62d845b5845b16aa2cdc204835908421c843a687150eaa1f041dd91a703f6024c11d826a9d4739541d347db84761f6a647c01b1ff1261e5628ecb159d1fa6311860e8fb7058415a8302804300842c487e90fb616244c6482581f2323a3edc021130e192c18586471d4641b23d8c64b0f6220941f087daa0db162454c92d70b1241b45449139152541b62c48a909d47187c751865f074a4b841a2848d05fe183a7cac23b234d261e01085890fd2261c4ca499388c24b3a4c3c0210b121fa44c9918f232226641ac80210b12261c4cb903708ae109446487c1024e3826704874e930f00842c48989060a261c30d82b706b2140c86e841d20da1d1c3a786670e46101c21484571f2941b60108589223d10761ac8503058e10743e0841b20d9464601085890fd2262a8c7c0210b121fa44c849938b120e3c8c891af1326463c4cc51b983fa284a8d7c589131546462c48990a31f45e43ac8711223d)))) (q (q (q (ReplayFast.packedGroup 6 0xebc54f484f80421264236912d0b161844311863f225e13f42e89083039a13d4257903716722a741c9884e94f7049c96749878e923bb23cdc79b1ff523fe8368a8c90731264236929309ee1ec60e587e48e97411c23b45ab804212649994563893216ac32f455f8042126425987d30f6237f20fbd2df1fb900860108ac900422b5447f82b503ee00849118adb0ac61d2c5608ab3093e10242af456383ee00843a5802103ee488c47f883915b5157e30986391cd21df43bd87570ee63f5c2b1855f265d23fe3f9922303ee008456d874b22722b023a5c45b156500860108acd0e9607dc01088fe8e9707dc010874b0572261c2818ab115064a4455f498783ee488c010874b057218348e9849d15062b4430b8e10804300840fb898708b62ada4c3c74b057207dc010922315a6261c5618a8715c9261e3a5802103ee488c30691d3093a05bc24b82b915a60b0431c87850e86136c0da9278907318340b7849723a612741609279267e4122010c74b057207dc53d883908ca0c2c01085030c2618e43be87490f1a261a010c503004140868818a049073125c3a588270982131424e924f204229ec0fb846502de125c1609279036a072426d873b1fae0c1c827883901ad29ee0fb874b057229ec281861722062802419c83315791bb6316860f0a1f143c376474b8e962b3428181f70e964ad430991c4a56b488c3a58ad091ff2ac423189008e9707dc3a5845b08d223f23a5c8ff03ee1d2c89cc613150f18e43c6c49f0f1923fe0fb87f3150e11a447f4a878fe62b0c3f981f70a062414540d1390a35261e9618a9e8e9707dc911874b15ca116c8dc89fe90672b1c2048aa7150d1d2e9118abc83ef4ad40fb8acf03ee2a04911934315d22b8c28193450c1a0ae45428833158a10243a5872b130e0e4c555483383ee2ba40b7849723a6124424e81b309820e3c41b8833060e411406b879103921c1c555818d06b2024c1dd534583ee2ba43f98ac50812127c9a2474b856e186c3a55345860a2a1415b861b249a4112552c4c1074a12423f9c16f0fe62a929a1c1f71531432e208908aa033127c865901920894ce620391d2a4470c2c9118a90a56b07dc56c522386162a3c81090972446116c1858317253f2a545468a7b0a064a462048aa6a44707dc1858a98a3c7169c96b85e722aa17928e6c6f30cfd44e63a69354a12f0c2c5454fdfa0724c4a4ffc9ff0c751eee13887ba954f185c8e64a8183ee2aea4ffcfdf24ed264e310854f0c81241e94f921c8f373e4490e44c9a12e1d1a0fbc4c903ee2b223b3d2910ecd07de2648acd0992140c0fb8907060a264c5688abf15421e6c558890115061024093861b056e4a1c21349938616241a485c127132507de4138611081e05bc31181f7058213048108497098a47c4887490789922a3a482c1fd140d1fce24b9138899313248f187f315b62b0424f922315651fce8f192b5060a132448589050406241c24f87f3156e487c55347f395021fcc8bc88fa8fe7140c09389ff0fe61c843a6927695030d7454e8a05072607f41aa884f0a9e3c7a483cac311fe4d145574905860a2a0424f8907156e2a9c506890503fa117494b4a81950223fc5038aaf056e049c9a14907a6724d14483930788b24c1a9a2c503024e117496789ff824e07f41618a0713fe10243f9861b250d4ce65028ab914fe07f499c490b89924ad41828a8712160adc5728503268a049c55e5345a372284c164927f18b14d0e22e92bca673186c2c88651215249da999d139154941a698990690cad4cbe4468566a6430d5c5c552b5a6424ad45455321a3c62a3298ac14d1d094c4e2818566a3c718440b784970c46209c20784c1092207dc1d282c123c507de0fb8aa4a62311641ab8ffaa61b1dac2e7530787e24c1a984c0f703214c0e95d8eeca0db0d5c204906ca5f74694974d2df0ac94b862138f912591132618584c8a4471164551921f244513262648a8aa5b30e4c1da44c989922a3495aca9522f22a22959c74f0e0a0e327dfc39306b23fec750872102c21d547ca83028ad711642b54f798c3e482a264c16f092e3de489c91d309222a9426384c905820e947df8c38a53f1c9c3a3529786b23fec946cf910a4144e600c802922714a261f683b4a3eb47d4396527983160634931c04b0265495606983fca4a3163424e8e9ea4830fc40388d98a4770f7c1d352338822183a916c38f234948ae00c80290265488e55788ff06a60fac093934709b1487e1a983eb08b248368218ffaa4130fc45c34f7982de125c7bc51fd809e063a8f8c3a523c7006c89cc1332271214e42983029ef3183420b8aa500323de28ebd29f0f2147462c8861b0ca1471e1ef83a4a377163432f51ad824e1fca369c1df0cca1b4c11e51839fee23e28bcc409072611641a983eb08420ed48a0c7150e4106e625281b8a0a3117c1a990511ff544e60c5818f01e20292899c4091fb9447e1f790eb8b22172a1b2c01906c9437e1c98e68a1971024928502786a62e7a810c4c3104d3ede23089569f6b2f3c23489448143186c0504f93856e185c1694f7982663a724abc95708b2250a765c08d004a2a92762c3a71d470f7c1f08e9e9d3b30e472ac1a50315393605d80c503ae49a26eec2bf058200ba686c08d2305321606a80c3055d30e60c5818f01e2075a60cc33907492e862c8934e96eb) (ReplayFast.packedGroup 6 0x35a6f3c2331bcd4f7e01b93dea7cf0a3c2e04e75a7ce057473a53e79a96054c68853e58466000a173c22b044e0b9c82a4f259a9a0df4792410b821604fa88cc6b30d5244629f1c1f10a66089a9f0c05302590a563618294a16742cc03953df846a01ca9eec10107fd30661ea8c18a7b7021c0428dd4a7b3052c6da53d7808e081a7f3c587022506c60d88fe6850b07c41428224a7634ec4115811901a205229eac04502654f4e07b81d6a7a30024007820a9feb0a0c8708ff4a79f0f4c1e384d88ca3017402f82d68b33162413344a38b32128c32853cd851a08aa9e5c2910b9d0d1e304848d09220d1c8e3524da49a19529e4c4972259057e0af8428a78f0f7c1d153c58c1a181c22753c3895205943548732a78316444c39276a77f0fb41aa93bd8b961dac28c53bb8a1a15124f9c9f30b4615ea9dcc58d0ad94ede2098450a15336548548866a723140c3a687552722146a7a5cf4b0ac9382e02a8e0aa76b1d2438e852127670b1c21353b1a0aa08a29d7c19f0dad43c607d8063036643c29d6c08f050a035a9d5c109032a05929d4c0fb274f139c99753a58b42179a9d1c5a10af94c0e1f893029ceb054473a53a18a1a4b7a9cfc6050cb6474a9cec38f0af54e6e1bb8fb2a427484c31b5399829a052c69e53979a9e14946b85391a62607ec11d82668e8b162415285e68a4f14043c887930f2a1d243a2866d0a4d4b7e2c391be9a3b14fc96f403b807634723cfc14b0f3d4db6311939099df16149b64839892e20e23d9c1b30f65037e06f8cee9077037441d4e67892a399a0b6c49702d9085602f82148dbf017436f454b81c6152a99ac23126694266292923d21320872001c6c10cf601cc0018218a72b021491c539395c6008214ec2a3053a035a9c8c46d0c7d4e3e3a48520a71b03fc85f51cb8b52472a9c5c49f2089385604e8e14a71322f46d05387828e0bb2999c2bb26654e16046808f018a031c8ae538381de02920d6c49703594e063548676a49f125c9275157839a465a7eac409084d06b68ab84911faa06b406b45498c5e1522709c0c11c254dfe0c8818d021e47fa927d24f154a00ba9bac1a5031148ce3189232a6e30694429536f8b4a15f2733c4af026d381e7038d311cce33fa9b6c59f0af93ac63168eb0a6d7023404783029c170244705536983661332765c0bb018e0aaa0b6c16d1d954b4e20792d2a6cb443c247536381aa4d8a92ac0bf24a94d8e06182aa9c230adc70851478052451a9b0c30505ed385e39391da9c170ce40174bff97ca2ffc60a4d219a42385c68381511c154d7e5218213178d39ae152826c9a434d6469081571cd54d660a5814d1a712ffe6178bb922f22ffa9aac2f7267547c62b08242868b0d141d147f38c1a182c3f94f6b8caa41148f84d779aee3dac1198f3ca6a30a2c11345c5851e17129a3c3e306e12a9624b8aa4a68b104c08f5009a5ea17a2552c41702da2a9424b9157091a0e940b6900882d305a424652af88de4aba967d2cf0bd54d0e31782bb0c1d475e0838197210d3c168eb8d431e0a3bda999c6311d610aee15d9332a67f013c84a443b887610bc307522395063eda8ebd22323ad4cce15e802ea65f0f641fe52df851a089a967c3fd07b6179a95ac05f26d14a7e2f78420a5230fac26f528f8292114a7dbcfb712ae119c5e65223846a08bc6a7521f87d60e3290ac2331e8141b68368b5e9f6b485422f8fb4a42b2f9422c8c14a3e3186458f506da35e41b28ebcf2f1e0a358a8e2c053026546be5a9849f16bd46461f58bb68227126489641118222044c30751838b0e44b28abc497091544e6087818ca0db2cd45a9921f1689408631e8f849cd30fac7344fbf893e487a776c09d03193b2e20b848c9d330a0c1584e6986a611647d74e11a3ae194a6fec09d04d137ee183915695cb161c571c4990c992b5604e82a304d12b4e230894e959b474c3e9841507492b0e2c89030956f3d4c23b4a9fa206292a541c45f08d623f253fc62d0a89241e228916b089523fe91d8010907305bc2484833920e3f72411c0c1017e0c7a3f9c3491bb919ce1fb83f9243516ae28185648abf157c18287f30b5619cc55b8ad31d3218d23f9c5030042157c2d587f305820ae41858a83104646bc41948238572140c53f861720411fce281855f0b561fcc18583051066184c8c886130a064082339c30b0abf2a2c2af82b90b5620e494f455f8abe16ac54587f315362a3430991828ac70a0418f455f8b56158c18b855f253d158e339831b1d96008441184b90c52158a339c673151623fc54a46738b56157c3398a96950f18bc2a24673952a19cc54d47b18b22485482445ab804216ac15a82c105721ec454c830b15762a0c5718503158a10241ab928f15d2186c5424a83839a1264427c16f24f11ec615c8021093244b42c5846d25261ec430386010c7e44bc27e483985821834010849902de474c24884b123e11a2625c88388b5716ac57180210b5617443448ac51f7e2aaa344c5ab1575174625788268b57008424c84cf0c2244b423686230b1618fc2e385df0ba244bc1ae84fd09ea073425b84af0b560e9c0ba8177109e2d041ab8fbb1ee637ec7298faf1f560f34076803b075e025c1fac68907e9213e010849908da44b42c586110c4618fc89784fd0b5605dc27a84af096e0e9c1ae884f20da0d5c6fd8faf1f56)) (q (ReplayFast.packedGroup 6 0x3440f492f11b720ddc8538db6a89f0b2c11246bb84f237141388db30da21aea998d45d1b614b9e1428db0a20303f4880501b87820cbc1cb47d7a16a36f2003d17f06e10016002800726610a5e2e480ed04de0a2c1438daf1b62515ca2c8dad2146406c14b46a1810e07843eb93011b5a08cca27421f843e1a84973520f9b8a035406083c707a20f4c1e68dbd1b7237046dd836d21ba14349f7920f095e100aa3bcff919c951d61c28ce4a1233f940df46bb81b203e467281011b7a03f46d586bb1b5e0304a3a8db92122089aa3ac0f92887339408091fb86f636f2848c02d01860dc235dc08702a209dc11886bb0eea0b2c1e283c71b6a37046e2832110513f960a886f98292369a11ec27104791b462998dc28d8311146e046bd84f603ec37c8db907ae1af4a3a852328863f9235ec0630d7a1b04368900f027e473c84881ab23d236b48fd8db0a8eb4bf48488dac8df309ec29283d10df251041b58db706561bee024835e8df31be437d900f20d604fc005c00b0431518e07d8ff9008e36b41179462a8e714dc03a8370a8e3018c07c80d6a8df0dec1be8dbd09ce36fa874c27304ee36cc8748db0a8db36d41728da6a8d710d46df5219a5f248629f1c26f04e209cc13a8db11b5e4f8c6e2546986e64be46db54678e620b62a32c3211b69518e8778db2a8c30c9c6da473186f60dcc67287311b6d0a5e1178296a8bf0b946da5201904236b2121c279048648042ce545d850a516e1708db4a6b7021c9ad5459845e08cc6d68ce528ae1a446de545786f642dc6724763845e1d8aa2acdc30bae0ffaa29c087010a36c4a28c3011b51418e139805f20c5513e8488ce4a89b313c326544b846a36b2a24c1af029210d400b8dbf06f20df46de944780ee3392a22d4451b561b3c08b81151b5206746e09025086a1f946dc8dbf06f20b62a22c19509ba36a2a21c01b00ed5106292832d07a20daa8fdc1df0479436e12e933e8a5f4b9c86d91fa8a5314bc294543f813a06428e5c0d7239645d41ec85e8a837506c6c2837b1f5d506e1b983771b313ede7db845f08d6506aa1ec46308d22f12a1dc437085a183aa1ccfd1163937fe0aa815b02ba37faa1bc8c9024e26320b4c49702d150d69a58d6ea86748647284e5fa866397c1d88dbca8670ecc1d68dbaa85b049c4965421a85a5082a18c01b06e150b630882a505f650b2a17c4bd22e950b6a17942d195950be2f18cb2a85b0e041ae8ca8a8570b1c62a4fc78c223f1aa14c1a3215d509e1c08c60a8430a94a10861105f630f2a12c2f31965508e279846ea8430a9c87653bb8c42167c9dd541f9e2a3d041188d7a9bdf06ac1814de791b2049c4e84cf39bde379c67950478c1615d41814e3f8c1e0bf42c044758812411c23a40c5899a031406b4e359c7e342c1198e34a83b03ec80a541586ee3672a07c37b06e63622940c58925014d961f784dea50b49f4047936b00420c2c30593ef25094566045808f22b14ba61c992e908e9031606480c5012202349b2514f8b0e453aa04c08b011e4982a03d1510afd4ac688b85eaa2b7023c046915aa50b03240638091011e4a12929c49f1af1124e20784928d971b2c16451818b1244b287ac25505020c0c0d580d6a1670c041344d1d8496032c13580f3014533be26190f4838342cc0e04c7186b24b224c7c37b0702263a565c6110ab5263ea0a8cca92af07a468e421b83ba08c410d47df93e207f44c247a9846631c220dcacb159109361de92b10a410196032846b02b6056430887a91f6e0484308824d08360bec20f8c75187a29345ea90fb131d1ea609394068837184412682fb195231d461e81cb00fd09360e6915720ae30da032c0650c22250c46f841b083e1ea422b812112ae18444b088f503fa1f7c324824d12d233bc0e2940e849b18444b089430a424ed43a7876912461c5c9299157049a024c1de893299df1924308864719de4fec17b81cd09fa13dc18691aa99df32a48da8c8080cb1ea422b940908be0194677894111fa4604a0dc465127146062fe9181128a2b74377893f0b1a4b7a677ccef28330d544934cef91d207f4677918d127933be22b87a90bfa119449c9181128a184c33388fd127e092c677540988be24ea9c6c0f507aa0ffa126c6470b1a17f430887df230225b42c889670afa19241f484f509fa12dc12691c8a4a7184432485cb07d213f40e68922a3031924841918124a60a3ca04938ca82f073427b541599820154849541387060e1465d541184f609cc6534401899e1002705c1eb1c15503e25d84f6a6df17f4323936ea81b18049b5540b899645d2a04c5fb0bfe069c0d1844ea80f18444eb4d0d824e275a3d4c1210c921ea2032c5fb0bfe019403484508f5334343d446158a02185488154058b0e500e286857ca80314342d6857ca7ff0274136539185224e429fecfb3204340847d75333848e0c0a992c4310a8d4bae14582e125d54c36999802e9e674c342904f0b881e0d1277ecefd264a353277ecefd046608c47854efd9dfa08d479953fba25a0bea0dec4d503794fe602d80e504e202e214ad3df046a0a529fbd1551d3d4d3e24f934ea7eb125424c8172a707010c9c153f3809a4252264c4090a060d6428c8393099112262448302a7e30f9c9f353ef8a1a33ba9f6c59f23354fae854896ca7d313d407f84f6a427484c2e75295a52a) (ReplayFast.packedGroup 6 0x17c08a8da9010a02bc34786f70d2641ac2a08db90a4a003c00f45418166035408c81170056313c224c7771b85111e22483d1088d112602f90a705d602cc08a8da9010a02bc349906b089114a61be946a88930a1c6d881e1003e111e2228db885d702cc06081151b5206740ca8dc11b56156467284451b720deca37932f1b7902ce08a8da90ae636e4059819d0d8102ce011801d0012150406b84471b560b641758dc5220236cc2e483c70dba03640598daf022a36a40429062888f0bac6e28529022a36a40ca85410ae636e4015914b016636bc02f81151b5202140578023003a00242a080d701b202e435685731b72111c6dd86dd0232045c082802b189e4d6c6d8816508e20eac2bc84490c1d15ce1758dc50dba008c00e80090a82035c06c80b31b5e04546d48085015e14941e894671b5606548d1820b001f003c1b544ad81721ae4256444785d637141e68023003a00242a080d701b202cc6d7805f022a36a40428117015e04142238db9204a1abc6e0444785d637140598daf0a4a1962175c1150232045c627869705d6411c30742eb8ae615043c085c30b8e002408a81170d2e1d846dd86dd0046007406b80d91b5202bc08282eb063e0a846d9829b0db61aa445a84471b811e066278115022e046434b87611b76148c29c86591b711d862bb83028d2f15cc2a08119022e00ac62785c50a4614e46dc8659074a36ea32cc6dd00460074004854101ae03640598daf022a36a40578105079219646e08697032a1c36a338daa8d2f02143c082cb2891196602f80850d5d15ce011801d0012150406b80d9016636bc02f81151b52021408c8117015e04140158c4f0cb219743078dc1033a15cc6dd83cb0d2d1b762a08119022e00ac6278dc30dba1ddc6dc46dd80460074004854101ae02cc6d794591b6651c4a214575a3f633922a0c5750a811abe0ce869781721ab445a45758012039c6de83d71b7215d467280e501c636cc6d58325215e0df46df457581ce36f42ac8dab01d242fc6d945418a8207d46da4541802e15d41ee83d51b7236f406185408aeb04546d48085015e0efc0598daf00be02e435680c3020a005c6dd88b51b820f8c1ec8db91b7a15061bd94768a5b0074011800901b2039c06b83db1b7914a608b811507a60f446e090251b7102cea2f80b2873314ec2a0860e84a3313c316860f023f14b46e140b380520892057c0af04de00a4112945b015d02c61bd946919c902be055826f020a00ac00b801d004600a40048daf04f609cc13b8dc51b6636c4057886501ae51c46d58ce51bba0c046d480b104a21d848718dad117616fc6e080b30232105c6d383ab02a236ec36e9381116902ce62785291b8502c66d782771b620c040158023003a005c6ee827b1b8a00a46278575016237042098ec3088e047a058cdaf04ee36c413d8dc50aee36ec1808da904e636cc01180af003a21946d590e91b7a02dc059810509aa11cc45a937b0d5d02be6d7827b1b8a0f846dd83e51b720cc41f38dc1003a43a46de82771b6209cc6d980b7016202bc082802b002e008c6ee83011b5211cc45a86ab0d5e1c341cc86970aba36dc3b08dad03ba199401b918b19c943a613d8dc500120f6c87454638cbe180c2bd54458872517274fce9f05f115ce2b983a483eb0b8ca2241f3989e07cc0fa943b1b7e00b400c837101860e14a3b545d86f636e291cc471095143061478063001203e419090c105620c7c2d480d6a17f0404876485d850642fa0c9c27923e101de0c9801b00ee0cdc6db8dbd08620dfc6df4193a68e064c35ecdaf0d4b14dc6e1419387c611146d3843d268e313c0c98dbd0d4a039c6e185310eee371413d939505fe36a2352c1931b7a0f1c3524193888a064c352d4791b89064e2ac8dab1b4e065ca3186bc801351ec0c98dbd01ce48e46dc80091b5e034c1c283811b7e36dc6e18fe9086214c421c8dc11b8a369c42e945d04f64e5435254798cde370a3bac4311b7d039e07380eb0ee948e60c98dbd06f651ea42ec3cf247236e20c9d47b034a06bc0d58dab1b4e473c0c9867da01e1d920c9cdc303663704a2e81ab034a36ac071867d1b7248e46d48085001236bc02f81930cf61b746d6885d017148e61e983cb1b8a51f46dd485d801236bc068827704e651e233ec1ab1b5202140d28dab01c606cc6e081af1b4e473ca2e8dc3001236bc0c980d1079e19f495a9239201e36cc13b867b1b621b7442e8dac880310040df547d867e19baa3ccdb11b662176129885ca8af10e46d35331916e36ea853c0e901ca1dd66d5855919c91b4607293de80fb36dc7f58db8801306bc03e8008827f14dc11340099b4e51e4672800901c605443ba8dc50da207a46d6803700e619d434d81930356473c09f477599ca1dd401b90a71b591dd6a2e800901c61dd483886a5835636a2004c07d19ca01c4004400d87a23712004c0d10012516c1154009a8ae370c2998dc50a6e36e41e88ce50012370c67280bf01a208940f48dad046a36cc6da800d0562153c179400d99ca36d411a83211b6500266dc8dc50a46064c16581430d4a1bf41b5806f0012003436f827926611b4606886d1044d51ee03e8ce4a8bb5174a3cc1a51b5551760a89457835e369a3bac2cb050a36c413c808701a208940f48dad003208ac05f8ff919ca1dd46e183d10a6e36e2853cdc319ca))) (q (q (ReplayFast.packedGroup 6 0x369a14acdb1012220546dd852b0a62160c6e28561102d09f60a28dbd1b6601dc67281f38f0e0e046db41459b66370c44c80cf9b86033c9ae827d1b71033e6dc8dc300ee339406a8145019e41cc8fd40cf83e636bc067827d816236f2067c07719ca51846d580e3077e035406780c900b6002403c90f307aa43a46e28dc11b760664044868f0dee48f20f9c1f30c960c14142905d04d507ce06a8dc3055e01dc67285e323f5051606a944d28ca0b3a08fc11f1b5e370ca3281711b8a14946dc81451b8651940b88dc5023e36bc2928db90a4622dc6dd83cd011201a413d807719ca016c0078009189e039c0f9827d21ca0b3c15583e304a637046d6864d0462077401b83851b7e0a5434790610d7e085c10482cb052f3f946d54295833236ac27792ee83e7039c6e1946502e2371408f8daf0a4a36e429188b71b760f34044827b00ee33946d881e1070236dc19b93471b82064c1c286d51b7e4b94a2b41718bb23a620a2c8991b79047e2918dc3023e36f42f18554823f148c004827f25b6047c0a0c0b11b71047e13f80af0289047682a822680ef01dc6e140759ff201d4a1840b784ea1a3a03bc0771b8a02dc6dc866f0036408a05bd0b528d236f203bc077216a02dc6de4077a8a604746d3811f1b8201dc3ba411fa16a36f407383c7023a369c02e90ef1b664f8c2ac8dab032e1a5439b85c909aa19ac08f8dbb24723fca08fd0b5243236f208ec7d7001e002462794691b7236d487681492046030c22082df00361dda05bd4691b7102ce0cf946c815f370c0f9813e815b0544a36407d86fa0e0c03e40799b86175c6da80790fa236fa03ccdc3015a03ec03c40ad87b65152054c0ff0bae0f6c888407999ca0f6c1c1837d1b6e36e42988fe8804b0cdc337402384fe0d3200ec013003e002400e828321e5007e0078025002a009c0488dbb1b860f246dc853125ed00766d58ce51b6600746d7945b19ca0a3c0a880ad016e208414a8dac803b0a3c0a880ad016a02dc00780090d460b2c414801d239e36a400f84cf2356424489f86b70a464f9200fc0b50f8a11c48918764803b19741df800901ae003c62782ff003a36ec1e48db9003e1f1421e8443090214e4307864d0ade4bb200fd1ab22ae44fc0548538803b13848ab87c8801f00ac03c8db90a6a36a400783bf079e0f240a08dc0801f14d46d4800f1b4e02bc082801d004600240598dc1003e04746e2817107ce035c08f8dbd05b2441407d8dab1b6633940a884e282830eac6dd411f80f236e400b837b028104760598dc1003e14d46d480791b72005c00e811d1b6644146de837b1ffa339208ec0791b7204746d785250166370400f8325001e369c057801d004651642a081971b5615648088574803f04746d780791b72007c1478dc50a4a0a041438db31b62516414b90a31b7a1b1437e923d288236ec7f18db6803f007c29a8da9016637042438dbb08e204746d780791b7214948738561050e36c208ec28b0a6a36a408e802b002e00740118029189e0894113811f268511261ef83ab890e0e8a192c01d0046002406c80e701ae0f646de40b380520c946d7828b289e0c946d7828b001e369c0cf85351b5202bc08283ab2162021c05943ab805211242918226864b14b41d58db300f236e41928dc50a4a0a040078da7033e02bc0828449000a42c2296c3ab1b660c94140849d00120b2c6da83211d3e0c7a192c3ab1b6614d46d4800902e214b46d5832501fa05ac0e841718a6a36a401581708a5b0eac6d982830a5a003c6d3819f015e041484390b102a24f6416590c119c90eae00b83ab028115ce29294590a810eae853800f1b4e067c03c8db90a6a36a4057802b046615042928dc51b8615cc0b8c087011236c46dd83e10aee05c41d54573801e369c057819f1b6a041484390b102a248441658dab06460bd22a0d1a327a20daa29ac023003a003c0b0802b002e37749a2444980f236e40078da7020a0074011800901b2039c06b8dbd07b20f546e087711b750d36a2d8224828b0f5c6de40799b8601e429a852b0056005c00e80230052313c7614141a046339208dd1e91b6101e6015807906e102ce1808db080f301e4165800f1b4e02bc082801701860efc1f183dd07ae37046dd8dbd033e02240738db5210e3fe43f28ce502a236aa03cc00f1b4e02bc0828079077e0f8c1ee83d71b8236ec6de819f0112039c8584079802e05046de944700f236cc0a08dbd0056104c1b8800f1b4e041405984311b82067c0a2900f023605446d582d90699046e8538523001e369c0578c4f27ca36bc1cc853f023637146d483d3272902ce03c8db3214e00ac1b885230826404c00780af089e4844059900f27ca1af203cc1411b7a00ac1b8801d0046002403c81010ede2174872920e8283003c6d381411b8210c46df947500ef156403b81531b55111e6e082eb886209461c28dbe8283039c01583710a46104c0078da7015e0414627819f078a42c404280051b5236bc08d83988167003c6d38105086248440a040798502003c6d380af020a00ac00e80230012313c06b947101b203f46728dab02a2065c36f80851b52046c08e8448801f02cc007801f851e3712007c0b3001e0a046d9400f801e36bc6da8117023200a417282510451003e05980c1002e003c119945919ca01e46dc400fa14e111c6e083d305d6) (ReplayFast.packedGroup 6 0x1f603b8ce5078a111a00ec0031b4e007c03b83c307a20f3c6de82d9001f371400e8dc0801b07a400f80c1044e370c9788533001a36e2002c0051b5e003c03cd45b003e030403b8ce50456417c6d682351b66370c080853728ba36f2007c0051b5e000c6d3807719ca003c0a88db51b560b84889400f815e003a034c1df0479003e0028daf28a6000c6d3801f01b201dc672805b20c2000401b86df1b5a0b2c034400580ee33940078dad03ba007c06c8079000a19d483e8217015a42e403e8db3047a36c410c80031b4e514c1808215033636a2056c00f1b5a077403c80050cea41f410b801f01b201dc672805b0276514c3454005801e36b40ee807719ca00dc03c80031b4e007c06c80c300e605446da8dab05b203f41c0837b1b6636dc6dc80b11fd2148c98092050009003e0018da7003e02f403b8ce5001e02b40a88dab05b20e046db80b320d6033c04380891b62382c6dd40cf80ee339400f80031b4e05446d582d9242203649728dc108625172059c079003e000c6d3807719ca02b40a88dab05b20e046db8055016636d41919211042e0b2c17a8dc2816701dc67283811b6e007c05e80bb001e076c017837b066e36e2056d453015e02b2058c01f0006369c0cb8dab05b2067c6e0807705d63392057c01f0006369c0cb8dab05b2067c6e0807719ca1cc41c287751b7102b603e8db30006369c03b92b519c901f603c94530006369c00f80fd1b56065c06c807719ca016c9b34079803e01dc6728233046236cc6d681011b7a01dc67283811b6e0dec02a90931b7101a60f4801f01820892004c07719ca00e400f80d900ee33940078009070201cc16c829680cf13542554003803e000c0808dbd00ee33941c294451b7d000e0348db9087236fc6d980671b5e09cc03b8ce50466007c06c83851b7a0b6403c8dab00fa1adc0ae8523000501e60348db9088a370421c8dbf00ee339400f80d901fe36ac0ae819909a606fa034c07719ca36cc0338daf00d214a46e0406984e601dc6728233003e0f3c03481990e1901a600f80d900ee33942a0814123f5019e007800928be052200fc01f00f236f40578db900ee33940338da7033e111a033c0791b7a02bc6dc807719ca10e4128401f803e36c40578db900d200248f4807719ca016c06790a700ce36bc13980af1b720f746dd823307c6370491b86d900f236f41f28dc50b920a6a00fc0791b7a007c0578db9019e019c6d7827300ee339411990a700b607849ad92450a461b541c08db7066e22dc97a8dbb23e2371203cc079015e36e41eb80ad1b86313c1ff91310bba02c46e081991fe236aa058c44509d64d4a056c0af1b720f5c00f8069019e019c6d7827300ee339411990a7001202b49ad811a815b033c0338daf04e6429c0568dbb011201dc672805b003e37148d086d9015e36e411985231fd601f46db8dbf007210e48308da702a2039c6d540ad815e36e41eb801f00d201dc67280cf00ce36bc853800923d236c445b8523015a1a846db83831b7e10e42188da7033e370200fc0af1b7202c46de801f016637141e69330816302c46e080af1b7201a41e383c11b8a36ec0489152816700240578db900d2007c6e283cd1b7642341df91e9241d007e0588dc1015e36e4034801f22a502c60578db900d200241e283d3079636f46e28dbb051e4232057c0b3001e002405882cb0df202bc03b8ce50012067c0cb8dc11b5636d4a37934882770b2c007800902761be2058c0b11b7a01dc67280cf00ce36bc1398233028201e46e283771b6e087436286f1213236ec1ea8c1907fe15748b441418a4a047a059c3cf0166370208fc0791b8902ce0588dbd07b201dc672946f07f902be06780671b5e09cc85380af1b8a0f442b940af816201e46de40678516019a056c3ff27de3062033c067019e01dc6728009015e36f48468dbb016636e405682351b5a41bc6da40b3815e36f4033800907ae035c0138dc30a6e45ea056c0af1b7a019c004838f015a37041ec93ad01ae36c403c8dc50ac202cc1ec807719ca51bc20140b380f2370c2ee857f102d02b60578dbd019e01dc672800f00120df403c8dbf1b8a02cc13a833107920224853807719ca016c34786f706d609d4853807719ca016c8d086d90cea003c0048523248636b49ef80e71b5602b47f240e784ea13cc14d85c707f502ce059819f0df102be6e180af0281033e6d98dc3019e05146de80e71b5e09fc057c537015d039e0a28dbd1b66033c03480090326039c1e383c11b8a36ec141809101ad039e6da8db31b86039c6e2832102e1039e6d98193019e01a400480e71b76024414080d681cf07cc6d88277028a36f4073807719ca016c08f80870d261b540f091f0823f064c0f98db103c236d46d980cf00d2047c6e18009016a0a0419080d702e20ac40488dc50b8e36ec2b08242832707cc6d881e104ee01dc6728db5028a36f40738db3019e016c1df83e307ba0f946e08dbb1b8a064c0fa819f1b4d064e04386930daa064a0f9c07719ca082c1188dad028a36f40f98db2841705146de80e71b66033c034811f001236d414a90e504fa0efc1f183dd07ca36b46e08dbb1b8a077404492fd04f641ac155820a852b36d40a28dbd01ce36cc0678069023e370c03b8ce500b600246d8808704ee428c8358281052a035c1df83e30d263704155c1f525ca)) (q (ReplayFast.packedGroup 6 0x152e30287ee80f301e4a0d837d06f20dd46c1407980f2152c1c1837f1b19152e7d083851afd01e603c8fa28a830d6422d8de4883b119420e873d0e7e1d243bf8fb1258514e6749863a8a6b0fac25e4533898e45d2296c49f201904ee2c482a5027639aa294d2b91eb912f69618355256512d63818740851b0a3441044ab8c7a3672254cef50c7a3b82243c49910f5120624c903488ef165c37744478932505a21fd3cb06510f9e22f878a87870f6c00643c188c2394a1dfc35d1ca501e603c8fc087574fa41ff84f4869b0d34614859b18590d362c88597184d0c966158c310b1e30ba17acee31d2205446be4169898a05a2176c6110c463c2c30742eb8b22261c96442d98ece172a155c4f30f1d0a5607e81d684fb1144086890684a70a2c115424185da0a2c08e421b9d9239e40a88d4e83ef0e4c0fb856483f31b2411b414389fe17b4941857c8277080c103858921b1040e29e9142808b0f9c14781b304fa0634046813b0322043c0098253008a0a840a191ab27aa040a0a1c65d04fa06cc0fc818c808b011413e8191036619740c6814303f305bc85e41438c8e197414783e7095e0c0414a9150808b004c129865d04fa06340c8810f0242058404683e70b1a12740b782ff0f8a050c326862d008a183c203842b1e1613f41f483f927e2003c0fc82ab04362f5c5d4824117e90aae090821b158e11dc395871f157a0a0e1ab8426843740bc32b41f9824207e410d8ba517a62fc4120c353156d086e10d823f86ae0d545c3421b9572048455484270e421c6c3a68fd7111a02f20fccbfd176e308c5f1847706aa3d4a09dc27d031a05ac0c8932d0275050e32e83e7227e47e42e2413b8cba09f40c6816f07ce0644180813b227e17148fc85850bfa0aaa09dc2531052197413e818d0c6206440b582b9011a0a0c32380450c1e10f409d40458a1e44a402285d30baa040a09dc65d04fa0a3c0c6808d105205bc0b5830103221f1412982830572191c86580d9099e10ac21f84fd21e204041fc91c527e215740fc802f0062014409d853305c222f46b08ce70482350a09dc5230596050c10d82d905d604ec0cb823f1abe054c69a413b82760854768423f832e054411f854b1e550bae6a08f0307063c0216cc241211e34fc77c83831df509060ef80952192090210dc0950d0619fc35f90b90436423c7378240843739c468a821b1ced050e16c81431b92371c6e687631b950b6609d82151bb5050e0cb82d920f2050a16cc15102a633c20fcc22123fe07e2141c27d031a05bc1f3819106020a0c28682ab852a160214bc19703750a567e283a285070a3c0d9865d04fa06340b787c504a60f9c0c8816b011a4f9c57191ab27aa040c2ec93fb196509f624b84990f89094e32e81b3051e0f9c8a991e9011a45740c69273092e42f2128c151032e433a121c159224d08f631384bd0b6e197a116cd83075e360210bcdcf1d29085610a8217146d08760298fc506c5086606086a6842f0d4c923421586ae491a105c5912625080607b92c083eb0f541d141f38796134c25441f18796480a0f4c18d0096062a0dfc051009a063a0c9c05b046609cc830417186b24b820a2c4b502d105062a791e2827704ec0a08d2f04623b1a0a0c235045e34b209dcec11a5608cc75f412f8b0e092c135411f87de172a08dc7490dc24b3428d40e78b3e4e82067c589054a17aa05ec3590a3102de015801b025902d609389d481672b9c56783ef155502c629b88b6815f02441ef922e815b3a2c722814d1ae901f6493892b08b624ca03cd41b0702363a03bc58907fd01a628093bc804705ac18182570311007e1428a7e803b161ca0282670b1a4aa2007c58704961602006c28f2461002e07480b6801306ac9ba400581d645c2001c12f0b860f842c0400180120b2c0058daf0006369c000801f000a41746d686bb25cd001603b80050002003400f400980ee0014000801f001200366d9810304ea047a004c00b1b5e00040018da7003e00246d886bb1b5a07a40114009801636bc00480031b4e01dc67280051b56054400f80d903e20c046d49071006200dc6d682530401002e6da80031b4e01dc67280051b56054400f80d9001636b401b800104e636cc19082771b62002417882cb20e25142005c00104e636cc19082771b6209ec6e28253055a17646e14009800201dc67280791b5e09cc13d8277046236cc6e28db11b8636b46da83210bb2094c1564005803e03f46d9800528ce36e2002c00104e236c413a8dc504e636bca2d8fda8003007c0028009000202b416c4009815e36cc03b8ce5046600346d74001800a01dc057801f020600246dd8dab003a36e40018da719ca01a46d780010cea1a6c83e88b70a46002c3b240098006369c03b83cd0796003a000cdab00d236bc0018da700ee33940a880af003e040c6d9807d000a00746dc80d900e600240008db71fd6148c33e93e480d301f400f80c12402000c6d3807719ca05440578db3003e03649ef8675217202c40348db0816301f4002801d1b721a94116400d815e36cc002807719ca0034a2540af800a007c08080ad1b7901f6002801d1b720b2c0578daf00fa000c6d3801f00ee33946de82d9020236ac3518db2815f0b2c05a80031b4e007c06c807719ca00346d680ad1b7a0b640808dab1b6605449ef86750d36050a056c01d1b72) (q (ReplayFast.packedGroup 6 0x45646a093ff01ad1b4e8d985ab234e09e43694c398b224a6a578c39307752bbe2358aef15e22bbc48f8aef16ca2bbc51486170c6a1df438e874918b217cc4ca8b4095df30e45778a150a0607f4540484f8aee213a768d0ed20ae01ec9844ec39d1e26aa61ccec318722cf2763c071243d3b0e30b86350efa1d2430b85032206226c50e4dd3964e0e4c59c4c398c2e18d43be871d123626c4093903f1696209c24b840f02d217440b78839238e3f1461c4dc587e22e5210cc2191a5d14ee04e80d68a23180c29d44a78c52371220bcdd3082d06f622d84a680cf0f1403340eb81d606f2110c51104413b0624b91ec899718a426546ad81fe1ab22bbc02b0aed1e2e042878a9d7f060c09843dd867e0f7275dc05b20c1064e07281928383038c0e04dab811636aa0cec19d2785008e160802283e706640f9400583320012033c19900cd34762c38d1c837b06640de434f869e141428c446b88be11ac48a442388462672752cfaf1ee617247dd4e9f86ae506274cc45f08d6251274ac36d0a992c56015836d16293a4e3c887d89abf0c6c18c8d5e9d23073424c913922ad0b5e0a782d69cff024c1de4e7789720c8c27d4e7581ea3812738c0510311123e008848e9cdf10249374e6d80562c56208890696172c5422d8b0a9cd706cc0d784529cab45041dd4e059c0a099a70ece1d259d278e07a89e29c53013402881909c3b03d41344e198c721df438e86e11ec60b22705c0d1017e0aba111c2230b8138164f1826882d3103c0b44dfb8c12122a6f9c0bf018613326f2c2910ee13776189831501ad375e32385ea9ba33a2c0a88d748ee3099c3b882689b9f4bbc1d2453b8c1214ec22a4dcd8c9613f26e5c613093e40b26e4c1b301ad371e1c788389b8b12e41e14dc38962122c631839b073e45122dcc49f104e2fc22dbc5b90b6e035a376c30f01ad16be20886ec889b4e842d78d86826f125c09b840f0fa611bc26e8453089a0db445b45cd8b221732243c1cd24e6121c2234dc18b5e16c406b4dbf84d2401c3b84dbd8b4217926ddc7470e724c4a695c64b04d90f0e1e1865e83a3030c06981d099db39d469548639b760eb643183af075a37c2431cf83076637ca116c22d10c60eb41d98cec9b7737d47cb83b11f0936e673f8e73046a34626dbc2f7214936d60d784549b67415c8cb4db1835639523ebc0211311004e00987d68f03004c3c043c380260f0a3c3c0130f0d0aee00982ba8ec3004c3b044878026121a081c013020502be00980ae8a1f004c28746ed80261bb20a0c013028136be009908c801b004c0064dad8026472a6d5c01321e936a60099342818b004c0624da780263b0a6c8c01327ed363e0099294853b004c14e4d8d8026493a3f9c0130fe506b600981ac9b0f004c6fd4673802619ca6c0c0131bb935fe00992c09ac3004c8f44d5f8026486a432c01310c9350600990e29a5f004c8cf4d2d8026472268ac01322a5344e00991548543004c15040d78026035a017c013005d30be2d0824b185e197a67ac49903c647e42af4acd89662b323b9c013097211b467a45418a7a4b7a05ec5f301790b0e1618772894f0d642a085ed0bde129c28c4d11a31e47522e6c66d27221732686c013285e46ac7cf4c2fa2ce30bc3474d03872646a267ec0130b0a16842f28c2d22ca4554a3144c986b20e4c2649251235133d61e1908299e33ef47d684731d75339630688388a7b004c29e4c4f892a13da2d6c5ad274130be28993c6985b16149d245718c5204dc26e92c4882f004c2b891d3048e105a60cc5ad25a92a1e0d0817503a108861108a86845b08b46744bfda4d6400a563c7ff023e2ae624e91ba956f34c46bc84d51ae9028610980a09553161c2be4aa59c5233f41188e1c94ff12548fc49f3a62a38f24c3cd13045e344245dc15b02aa381245ac47107452236280925e90f73c3c77b85251e2d217611a8d56904307247764817849e0c0a40ac05323f91fbe2c391e123c904ae09587e59b3a4e6c7e1412b8256503c6c847d7811a361a3e8c64909e91f262c3919a8f1f03dc194478b810602246eb40a78726029a3c3d23326191e063078417882e105401742179b9e085c6e883b31d490f0e27b83c309e91dd600783e125bd1dc602682068edf4b7c386800e8ecf0d5494447658b0e1454124857c8ec7092c8854075a8e614dc01680750182089a28ec50103fa147236dc6db200102d605a88dc8ec337744294035806a038c0ab8072869b05240d18ee0864b0d34192473786b2382405e473187de173a38dc45b207d1c361f083a28df30e0c1ba8d028de308cc10a46df82a633d236ececd13b11b6e9a393408db33fcc1a284508dab0a2c2a542bb818e0aec318907e8d8b036c93246c19a1a237a35ecfd724691aee70c93991cd91ae630582408997132c903419b832a066a1e1c0ff07851abe04393f88d5b069c8b746a78b0a27ca2bbc0290aed08061d6901a80c7018c10046a58a9e4eea351d27325091a8632e93f08d370a942cc469787aa47da349c14f275d1a3e2c293a28cfb162473546598c52502a313c58527d9175604193da8ba70f7c9b441ad881e06b22c7d04f1ed515e613d90988aef005c5524575829e4d622b9c3d7055507ae101820703d649ea2b7c0f126ed0f761ee88b7085a0e643bb8a7e833703740dd410b8336042a2b2c33906c1) (ReplayFast.packedGroup 6 0x173c52545cd838e0c3c12a91570242046c0fe8a490b9a292a1cdc07d026e00740e381cd0932430c3c1866d0efa1c743198aad109e294c1488ec7060a0c3c17b8261090e455c748845702423f148e2839b07520eb42e74a53a6c24292187c4990c9a09ac300830302f60c84a158c80838f2b9430085fd181901f60e381370d3608ec00e8589061e0a94861877b1fae1df43a486130c6641bc0658a5315a22c44532846900f92c465c88ee514652b46861877b1fae1df43ab8613017a2b4428191a72206417a568cbbd127e11a45324a538e92271405e892b1fee2e324e2cbc91dca290a0e3c01d026e162418782a521861dec7eb906f0196427c0e38a65171e430c3bd8fd714ca294c5dd87830e062b444e24ac997de46b45e849c59292257486f893a838f184c5e28be71fee254200ed07f038e04dc00e907f038e430c3c1866d026e18cc4be89bf13da41f4564401da1861e0c336877d0e922c440fe9277231a14848408359138a270c00e89c0a103274c4ea89d1003b092c00e507f838e04dc319869b0cfa4d8499d901701e235fa6f7d0c30ef63f5c3098a3b0fb228e20e3c1c721861e0c336877d0e9204dc3198def20fe25d40fe9277023602d483e88daa0ff04dc0e38def21861e0c336877d0e9218cc05e89d512ee41f477289d2a0fb032c12583051a3a04bc17b80190086431c00e8553283d02f63a480bc9bdf4b74861877d0e3a235c4e784631bde10a283bc9d312fe0d64835c1fd271d071e09b869b0cfa18cc12293612676071c69783f727721bba7cec30124cd30362c38e15019604bc3ba8daa97b7297c51c81bd14912ebe6068baf037a2f6a763c499039a09546e5c301031929969a791891b950c3e34d8a65050e0c3c86a8ee3093a0fdc6314ad186a63b1a564c9e113da447c4f54aad97462b745d24a65839a18cc9aa4a1386b24a7c6884137860a04da4ccc77d06aa4e3a3d2ca4f14ca06f451f413793321e9409b8adb15a22ab40de8abc826f1e9409b90c31f3a1df209bc99121861df438e863315922acc48191ad158241ac09b47a58f4a266650990c30efa282c3a48a03140a02f61ac80bc8f4b266424c87a50c662b6c0fe82f7214a32049ab8f1493331e944cc50739a860ddc78747a5a1861df47ce87a4a0e30d642904f9d8e9207f47ce85208f4b1e94861877d0e3a2acc551845f06a63fec2e88ac08f4b430c3be8749132210943d28520a0df434c835c49d21a93d4617b8f509fb716140104f559eaa3f6a831c39f00213dae7b584fc8d734a6c944858d273916be30486b886db16bc017860d06da1152830ca5f07de28e282fc3931481124e0088492a0bb03e4136478f8f1e43b282ac3ed173d414e069928ea09f492c782503588be3fea7d2c09d1f4922f645e85d700f140464a683931265343645b92f50afd30be5d38bf30726307232ecdbb24ed196e2c4865b0cba34322dac24b202230ba28bd0070a2d16ce2da85b301ad2b1e39e8769158d3b8e2c48ee2a05f2f241f78b84a04b289450e8a23037a287a588c97d12f625dc0de8974960f1624060829f050e381221fc1b5087d2bee58b8b07162206f457d501d979a0d645ce501b881e42aa6e2c3ed1b8906b60d68bb490670d6441950118c061a3a806cbd508ba3012727c57d0afe144c1d14def86a60d5c4df4d2392c62fd48298bd6828b051406b422d9bde0c7a10bce4f045a053410b4d0b86aa3a6a4b4c96712d216444b646bb8d76348c68543a182de125c20a83a1092140060d293d28fd30354840460588221fa21a4c6050c060d227fed0bd08a53fc65f0859117c93f967f28bd506a60d5c5d34fe586aa0d5c5c4496592d225949f589609b6b181c30681b31b690e6e5e9903f17e106b61ac8be082d305a41cd81ac9ea3156c7a84fdb978a0d4c5ca4f9d86aa0d5c54e4f5586aa0d5c5bf4f5188de3edc7ce4efb9df63d42706c2311ea93686295943a84fb18b480e827c9b2f11cc6cb40eb8d6203aa35dc6bb02ae054470643338666424c6d048bd917a4e2246cc21311b116be75885af005d3f369918e5106ee396272fd31b1a09393e72f94331c9d3f0667c822f19f536866d08fc107060dfc6ce4fc19b120e147d94a8395062aec23089089f7b3ef41f583f114753ef65308fb987da28d274dceeb1b12054474d4da19f723f341c08da09a474e64691401f8b3e007c9f74f319e6225541f6892a87370e6c06b4e7d9cfa353a157c281055d3cc61f583f112613c2679e81551cf1354e6a983751aa13bee77d8d5507063d1a77dc38506fe354273ecf3706f63cea001c0030af921762be857f012214f2403c85d100e352c1198f0890bb3cc442e8efa93e739f411989f29cfb38cc0a68e7c9f630d7403c4fad9fe242127d0c35d1ea50a6e139829a9ea3355c7a483811ea91b0e7a88d5685370394119807385361b0c0394f9f8b22258a7a8cf4906ee3d4272dd2ab24ed22f645e8e5a9f2f115c1c1837d232a08d478c4f6b87b213da7b1c10123090b662c882d89ea7470c7a993169ebb01c410a4e0986ae38249654f53a61e0dcc6b74ee99fae411255cd30315724c1a69ccd3d1dd234e26d4d08b0a1e36a2795c2351d753c2e2f98426868f125c0b78346817b02f49da4f0387de047c9b287ff0b9e4f3c13a819920ed3c06047808b04d53bd682b8d4e9ddb2c9c7fd8b289dc7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec00e4bb38b0a092c152869b0ec61dc44398433009a07bc81481030eea4c125d7c5f518b1007e286801e97470bc431282fa973f09cc1179378972306440c6810f27a911ee23d8a90971b1144229840f1be52c8e8769023017e005c0a4401f8a9e007a3b2d15b0ec92c460a28aee961735cc6bc84731a492bee2cf855695a310f43bb4ac98b0a179a556d1e50c16003a405c5031fba202c395476b86aa4a6c3b58520953f05bc98f860106052a061ac82ea94a712bc6274443888610f48034a13a7e6098c7f749ff822247fa36fc15b266a055470142ad81a20ab22bacd211bfe1b7c2ba81591a1d1b7e6ff86df19ed0ac61588e8306fe3a02158c1531db20dfc76a42ad817e0ac212fc25f055927e61428efc93cf035487049d1818e02ec7659159056127262ed8d9091b3236446549c58b12415c87682a704d9266e0c8899b031d0a5614a80d113890e8e97183a2938b03f415849c3a0ae417487646ad818245821e1c6ad09e20f0a4e0c05b00c235c24d3d0731e190af679b83cf1e7d0aee697826c844f051c15e82bb044d267e24f9043207d26664cc91ee9337068414a4999a08240fa15ec6310579262e02a802e8ffb13643fe8ed6930b0d7478f4595892e05bc1818595221910fe3b4843f09bd23862338459122922be0fe88e288d3166c234476d8eda48d215ec2bd270d21fe7e68e5e90fb11843ee47f387da3cca289c5130db51e965dc835917c91e1e1aa93208ecb0ae46d4475f90ba16041f0800c8da70d5c1aa8b268d7b18343c3469381ba4522333c16b060519462378fb7195d181626a841a826f04dc663450585ee32ca219c02d1cf5097656a8d86828b09740a286331ea10976319839f003a17c40e6849905ee4dfc12e90a4884f371c36942d583f6050c28d4211a2424dfa107c7f3060505a686b84330315051618585c7028a00740fd842702d2184c86186ef21aa1df43bd83d30e921b84374927717b62bec15b8f93200646347f085210ca20b54108820f0082041c282859d0ebe1a7c332869310fe344443444278c6617c41528db7073d05161cf85f10b120a94319801d028a109c3028557259d18162c485a584962b520a2c87325020a9424c81cd03c638a42ff85fd040e04ec353802d0eca092404e85a5020605141d145f1840600722e6c24b1c724dbc300822c8b73092c1164595871e3e522c9c5cb0a0f16349d044ad86ae40d2234c8670d7a1d1a1cfc39f095a0e7c234850d13164b7c2d6858d0dde2722256c99b0c2e05cc0fd8fe10a06270a234c39f02e607ec8c689c0884f167c9d08202873f0e7c0b981fb08d22bbc21386170c6e3f843be850320ed11a60b981fb095a11a44dd918d024626ca256c17303f612b430b918d0c6e1df405e89d1131a16b44ec44ad933a06f44cf4469884e185c18589d906b24892213c30b134d0e7e0b981fb1332430a0b9c01d02e626c20e3c5a1210505ce00e89a9003a05cc4d781bd135505ce00e898908d205cc18b89b51376184c3338359135506ae1ac842682e70ae40978d1d23ca032c0e38017035605cc9fa877509620e7c6fd4469803a26a400e8aef1312161c065824b052226ac1ac805913665004a0280e71376163457089b6873711c47f9435b925a0d4c49d430f8c2218120e3c0f31b5504de1bb8cbc824712e460c407d8a064ba200ec30b024601f400e813702d31e940fe8169173e2e2c5d9845b13fd05a60fe81690a062a047f08617060a2c2a0b4cc0f037a2f7a09bc01d0246071c03e813714da2ea445588ad183e301c5eb845b0c761df43c187850e3a19b43a181691846047c39887ff26ca3c0c2ca8593052606648d684ac82d322bc2c4869b0cfa38541238245013e258c8d68bf502d236320e3c12300fa00744c289f103fa279c4fc8503150211a44704123838e01f400e8123147e293c53a8c710e9e1c8c22f8a128247048c0e3807d003a07f41878b8b209a049c49a430f839a12641878bdf0a0649dc8268fe10e8e04842f78727263a062c5918bc2861f0d6405e85390a421df422b87510c6e120437385f107d20b2412681210126455a091c1c7003a048a0e3c01d026e27c40e681c706b60c141878b1d04c2185c8ab9267024205bc691435b9d8e071e3198a5280fb04dc1d4801d00fa071c4e489d9037a279a0e3c13700fa00740e381238fbe2764766904c80fb007409b83a913e1007603e8137003a0ea41cd90c30efa1d242dc85cd21861e0c336877d0e92184c05e89c5153e430c3be8749017a27143bd8fd70f0619b43098a49127e2ebc43f887d205e07f488184690e62128c08f902d0a42046c282850704ea0a4c252835b024641ea54fc503223e2a7a2dcc3a921861dec7eb877d0e3a184c84f85b9174a24b45d18b8117423fdc4ca849d26722e3a2dcd09f21861e143a1877b1fae1e0c336877d0e3a184c5568ac90fb2427c60185b921be136c5688bf09593306c600895d26ca2b24568c1b5109f125c4274aad978a2f4c88f8bd08b7312742dc8c028753161c0978e150116027c6c387750c1614f40b591e4828b49cc24c8dc302890e6e03e801d21861df43a48137038e0e6c1d485cd9bde07f493b811b125e049c5c243a98c6600745298291026e12640e681c7109e0e6c03e90c30f0619b43be80bd0b9a098418291571d220bdc0908fc5238a046c1d481fd075a) (ReplayFast.packedGroup 6 0x13ac79f8eaf03a6378c01980db1f8a471479a81f103ea3ce214cc305150d02a607c8ec9075a3cec27983fb03a6378c0828d4f0066036c1d68f3b01f23b242e38f410152178c7a18f2f04ea0254343866905310f168568ec883a70f1407c8ec903a606141d68f3b19160fec8978f40878b03e476481d3030238ac1d68f3b09e63cf40ad8ef483a70eb479d80f91d92019c82b8d4f078e074c2798f3d1e12056c1e28e2a878f415c6a780f91d92068c73c814d0f1238aa1e2c04b203d0eb61008f3500ce01fc6a783ad070a3cf21d6c06704023cd403f83e9075a39e421c8e7c875b019c1008f3500fe353c0a68a6e843704348e2420180ce0e048768d4e83db019c7fc40f981f204146a741d9a0ae378a082c06721d903ee21c92a681f301ac0da89f481bf07b410340d98702353a033c0fb1e76030c64580671e7a0e141bf83791a9e3cd479b8f4101f203bc07b8337004a3cbc6f18ec91e86172426b827501b23cfc08281990eee037c220805d1cf1036607d8f3b00ce3cf41c28d4f01f23cbc1bc8f371e820dfc79a80251e8609d41e380f71d92135c0778de3010603642228e7900ba054c0cb912a820b03ec79d80671e7a0dfc79a83851a9e01241bc8f37066e19da033c0671e81037e07d8f3b078a020c06c866b26fa0ebc2388ff31e71019e2b280fb1e76030c08280250a623cd421c8431117222dc73c8f3f01f203bc07b8f39075a198c02e8f2f1bc63b2406f867f0de60764002820100ce09c42ae864f21fa3cb2082c56501f63cec06c80c319163d0c2df8f3f07ea3cd47f483370a46368421c8e7900ba067c082859d1e5e03f4764821b09aa1b1471580530ced1b1683c879e8cef02ec6c0459d817616746f1804f1b01167607d8f3b1e86172413a8f3f078e0364061808325ca1cd42ce855d05fa0e94951410581f63cec1e380d901f203bc7978de304ea020c84e810487eb16fc79f80fb1e760f1c06c83811a9e03e407780f71e5e378c76485c90766037c26a83f48b7f10c42b2c0fb086f3cec73e83979e6e0dcc97c8f34820b012406f83af0aca3ce206fc0df216e3bda07dc0fb020a0cae1ae92a6820b04147a181011e5e03ec6a780f51bc62b7c33b86c5242a175c4c58d7701fe3b2441d86d11dee030c0608c8b163e0094298866f1e7e3cd421c8437116e16fc19583431cf23ce42ae83b1079627fc1cb8e2b1a6e1c2a33bc1051e8603ec07f8ec901ea378c06180c10cea1bcc33b8e2b16e23cfc5ec8bf71e6a3d042eb85310cde22dc2df832b1e7215741d883cb072d2fde19b889697b308749534b719a9e262c79e84e71e82175c1fd4b1f931610c479e498b87060df479a8f41004a3cda41dc199032e262c79f8e791e7a0df42228f368cef19dc340883a95bf03ec6a780ff1d9227d60ae8f3d0436055c7158443887204348e292a6820b03ec22192a715be3cf408284e388623cfa082c1011e5e09d407d8d4f00b603d46f1808301fe3b2406c83d303321a343408105107638aa082c0ff1d92066407a8de3010603ec6a783d301b20404797827515be3cf42218f3500b64a9c58f89f50176322c02884391cf210b421b84e3200e0414017833f23323ce258fc0fb01fe10e410d4adf88863cd407d84d38706353a221c0fb1a9e110c79b84d306fa3cf2537c21d1c5527d60418d4f00b61a343408f2f220e3bda269c0ff1d92134c4c5c199032e3cfc21a8e7889a7110c79b83d102023cbc13a80fb1a9e016c07a8de301060364346868101f6353c07a8de30066036404a444382023cbc13a80fb1a9e03d46f18033010603fc76480d9018602ec64583372026110c2188439085a3cfc73c821b07a6066475d84e31e0a0414803898a88870cdc0808f2f04ea03ec6a780f51bc600cc04180ff1d92322c79e815d09a6111473c8443079a3ce47f1844908e23abc89288971c55110e0cb833701b202ec75d84e31e0a0414221898a89a703ec6a780ff1d923cf40ae81011e5e09d402d80f51bc6020c06c8f3f09a60f4c0cc912a9173353c79d8e7d07023fa479a487798b619323e2c16f0fdd1a3e31e8f7a8c8b1f142e9857e8b8b182c17e868e80072dc400189f48b4b0c2c15280cf0e8a0f6c6c385c501ea1d8a001c30b15be000c2c488b90aae033c3a283db1b0e16942e24245848a09a2001cc17061630ac1838adf060a2c7c32285870496000c30585fd060605844fa8ae302de302c5fb901917b11916614830b18560c1458f861b184e1f643c887490c891f4628f87231e1519167728a6e89f7073424c867d1c5204ea235c0e322550d7e108820285d313d43e884fb10ee0ba424c8fff21763ec2199c44b08a6104c36741cf86ba13ec27a84990c8a05cc87d86330666073c235835e866713ec27a84990c8a05cc87d8333117a0f94006435f85f63a22199c015004e0ccc1af866f1179191627a84990c8a3f941ae89b909ea126427d81cf02621b048768e511ca60e14680464589ea192c27d8cc70bd618fc322862521f1331e3e884fb05d20d7466342e98cde190c311802b0822113c0d182e90291331e2ac807898b31a1441d41f1865e0ec40f891cd012d313e1ec8dc8983734540458044981f2c940a28b18975b2eb45da8ed7177130360e480d6956b2ad456c4997840605cc4cb4c0189324dfa5edc1b31ac12f466c3816f1041294e2368a52977b)) (q (ReplayFast.packedGroup 6 0xfec1f68bc506ba3d540fe8f1b127242dc0388d8280cf2ac42c480671676153c15285e70b3e2f2449c85eb07d240dc22b8a4300e22f1428184bd16fd008e5e380670c222ac443a807f06520bbc581861d26be0adc16986eb0ce21b843cc900302422734185802304222f3c833864b1b2a48d45e5858d0b3616945e4863d0a2646fa03fc305178e290c581881d0c3a4d7c49c90fb00260adc03882370d96356436390050dd20b5c6ab4067978a2f3403381451675019e1828b3a809f125c3e2404988f6080c2ad82fb1e2900d61578328802704146a78049006a3b240098f390112025c71580a900ce0d7479a804f1e7e0f2c1c183811e823cf479d843907ae13cc73c8403020e067c06d85e3210e0394797404f86ba3cd40828d4f009210c40854049886e42d4195404389d64cba01ac07f006a01246f180431e6a013c849407f806a10da021c0350092378c06c8f3a806b01fc1ae8f35014a004c79c80971c5600d46f183b1105e1a0c340869f0086028c79b403586ba00d482b92a6806b01fc01a80131e7202941e58199011210e40518e79201e017404680b880ef01dc84a4043806a004c79c80a507960664044806100861a32046c0e31de901fe0098f3906ba3cd405280971c56019c79e83831a9e01fc757808d01c206a41ba8f3707ae035c3568f3d06ba3cd40098f39012e38ac052807f1d5e0e0c6a780e1015611c47b281b51b6502ae79e80131e7202941ae8f3507960e0c6a7832f00ce322c0f9873306ea1c241ca8f3707620f5c89883ff032a378a03fc10908e6090c34c93aa806b0d7401a8e79015603ec03f8d4e82170e0c79e40ab806a39e40b2806704e209d47968f43011e447201ac0971c561e7c0558d4f006a0762055c69f0d6a02ac1ae80a5033202a4033806b254e3d041eb840101b7178c2eb810a814b004c79c80a501b60f241e68f37022a3d0a070c0971c563cf420f80131e7202a473c810701c1045679e80671316353c7a08c8f0cdd03860ec83b101c1036e0528f3d022a3cd426980971c56029479e81151e6a107c79f80131e7202a403380db1e861ecc68a8de3011a0ec407081091d5d036e04b8e2b022a3cd40208f3f0366019c06d83d91ac23cb40da80131e7209e40cd8d13011a022c75781891bc61e741d887788337004c79c8f2d0ac2025c715806719163cbc3488ef703be34246f183fd032a0ffa08ac0db03ea3cfc0d9806701b60f646b08f2d014a3cf40098f390112025c71580a901c60df44c58f371e86111413c91d71cf1036e0528f3d1e76036c1c28d4e81b701240ec40a59e7e10c421b8f3f00ce4e9a021c0dd01c63bd46f14013814a004c08a84e28027036c6f180431d92012400980a4822b010c764819901b6378c04b8e2b00920f5406e80a50152019c21c8e79022a1b1206dc0db1e760d741008f34832b1eac0f1938281b7010c76480a500ce322c1ea8013067e3fcc9c680db2261010e05280431e760d7479a83811a9e0764082835d254e01242b980a482cb43bc79740a5820a029206dc80d1a7502966a7835d00ff3cf41c18f3480933cec0248f3d00fe0dfc79a407f80923cf479d8067070a01fa024cf3b014a0e5c2188f3f01461a7434091371e6a012484940a59e76353c1c0835d1e69028e04b8e2b015210e49d78e7880870f541554035812e38ac3cf900f18b1004e79b83d500ce322c05180351a9e4ea41ff83fd1e7e004c6f18043014a078c3d5403581c600d433d86b707aa019c1fe80a9099e139c0dd81991e7d00d604b8e2b00d60f540338035254e0ffc19c8f41229a178c78240a39e6e06d404b8e2b1d5e04240ca80a303361acc354816501b64a9a0cdc1b51e6e028c6a780e31d5e06541ea80a900ce06ec08ac4cf07f9028e75783d5012e019c9d483fd1e7e13b40cd8de30086062c05140db88e23f8a009c3d5099e0244033819d1d9213cc009826f01b6067c73c81151bba1b3a06dcf3d0106074c06d8d4f06ea3cd419c86fa83a70f3c03081d326f9067604183cf00c2025c71580a900ce066406e912b037609bc35a8daf0d3e06a436b8e788337025c71584cf0152067479e84f31d9244640cd419d812e38ac08483cf033a074e2388fe306ea3cd204bc131012e378c02581d31e6a07c479d838103da353a0f8c1d301f212640338c8b283a3d04953912f2451074e04b8de303023b240bd8eaf032a012c07c81d3212607c40fad0591a9d07c679b84cf0152322c07181bb0d6a1adc33c81f11dee1b441be8f2f1e7a121488b41f1a67e322c86d825714263cbc79682bd0d5d074e033807f00d6025c6f1818103a603e204bc097043a3cd20e9c49909fa4b1c2188e7c82173d0c13a8f2e812f025c06d80dd078a353a04bc0f900ce025c79e810b1cf2405401f84cf0152353c1c08f3b09e63b240cb8d348217025c79e80670ea6110a04bc067012e39e41c187531a9d025e01f810b0d0a0dd489b80971e6e3cec1d88f3921ba3fcc1eb80f900ce322c53f83fe821703e426780a9201e1adc08582971d5e05d476441a3886645ea07cc067202a353c10e8f3501f20e0479d40f9843a50740339131254d036682b80d880ff01fc6a740a980ce03e476481051a9e02a479e8f0902b6068c715911b03a6075c8258fb683a703e476483ad1e7602a40828d4f1e123cf40ad8e2b2236019c08682991cce) (ReplayFast.packedGroup 6 0xfac2e9465b88ce0d74734862d174918d64aa8c03004612fc316c1fd14f5138e25f84e28ba70d541fd835d1f5d0266768864b011901de25b8499090244b48ab83ff013201da220c4132096110473581488adb0c8c190819103120c0493d444b84da3e7413242ed9c6238bc1b98e2c8363192c20886230c7e190c0d8866f22f60c842f441b18c22192c2b6939309320c2c35184970822188c32182ed0052005c0b58413276e369c2258321208e06c42f442ed8932125c32586232096241c30482ed0af639ac0a48ffc85db188c483860d0c120bb42e990528adb1a8c24c84970822188c31f904b0c220c2c5d986031cd618b40a48453171a42f4997856c8c5b00a400b90331b4d180e337917b0ad91046311863f209618442088e6d08660d0c8bf85f90c96180c9c982fd0d35180e45b86111c7d17e630891f9230244bc24080208b7f043436d81108b67188c31f8611093244bc24041eb84da011c0f545afa09612640e68481031642d426e85748b4b188c968459d90e647fa2cdce211c4a0dfc71145958d86354c1c1837d1e8915ce2b98fc91f760ddc6d145738ae63e9c1be8d8a8ae70dd41c18d9281f303e478982311af115c63088e390b124cec15281948acb0d6494681aa8a3b1d3428e4539a2420072289c5131a2e35aa289c8bb13e513c685a80ff0ae9053e28486df09e2053c4c34509954a3f0411a82331c3513c636f8d1689df08d478744ed9dfa1aec20544e582ea04c219ac3351ae9132e1098af885630ac476d8e85029638f2003c4cb000d138e6cc807b0671042e0b7810a89a314dc40e4219843205dc0e844a79d460e920fac499094d02a63ed875701521574588874903ea140c28c82b91d1a13441ac8595125113460fa87db0eae15740548b110572165449b41f581521f6c3a4927703f605ca054c55d099e02a401088c9015302a42c4855d11ae246c7468949263e125c2bb816f21a617fc93c8307104202bc41c40a9a1861e0c33684e3223e24b427190c30f0619b43bd8fd70b222e842e584d103ea02a2271c61312be140c881840a8153246c3da80a889af0d543f9419589de0652269cbb3114512fe233846100cd12f60938976884f4b74206c35506ae26f2205c8ef11ca231c471840b081a036447a440d91da239c21388f1081a162418593c911d223dc7df88ea881b1034477442791de184447387af0b0e460c1d4931f176610cc47588e903fe1dbc7df84592576180c56388f68817231c24c88e311ca23bc2058fe72302239c478840d83fe140c9df830b2111102e47788f511d2100e1ab845f0a7107fe4c08a2b061607fc25f8a1883ff292c53c84bd024210dc5158a0f0c360adc5348a3b14c220641ac88f308ba10a439087250e461d54373900303f607fc1d48a710a0617e42018407081610342138a56897f0c1451544bd949610dc530845911e6049c25f81b5130212f453c931d14ae3ef44cf44bf897a12fc4798a4b024e10dc5308459103629e44cc8a57145626040e488270982361a25fc4bd14f210dc5308a4b08b223cc093899914ae4c744c044bd861628aa08cc119252508660d08218892b180c24a44b387be418a021c0ff008512962c28dbc86db18b41b64037806e3caa251c4bf0cb512562fe85ae890b50f480644379456292c2428a7708da412c4798437143112164c0830b0ba229e452b86131fee23ca21bc9810596073424c843722ae062c82b84dd1c0e43142ba44378242292c2428a77086e118c391903f0ba2295a242c1210932073423684fd14a6111c1ec8a57093a44b4221c40901c211840b0874a886f1e1453b84631fa1107e0fd83a8880710249438fd482334db4841846d023239da200c17f0ec50fd6152867d0d36415c82743f38a1249c21eed0b713890f1e2c3866d0e2a1d34961835509fe1ae21e2c2dd07b90ec62d08cef0b6902960528002848b0a7c12243ad86263b4a1cbc9e727b90e560fe852124fe0b2219cce450c7a3982197d0ef0f1d0cae6b1863d1ad90b5e0938bfd0fb90af61528e1d019d0abe0fe874910cd0aae109826f84a6004a11ec59715c106ee259826f18320c2c0dd823d05560c2c4dc42aba4ea12543b9423d84de08f42598c1915990a666258ccb06ee3302137c31704dd0a5e360839f25b908660bb821884df12cc24a857084873bc477583771a79082e0fe8a58840316cc2a041df92c207f447a40a98c2618d43bd8fd709461df43ab874924ee02a41058ba10f620fcc0ef84a50f7507d631d877d0e922ef493b41f386ba3eca0f8c1fd252d04667ff861f0c2212e40f69067023200ac337844a83db114c9e28531102107666c38ddd15dd074e11987ad2569073e808896683770c5c57741a9a2be17920cecd5b1eb208d477f419b9eda3c5c11a8d7c832b13c427281cf0bd105ee9b186a682cb46e456d412d915e240a08ac58902de125c71c8317273e1804a10853321a6357c4148fa50bd1042e6728302820f024c12641059b9609a207dcdc1274103860c681e900ef03d403b40dba0ae2e4206cc305028902ae2c6865c815316445aa404b8096043c0bd812c814b084c00940a3813e09a204bcd7d04663db203fd3971af9019e59d8023860a290c5588b031676019c9af8bc503fa01fc15285890046099c136828520ae34fc0388938811b42dc4e1406780ce01fe5e58a4316fe))) (q (q (ReplayFast.packedGroup 6 0xf601e8af708ca3f443be8059055e28c202cc46515ee3f443c1866d153a2c445c180e7170e0fc42c9403d88ca10741aa83eb0c7601643be87830f0a1d2438387030e860d3c29083b5077a0e1c94883cb01ba00f404a86f506d50b66027878d16510b4e18686ec818f023c04880c70192501a168c225040d0ac656185910bda3d2a14ec61b05b10a4e6df826684fb0cc41e4836a84c730241098b1284934364136423993720e7c4d84225805a161c28a822483df161c10381ef044b092409241a3805e36049994171854a156a092c57d0e1a160205fc2311e3502de170832881373154326408d80320bda03bc285112a099a022c2630679006600c804512ee102c093813106ba08541e0405786a621f2022c019008a01dc205904b0c46184404d8057093207349398447090216bc7b584bb20ea2b8c1af858b053a112c07a926324524eda02bc40b011a282451a809b14be204c093805714a210240b88a5c8137102c04681270c22026c51a8a091146125c5288409075207ec2b28a5c8137102c09386110932073422384811fce2b8c5298f6b093a110c503408da096019c50b844709021a242d98437093a0fa4527861b158629247f38a0480af125c41384c117a1011600c80450816119c26786230c7e412c1ae821514620fac81083fb0bae1ab481b84111f7608ac523917b1e9214947d1404580320114205812708ce28dc7048a7b1472107c501404586ba133c734807707f50066022904b00ae4b7404690ef25f243b403d9023216e42d406080190b36089413e822f1c7a38dc1bf8e3a811b4b7409888d700e2341c23089ce80af412c32180b70c422c5481b804503fa04940d18131017e50dc046805710e6110404d835711a2419c2ba409b808a02dc05f84410c42412c58a9037024a068ca1b8057229a21cc0fe808d1b0a4e3c69986c902b208e4149830911a2052422c8d1b032e1b1202bc1fd286e02346a5943703fa015c04d81e786ba351204dc37f06ea35249148d4680af04c402b8363084e351202bc09b06ba015a046d0ef20ae42dc04682650b0e08ec18588db0cba164436e40bf808a04c40fe80bf25f242dc85a859a817f011405b81250c86412c310903702622c540fe8cf9229a34046838e9f06fe1be4682836f07fe02fc27841a3a06e23740fe890b13a9049681b812500e22372092c06d00de01c402d81fd209623243d388d111960d5c15b8521072a1d1c3a781250e2e233c1f684d70ed61d9c12682330b1a02549d0867f11b6140c1c8856103ce198209dcf231e3a0dcc793411183fa2a8a07bc1fd125902fe67c887320cd02de022904b0c4618fc05b80bf01ee42dc158813b1bce04441098efb0346165209dc055040604ec2aa42b181ee013489a80f7216e02fc8258de70222084c4f18efa8223232c093899c81ef188c31f943701ee044405f82b120ae201c8258de705a2232c230899c85a304e410982ed05a104460908de720960ac482b80bf0222232c30e82b704260b4c176c6eb055e4b72158c6230c7e50dc33e8554817f412c12940b7a096094c02280b705da190c19080be81ef0a942aa40bfa096188c09880f70c7e184428480bf08260ccc19d82b108a50cee098904b10e645ac19d43338c46412c3088fed0665104e8e08202867715d446c42b18c46412c32182b10826419a158c873120d02fe0988509017e0ac4439814885631424228860d0676236428984f1046634042b68d0681ef43bc97c90ed204642dc85a80bf01ee005c0a488d9056208bc7078e2502a63802176c045026212dc31184e30c8618fc17685830056180c2aa4583a0ce190a176d067228e0bb2271c64309c60c8c2ba456d86fe3412271c045016e412c46c42ed8642142205bc623008a184405b82ed1fd60cdc27185bf27c1138e97c8cfb1c660e1471842eda5f204c467d8e3306fa38ba05bc045016e165403d90b505d902de05b84b7a1da408c0619430816f3bec8bd80b71c5a33ec1c18e3284fb38c4719837f1c5906c61f4899e829f07f41ac82c90dc61b943a687d0808b011403bc6230c7e40dc0d885f8808b16942208077008a005c015802924d2188c308863f276e14ac6d34045888201140a78021008a11040a783fb0c8649a41ae809904fa027403c844986de361a13ec3210ada47fc225414f8c860c843088499088e120425b835f24f20ffc180912d01ea09942c540778c86412c30884dd00ee053c83340778882188c31f835d20961844304860b0a563dd413e807703120fec82b807888830c8c32140458c860c8c022414f822e3ac2088c14f100d0116311863f0a1a01141ae81110b061104271905721da3b4497f864b08920c2c5c644e3840615d427144418c4618fc286904b0c221374220818b0c1e192c24b81170892241a2c1c50d0c4618fc82586111146161c24b84491cda1dba224c50d0a623fcc2bd4111a096188c31f86110a1a044493191ff00f601141fd835d0ba604bc271830920ea1122271c3fb1e6204b46a48f1b07063c9a224c07b024211246e2807109c511260fe807119d9011624c81cd088e120425b912d00ee0ffc0708fc501ea112418080450b05174e30885d3093207342238481096e0ffc1af810101ea455c326818d008a112c7e2844906024bcc2c545d387f60d7431a85d3126239a44a045d387f6119c32d8bd3170e) (ReplayFast.packedGroup 6 0x2160428bbf16a2006422b81ff03fa29ec4a54085810a288452080890c3e2ae452881190111021604281fd02fe0706185808882ff242c48b415b80e20e3483586fe826716b4577408997ea296c4a7808903fa29ec5e1411384260abc0fe81f881bb0cac6b5408995a62f0a043c24927ad02165dd80851782036459c40858b8e021403383f117762ce400c845716fa0d741fd835527f902163088bbb03fa2ce455789cb039a12645be835d042224dc06d835500e23512041c15b0815020644b8862809b12047b583f91b0d008e46f804d071e008c0e7840f10710136026823b1286008c4b3840b12c2469c0fe87590e223572026c1df1212008c4b389611246237c18282f7009a396c1858968809b162434d82a526761dc41348177205100c6040812112c2248c0e684991266008c4b3894306b200c4049818d02c201344a68fd5207644ca026c923039a1264018809302de0632018c0811f8a225c4b0893312860d640908923039a01342678023010615dc93193d50266376c6748de1006207f40e040839266008c4a681cf1caa3f52040c961124612640e6818b02c2455c04989330046259c98e894d039e250c02cc35923ea44ca026c8df009a1d1c393893300b20484491802312ce12640e6818b263a05844a69133128501660fd8923009a1d44373830520062442026c9610046259c0fd921d06aa24ca011c02312da0c2c49140238046161c48440238c9e008c49187e31212237c12583a915aa07ec226896480472424205892301ce0c14001891105ee0aaa000c0230002016406c804c80b30004011814500b220fc30b8080809b000402c90c3009a008a040c63700010166011805901ba044c04080d9000102060008081010a022404180870ff2125c0b783b90c9a314486982ed18de31b41ef83a108f2076412b8e1482271df43948001010a0224182814502fe222206ec00101b2229a008c47f00210166011805906161df406e8113000205143bd8fd7107e229445686170496194c6ca858d280a0d9a089c001028a1d5c04480870ad20c2c45640dd800205144154059860a008a026c3111159008e40f87eb0046215c0008089010e03743be877b0eae3f5c02c885b0ad221543778d950099016618b805881bb0004040863b2186115c42d81f5109a116c4234059903e2144000883d0c2e2bbc0428089073e18dc3be8729009e212c8d2884680470004011805915de207c06e81c710b50376000864f0046016457787eb0932173202cc0230fd612640408059103e228c2fe94210d4e1d8c04e8ddc80b3008c42884cf00020214044885523661d643ae877f0e5e211c86191a500b1008e06e802310a1037606e885510a249dc7af91b281bb21343f5800110a200f440f8317009e216c746884a804707f440440018002008c3f5404d8a0e0d9a000c02310b2008c08980008013049c0334001903e0cc406e86110676000430f8ea31d8a0e8c12582ff0ba9000619d804d066203743088083010e0d3c00483630baa37b417f8001074e0e8c3b186250ac5000606e80830002021c1ea92ef1bd6376426a8067024e1f2a1b1c3010496062497783a6869f02140418087247613841258dd4867703740418089010e37a4180878a809b0cec06e878b02fa013219dc33101ba0cec06983df13ba04bc1ce805103dd0cee1d3812f044a4672198c0dd092e05bc027818d25de0204760816f0f160ee47e291c7092e05bc0c68ec102da47fc432826c82ff469443c40dd810205fc06e833b0662214219dc09d013e0c6c20b84c70632035a198c081013e02741988333a3ca0b0418d82008663211442588470992215206ec0dd0b124f2442d884510a2021404480830662221c03391a506b247d2198c84b010a022404191db0e5a1c541dd8359108d037606e88570662021404488a1112621bc8db870f1cba220a198c17f01ba215c04e809f109a02040428087066247942c38aad0496182c160869710ba3acc3af8d151d5a135475a433181120cc443088b110d103764268857009e211442a80dd10b50cc60428089010646c406e870f1c2e223a0bfc17f009b18441dc864c8047008c0268113004601343f8801908ae18441dc8d3b0f4e049c8ec87f482270ee4089404d9002008c0408835009a22fc57285fd04bb1dd4082c58704960972026c835004612640e68089010e0c2c1848305060e230c421861b1bf2230471c8589054a18040828673013a4b1c60d85e88047013401183310fc20134011833111222204093845d23b10cc619883330112021419d91db0616220a19dc08901061cb438a91bd10bd0cce0448085234a1cac38f801908ae3a848d683530f790cc600c84570f8e21c409388610112020c1994023809a2274443801908ae008c3e5812723b1013602683310c220ee498f87a68663006422b861106620ee498f87f70112020c3f6812706670fac1a9842922820eda198c61107724c7c3f8430d897a102a026c04d117e200424b889d06160214044802102de0c1c410830d118238e42478c6f03660f7c062430d91860374435404d900202041d0816f106a092c1d491e50baa01346c042ed82de125c04080850112020c043864d21a631b46378c5107be361c2de80f301ea17a206ec0890106021c8f591b080b3212c42d81bb109900f601e840300cd00f601e845b0a51)) (q (ReplayFast.packedGroup 6 0x10e42378c41079e018407e8c3b04e61844279835d186e30fc0cc8c4b065a175c626800b0dee1e841b5406581fa184432380651866043493191ff04da2a0a208c41f082e30d42088c4708723104622835d06e630fa20fc417082209cc07e86470bd2375c20f843707020d74213443799aa10e46628cad06ee32ec8159066884f32f421c841c883f31940668025284d107665b8cbb06f630fa20bc13904e603f432385e91bae184406685310aad1046324845709ea100e3088fb687af066467543c792d6049c5f142738c2209cc1eb83c70806156c66b44038c22156c4c7427384e60f5e07e8611078e156c6528c87046a0d7410a8cc0878f2b2c62543c58c2211bc27380cc87830f04620837506ba30fa1e0c38306fa0d7465b43bb81fa30ec1c18c9c85f73fc45ee40538c92191c17d909300a6019443b4273a36a09ca14cc14d081509ce5658299159603f432383d71896329402d82fb01ca336c101843306e210c421c8cdf18d6067c1dd853f192608cc13983cb19a24e342de826884e709cc17443bb833e03f465280e500b619242fe85fb0c8e338c2a2827507a609fc05c8877201e053436b42fb8706330213fc05121fd03f607e830505f505c62018c5e81fb05c410183c1190a382c17d861105ee0f14640812d08220eec61e827f1b1e0f1c07e8c748823192476843c78c92191c0ab8151013641d462f43c58c9218443238131078d05c617d861102e214121e0c61105ee0f041e285e30bb250342fe85fb195a10442a68cab104a0dec61e441185f60aa422483c0878b32cc30882f685f70f14308855b05f50f0630883c10aa610441908cb28823184417dc2fb1965100e61e815118e90f2655a8c52878f0a5c04d43c187820f16a10820308f63f1a1e0c6112842080c1e08ab5064232021e0d4210be10eee308820305ee30f46408013156a08c40a28a0a8773140c1c992be8557148c1554367854a00643088366876f11b400c43a3813a027c15c8ddd23ca1dd40b5853c873b1e4c3ec4105820a14343ba4391842a3e021b3c5710c7a4ac2199c30b16790afe091839083df0afc40b4123862e0c2c09181ef0c6601220f7c3670aba0c2c3198587009e092c2d682010ec609ac924855305e610cc7ad8df7002609dc0f0913b1af6011c0f742018116027404f833302d6059c1004123862e0d9c1ce830b024600f4548439d809e16d20facd410b1237f46d64123862e0e441ce812309320d9c451830b0b5a18cc0fa43a189324a2a0fac5512849048e0dd830b151a0e4418b81230efa1c7484b84090742118c4ca412386ce048c31d863708ae21040fa43a1861623e21cec317038e0d9a1c8c317073e0c2c4d8436786162bba0ecc1d902550c761ed9108855f17ac73a8268846f406c17f9256841b119422c8bc08267415c33e40e7826604645a28317168e1bbc54582ad167e039c5a1858d0b22083208cca1f1516039c5a182af122a01c408c8067135612fc1f8809907f612ac920411993562cf408c8b4701ce2a2c5a18fe7046e2d0208cc11902650abe9498366855b2cf41568b47062e04ca156c0e7168618642cb92350a4e287a099c2ad167e2cf40998aea855b2a2c0738b43167a0ab45a28aeb0c2e2c9c31b8783078e2bba156ca1f15162cf41568067055e2d1c18e8b410c22161c1c8931f13550e4659e82ad00ce0abc5a3831d16822bac30d80e716860fc459c849f0a0e40c218ec0e716860fc436982ea855f039c5a182ad00ce0fc459e8aeb13560adc0fe8b2707f60d74369876b049a3c6c1ca858d1516024c21981212742129c7608b411ba63ea2156ca8b055a2d1c50f81bb167a16b45a080e716863b943a78717164e1b4c6e99288855b2cf43108611055e2d0454585871fce0c742d88d3b0b0e039c32785b9049618341608293055a434218ecb3d055e2d049d08a8a855f039c5a182378a0616449df8b26841b4e845a04133855e287a073c367143e04cc5a28b3d01ce185459f4133951616243088ae31355039e1068b4507222cf44248a1f03fa2a2c0998b4721861df4073874924ee2d02099d2d709460c74099420d922a0a145a08b3d143e01c40fe92770ea21b3411b820d07390e461c8831710920e4459e803d168a05042c48a8a87230e445a080e715150a16286862727de167c308903713261a9476783c505090e465a38b3d0a060e441d083a287230e4450f43a39ad22d121d0c1fd143d0e4681b8457122a01c41c88b3c873b1a945a0903708ae184459e839119ea26aa1c8c50300ce14d4593411982320d9a157c61d055e1bac81e4367964e019c470891507d6287c59e835502b506a60d485e686230c5c86183110c760d9c231892486cf430c5a38311a1860c4474c863a800300042354037800200da1b1c0011e050d3e000912a832700040c9400b8002002a002c00100090cee00088b28663000434a40b9800202e2195c0010d150bb6000866485d3000483242238c5e1524111854284230d640fe814f0bea17dc28f8f91035501de40e807683f3500c00141eda06e153c2d3932525ad001e30f8611000d077e0d992d683b318f47a940858c9e0c2c18b8084839f19646a04085967202140e78b4d05e2264a0e7c91706ae022430f81cf08ae1f744468720839f0064905417f8d1e3df208cc61f0c224a4c23684b921064db417181ed05d1) (q (ReplayFast.packedGroup 6 0x19b400089cf0e3a27ac4df8c3907ce27b401b9187002238e2039c001028a0c2c2c38d3b006e27c430989cf20a226fa029c001054a1624532931f006f021401b8b4b00a62d441f68b2880a700dc5108037122e01c40398aed00a60bc408989931699021601b8b4b006e245c5108071006e014c08c835708c20e3437f871d231e3bb201bc0a90136014c00c845701120fac01b83fb01620d5404240b1813602c41a98bba8163026c054803707f602241f580530032115c042c35d27f900de04d808907d6014c00c808508ae01cc01b8bbb161e0d4c16b87dd03f61c84560867d0e2a39fa01bc0530032026c1ae8355006e080c4828f0d0c7a3c7a01bc0530032026c1aa8037054a162493e808907d6115c02e80b101721d3c38b8743077a4a4404981b50cfa42cc2ce81888173226c04d40b181360d5404483eb010a014c00c845702b62952044c0a900a60064042809b08ae01cc01b8b0d00ce0adc093835308521c84392874d0dce2afc16481fb07522fa46388be6810b24dc205809b06a602a4029801908ae251c4a483eb010a4ae410881fd049a022439e8129252206e426c40a9876e014a04dcb7d00a62e3c00c8457125218b45194073860a014c5108917023211843168b4a80cb161c12583a305aa09aa02dc3a3025d014e01b805300b6048c044405b80e60004029805b01362bbc0328037007a12648fc409b80e6026c02983110efa1d2402d80a918e22ca2054c05b1671026e04d805b1519026e00080530622019402d803703c62d2c5a780e7169206f416c406580a6016c0328aef06221df43a48b4b169e226c594406580ca01cc04d800100a6161c01b8ae30079026e02d804880e7016c5a5406580b62d2c032805306221df40fe8a33017a2902032c05b0092161c02983110ef63f5c3be87490a360c5c12581430111016e02980d900b501860008ae280b70004029830b011200dc02d849900c22b945f78add1c722fc2030c5f100a5016e5608be700a60c2c044861300c22fc431b87830cda016c5f7911f171d016e029830b0112222c01b858704962b542268bed00b6379411e406197ce222c029830b0112184c00e8bbb03f6116c02e8bef1c32049c054405d8002134a02dc515005a014c185808901b2093c5f6847717e21614092405397e6082c5a98b9317e60d54562805317f60fb426b876b049a0a44049876317f216440e0405380022fcc562803703c62fac5e0820d14f6008a01cc58d0b2e07e201bc9ad006e277c00c845713b625e40fe88d314f6272a01bc9db01b226b2012c0ed036e137a000c037004a000407e86490c22191c85b905701b609b43608131079100de2ac8000804b00042ac80010c9242dc06d817280172354033400180160004222802480030f040004025800200e41c1805b04e600941ae8c61001613ac63b81970776014c2eb8cc304ea055407283e308ae17ec25786d919720f340e9833b006e323416584d11905009607e86471bae17a401294128073000401c8065186900e607e8c3b04e600e400084570272312c2eb8c4d04ea017400583d90bf6016c26784eb095e30dc36c80e902a6065c62183cd069d016e20180008073000413980fd0c8e375c2f48c4506f20dfc6208025187d00060008c470016184402d8c4106ba30fc1b980611889000601c800100b60d7465e405b8862002a000c039001603f400084311941000601c83810002002c2188cd480030e04005803907c6016c24e82730bf6010c2188cdb18f6175c2228cdd18ce09d40a8819700e6133c25786d9199e0f3400040738c22026c7f2403980161274308835d007201cc1c083771fca3314273809b880a3d52039c35d0072002c308841d00c3139c2374039826e0e0c1be8cb68017002c03085fb0bfe113c30882e305ed002e1ae841100c20814039800b04e6026c0f2803918fe03f4639837718f218442ab82150a6e1ea201cc37701fa191c0b880390bce332c10a8233046a324c4ab8c8680730ddc0b885d71eba0664267837700b600e4666827507a6000201cc03901720f4c1e58cd301621bc464a40b98332064c05c827504e232540668c988173066407184cf00b602e20b8c199099e016c07e8ca5193e175c21c8ca718ba0f4c0a8800101fa329ca0882791912325c066c5372495026e308846f013603341e983cb198632e445b859f21b903361028c770136033466185d71981033621c8c6102a2133c0cc80fd193a039402d827501730cac35883d6813708141e286490c22435c1718169052e315a039c00b082209cc0398c690172336421c809a817302e4005407380e6336405cc383019901ce66f80fd1946184403982330aae324429b809b87163322039c20518fa054407e8ca319be175c67082750b8e0d7465f803900e5018604d800b00c20d746548377087232aa030c0610c92184427b865080c31044005809b017250a403040b981fa0ca4308865109e601861ae8061195d01ce0728072813717ec2ff844f0822002c1398cb101fa184462f8c9b1966067c2eb8cb504ea0f4c04d942302e1026e02d80fd1936039419586750172403c32486470da21b5c0e98c81013609fc009438b86ee03361ae8cbe80c30e0c654400b8bf617fc005844f08ae002c20883e90c2203341b4835d187e30f47f282f706224d341c5400b989210443088065188e) (ReplayFast.packedGroup 6 0x28b2091c011134903660088a4c815300444eb406580222f82029c01100462ec45ee80a5024e0844539404982da00da020c2b9015100f693e8d8680230afc0328053008218cc01e830522b600442c3804f0496016c1d184330ec6343402480730c8a1dbc30492ae80933fd44f38e4e8023004401e805300820c1431980490b0a155c18981a8802300f4182858d00221bbc5b54087a0ae43dc0434053802203640294119a29e1434219876f0496003c3ba858702321dc40f78483011104661518d8681b30ae406c410981521dd40078345001e092c0b840d98082143408c81230ede010428681190c5e02a4020850d0c6617c4024862702f60d12057c7d3006d00a62038409015e00da00bc029002e00ac113404180820196008803d060a26c2020c041060a00f2020c2bf00222dac309804115de0c443bd8fd700222d943ec8b668083010424c8113002217c45484041857e0044010858900ca03640448497006e3a3458e88ab183e2ea45eb861708b6102431c877d0e3a1ca438d8ffb1cde44cc084804106a212840b186ab05da142c55340d9857e0194188877b1fae0c1406c878d006e125c0b791e7091d03660088b6a80cb0afc0088c0721861df438e80210b122e54044849700ce0f9c01b40118022019416180d902d2161c188877b1fae1df439487490572092c8f281610dde050c2c6857f071e469401b804f254205ca06cc0d905750196032831105860364112877f16622ccc15d861307390196188877d0e920ac40fd80d9058641c4188877d0e9249dc3bd8fd702d226a415d928100ca2cc2161c0d901cd0ac60b4817300e605cc06c82bb0c260c440739025044a440c28182b085770afc0738225166d0ac60b48b2b05b22cc2112c311017a1df20f6c1d3006d06f6245803682d317c4319898902d212640de82d1162106f64c482bf1536184c54583110efa1d240de855f152a140c964927708320b0a0dec1691312126431982d082d32a2c54781bd151104e60d288650575010e21880431ea502e630f9037132607b496b842b027102de5928b2116ea2bfa03ec26906020622018cbdd17120bec03e401d876e126476882250562073417b835f016e05a408980b90ab6007477e84ed0062029451e821d1a150d7e112826100c10ac624c90a504c20222112c3b709320734127801d06ba13ec0c68ed10062156c7f28e9b060a1372052c22513de2da41b482b1180a008c01b8b69184a2f5424281271e9e029461742d1833e0122158c30b16d108964f78b6915b20d7c602830f06160ac2057c49702de474c41c804f060e2084057884e814b27bc53588a9060a2c6c56c83a90b0e013c12582d1044a2b5405190c7089a0c84052436995b20d7e24c820b0226308460e830b184a16441af8b1b0c361f643ca866d255236da1afc30516d10cf698e8036856330845d383ef184a125c0b7804f183a209c886849d071e0ac2187c58903a50ba6100812e83cf178c1cb80190ab5041e0fe83550a421d3c38282e903fa0d54290874d0f06041c85a81e6820f42d40fe835506ba3c7c1f4835f067a156c2ee85e3020e09b2174c3e906d20c3c1c4835d1e3e226429b82e91e0d0d7e1af81fd06aa14843a6878304060cf41bc855b0bc60d746a28f9706d90de66a68f2506db01c41b6433d867a0fec2a78984867b11b419e435f83fa0d54290874d0f061d3c3828203061e079e0f3807106be155c792836d8c76008a1afc98506be0d74786435f8c7a0cf61ae829686571ab408e430f87d20da48bd8feb07120d0c7868f1f0aae15542f1830f1e0e20c4174c2331df10a5e14b8d4485cf1e1c1a98ba885ab3e247c184731d6d0a5e78c837d1e390a4e6a383751a9504ee09d82931e360dd4790429386f20dfc78c427f88da006418b8f78823f381c20540258ffe047c39883d304ea0092139c45d024e267a11bc1bb006d0006000823684e30004149404580020112127c00106bd09060008764847b0004568411d8002047211ac00111450836000836c8417000457242098002145a102c00125c507e6000900a83cb000421d41e380023eb20e9c001263d07060008cf4837300043c041b7800209020cfc00123f1064e000839882e30004244415b80020b9a0a2c001276104e600092ea826f000419e412580024e4a091c0012465046600092d28227000471c40fd80020822076c00122fd038e0009220819b00048b140b980024482058c001200d02a6000860e8137000430486bc81130004326403d80a6004601e80110ba20e7a008c053002200dc15f80e708be12b4391878520923f4457a40858b42197a029c0110c660afc5778b3d04722a4422f804f00a600dc3be871d07ce2cb202bc04f006d014e8249438802317c4029817303f618cc18581450022427c4f890490efa1b844d082972005014e008814500a60c2c6038fd30efa1c7402b405380220514319801d05ee427c85b90490ef63f5c319835d08de3e1c7448f5500a60fea02bcba912c6015c5eb40258ffe4d94012819905d100460008011093218cc04290c30efa1b8471c809b024202a456e8089181d02a6000812115ca05140448b168137000424c81cd0a72465a044cbbd200502160088145061601cc6118ba90616051458e861707da484c14890cd214901ce00081e28023051418589f100e60514861877d0f06))))) (q (q (q (ReplayFast.packedGroup 6 0x2348ab844708da0c1401ac1cd09320bdc01a408d82420734046915701ea10d482b802326c2381a07ac46d011b455c24080f5093207347b5927305a6023424340f3a4e603cc1fc83f71b0d03ce2408457038211b405240358652022407982610069071e1b4859103dd06ee6d28d971a5106e6745814b1dc106561bf801d0621062638a92d882ef07f4052416f8c6201020b4c4091015009e0788027006d050e23884cc828311c41d34037891a00da09dc491006d04d625880368267131c01b4115898200da085c4c5006d04160b780368207105401b4101892e00da078c40f006d038e071823c81df453c08240e186ce036206bc08b074503268a780fa8177460406c40b786662f5a050c50f0419021632580e080fb13cc1e1405b8c464a9202cc5970ed900561c989f6801f003c2868d950005001e05080028003000418582c3009e000618580070b1200040e98037002a0164073805b0da616d403e8b2b09922d6a03ec409262215ac3908b6d0a3a28a202dc001000e039c2c481d3006e01645ab8b2d22f216d45b24007862e016c101861f0002005402c82530616008418c85c526d611ec2d0808506ba001c549887b0c7a01f4878813a80fb269c31e8573052e0a4c2ca852507063c8a000c00106162622000c3b1000218ac30f80d9047100060898059093614cc18c92810b12005418d804f01ae350405b800106ba01f429992810636350418c80d70226016c2c480150bae03d432f926104da11f417e8433041102e676f863d1ddd016e02d9281017216242f285a90bd60c6c6a0405b80b202e4252805a817302e402c92548173016435680b90616032405d80ef0226162402c92cf01ea34ac0fd9261047609242f3858d01fe01444da865d136103be4e4804e819330b467e81011b5d02ee02c87d680030dc445b8343000102e602c916506164a043eb40ab82620c34720407d8bd2076445e4027898600da00ac30b0b4e005403e85890bce153c0274015802a077c01385890cb20a8403ec0b90585009e32c80150282077c6a082a1058500562d38059002a009c04880bb019245941fe9259006e01f42f2854f0732014c1dd80a506c20fac90b407da2ca01642c4805b86161f5a02cc1c704fe029402981bb210600dc2c6804f07ae340c1bc404f80b20ec406c80590782013c03e805901561624133829f04d63c0406c80fd00b6027c081822d0ac63fcc6da405981b2162403e80ab04ce09ac049829f054e3c040788053014a0454085803711fe03bc04f8133062a45740b0838906da0e4c02c4133806e08b43f4856305e60bfc9b48db51b020cdc047410b821608b42b182ff0366124a085cddd078212cc08541158b1201f405582671e020c6c0e740ab80fa02ac18d8319250218a406c865903ea0f02055c07d01e202ac06c822727de000c052850103f6036430c836d055a0d6428f83c10e8e013c7eb83c90ca902ae06c83c100fa162454f80d903f6014c0528037015605841c4836d01bf102441940ab81b20f0403e80ab0606037c04f8e7081fb0b04333407d80fa095418080ab01b2029407781890242050c1b6821101cd023e1eb82d480fb03641e0807d006e0c040558497011e063203ec0f101b201f423883c480fb01f418080ab01b203f41e0808f84960bf41238301050e023c07880d9068e045424b8577013a027c24781a303720d740d980c507be0f8c1a440fd81b24a741e0407d81b20f0401b824b00a602942818287047603c4055858907960c6c07e83d701860274771807d03f6048490e87470e9e1ce4391926d1faa0df2028c257040e014403e40fd863604ca078c58900c203ba055c1a501560a7c06c80fc815702ac077c0d9078102ae2c480ab050e09142cc80a3026902aea04816901de069406c858903ae4bbc078813904d21d8c0fd823b00a617a405580a482d303bc0d280d901fe075a09ac17722e504cea048589063218a46d640ef8b12065408940d986ba0f5c09980d9003a162415280ef0bd205a434d82690aae1eac4398531026a0f4c43f4169854a16242f4858d0266029411d8fdf15f6014a077c0d924fa0fdc1fc82d3054a162406c801d07f238141fb82f701dd04ce2c480d9003a49f415280cf0e8a0abc1fb83f905120c2406b40878b12021c09940ef9afe4cea06cc0a5004611bc7db83dd01de0f4c0988d0700e203641ab83be81df3edc23783dd00460294152830f06ba00dc1eb8d8500e20bec06c8169121645e40fd80cb00a502de07781ea8023004405b4031802200c2052c011014900e600880388047004401140038022000a202c0111569100e0088bac87cf00443d243d9802240720d6c01103590f5e0088fe487a70044360432580220c92059c01101650f2e0088bfe879300448d743c5802241b21e0c01113710eee008886c873f004440143998022227a1cbc01111890e2e0088b5e871300445a2437f80222de21bec01117110de60088aaa86db004459a436980222ed21afc01117390d460088982868b00444e3431380222792188c01113f50bee0088a6285db004455d42d980222b9a168c011159d0b0e0088a98857f004457442bb802220da158c0111821089e0088b7a844b004461841ef80222ee20d4c011182905ee0088be482e70044542417180222c920b6c01113f905a60088a3c82c7004450841438022) (ReplayFast.packedGroup 6 0x341898053001a05b400181fb014a0fc49e04003810a0c2404280d9001a0c44042808b0006014c00680a506a23b94388839d060a186c091400381b20034182824b214204bc14882a30642032412980030aa61eaca0f805903fd022e006816c810b00341e04081820a00da03ec0d9006901de1aa8fb280d33af47e784731f95019672280ad1aea07940ab81170699013e7458f9902aa054c6ba90ad1dc101360d38142806b009c4cb4031887a10ac03c4027801a0b0c00ac015014a003401382d9060a058c1bc8173011a0bdc01a8203080a0adc1ca90a51bbe046c14883b3256d009e00a8499039a003415d819f014a157c22b804c802b0034168801507d60de200ac00d06f2003400a82bf004e0bb41689223093e0d4c9064027801a008405282ed06f20d640078101033e02cc082830502e603c4013803702760afc24e838f076a3ba438740238386303200ac00d00230c2c161400f858600360068317001a0c2c011801506360c64007855d000200440828101026600ac0c6818f1ec20be47e2836d238e0202015c08b0a75008e00684b9002b003400a8061046e0c6c18c830b014a003c2ae83a10c52197c2c681d905f2008c0e58d2d00fa16dc1f2800306da0fcc3ac871100560d2c99e402b90c6027c2b7825b041d008e006830b05f2008c00a86290cbe126403084f907b60f5c1ae80db010a1374a1a4015801a0c2c007855d000200440828101006e02bc02481030122068c1d292ef03d10046052836d07260dfc1c580e708120d643ad87130e221c7c3e082c70355003e006800100a6161c2d682e9062e092c10080770aa61d8c18582f300263d6c6fb827703c244ec87b8d7a801b003c006820b00a50036006800f020a01cc00a80650812004200ac00f003a0294281800d020a05840b48591002a0e4c97d8388802b003c00e836c80230294281800d020a0584007801d00e604540fb836c801b003c006802b003a06cc9c280110c1a0c0c429824701350046007800d0056029424c801d0fde014c2818073093a004400a80fd0476013c01187590eaa1c7c3ca80310bde102432a817a806300c409381ab06d900ae0d9801d270a126404f81bf03d2426c40a802b039613a427588531bba0f8c03c4015801e01cc24c801d001a1fbc0d986a1093a00449c280a5034601a4429831f0c0e182c1458e95002a014a034c0530a060ae4120830300060c9411d804f20d21d641f38711267900ae15c82fd0ac60992006c00f003a00341c4800f003a02941ac836c801b003c0088073014a003415c830323ca08ec02985032072013a006c00f003a01a40e5802b00224e1442987e905f2182c17e800d155205041ae82d480d300ac007801d270a12640f4818d031604841eb80691f8a1d82034c093001e004403980a50572035c18180530476140c02787590eba1c7c38b8fd515e20df2027c56724da071a015c011001e007424c80d101a6071418a81af1b6200ac45a82f9112e023a015c00f093207a4008801d270a01cc016802b0142170c1eb835d0aa215040a08cf08023003c24c801101e200da008c00f0932013c0c681cb0021013e0078499003a4e1404f804f013a0042027c049006e040c0d14011801e007424c87ef026a2f6c0278226801f003c08081050352003c08080890022003c080810500d2013c12d82fd031a4dc40d280a7015e4bbc88740a780a60e3c4fb80030c5e08146e7404f80a6040408283030c1a181c30582b9027600dc1c790dd021620a44fb828b0a9a000a008c057001f003c00880a7155a4794048860b009e09741bf40a7809e014c00880690562029c0b8830506fd029e1b48393093e0294281861b021217dc956872f0f2e4e2a008c069001e029405380530b2200441af83930b561d64388871f07b2019c3e082c71fa900460298591014a140c24f8b7506fa1024008823b20d1004624f85c706060ad415c924d0c360042053c5c7001e161c55691e5018e182c15c877525be097445a828f10520cfc09e9372801f029c17d806902c2013c0538177056202941af83d900ce41ac29080df0f221d1c0298727245a003a053c04f02c201a405280a701de014c2818053093e004430d82b702122dd48e887910e52489c1be410986d20e4c8bb840900c903be02780a700d2127c0b380ef06da04242b1840081df02941d480ef03f6000c2c790a90f2206b49c740a7814e0c14034804f06fe0fbc0ef80e682130dfc11a8b7500a5029e027816100d20ae424f837d244e1cbc3cb84030c5e029c029850d0211029e0e3865680d3065411380690202029c0d4c3071042031607880c5006d01a60f781d7014a01a4029817b07ce102496c87130e221c7c9d987c080d301a40778226814f01a40b38105014e092c286858701921dd42c0809d116a10cc09740a7820a05840f780a5014e014a0b4c1ef02f60f9c0b440a782f63ed4053406983de000c0528195044a075c0d4832507ce01a20d4c0a503de000c28081a9072e08940eb81eb0ed21d241f3851883d7092c07e85870b961cc42c68291014615020cac0d9044d04560ca8591044d0056001836d002a089a085c30303660aca062c10b022a03120efc273004507661f0814083af08941f781a883a711841a98428839f3a7c1ad40f599fe0ddc72140f38b120382046c08d076e0f4a046c12101e6)) (q (ReplayFast.packedGroup 6 0x6941b881e31ea5010e0018043000a0064236805f024e002c03283f1016a4b741ab88c9007246d4063406580060014021805f003211b4005812708ae019403492dd03fa4e3c464873d0f6e4cea034c0030066016a032c00500be049c1a988ce80bf00140988033003633fc038830504a62364009401ba5f242d487690231c823914061801b06e60dc47214043800a010c0ff896f000a04c4186933b0b12021c152940901c233fc0d28b07202e078c09c8e45236a0e040554043800a0c3409880330b8e1554724403987ea00ce00180050262264c01c81ff065e00ca01cc0050086017c01c80a912ed00e6021803900be0014098806506ae0d74720406580064a4c033405f808600144be4043808607f402f81fd0006001494989e080bf07ec185800507e2017c3a0866d1322173c2e587df0522164406589ea80bf000c1f883050032115c26f81b506520c24185800513221fec3ef89a105460a7407d89ea8087017c001804325320c2c00281311c3e080c8da90b7001a33fc29880712742392c7cf895c80bf000c0218305000a006422b805f0e9e1d4439186e720060b242fb842280bf000c02180050032115c772800f0a420d540988e1f040604645c24043800a0234005804300060fc40468121060a264c002801925ba02a49e089d30a1a0cbc46883fb00c9010e185800513e202a44ec4039811a00144bd4033800a237405a807119fd00161858003000a07240e181b50032115c06280b3016e010c1f891ef093e1cf439f874100721c1c38e87010cda43ac019805f04e6073a02fc003000a070c0e480c5003202cc05b8043093e115c01c81b523de1cf4383871d0e7e1c043a0866d07e243ac019873b1fae0c1402f8355208a2c12019c00307e2006422b8ffb00d20e1c02f8731077a1d6c0728033012a1bd413e405f953a2e0c0648b848087000c06280b7000a073400c80b3060a010c22b8067019a3fec02f87250e3a3cc41f686e700122be48018aa10c3607ec74983a91731033600281cd1ea9017e0018005039a019c06280b7003202cc0e4804308ae3fec390866d21d6017c3e6890112a6113402d405f800a073402f80cc816f031400281cd00be02dc033902712b24154066c0091f0a087472240b78006001400c80b3018a06d422b83f109be1cf43a087070e3a19b40668b8b110a2af40f58bdf25b20d5405b40cda35a023c49a4081893a127c0808080818b000c02180c517c60c14584861b000a07345c380670032115c1f5852d016707240e680b2818b000c00281cd003207240da804308ae033405980c5173625541a9800902be01c40ff40cd800600140e6932b00be010c00c845718260b9c1e38bb707d60ce410e8f84818b000c00c845723de266439e81270e3a023c49840b38202041418380c4814b0fac904405f800a073402183fa800b010c194800522da30041fd8005065245b46008329000a45b487b804300be07fc0088d751dc237d401982511d16000c00c835d01a5017e0018329000a43dc00c8457014a35d4038932b06ba073c810403f80be218c01f806f07023b747c18e871f1a3e241e6819704f613541a7403f9a6235bc6738d19156e00fc0cb8692814b000c194800522da43dc021801926fe3cc41ae810100e23d4c21884390736381c585816b23fd00161ae800301660074995801906520cbc02183fb05023d4c2188439019a3f14915866f027e00140ff840b00220292002c01300be0fec07c83351e620bd4038827b1a62001407540b386520a040218fd90652010c7b1800306ba3d4c00c846d086202cc10a81cf00e2034455b841a81af0dc47a940cd80060fec00c80cd1c0e034e21c8f52819b0fec79881cf1f090116001801908ae07c2021c003132600641ae80d3019a035c2ac81c30392010c99580d1040610cc439804508260a9405d8603059a49ec0f68f53050e36bc5858f5d05a903461ae80d081af0d7499d8329040643bc068cf0d1eba350a066c00301a60d74000801903f603440b280d9065249a487782810552036c06f80d7093e106c24c80cd18c5037e2188c4f1ea5036e00180d9065243bc0fd80d106ba00640f681010bc23f6c27c84311ea50366001800101a607ec068816506ba264c00c81cd0ab2010c995841b01ae127c07881ed020206f42ee88b71ea5035e1ae8f891eba35e2069c35d039e102c0638f0d025a03462c4933b026e19f2063c003132642dc101905b1ade0a9499b40b384063c3476e8f850c0a3e22054c00307e2006422b835723e61cf421f40a78006006423680210b1219f415e824700a1029600184a91ba218f46ce81511d55028624f80f080fb01c46ce406989b212d41c6403987e21ff201ac0030c46127424f8455020222dc0de4027a82a3f0a00ac1bb19e20e04034401187e23ee2007cbaf2579001e0ba81d48007000c01383d2800700440078035060a009c091807d073e0054001816d00720a8c1a8844d000d00e601a801500fa000c2c3802702da092c01c800f060a048c30d80cb03f6384203ec07d001e023401380a902460d4415b8345029e029203ec305001d0056007807d001e0054188400f801e0f0204fc1b30285026e1ac809187264b648ef85aa810b0624390401180220c2c042408f86a6022e22c8ffa80b3350c739814d1c3d014e16a83811615003607a8e408007) (ReplayFast.packedGroup 6 0x42dc87690ef15360014695943f1375008e1f891908043000c22b82430c7a02e469c83771db9007e0028a2e803b00145b04019800a0bc2005c9b7000b000c002801f0262007400c863d004200a401180cf0e8a42d41528039007a38d496e840d0006007400280210052008c15280190c7a033c85a80390e8a00f41ae800b1b123d347bb807100da0a6a014c0030042001400f8131003a002c00c863d0052033c3a290b5054a00e41ae803d1c6a4b74094812706ae3d347bb829b1b1100a6001801f0016001400e801905de115c46e89a313da00960fe835705ad008e00f800b13a9008600180050406007c09880190c7a0084a1b8e268043109400fc0030032001431e936d0006007c0028029003218f40108321159100860148023004a008200fc0050052008c012801f064e0aa493480210b46361a00fc003003e00140148023004a006431e91150041007e00180050052008c0128203003a006431e82ef216a176c77e93cd003e0082012c003000a006431e80cf216a00e42ce88730646419c35d4023800600a40008025000a0bbc00c863d0046019c48787c31276251430d88fd022601743a28101127e163424f83b88047000c0148025003a006422b80231206157c2c2804503d9008e0018029000a006431e9281019e1d1415283db00ba010c01183090056029a021c0030032001431e86ad019d00f6001800505de0a3201cc003054a0064002863d019e42d400e82ef13f21a6a014c025001600e44aa802912bd00e60018025003a002c00282ef00722c240938211163100e6012801d00160adc01c80670012053c6014039803a0adc012800b0072049c0a78ad701320fec038835307d60d746c14039804a002c5e9802980060064002863d07f60d541f581f2804b000c005801908ae00945c3893100521f7411f8ba48053000c005800505de2bf44988b87024e007439286e7200607f45d2402580060094002892b00720484177890d000224d430d82b7124e24b43df80190c7a115c47d805d008600a4067892f093e0fa428191dc8073000c00e800501ee249c177890d0032115c80186e50e4601a2012c025007204040cf80208073000c01c801d0222006422b8a9d024e2ff481f4039800600141778a7c804b000c0008019000a18f40678745017616241f483db0b1a040401c802503f6385401e403980060014177801908ae019c57b8b8b0c36127c993402580060014177801908ae049c81f87250dce400c57c899f16010076001800b0032001431e8457081607fc000801d007228c451f812700ca28d450180cf004a02ea01cc975003b000c002800b03fe006431e801d00be00e403b896f0e8a162415282af0b1a08ec0438dbb18e1021e4be80778006019402f8039000a102c00e8127001607fc00080190c7a115c03b80cf0e8a02ec1f4858d02020e4c04d847514ba127c536407780ca017c01040658006002c0ff801908ae03cc4b781c11415017e00581ff0b0a017c03080e112dd017e00581ff00ca017c4b740658006001400581ff0b0a102c00e812700020064177845703da40fc39286e700ca282403b81652006286a03bc0030032115c205801d024e0fac4cf4065801607fc02fd28100b900e6001801d000a102c093800b03fe000400c863d08ae29d4533897f141a070408980cf14be00960d88100803b28140018005001607fc00e8a49148a006431e80cf0e8a16241f4858d12ee07b410a8090803b281400581ff101e0172005c003003a002c02f80670b8e001400c863d004a249c5c081fd07e20fec03e90b71e51009600180250016017c03383ef0b8e0064002863d07f60d7403b40258006002c02f806707de00742e38005003218f449d83fb1566273c04c807c803b017c043400b804a000c00e81270816023400c84570016233c3d192dd06b241ac39e876906c5009601c801d011a049c4a8892d07de00940908043012a01944ae409580061f5400c84570b0e092c1858ad512c6113424f87fd12b5010e02181ec80cb2dd418589628087192c00281050646062a01cc01d024e3a7c001801d024e102c0fe80250032115c290874f0e4600a421040258006001400e8127011a171c00c863d040604b448088fb07de0fec794401d800600e4012801d00ca006422b8095132a010c043c0030b8e001400c863d07f60d7400882151f65010e001801d0e421d3400c8457001e171c1fd8dc500850096001801908ae019401c8095132a1c843a6800505de009415b8971001e2682012c0030032115c0328039012a265438e873d0e4219b42e3846d07f6021c3f38975004a25ea04ac5f30bee00a400185c70032115c23683fb010e25f439b8974810f000c00c8457257a010c1f889e080cb000c00c845700be0194034c1cf08510196001840b0032115c390871d0e9a19b439e800f12a224b43e7836280bf0edc001403980060064002863d26da171c01c805f14120fec55083ed0085017e01c800307e2171c00c845707f6010c4028a0303a61c8438e866d0e7a0092021c003000a006431e807d00f6399201cc0030b8e0064002863d12020fc41fd88fb1cca0d4c019cfc5112e3eca002c039008600140988033003633fc02f807112ed017e0218033081624f418282ab121d00e60018005061a010c046803300b6263499d8589010e00e480b91b50866))) (q (q (ReplayFast.packedGroup 6 0xd74010408786ba0e42029c1190093069408e4041821601240204051840601440514049801e1b54921854a8087042c016c2b9036d003e08c800f008604540169255029100b6021802d0212021c2f1800f02322c8c0bd8145022a04f421a843900020434439902b1e0a0034010840b003e0c340ab800924a60122021c119001e10e40078b231f4100b60078119005a10e47d08119022a0fea016cb23001d008e1f883eb01b500460808112801f008c01580290022003c0bd802581ce0fb403640238052003c0bd83fa8023003c014802302f6004404a4023808a003c014802302f6004405d4023801e05ec08c8457004607fc01280d08047003c0bd802900230fc4061400f8046003c0148011005a00fe01f8038806b028401a403f82260d7410a8d6f007e3afc0c3934b0b7637c201fce871ade0a64720402d8052008c008802d0026014c101843310e616248a6803f008640247a94043800200a43569255019900fe8a6916d007e178c021403f823200ac7a988b708624bd41b8812f23fe381c01f405386ba00a40078023002200b4782941f0bc600ac2ec85df02c600047a9815d023210c445b8371068602bc2bd81251a82059c029402d845608a406a86ad005a0d9406b401187f600ac1378111023600441f884cb172d046e0ff8bab04262bf2088c3eb07da098c0ff402380b6000409990ec801f008c08c845700ba034c022835708521c843a6800e812f049c54e407f8026025c03f8525261503762778f6680230044061c3fb0055011e1f88459128100ee01d804701860372087c4611e39030e1bb817e808f0dd41c18d66807735948c98f6e8067040c0884031804e007c205803d0011009e023821d006600ac046804700f61f940158019006602340138047085a10e405f859d1e5200ec01840bf85ba064a018c40b042a011c0158019059600c403d8d831d2e054477380070a5e3ae2019c047043a012c023802b00f605c401380310222087403c85370b3a02fa013c031005605c4023807b004e044401980790b3a00dc91580d5027e012c05fc19f039e02fa025c197081500ce10e8046804f00ac02380270066225c0158047004e01ec0468431006610b41b880d502b6030c45b8131015e0054087804b02fa0c048ff80891e52046c01d8265007100ce1a1834102de0062013c02b011a01ec0134031822a00c2013c027006500c60238175022e00c4205821d032f011410a84611f5d05d603d821d00f204c47e28499268e13d2018c1030222148c015807b0b3a087403c81ab0a6214dc3258dcd02d213d40cb80311b3e355400c813103f209ec0d482cb02ea0b7c693821f034d06ae030813082d3360c7a380bf046605a47b841a983b607748ce8d48834f347c1c18ea6832f0e0c70681968347068c02240bf9b0602fc7a341a386ae0d4c06c419f80e212fc6cc419780563ca40468f26800709fc0014005800a11ea0cac2850005037606e8002831b001492e417f82fe000a0c5c0051c250626002899a82f7264c0014177800a08620b9c005075905c60028ba282db001414a4169800a097a0b2c00513cd058e00289d080b7016c001415fa652000a0aec0050fd1056600287d682ab00145494153800a288a0a7c00503a1052e0028e8e82874084001413d800a50a209dc00527a504d69b6800282670014411412f800a4bba094c0051d39048e0028e4c823b0014857411b800a0b3a08cc6430005045e81b8002822b11b400141118c7e000a085c6250005042631180028207188400140fd800a2cda07dc005142903e600289ae81ef00145ac40f5800a2d92079c005136503c600289ba81df001451240eb800a1ee2073c005165503960028b3081c300144d440df800a2cba06dc005166503660028b2c81a700144d840d1800a2d9a067c00516ad0336002831e819300140ea40c7800a244a062c0051235030600288cc8177001449040b9800a246205bc005123d02ce0028924815b00145ad40ab800a28a2054c0051369029e002891c813f00145b1409b800a2dba04cc54f000502560028af281230014513408d8c7a000a043c641000501f600288f880ef001454b4075800a2a22036c00516b901a60028b6a80cf00145bb4065800a2dca02fc005143901760028972808f0d740018e65067239441c183751a0a396403a8e3100ba38ec10a822f1c46011c0018e65067239441c190231a0901760018e511cca0ce41c190ef1a09013e0028a90808b0014073403d899e193c24f809f000a398c754814b029a3bcc8008d9a800f0014003403b9eae08c41178d9d0e323dfa01cc005140100ae1ae8f850056073a01bcfc506e100ae002800300723b8401d802b015a013c75f8d7500e24a4c2728fc525de00f4021821d1ea610c421683710a623e6c01b92d5093e007a021d32b000500f6001929300ce00ac01d80ad1aea01c410e8f8506ae297201dc003252600ec25f8f98807700ac21c835d263100e60158d7502ba055c6e88f991c8a086c069402b8006415c6fa85591dc201ec97c90b721da43bc7228f851e2203047b48159037200ec7cc8b23087210d434182cb0c4a3e3c7cd842f0dee1afc19683cf06d62e7c291811d002500a6949800280470014761401d803e007401183fb0052000c002802b0c7a35d403889248057001403e89248053001482b855900f6) (ReplayFast.packedGroup 6 0x360008009001a065400c800d032a011407e80e1018e09cc0088158803305640228357001a065400c801108b202a4060801b00b900660228459011e1c8438a92d9003a019a006c0450026019407980a704e600440aa4003808a003c036800d003d0006022801900d2000c00080cf001e034422c83f107f6068c1ae814280330064062401f87f611640a140198026027c02281270032003c002801508c201c401181a306ba01ec6c2401981b2013c009809f032a03d40228461024e034c2c4804500220e4c7a78061019d004e00f8021008a00940098317018a01a406c801901a2004403980cf07d609ca00bc5c7002d009600f80d28047068c1ae8e57000a394a010c04f003f0114004801f0042049c059401f8042049c03e80230042007c0fe8619024e0b14234882d016e102402b40238296008600f81fd13d21d3c3a887230dce0b242fb8282803f102c23081270a021cdc02f4015800a045c00a401d893e483200dc35700e24acc96440198b8e148c00bc555001d005601c8013062e007c20581ff002a07ec022805f024e074c1f68721004e19b40b980cb21d602aa00ac01b0072005400f831701f5005600a81ff001e00140a983f107f60d740254015801e01741058015000e102c24c8005049e01141ae8215021d005604880ef08d202aa007c00f002e005400480450166031406380bd0ed201f400c81350171006607583ef223e07ac05b4017801e02ea00ac0c1001f003c0938044801f04d400683fb004d0036011802480130c5c0094005811a0012003c0050012001c2ac8099011a0d7403c85370346005400b800f001a35941c28f70802f3d1c1c28d50801f00140d18007011a1564004835d00f2026400780171b06362c2e481ff045e35141b78005000e0d742ac81a30b3a34040048d83002a023403c8099005200140468019016a0b6c24c80e30755006e00282cb0031005e00a8009070a08cc0418026802b00140d18007011a1564004835d00f214dc04c800f1b0a3d2400a801b04663dca00ac007013200360c6816510c9002600280070132023407f92290ab2079c1ae803b034644241ea83fb063a0fa40048045000a00640018099011a003400a801708c201f4059820b01760bac05b4017800a361411982e11e91005600280190596102c2308fa31f563eec17085791e910036002800301320234027820b002a0034536840b14ce11842c88fba801b0034062401583fe257c006c07108c23612004c0070132053c8844007806601240028019000a00b40038009031648fc064820302f204bc15c830305c2018c0104009801200140038203005a062c91f80c90042415c856813b0342063a004c00505c2004a003c005006600b4064812f0316115c08181b500320c5c15c80090242060c00390ad004e08d40898089060605b42e082e1047609642a28efd0c1213fc00f81ff20c216442b3875d02a61d0c04084da8013001401680c900320ae418b8123025e062c004864b020205e400b91e5060604e40a080630866453400a4009800a00cc01680c900320ae401a8317024604bc0c58103046a044c0448129031217040b081a102d60414110813b002e050401b80ed005e10b40b780bf09fe00c477e8055000a00641718efd03f638d418b8457005600740068009042e482401e4031800a00640948105062e10e47de8030806f001400c83170446151c1728510806b06040bb81850251003671a8cf3001a05a47fd8ea10e420ebc3a6851f285900b608a803280570d740e78f311f6500a625f804712a9008677e803880370d740ff82151d49003e298831d001d005e097804c80270064002400f800a01e4046812a800b001418b800e800b00a4002400d824e073a002c00502f60fec007815f0056005c002801302f63cc47de8071001a33fa00bc0050026003c10e8f530a5600d2009c00502f64be485a807b00563cc400681a31c81003600483fb0056049c052400580b60464007801706ba003c0af800d0232042c00290b70826080c4e08d711ade3d4c2eb85e300a635f46b1803f1a620f440748275086a10bc6bc82710332492c19880130dfa5102002c35d001a001400d812d1a863c3c78690b506e600aa00dc3dd039e35ba002c35d001e057c006801b1ade3d4c6a182150bba178c782924b04ce001200dc3dd216a00ac03d801b00120fac04b4017887210b4021400d801a0464007810b002e10b421c802c802f01ac7d0400d87f6003c006801700d60464085815f0bba175c2f18021027a10e42178037040610cc92d80b1005e1dc4925805100fe03ca01bc119085e01ac007810b06563c12010c00f02be178c2eb803700a6008401fc00f092a0102010c06f00e201ac00782cb0232066c7828db92496067413c80dd07a20cec010836526a100de0078495006b0464216816e801b01ac08c800f001a10e4218803722f63f1401f815f0816017400f84330bba178c7038e47006a016409b826d083500fe0068119006e45ec7e2843900d645f408f40378232003421c802b0702021c743803f1e624d2c0a6812f006e390201fc00d023210e4035803f00b9021e08c800d08723fa409780a108150036035800f010e0ddc1bd802b081602540a8815706ba3a1c7c5800d028e47fc9318f0d07f617742f1826d00090286035821d1c0d0256029806b0232)) (q (ReplayFast.packedGroup 3 0x171c007801503fa14843a7871707da0ed41c7906b0ed2172c2c687c90422048439180070112002c54092d9020203c2005c04501520cf4030808b0159001600b8003800201140098003001a003c04d80db000a005400382110016048424c84fd1ed606441ff809d00ed00360228013001a115c2308117014d003600081c1001a026409a400d802603ca001c35d000201141ab8013000600341f4801908b20fac06f819501ca03840ac80450022017c0fe879a803301141ab801301ee039c04c8195015a05642c480f90bca00442c68d02801b000402283570026003407b80e7022e065422b80ad02b203e400880851ff5) (q (ReplayFast.packedGroup 2 0xfb40838f1a800f000400185c7001e01141ab8005002a07f4290874f0e46001c004913d072900260228127018d001e0008003008a00241ab85c7001e001400a81fd0a421d3c38b83ed076a0e3c1268093042204848358769000e172c2c687c90016192c0c880a9150203c2005c0050002000c022800906ae) (ReplayFast.packedGroup 0 0x2011400185c7001e0d5c1ae8005002a07f4003820300ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30765 : (runProg 6 (evenMask 217) (s30765,get4 s30765 0) p30765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h52 h64 h76 h84 h90 h93 h95 h100 h102 h106 h107 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30765 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4115 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2080 u102 102),(R Z5839 u114 114),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2953 121),Z7039,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z194,(R Z4583 u106 106),Z194,Z194⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5214 u22 22),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2325,(R Z6362 u28 28),Z2325,Z2325⟩,⟨Z3373,Z7240,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4777 u22 22) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R Z5463 u102 102),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u57 Z2509 57),Z6740,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3654,Z7504,Z3654,Z3654⟩⟩,⟨⟨Z689,(R (R Z4918 u14 14) u84 84),Z689,Z689⟩,⟨(R u36 Z1831 36),(R (R (R Z5711 u102 102) u106 106) u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2770 u125 125),Z6857,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3861,(R Z7741 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4211 u22 22) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5119 u32 32) u84 84),Z958,Z958⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5860 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7087,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,Z4671,Z294,Z294⟩,⟨Z1217,(R (R Z5261 u22 22) u102 102),Z1217,Z1217⟩,⟨Z2405,Z6518,Z2405,Z2405⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨Z440,(R (R Z4835 u32 32) u76 76),Z440,Z440⟩,⟨(R u95 Z1637 95),Z5504,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6760,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3712,Z7547,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4960 u14 14) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1914,(R (R Z5738 u102 102) u114 114),Z1914,Z1914⟩,⟨Z2853,(R Z6879 u52 52),Z2853,Z2853⟩,⟨Z3947,Z7798,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1048 u22 22) u29 29),(R (R Z5149 u84 84) u106 106),(R (R Z1048 u22 22) u29 29),(R (R Z1048 u22 22) u29 29)⟩,⟨(R u107 Z2230 107),Z6002,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3119 u128 128),(R Z7129 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4723,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5286 u22 22) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2438 107),(R Z6622 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z7400,Z3503,Z3503⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4865 u76 76) u106 106),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1700 65),(R (R Z5613 u32 32) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6794,Z2659,Z2659⟩,⟨Z3761,(R (R Z7595 u28 28) u52 52),Z3761,Z3761⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5007 u14 14) u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u7 Z1981 7),(R Z5766 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2875,Z6898,Z2875,Z2875⟩,⟨(R (R Z4010 u76 76) u106 106),Z7823,(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4523 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5175 u84 84),Z1118,Z1118⟩,⟨(R u36 Z2257 36),Z6202,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3317,Z7163,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4750 u14 14) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 Z1372 95),(R Z5306 u22 22),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2481,Z6706,Z2481,Z2481⟩,⟨Z3564,(R Z7448 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z599,(R (R Z4892 u76 76) u114 114),Z599,Z599⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5637 u32 32),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2735,(R Z6827 u52 52),Z2735,Z2735⟩,⟨Z3823,Z7668,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5036 u14 14) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),(R Z5786 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2920,Z6951,Z2920,Z2920⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4139 u32 32) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5066 u22 22) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u57 Z2089 57),Z5844,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z7045,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4627 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3380,(R Z7250 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4782 u22 22) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R Z5470 u106 106),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u57 Z2518 57),Z6745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7518,Z3663,Z3663⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u36 Z1841 36) u52 52),(R (R Z5715 u102 102) u106 106),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u126 Z2813 126),(R Z6861 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,(R Z7745 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4227 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z5123 u32 32) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7096,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4688 u114 114),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1228,(R (R Z5265 u22 22) u102 102),Z1228,Z1228⟩,⟨(R Z2423 u43 43),(R Z6538 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z7284,Z3443,Z3443⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4851 u76 76) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5600 u32 32) u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2640,(R Z6777 u52 52),Z2640,Z2640⟩,⟨Z3735,(R Z7559 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4980 u14 14) u32 32) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1922 u102 102),(R (R Z5742 u102 102) u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6885,Z2859,Z2859⟩,⟨(R (R Z3976 u14 14) u76 76),Z7803,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4432 u32 32) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,(R (R Z5153 u84 84) u106 106),Z1056,Z1056⟩,⟨(R u107 Z2235 107),Z6018,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3205 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5292 u22 22) u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2443,Z6642,Z2443,Z2443⟩,⟨Z3509,(R Z7413 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4877 u76 76) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1706,(R Z5625 u32 32),Z1706,Z1706⟩,⟨Z2663,Z6801,Z2663,Z2663⟩,⟨Z3776,Z7608,Z3776,Z3776⟩⟩,⟨⟨Z798,(R (R Z5011 u14 14) u102 102),Z798,Z798⟩,⟨(R u7 Z1990 7),(R Z5770 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,Z6904,Z2888,Z2888⟩,⟨(R Z4022 u76 76),Z7829,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4539 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5180 u84 84) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2261,Z6222,Z2261,Z2261⟩,⟨Z3326,Z7195,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1377,(R Z5312 u22 22),Z1377,Z1377⟩,⟨Z2487,Z6723,Z2487,Z2487⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩,⟨⟨Z629,(R Z4901 u76 76),Z629,Z629⟩,⟨Z1765,(R (R Z5641 u32 32) u114 114),Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),Z6834,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3827,(R Z7692 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5042 u14 14) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,Z5819,Z2030,Z2030⟩,⟨(R Z2928 u128 128),Z6976,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4055 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4162 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5071 u22 22) u84 84),Z922,Z922⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5850,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4643,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R (R Z5241 u22 22) u32 32) u114 114),Z1182,Z1182⟩,⟨(R Z2346 u125 125),Z6438,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,(R Z7256 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R Z4811 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1586 95),Z5490,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u121 Z2548 121),Z6750,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R Z7526 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4931 u14 14) u22 22) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1877,(R Z5728 u102 102),Z1877,Z1877⟩,⟨Z2827,(R Z6867 u52 52),Z2827,Z2827⟩,⟨Z3882,(R Z7750 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,(R Z4243 u22 22),Z35,Z35⟩,⟨Z973,(R (R (R Z5138 u84 84) u102 102) u106 106),Z973,Z973⟩,⟨(R u107 Z2220 107),Z5872,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7102,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4695,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1233 u84 84),(R (R Z5270 u22 22) u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2429,(R Z6558 u28 28),Z2429,Z2429⟩,⟨Z3469,Z7337,Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4856 u76 76) u102 102),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1672 1),(R (R Z5604 u32 32) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z6783 u28 28),Z2645,Z2645⟩,⟨Z3750,Z7584,Z3750,Z3750⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,(R Z5748 u102 102),Z1931,Z1931⟩,⟨Z2864,Z6889,Z2864,Z2864⟩,⟨(R (R Z3983 u22 22) u76 76),Z7809,(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4447 u32 32) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R Z5165 u84 84),Z1072,Z1072⟩,⟨(R u107 Z2239 107),Z6038,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7147,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4741 u14 14) u76 76) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5297 u22 22),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2459,(R Z6666 u52 52),Z2459,Z2459⟩,⟨Z3519,Z7426,Z3519,Z3519⟩⟩,⟨⟨Z551,(R (R Z4883 u76 76) u114 114),Z551,Z551⟩,⟨Z1717,(R Z5629 u32 32),Z1717,Z1717⟩,⟨(R (R Z2713 u100 100) u114 114),Z6810,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3783,Z7614,Z3783,Z3783⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5016 u14 14) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1996 7),(R (R Z5775 u106 106) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2905,Z6911,Z2905,Z2905⟩,(R (R Z4026 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4559 u106 106),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u7 Z1132 7),(R Z5187 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨Z3339,Z7203,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4764 u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5439 u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2495,Z6727,Z2495,Z2495⟩,⟨Z3613,(R Z7472 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4906 u14 14) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1814 u100 100),(R Z5645 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,(R Z6841 u28 28),Z2755,Z2755⟩,⟨Z3833,Z7707,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5046 u14 14) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z2047 36),(R Z5825 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4083 u14 14) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4177 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5099 u84 84),Z940,Z940⟩,⟨Z2138,(R Z5856 u114 114),Z2138,Z2138⟩,⟨(R u57 Z3029 57),(R Z7080 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z284,Z4659,Z284,Z284⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5245 u22 22) u32 32),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u126 Z2390 126),Z6490,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7268,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4831 u32 32) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5496 u114 114),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6754 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,Z7539,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4936 u14 14) u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1897,(R Z5734 u102 102),Z1897,Z1897⟩,⟨Z2833,Z6874,Z2833,Z2833⟩,⟨Z3886,(R Z7759 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4250 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5144 u84 84) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u107 Z2224 107),Z5978,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7121,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4704,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5274 u22 22) u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2433 107),Z6606,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3477,Z7372,Z3477,Z3477⟩⟩,⟨⟨Z493,(R (R Z4861 u76 76) u106 106),Z493,Z493⟩,⟨(R u65 Z1692 65),(R (R Z5609 u32 32) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6789,Z2651,Z2651⟩,⟨Z3757,(R Z7591 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4989 u14 14) u32 32),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5752 u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2869,Z6894,Z2869,Z2869⟩,⟨(R (R Z4000 u32 32) u76 76),(R Z7813 u52 52),(R (R Z4000 u32 32) u76 76),(R (R Z4000 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4463 u32 32),Z88,Z88⟩,⟨Z1109,(R Z5170 u84 84),Z1109,Z1109⟩,⟨(R u36 Z2253 36),Z6142,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u95 Z3255 95),Z7153,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z334,(R (R Z4746 u14 14) u76 76),Z334,Z334⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5301 u22 22) u114 114),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6690,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3545,Z7439,Z3545,Z3545⟩⟩,⟨⟨Z559,(R Z4888 u76 76),Z559,Z559⟩,⟨Z1729,(R Z5633 u32 32),Z1729,Z1729⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6816 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3805,(R Z7633 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5020 u14 14) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2012 71),(R Z5781 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2911,Z6934,Z2911,Z2911⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4567 u106 106) u114 114),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R Z5191 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6322,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5457 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2504 u128 128),Z6734,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3647,Z7493,Z3647,Z3647⟩⟩,⟨⟨Z682,(R (R Z4913 u14 14) u84 84),Z682,Z682⟩,⟨(R u36 Z1823 36),(R Z5650 u32 32),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2764,(R Z6845 u28 28),Z2764,Z2764⟩,⟨Z3854,Z7713,Z3854,Z3854⟩⟩,⟨⟨Z859,(R Z5053 u14 14),Z859,Z859⟩,⟨Z2076,Z5833,Z2076,Z2076⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7009,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4099 u14 14) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4116 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5062 u22 22) u84 84) u102 102),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z2081 u100 100),(R Z5840 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2955 121),Z7040,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4587 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5215 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2330,Z6370,Z2330,Z2330⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩,⟨⟨Z386,(R (R (R Z4778 u22 22) u76 76) u114 114),Z386,Z386⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5466 u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7508,Z3656,Z3656⟩⟩,⟨⟨Z691,(R (R Z4919 u14 14) u84 84),Z691,Z691⟩,⟨(R u36 Z1833 36),(R (R Z5712 u102 102) u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2771 u125 125),Z6858,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3862,(R Z7742 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4214 u22 22) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5120 u32 32) u84 84),Z961,Z961⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5861 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7090,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4675 u114 114),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1222,(R (R (R Z5262 u22 22) u102 102) u114 114),Z1222,Z1222⟩,⟨Z2409,Z6522,Z2409,Z2409⟩,⟨Z3428,(R Z7276 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4836 u32 32) u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u95 Z1638 95),Z5505,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2613,(R Z6762 u52 52),Z2613,Z2613⟩,⟨Z3713,Z7548,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z736 71),(R Z4963 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1919 u102 102),(R (R Z5739 u102 102) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2854,Z6880,Z2854,Z2854⟩,⟨(R (R Z3973 u14 14) u76 76),Z7799,(R (R Z3973 u14 14) u76 76),(R (R Z3973 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4363,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u29 29),(R (R Z5150 u84 84) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u107 Z2232 107),Z6006,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3120 u128 128),(R Z7130 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4731,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5288 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u107 Z2439 107),Z6626,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,Z7404,Z3505,Z3505⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4866 u76 76) u106 106),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1701 65),(R (R Z5614 u32 32) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,(R Z6796 u28 28),Z2660,Z2660⟩,⟨Z3762,(R Z7596 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z787,(R (R Z5008 u14 14) u102 102),Z787,Z787⟩,⟨(R u7 Z1984 7),(R Z5767 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2876,(R Z6899 u52 52),Z2876,Z2876⟩,⟨(R (R Z4012 u76 76) u106 106),(R Z7825 u52 52),(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4530 u102 102) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z5176 u84 84),Z1121,Z1121⟩,⟨Z2258,Z6206,Z2258,Z2258⟩,⟨Z3319,Z7164,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 Z1373 95),(R Z5308 u22 22),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2482,(R Z6710 u52 52),Z2482,Z2482⟩,⟨Z3568,(R Z7452 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4893 u76 76) u114 114),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z5638 u32 32) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2738,(R Z6829 u28 28),Z2738,Z2738⟩,⟨Z3824,(R Z7671 u52 52),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z825 1),(R Z5038 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2021 71),(R Z5787 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2923,(R Z6961 u28 28),Z2923,Z2923⟩,(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4147 u84 84) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5067 u22 22) u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2091 57),Z5845,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z7049,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4628 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z5237 u22 22) u32 32) u106 106),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2342 u125 125),(R Z6410 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R Z7252 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4783 u22 22) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R Z5472 u106 106),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u57 Z2525 57),(R Z6746 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3665,(R Z7520 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4926 u14 14) u22 22) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z5716 u102 102) u106 106),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2821 u102 102) u114 114),Z6862,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3875,(R (R Z7746 u28 28) u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4231 u22 22) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5124 u32 32) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z2216 107),Z5868,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3057 121),(R Z7097 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4689 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),(R (R Z5266 u22 22) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2426 u43 43),(R Z6542 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3445,(R Z7285 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4852 u76 76) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,(R (R Z5601 u32 32) u102 102),Z1659,Z1659⟩,⟨Z2642,Z6779,Z2642,Z2642⟩,⟨Z3737,Z7567,Z3737,Z3737⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z4981 u14 14) u32 32) u106 106),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1923,(R Z5744 u102 102),Z1923,Z1923⟩,⟨Z2860,Z6886,Z2860,Z2860⟩,⟨(R (R Z3978 u76 76) u84 84),Z7804,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4439 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1058 93),(R (R Z5154 u84 84) u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u107 Z2236 107),(R Z6022 u52 52),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3207 126),(R Z7136 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4736 u14 14) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R Z5293 u22 22),Z1341,Z1341⟩,⟨(R u107 Z2444 107),(R Z6646 u52 52),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3512,Z7415,Z3512,Z3512⟩⟩,⟨⟨Z547,(R Z4880 u76 76),Z547,Z547⟩,⟨Z1712,(R (R Z5626 u32 32) u114 114),Z1712,Z1712⟩,⟨Z2664,Z6802,Z2664,Z2664⟩,⟨Z3778,Z7609,Z3778,Z3778⟩⟩,⟨⟨Z799,(R (R Z5013 u14 14) u106 106),Z799,Z799⟩,⟨(R u7 Z1992 7),(R Z5771 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6905,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4023 u76 76),(R Z7835 u52 52),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4547 u102 102),Z141,Z141⟩,⟨(R Z1127 u94 94),(R (R Z5181 u84 84) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2262 36),(R Z6226 u52 52),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3328,Z7198,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4760 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1386 95),(R (R Z5433 u32 32) u106 106),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2489,Z6724,Z2489,Z2489⟩,⟨Z3574,(R Z7466 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u93 Z631 93),(R Z4902 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1791 u43 43),(R (R Z5642 u32 32) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6835,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3828,(R Z7693 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5043 u14 14) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z2041 36),Z5821,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2930 u128 128),Z6977,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4164 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5072 u22 22) u84 84),Z926,Z926⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5851,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3019 57),Z7074,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,Z4647,Z247,Z247⟩,⟨Z1201,(R (R Z5242 u22 22) u32 32),Z1201,Z1201⟩,⟨(R Z2347 u125 125),(R Z6442 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4827 u32 32) u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5491,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,(R Z7528 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z705,(R (R Z4932 u14 14) u22 22),Z705,Z705⟩,⟨Z1879,(R Z5730 u102 102),Z1879,Z1879⟩,⟨Z2828,Z6868,Z2828,Z2828⟩,⟨Z3883,(R (R Z7752 u28 28) u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4246 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R Z5140 u84 84) u102 102),Z976,Z976⟩,⟨(R u107 Z2221 107),Z5958,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3071,Z7103,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),Z4699,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5271 u22 22) u106 106) u114 114),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2430,(R (R Z6562 u28 28) u52 52),Z2430,Z2430⟩,⟨Z3470,Z7338,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4857 u76 76) u102 102),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1674 1),(R (R Z5605 u32 32) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,Z6785,Z2646,Z2646⟩,⟨Z3752,(R Z7586 u52 52),Z3752,Z3752⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4986 u14 14) u32 32),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1937,(R Z5749 u102 102),Z1937,Z1937⟩,⟨Z2865,Z6890,Z2865,Z2865⟩,⟨(R Z3990 u76 76),(R Z7810 u52 52),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4451 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R (R Z5166 u84 84) u114 114),Z1103,Z1103⟩,⟨(R u107 Z2240 107),Z6114,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7148,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4743 u14 14) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5298 u22 22) u114 114),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2461,Z6670,Z2461,Z2461⟩,⟨Z3521,Z7427,Z3521,Z3521⟩⟩,⟨⟨Z553,(R Z4885 u76 76),Z553,Z553⟩,⟨(R u36 Z1723 36),(R Z5630 u32 32),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6811,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3787,(R Z7616 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5017 u14 14) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1997 7),(R (R Z5776 u106 106) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2907,Z6912,Z2907,Z2907⟩,(R (R Z4027 u76 76) u114 114)⟩⟩,⟨⟨⟨Z162,(R Z4562 u106 106),Z162,Z162⟩,⟨(R u7 Z1135 7),(R Z5188 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,Z6306,Z2310,Z2310⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4765 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5440 u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2498,(R Z6729 u52 52),Z2498,Z2498⟩,⟨Z3620,Z7480,Z3620,Z3620⟩⟩,⟨⟨Z647,(R (R (R Z4908 u14 14) u32 32) u84 84),Z647,Z647⟩,⟨(R u36 Z1819 36),(R Z5646 u32 32),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2757,(R Z6842 u28 28),Z2757,Z2757⟩,⟨Z3835,Z7708,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z851 65),(R Z5047 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2050,(R Z5826 u114 114),Z2050,Z2050⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4084 u14 14) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4180 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5101 u84 84),Z941,Z941⟩,⟨Z2140,(R Z5857 u114 114),Z2140,Z2140⟩,⟨(R u57 Z3031 57),Z7082,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z285,Z4666,Z285,Z285⟩,⟨(R Z1207 u32 32),(R (R Z5246 u22 22) u32 32),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6494 u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3422,(R Z7270 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4832 u32 32) u76 76) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5497 u114 114),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6756,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z7541,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4955 u14 14) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1908,(R Z5735 u102 102),Z1908,Z1908⟩,⟨Z2836,Z6875,Z2836,Z2836⟩,⟨(R Z3895 u76 76),(R Z7760 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4251 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5145 u84 84) u102 102),Z1023,Z1023⟩,⟨(R u107 Z2225 107),Z5986,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7123,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4707,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5275 u22 22) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2434 107),Z6610,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R Z7375 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z499,(R (R (R Z4862 u76 76) u106 106) u114 114),Z499,Z499⟩,⟨(R u65 Z1694 65),(R (R Z5610 u32 32) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6790,Z2655,Z2655⟩,⟨Z3758,(R Z7592 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4990 u14 14) u32 32),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5762 u106 106) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2872,Z6895,Z2872,Z2872⟩,⟨(R (R Z4006 u76 76) u102 102),Z7814,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4467 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5171 u84 84),Z1112,Z1112⟩,⟨Z2254,(R Z6162 u52 52),Z2254,Z2254⟩,⟨(R u95 Z3256 95),Z7155,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4747 u14 14) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 Z1368 95),(R (R Z5302 u22 22) u114 114),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6694 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3546,Z7440,Z3546,Z3546⟩⟩,⟨⟨Z561,(R (R Z4889 u76 76) u114 114),Z561,Z561⟩,⟨Z1731,(R Z5634 u32 32),Z1731,Z1731⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z6819 u28 28),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3806,(R (R Z7650 u28 28) u52 52),Z3806,Z3806⟩⟩,⟨⟨Z811,(R (R Z5030 u14 14) u114 114),Z811,Z811⟩,⟨(R u71 Z2013 71),(R Z5783 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,Z6938,Z2914,Z2914⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4571 u106 106),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5209 u22 22) u32 32),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6334,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7220,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4773 u22 22) u76 76) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5460 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2505 u128 128),Z6735,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3649,Z7497,Z3649,Z3649⟩⟩,⟨⟨Z683,(R (R Z4914 u14 14) u84 84),Z683,Z683⟩,⟨(R u36 Z1825 36),(R Z5652 u32 32),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2766 u125 125),(R (R Z6846 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3858,Z7714,Z3858,Z3858⟩⟩,⟨⟨Z864,(R Z5054 u14 14),Z864,Z864⟩,⟨(R (R Z2077 u100 100) u102 102),Z5835,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2949 121),Z7012,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4100 u14 14) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4121 u22 22) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5063 u22 22) u84 84) u106 106),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5841 u114 114),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z7042,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4588 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5220 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3376,Z7244,Z3376,Z3376⟩⟩,⟨⟨Z387,(R (R Z4780 u22 22) u76 76),Z387,Z387⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R Z5467 u106 106) u114 114),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u57 Z2515 57),Z6743,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3658,(R Z7512 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z693,(R (R Z4920 u14 14) u84 84),Z693,Z693⟩,⟨(R u36 Z1836 36),(R (R Z5713 u102 102) u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2800 126),Z6859,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3863,(R Z7743 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4215 u22 22) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5121 u32 32) u84 84) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2160 u58 58),(R Z5862 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),Z7091,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4679 u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1223,(R (R Z5263 u22 22) u102 102),Z1223,Z1223⟩,⟨Z2411,(R Z6526 u52 52),Z2411,Z2411⟩,⟨Z3430,Z7278,Z3430,Z3430⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4837 u32 32) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u95 Z1640 95),Z5506,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2632,(R Z6769 u28 28),Z2632,Z2632⟩,⟨Z3715,(R Z7550 u52 52),Z3715,Z3715⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4964 u14 14),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1920 u102 102),(R (R Z5740 u102 102) u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6881 u52 52),Z2855,Z2855⟩,⟨(R (R Z3974 u14 14) u76 76),(R Z7801 u52 52),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4427 u32 32) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z5151 u84 84) u106 106) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u107 Z2233 107),Z6010,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3123 u128 128),(R Z7132 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4732,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5290 u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u107 Z2440 107),Z6634,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,Z7407,Z3506,Z3506⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4867 u76 76) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1703 65),(R (R Z5615 u32 32) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6798,Z2661,Z2661⟩,⟨Z3763,Z7605,Z3763,Z3763⟩⟩,⟨⟨Z788,(R (R Z5009 u14 14) u102 102),Z788,Z788⟩,⟨(R u7 Z1986 7),(R (R Z5768 u106 106) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2877,Z6900,Z2877,Z2877⟩,⟨(R Z4018 u76 76),Z7826,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4531 u102 102) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5177 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2259 36),Z6214,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3321,(R Z7165 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5309 u22 22),Z1375,Z1375⟩,⟨Z2484,Z6713,Z2484,Z2484⟩,⟨Z3569,Z7461,Z3569,Z3569⟩⟩,⟨⟨(R Z625 u29 29),(R Z4896 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R Z5639 u32 32) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6831,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3825,(R Z7689 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z827 1),(R Z5040 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2022 71),(R Z5788 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2925 u128 128),Z6965,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4150 u84 84) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5069 u22 22) u84 84),Z917,Z917⟩,⟨(R u57 Z2093 57),Z5847,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),(R Z7051 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4631,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5239 u22 22) u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2344 u125 125),Z6418,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,(R Z7253 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4802 u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1584 95),Z5481,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u121 Z2544 121),Z6747,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,(R Z7523 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4927 u14 14) u22 22) u106 106),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5725 u102 102),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2825,Z6864,Z2825,Z2825⟩,⟨Z3880,(R Z7747 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4235 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R Z5125 u32 32) u84 84),Z969,Z969⟩,⟨(R u107 Z2217 107),Z5869,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7099,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4691 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1230 u84 84),(R (R Z5267 u22 22) u102 102),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2427 u43 43),(R Z6550 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3446,Z7295,Z3446,Z3446⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4853 u76 76) u102 102) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R (R (R Z5602 u32 32) u102 102) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2643,Z6780,Z2643,Z2643⟩,⟨Z3738,(R Z7568 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4983 u14 14) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,(R Z5745 u102 102),Z1925,Z1925⟩,⟨Z2862,Z6887,Z2862,Z2862⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7806 u52 52),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4443 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1064 93),(R (R Z5155 u84 84) u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u107 Z2237 107),Z6026,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7145,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z5294 u22 22),Z1355,Z1355⟩,⟨Z2451,Z6650,Z2451,Z2451⟩,⟨Z3515,Z7416,Z3515,Z3515⟩⟩,⟨⟨Z548,(R Z4881 u76 76),Z548,Z548⟩,⟨(R u36 Z1714 36),(R Z5627 u32 32),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2665,(R Z6804 u52 52),Z2665,Z2665⟩,⟨Z3780,(R Z7610 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z800,(R (R Z5014 u14 14) u106 106),Z800,Z800⟩,⟨(R u7 Z1993 7),(R Z5772 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6906,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4024 u76 76),(R Z7844 u52 52),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4548 u102 102),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1128 u94 94),(R (R Z5182 u84 84) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2274 107),Z6246,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3335,(R Z7200 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4761 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R Z5435 u32 32),Z1391,Z1391⟩,⟨Z2491,Z6725,Z2491,Z2491⟩,⟨Z3575,Z7469,Z3575,Z3575⟩⟩,⟨⟨Z632,(R Z4903 u76 76),Z632,Z632⟩,⟨(R u107 Z1805 107),(R Z5643 u32 32),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2745 u61 61),(R Z6837 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3829,(R Z7696 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5044 u14 14) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z2042 36),(R Z5823 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2939 57),Z6979,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4079 u14 14) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4172 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z5089 u32 32) u84 84),Z935,Z935⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7075,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4654,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5243 u22 22) u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u126 Z2377 126),Z6446,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7266,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4828 u32 32) u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5493,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u121 Z2551 121),Z6752,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,(R (R Z7529 u28 28) u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4933 u14 14) u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R (R Z5732 u102 102) u114 114),Z1893,Z1893⟩,⟨Z2829,Z6869,Z2829,Z2829⟩,⟨Z3884,(R Z7753 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4247 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R Z5141 u84 84) u102 102),Z982,Z982⟩,⟨(R u107 Z2222 107),Z5962,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7105 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4702,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5272 u22 22) u106 106),Z1235,Z1235⟩,⟨Z2431,(R Z6566 u28 28),Z2431,Z2431⟩,⟨Z3471,Z7340,Z3471,Z3471⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4858 u76 76) u102 102),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1675 1),(R (R Z5606 u32 32) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,Z6786,Z2647,Z2647⟩,⟨Z3754,(R Z7589 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z758,(R (R Z4987 u14 14) u32 32),Z758,Z758⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5750 u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2866,(R Z6891 u28 28),Z2866,Z2866⟩,⟨(R (R Z3997 u32 32) u76 76),Z7811,(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4455 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5168 u84 84),Z1105,Z1105⟩,⟨(R u107 Z2241 107),(R Z6130 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7149,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4744 u14 14) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5299 u22 22) u114 114),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2463,Z6674,Z2463,Z2463⟩,⟨Z3524,Z7436,Z3524,Z3524⟩⟩,⟨⟨Z555,(R Z4886 u76 76),Z555,Z555⟩,⟨(R u36 Z1724 36),(R Z5631 u32 32),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6813,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3801,Z7623,Z3801,Z3801⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5018 u14 14) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2007 71),(R (R Z5777 u106 106) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2908,Z6920,Z2908,Z2908⟩,(R (R Z4028 u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4564 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5189 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6310 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,Z7211,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4766 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5442 u32 32),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2501 u128 128),Z6731,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3644,(R Z7481 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z679,(R (R (R Z4910 u14 14) u84 84) u102 102),Z679,Z679⟩,⟨(R u36 Z1820 36),(R Z5648 u32 32),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2758,(R Z6843 u28 28),Z2758,Z2758⟩,⟨Z3837,Z7709,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z853 65),(R Z5049 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2054,(R Z5827 u114 114),Z2054,Z2054⟩,⟨(R u57 Z2946 57),(R Z6996 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4091 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4182 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R (R Z5116 u32 32) u84 84) u102 102),Z942,Z942⟩,⟨Z2145,(R Z5858 u114 114),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7084,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,Z4667,Z287,Z287⟩,⟨Z1210,(R (R (R Z5258 u22 22) u102 102) u106 106),Z1210,Z1210⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,⟨Z3424,Z7273,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4833 u32 32) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1597 95),(R Z5498 u114 114),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6757,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3708,Z7542,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4956 u14 14) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1909,(R Z5736 u102 102),Z1909,Z1909⟩,⟨Z2848,(R Z6876 u52 52),Z2848,Z2848⟩,⟨(R Z3898 u14 14),(R (R Z7764 u28 28) u52 52),(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4319 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5146 u84 84) u102 102),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u107 Z2226 107),(R Z5990 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3117,Z7124,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z319 71),Z4711,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R (R Z5276 u22 22) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2435,Z6614,Z2435,Z2435⟩,⟨Z3500,(R Z7390 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z514,(R (R Z4863 u76 76) u106 106),Z514,Z514⟩,⟨(R u65 Z1695 65),(R (R (R Z5611 u32 32) u106 106) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,(R Z6791 u52 52),Z2656,Z2656⟩,⟨Z3759,(R Z7593 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z5002 u14 14) u102 102) u106 106),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5764 u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2873,Z6896,Z2873,Z2873⟩,⟨(R (R Z4007 u76 76) u102 102),(R Z7815 u52 52),(R (R Z4007 u76 76) u102 102),(R (R Z4007 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4514 u102 102) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5172 u84 84) u114 114),Z1114,Z1114⟩,⟨Z2255,Z6190,Z2255,Z2255⟩,⟨(R u95 Z3257 95),(R Z7156 u52 52),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4748 u14 14) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5303 u22 22),Z1369,Z1369⟩,⟨(R (R Z2478 u46 46) u64 64),Z6698,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3547,(R Z7445 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z564,(R (R Z4890 u76 76) u114 114),Z564,Z564⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R Z5635 u32 32),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨Z2719,Z6821,Z2719,Z2719⟩,⟨Z3808,Z7660,Z3808,Z3808⟩⟩,⟨⟨(R u1 Z814 1),(R Z5032 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),(R Z5784 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2916,Z6939,Z2916,Z2916⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4573 u106 106),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R (R Z5211 u22 22) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2322,Z6338,Z2322,Z2322⟩,⟨Z3357,Z7223,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R Z5461 u102 102),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R Z2506 u128 128),Z6737,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3651,(R Z7499 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z685,(R (R (R Z4915 u14 14) u84 84) u114 114),Z685,Z685⟩,⟨(R u36 Z1827 36),(R (R Z5709 u102 102) u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2767 u125 125),(R Z6847 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3859,(R Z7716 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R u26 Z879 26),(R Z5056 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5836,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2951 121),Z7017,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4138 u32 32) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5065 u22 22) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2083,(R Z5842 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4623,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5221 u22 22),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2336,(R Z6394 u52 52),Z2336,Z2336⟩,⟨Z3378,(R Z7249 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4781 u22 22) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z5469 u106 106),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u57 Z2516 57),Z6744,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,Z7514,Z3661,Z3661⟩⟩,⟨⟨Z696,(R (R Z4922 u14 14) u22 22),Z696,Z696⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5714 u102 102) u106 106),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u126 Z2807 126),Z6860,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3866,(R Z7744 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4223 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5122 u32 32) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5864,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z7093 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4683 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1224,(R (R Z5264 u22 22) u102 102),Z1224,Z1224⟩,⟨Z2417,Z6530,Z2417,Z2417⟩,⟨Z3439,Z7283,Z3439,Z3439⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4849 u76 76) u102 102) u106 106),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1649,(R (R (R Z5598 u32 32) u102 102) u106 106),Z1649,Z1649⟩,⟨(R Z2635 u52 52),Z6774,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,Z7557,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z740 71),(R Z4965 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1921 u102 102),(R (R Z5741 u102 102) u114 114),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2856,Z6884,Z2856,Z2856⟩,⟨(R (R Z3975 u14 14) u76 76),Z7802,(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4431 u32 32) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1054 93),(R (R Z5152 u84 84) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u107 Z2234 107),Z6014,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3204 126),(R Z7134 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5291 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2441,Z6638,Z2441,Z2441⟩,⟨Z3508,Z7412,Z3508,Z3508⟩⟩,⟨⟨(R u107 Z535 107),(R Z4876 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1704 65),(R (R Z5616 u32 32) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,Z6799,Z2662,Z2662⟩,⟨Z3775,Z7607,Z3775,Z3775⟩⟩,⟨⟨Z794,(R (R Z5010 u14 14) u102 102),Z794,Z794⟩,⟨(R u7 Z1987 7),(R Z5769 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z6903,Z2878,Z2878⟩,⟨(R Z4019 u76 76),(R Z7828 u52 52),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5179 u84 84) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2260 36),Z6218,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3323,(R Z7192 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,(R Z5310 u22 22),Z1376,Z1376⟩,⟨Z2485,(R Z6721 u28 28),Z2485,Z2485⟩,⟨Z3570,Z7463,Z3570,Z3570⟩⟩,⟨⟨(R u93 Z628 93),(R Z4899 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R Z5640 u32 32) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6832,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3826,(R Z7690 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z833,(R Z5041 u14 14),Z833,Z833⟩,⟨(R u71 Z2023 71),(R Z5817 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2926 u128 128),(R Z6969 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4049 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4152 u84 84) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,(R (R Z5070 u22 22) u84 84),Z919,Z919⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5849,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7068,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4635,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5240 u22 22) u32 32),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2345 u125 125),Z6422,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4803 u76 76) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1585 95),(R Z5482 u114 114),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u121 Z2547 121),Z6749,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z7524 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4929 u14 14) u22 22),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,(R (R Z5726 u102 102) u114 114),Z1871,Z1871⟩,⟨Z2826,Z6865,Z2826,Z2826⟩,⟨Z3881,(R Z7749 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4239 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5126 u32 32) u84 84),Z971,Z971⟩,⟨(R u107 Z2219 107),Z5871,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3059 121),Z7100,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4692 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1231 u84 84),(R (R Z5269 u22 22) u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2428 107),(R Z6554 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3449,(R Z7322 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4855 u76 76) u102 102),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u1 Z1666 1),(R (R Z5603 u32 32) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,Z6782,Z2644,Z2644⟩,⟨Z3739,(R Z7578 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4984 u14 14) u32 32),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1928,(R Z5747 u102 102),Z1928,Z1928⟩,⟨Z2863,Z6888,Z2863,Z2863⟩,⟨(R (R Z3980 u76 76) u84 84),Z7808,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4445 u32 32) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1067 93),(R (R Z5156 u84 84) u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u107 Z2238 107),Z6030,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,Z7146,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1361,(R Z5296 u22 22),Z1361,Z1361⟩,⟨Z2454,Z6658,Z2454,Z2454⟩,⟨Z3517,Z7419,Z3517,Z3517⟩⟩,⟨⟨Z550,(R Z4882 u76 76),Z550,Z550⟩,⟨(R u36 Z1715 36),(R Z5628 u32 32),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2697,(R Z6808 u28 28),Z2697,Z2697⟩,⟨Z3782,Z7613,Z3782,Z3782⟩⟩,⟨⟨Z804,(R (R (R Z5015 u14 14) u106 106) u114 114),Z804,Z804⟩,⟨(R u7 Z1995 7),(R Z5773 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6909,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4025 u76 76) u114 114),(R Z7846 u52 52),(R (R Z4025 u76 76) u114 114),(R (R Z4025 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4551 u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1129,(R Z5185 u84 84),Z1129,Z1129⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6270,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R (R Z5437 u32 32) u114 114),Z1427,Z1427⟩,⟨Z2493,Z6726,Z2493,Z2493⟩,⟨Z3579,Z7470,Z3579,Z3579⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u107 Z1808 107),(R Z5644 u32 32),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2746,(R Z6840 u28 28),Z2746,Z2746⟩,⟨Z3830,Z7705,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5045 u14 14) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2044,(R Z5824 u114 114),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z6990 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4082 u14 14) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5092 u84 84) u106 106),Z938,Z938⟩,⟨(R u121 Z2128 121),(R Z5855 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7078,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4655,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1205 u22 22),(R (R Z5244 u22 22) u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u126 Z2384 126),Z6450,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,Z7267,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4830 u32 32) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5495 u114 114),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R Z2556 u114 114),Z6753,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3677,(R Z7530 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4935 u14 14) u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,(R Z5733 u102 102),Z1894,Z1894⟩,⟨Z2830,(R Z6872 u52 52),Z2830,Z2830⟩,⟨Z3885,(R Z7754 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4248 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5142 u84 84) u102 102) u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u107 Z2223 107),Z5970,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7120,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4703,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5273 u22 22) u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2432 107),Z6602,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,(R Z7354 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4860 u76 76) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1689 65),(R (R Z5607 u32 32) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6788,Z2649,Z2649⟩,⟨Z3756,(R Z7590 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z776,(R (R Z4988 u14 14) u32 32),Z776,Z776⟩,⟨(R Z1946 u46 46),(R Z5751 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2868,Z6893,Z2868,Z2868⟩,⟨(R (R Z3998 u32 32) u76 76),Z7812,(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨Z87,(R Z4459 u32 32),Z87,Z87⟩,⟨Z1108,(R Z5169 u84 84),Z1108,Z1108⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7150 u52 52),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R (R Z5300 u22 22) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2472,(R Z6682 u52 52),Z2472,Z2472⟩,⟨Z3525,Z7437,Z3525,Z3525⟩⟩,⟨⟨Z557,(R Z4887 u76 76),Z557,Z557⟩,⟨(R u36 Z1726 36),(R (R Z5632 u32 32) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z6814,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3803,(R Z7625 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5019 u14 14) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2010 71),(R (R Z5778 u106 106) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2910,Z6926,Z2910,Z2910⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4566 u106 106) u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5190 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6318,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4767 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5454 u102 102) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2503 u128 128),Z6733,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z680,(R (R (R Z4911 u14 14) u84 84) u106 106),Z680,Z680⟩,⟨(R u36 Z1822 36),(R Z5649 u32 32),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2761,(R Z6844 u28 28),Z2761,Z2761⟩,⟨Z3840,(R Z7710 u52 52),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z856 65),(R Z5052 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2064,Z5830,Z2064,Z2064⟩,⟨(R u57 Z2947 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4095 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4203 u22 22) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R (R Z5117 u32 32) u84 84) u106 106),Z943,Z943⟩,⟨Z2151,(R Z5859 u114 114),Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R Z7085 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z290,Z4668,Z290,Z290⟩,⟨Z1212,(R (R Z5260 u22 22) u102 102),Z1212,Z1212⟩,⟨Z2404,Z6506,Z2404,Z2404⟩,⟨Z3425,Z7274,Z3425,Z3425⟩⟩,⟨⟨Z436,(R (R Z4834 u32 32) u76 76),Z436,Z436⟩,⟨(R u95 Z1604 95),Z5501,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6759,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,(R Z7544 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z723 7),(R Z4959 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1911,(R Z5737 u102 102),Z1911,Z1911⟩,⟨Z2852,Z6877,Z2852,Z2852⟩,⟨(R Z3931 u102 102),Z7797,(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4347 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),(R (R Z5147 u84 84) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u107 Z2228 107),Z5998,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3118 u128 128),(R Z7126 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4715,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5285 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2437,Z6618,Z2437,Z2437⟩,⟨Z3501,Z7398,Z3501,Z3501⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4864 u76 76) u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1698 65),(R (R Z5612 u32 32) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6793,Z2658,Z2658⟩,⟨Z3760,(R Z7594 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5006 u14 14) u102 102) u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1977,(R Z5765 u106 106),Z1977,Z1977⟩,⟨Z2874,Z6897,Z2874,Z2874⟩,⟨(R (R Z4008 u76 76) u102 102),Z7818,(R (R Z4008 u76 76) u102 102),(R (R Z4008 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4515 u102 102) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z5174 u84 84),Z1115,Z1115⟩,⟨(R u36 Z2256 36),(R Z6194 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7158,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4749 u14 14) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5305 u22 22),Z1370,Z1370⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6702 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3550,(R Z7446 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4891 u76 76) u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5636 u32 32),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2731,Z6825,Z2731,Z2731⟩,⟨Z3821,Z7663,Z3821,Z3821⟩⟩,⟨⟨(R u1 Z817 1),(R Z5034 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),(R Z5785 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2917,(R Z6949 u28 28),Z2917,Z2917⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4575 u106 106),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R (R Z5212 u22 22) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,(R Z6342 u52 52),Z2323,Z2323⟩,⟨Z3372,(R Z7238 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4776 u22 22) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R Z5462 u102 102),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2507,(R Z6738 u28 28),Z2507,Z2507⟩,⟨Z3653,(R Z7502 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z687,(R (R Z4917 u14 14) u84 84),Z687,Z687⟩,⟨(R u36 Z1829 36),(R (R Z5710 u102 102) u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2769 u125 125),Z6856,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3860,(R Z7725 u52 52),Z3860,Z3860⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5058 u22 22) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5837,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2952 121),Z7038,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4107 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30765 ok30765)
