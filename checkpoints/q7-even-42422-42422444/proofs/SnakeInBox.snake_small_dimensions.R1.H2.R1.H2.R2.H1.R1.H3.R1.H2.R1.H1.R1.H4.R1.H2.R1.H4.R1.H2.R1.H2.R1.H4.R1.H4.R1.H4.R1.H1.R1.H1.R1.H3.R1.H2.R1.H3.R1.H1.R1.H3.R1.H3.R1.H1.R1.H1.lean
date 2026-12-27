import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 82473304375316) (lf 57349)) (node (lf 12819095703) (lf 981901273039798283) (lf 122057199960106) (lf 12819095703)) (node (lf 4765294659) (lf 8043735278220454035508) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 8486511200076538052698) (lf 6913024067) (lf 6913024067))) (node (node (lf 10268844169) (lf 810731505138958360) (lf 828752501456273430) (lf 10268844169)) (node (lf 56628540137507) (lf 6862999526919656341528) (lf 8781560010671462629438) (lf 56628540137507)) (node (lf 40136939708425) (lf 1026937269984591926) (lf 40136939708425) (lf 40136939708425)) (node (lf 630829) (lf 1103486373316771876) (lf 630829) (lf 630829))) (node (node (lf 14027071633) (lf 954862086109429812) (lf 855768598575562778) (lf 14027071633)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 9372062984415078187066) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161192) (lf 7010483398720960593928) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768329) (lf 1035930178205564986) (lf 7010528450110397169700) (lf 18143619768329)) (node (lf 65424633159703) (lf 8265105209906579554348) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 8412724213885960978504) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3539291) (lf 7674566191972782178324) (lf 1204359)) (node (lf 123705863905425) (lf 1117010364661170262) (lf 114361021104176) (lf 123705863905425)) (node (lf 55530505183301) (lf 8486511179185817124916) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 9372063007504822370404) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 963853892201398296) (lf 7305766419586253045782) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 954846689523843096) (lf 122058944790596) (lf 12416589989)) (node (lf 936859236700815496) (lf 1117015860944044086) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718415) (lf 2007224) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 1116991671687872523) (lf 828752502127362080) (lf 14161240211)) (node (lf 12819226791) (lf 7822230229749414133804) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 139646433067072) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 7010528434717234380808) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6789122479188201341064) (lf 117653516058635) (lf 909817291662245924) (lf 6789122479188201341064)) (node (lf 1414162721943142426) (lf 9371981911925203976236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 1026938369496236108) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 6125039685380314759180) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 7453340371076686266388) (lf 4630618117)) (node (lf 15235063971) (lf 1117015860944044043) (lf 909835988728627270) (lf 15235063971)) (node (lf 1026937276696404100) (lf 1026922976333217846) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029808136231) (lf 1103472078054785036) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 810742494416699403) (lf 114359276273686) (lf 1302673)) (node (lf 102815948431523) (lf 83567984508952) (lf 130855843250256) (lf 102815948431523)) (node (lf 5436448781) (lf 1116994970222854202) (lf 5436448781) (lf 5436448781)) (node (lf 2007251) (lf 2007144) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190661) (lf 117656804573238) (lf 891813892027105312) (lf 99516071190661)) (node (lf 1450129) (lf 837764092986343468) (lf 1450129) (lf 1450129)) (node (lf 52232641470487) (lf 1117012562409111616) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 104462731952136) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 139647037456448) (lf 1071957877524906022) (lf 837756402512576650)) (node (lf 12685058221) (lf 7822257255745224917044) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862863) (lf 1144040757645852748) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473717) (lf 7010528436916257636364) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3506553) (lf 114359142055956) (lf 188423)) (node (lf 11611185315) (lf 1144050654123114616) (lf 130854232637544) (lf 11611185315)) (node (lf 118210990497987) (lf 981894675969933366) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273498697) (lf 16442900502) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 1035922479140667403) (lf 7453223280784909303834) (lf 3288473613)) (node (lf 3288702989) (lf 954846689524023320) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 8265096210403906191418) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 7010438362724686807048) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 139647305891894) (lf 108862389141536) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 7896107278036934131756) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108003719927611542) (lf 1026930672914759752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 8191264170624869285896) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1144024265575612488) (lf 7010555475006696325162) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 900818886621462580) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332689952801) (lf 9372062998708729348180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 7305793435686459179020) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286727) (lf 3424597) (lf 7010456383720266088468) (lf 286727)) (node (lf 1318945) (lf 1117009264881107028) (lf 909828291610361904) (lf 1318945)) (node (lf 13356277955) (lf 9150539922645040398388) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 9371972930014716657754) (lf 15369789635) (lf 15369789635))) (node (node (lf 1138699) (lf 83572212285464) (lf 7453232285785140805654) (lf 1138699)) (node (lf 10847144912192639614982) (lf 7822230218754297856024) (lf 130854635290686) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 1008923970718318646) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648378493358686254) (lf 1103486373450989606) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1812111379) (lf 963869282075574283) (lf 108861986488346) (lf 1812111379)) (node (lf 7449485359) (lf 8412724187497681911832) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 981894675969933376) (lf 5839167571) (lf 5839167571)) (node (lf 16712122612) (lf 7674566185375712411656) (lf 16712122612) (lf 16712122612))) (node (node (lf 1261025489527685128) (lf 1116994971498381370) (lf 96768029491236) (lf 1261025489527685128)) (node (lf 11437512780695877238806) (lf 9371909854331165917228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 9150611991234194735176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 6493929530858903093260) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3318163) (lf 90169885884436) (lf 1335435)) (node (lf 123156108132496) (lf 1008926169741606923) (lf 882809992917844030) (lf 123156108132496)) (node (lf 117111478853827) (lf 9150611980239078457396) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 1103472077786349576) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 94567664820362) (lf 1008889888743620632) (lf 855766399552307222) (lf 94567664820362)) (node (lf 828759099600830600) (lf 1026904284635512856) (lf 111063962566726) (lf 828759099600830600)) (node (lf 114362699776136) (lf 1144039658134208566) (lf 114362699776136) (lf 114362699776136)) (node (lf 1949872) (lf 16443228222) (lf 1949872) (lf 1949872))) (node (node (lf 3556941843) (lf 1144013269854748683) (lf 828753601639006240) (lf 3556941843)) (node (lf 35737416622125) (lf 9150395803058917769260) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647172) (lf 1026937269984591936) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203773386943) (lf 855785093397463048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 828750302635278472) (lf 119856096297024) (lf 130852890460196) (lf 828750302635278472)) (node (lf 103916399583387) (lf 900818886352879668) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451407) (lf 1008926169741606988) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 7305631306099873546252) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 7674728321559367811092) (lf 9463472261)) (node (lf 12013887651) (lf 1035953265466703883) (lf 108864000032838) (lf 12013887651)) (node (lf 47834058006599) (lf 109955995140150) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 1103464382010146836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 94567060209708) (lf 130851950936086) (lf 1433739)) (node (lf 12550791339) (lf 1008889885857677336) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 8265042167208377647162) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 5682227753418909384712) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 123151745204231) (lf 999900283084193824) (lf 810731505810817156)) (node (lf 3557187619) (lf 8412553061706957799468) (lf 3557187619) (lf 3557187619)) (node (lf 12618104422856248672278) (lf 1117015860944044096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 7453367386077380771848) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 109960223096904) (lf 855775195645329446) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 9150422829054728552500) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245099679) (lf 9371909876321398472788) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408183) (lf 7453277316283856453644) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3416479) (lf 5903651740395191353366) (lf 1237127)) (node (lf 125906229436579) (lf 774702703086764056) (lf 107764890763326) (lf 125906229436579)) (node (lf 127008023060679) (lf 1144024264971190326) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598311496) (lf 1103473178505953306) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 5435957257) (lf 98965375074356) (lf 91269800181786) (lf 5435957257)) (node (lf 103915460059301) (lf 1116976278525280280) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 8412679170193105797178) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7674521149379438624776) (lf 8523800631) (lf 8523800631))) (node (node (lf 87421443301523) (lf 102259682131975) (lf 111061412429856) (lf 87421443301523)) (node (lf 99517816152213) (lf 9371846803936382615596) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 8265096218100487585864) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 8191291192222633558024) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 119852807847947) (lf 909828291207708714) (lf 4228112411)) (node (lf 139650796044462) (lf 8412616116499787612212) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457250336) (lf 9371927891819419615318) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408193) (lf 108861046964236) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 7674539170375017906196) (lf 548883)) (node (lf 6509830169) (lf 981902375571374166) (lf 104465416306736) (lf 6509830169)) (node (lf 13624729795) (lf 8412679166894570913844) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 8486529217773582450784) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 83567178874891) (lf 7453277321781414592534) (lf 614411)) (node (lf 15503515811) (lf 8412526029114077249560) (lf 8191246189211708604484) (lf 15503515811)) (node (lf 12101532530700077023300) (lf 1144031961552699446) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1958063) (lf 1103478677137915946) (lf 1958063) (lf 1958063))) (node (node (lf 10134659219) (lf 1008905281637974068) (lf 8191264180520473935898) (lf 10134659219)) (node (lf 7449468967) (lf 8486529178191163850776) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 1144024264971190336) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 7453223270889304653832) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462613) (lf 1144016569262653498) (lf 7453340379872779288612) (lf 101715094462613)) (node (lf 136901614280857) (lf 9371927868729675431980) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305045) (lf 9372062992111659581512) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 6272586616372495335436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3440993) (lf 93468420816916) (lf 1597603)) (node (lf 2617548835) (lf 1117012563684425818) (lf 999903583229689918) (lf 2617548835)) (node (lf 117111478853765) (lf 9372062981116543303732) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099004218327990436) (lf 1103489669972656136) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253969) (lf 1026904287253135384) (lf 7453376400973216923670) (lf 253969)) (node (lf 101166882275464) (lf 837753097870065688) (lf 130855172161606) (lf 101166882275464)) (node (lf 14698504387) (lf 900822184887844922) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 1103496271069052996) (lf 974947) (lf 974947))) (node (node (lf 5704458261) (lf 102263909990454) (lf 7453250305681208459296) (lf 5704458261)) (node (lf 11215908654132681342992) (lf 94563100704812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 981902372551442496) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203706269886) (lf 936849886690279432) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6107160603) (lf 125353386082368) (lf 96768163708966) (lf 6107160603)) (node (lf 102816351084699) (lf 981883680853508148) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664186910) (lf 1026943867054456908) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3178801) (lf 8191075021639542636556) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 7453376399873705295892) (lf 10000375941)) (node (lf 29140078338083) (lf 1117018061242564708) (lf 999910180299456586) (lf 29140078338083)) (node (lf 56630151012419) (lf 119852807749686) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805189808295) (lf 1103486372243030036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 94563100622859) (lf 7010483408616565243930) (lf 1695879)) (node (lf 26941055131685) (lf 1143997876692058136) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 954865381221695546) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 76974940848136) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087049461892) (lf 125351036895243) (lf 855771897110446112) (lf 954862087049461892)) (node (lf 12550840499) (lf 94563100786732) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 1144039658134208576) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 882780300735184904) (lf 3211529) (lf 3211529))) (node (node (lf 2214764557) (lf 963880280748900424) (lf 7453376409769309945894) (lf 2214764557)) (node (lf 35738356211743) (lf 954862082686713908) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699579551) (lf 8412724220483030745172) (lf 140202699579551) (lf 140202699579551)) (node (lf 3359035) (lf 909828289194442764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 8191048005539336503318) (lf 40133852209157)) (node (lf 12148056197) (lf 7895981166252251250712) (lf 108864402407486) (lf 12148056197)) (node (lf 7896134315035445444742) (lf 123151745384502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040681643) (lf 1103472079396962336) (lf 16040681643) (lf 16040681643))) (node (node (lf 9731940489) (lf 98960341893131) (lf 96767358402586) (lf 9731940489)) (node (lf 97318390243469) (lf 8265096191712208519192) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 8412724206189379584058) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 6125012661583527231496) (lf 17114800375) (lf 17114800375))) (node (node (lf 711652314142883974) (lf 963872580610506763) (lf 936836690403262496) (lf 711652314142883974)) (node (lf 103915996881045) (lf 1008900880974053420) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297154224209946) (lf 8265105225299742343240) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 130851011411976) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 125351037075467) (lf 104465013653546) (lf 6375858207)) (node (lf 1144019321196232862) (lf 963869282075770932) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709890896033) (lf 9371954913417183887446) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 909804097522712588) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7010483405318030360596) (lf 1138821)) (node (lf 53330676293657) (lf 1026938369496236043) (lf 7674755358550294872112) (lf 53330676293657)) (node (lf 15235375299) (lf 8486484157588052852788) (lf 15235375299) (lf 15235375299)) (node (lf 7047258211) (lf 9371981940512506298464) (lf 7047258211) (lf 7047258211))) (node (node (lf 1663115) (lf 83571944030232) (lf 909828289865531414) (lf 1663115)) (node (lf 11208532105) (lf 837753097467379736) (lf 909834883848290372) (lf 11208532105)) (node (lf 110514274869385) (lf 1117012562409111606) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 16443113520) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1026919680415924276) (lf 936833391868379162) (lf 10403111059)) (node (lf 16040468655) (lf 9371981900930087698456) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 123151745384512) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 7305658325498614562824) (lf 2089087) (lf 2089087))) (node (node (lf 88520954912905) (lf 5100797963) (lf 7453376408669798318116) (lf 88520954912905)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 1117009263874179148) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 7305604284502109274124) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 909828289731313684) (lf 1409359877)) (node (lf 6644097059) (lf 1026943867054456843) (lf 936856486981271620) (lf 6644097059)) (node (lf 954873085387358340) (lf 954865381221548086) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616103) (lf 1103503963624030216) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 1116976279800709144) (lf 111060741341206) (lf 647215)) (node (lf 10994466657705893576714) (lf 8412553050711841521688) (lf 122059347443786) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 981886979388473402) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 16443293766) (lf 679987) (lf 679987))) (node (node (lf 46732801122309) (lf 109960223064118) (lf 7453277327278972731424) (lf 46732801122309)) (node (lf 1450159) (lf 1008900880973873196) (lf 1450159) (lf 1450159)) (node (lf 1098995421161226388) (lf 1144031961552699456) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 7231979435594699227144) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 126453166161984) (lf 909828290939273254) (lf 102815008776339)) (node (lf 846779546229620890) (lf 1116991671687888948) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195679) (lf 1035953265466703948) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 90169349013516) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 111060607123476) (lf 13221666949)) (node (lf 55528894275589) (lf 1144040758250029158) (lf 1507432) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 136347495432246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 1103472078725873686) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7600842271574581133446) (lf 1026915279751708679) (lf 7674566195271317061658) (lf 7600842271574581133446)) (node (lf 3020251173) (lf 8265042148516679974936) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 1026922976333365306) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 7453151213295266594824) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 136348770959414) (lf 107762877497376) (lf 30238650343447)) (node (lf 12550824083) (lf 1026915279751872556) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 954873077803089992) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 891787499989942280) (lf 3326217) (lf 3326217))) (node (node (lf 156132396138508) (lf 1026930675532202056) (lf 8191264187117543702566) (lf 156132396138508)) (node (lf 34638576148511) (lf 1026919677798383668) (lf 34638576148511) (lf 34638576148511)) (node (lf 9371954918371161129118) (lf 9150611997831264501844) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522875) (lf 7305766414088694906892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 117656804573195) (lf 7010483406417541988374) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 8486276976612030644248) (lf 7674755366246876266558) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 139646433067062) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15168258218) (lf 1103503965234642976) (lf 15168258218) (lf 15168258218))) (node (node (lf 10805715081) (lf 900818890849321012) (lf 7305766421785276301338) (lf 10805715081)) (node (lf 792728653582860428) (lf 9371900836136794882072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 9150611983537613340730) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783959) (lf 7674539163777948139528) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191810515078) (lf 1008908577555300363) (lf 999887085186564128) (lf 963857191810515078)) (node (lf 9002857884217955877012) (lf 1144008871808434220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350171) (lf 8265123239698251857992) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424537) (lf 828743704692031500) (lf 3424537) (lf 3424537))) (node (node (lf 14966595743) (lf 136348502523980) (lf 7674755355251759988778) (lf 14966595743)) (node (lf 1441187619047604256) (lf 1035926877187440692) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709957996704) (lf 9150621006130030886998) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260743) (lf 130851279847436) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 675621314945531924) (lf 155653)) (node (lf 14966579351) (lf 1008922873824018516) (lf 11409358890) (lf 14966579351)) (node (lf 5033730115) (lf 8265096207105371308084) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 9150593986731289870426) (lf 6913024035) (lf 6913024035))) (node (node (lf 13490069641) (lf 83566507786247) (lf 7453223278585886048278) (lf 13490069641)) (node (lf 56628540203047) (lf 810731500105793560) (lf 114361960628286) (lf 56628540203047)) (node (lf 57729796874311) (lf 1117009263874179126) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 1103492970386636836) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 954862082686615563) (lf 7674728324857902694426) (lf 14027202705)) (node (lf 3288719403) (lf 8265123213309972791320) (lf 3288719403) (lf 3288719403)) (node (lf 15101206673) (lf 109956263641152) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161192) (lf 7231844327605877866504) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619751945) (lf 1116994970222804999) (lf 7453250307880231714852) (lf 18143619751945)) (node (lf 11437260579116744491030) (lf 8412679162496524402732) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867210) (lf 9150593976835685220424) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 7674512144379207122956) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3211615) (lf 87970862596116) (lf 1335431)) (node (lf 88521290481808) (lf 1144031962157006934) (lf 122057602613296) (lf 88521290481808)) (node (lf 55531042054213) (lf 9150593965840568942644) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 9372063008604333998182) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 981868290979348504) (lf 7453340372176197894166) (lf 95117487743109)) (node (lf 11879620745) (lf 963853888912801816) (lf 13154189380) (lf 11879620745)) (node (lf 936859236700815496) (lf 1144037459110920246) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718383) (lf 134705074077790) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7453223284083444187168) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 7896017206044386557996) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 963886874261880896) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 7453250292487068925960) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 720660063086346376) (lf 117657073008704) (lf 114360215797796) (lf 720660063086346376)) (node (lf 105016045559979) (lf 9372062976718496792620) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 1035945568885194828) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 828750301761896460) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 104463537258516) (lf 2483200005)) (node (lf 11476983971) (lf 1117015862219309152) (lf 936857586492899398) (lf 11476983971)) (node (lf 1630279) (lf 1035930175722176566) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1103475376589717516) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433745) (lf 94561624227851) (lf 936831192845123606) (lf 1433745)) (node (lf 11611234467) (lf 954846689523925016) (lf 999913473465630800) (lf 11611234467)) (node (lf 5167947789) (lf 1144016568389730362) (lf 5167947789) (lf 5167947789)) (node (lf 2007219) (lf 16443621486) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235077) (lf 117653515976715) (lf 909828290536620064) (lf 117108257235077)) (node (lf 1466419) (lf 7379535393577343860780) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1144034160575987776) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 8191210127429340741640) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 139646432968715) (lf 7305766428382346068006) (lf 981871590588432522)) (node (lf 103916332548268) (lf 8043618184630142189620) (lf 103916332548268) (lf 103916332548268)) (node (lf 140202833862815) (lf 1144050653250650188) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506485) (lf 7453250294686092181516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3539321) (lf 122055723565076) (lf 319495)) (node (lf 12148056227) (lf 6641602569237720039448) (lf 7305793463174249873470) (lf 12148056227)) (node (lf 127007083520195) (lf 1008916274136809526) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755017) (lf 1103503964563554326) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 90170288537626) (lf 5435957261)) (node (lf 3020201997) (lf 963853888912982040) (lf 3020201997) (lf 3020201997)) (node (lf 13893198023) (lf 8412670162993851039802) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7231799291609604079624) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 102258876825611) (lf 8191246169420499304480) (lf 84023517438318590189256710)) (node (lf 1387137825643986964) (lf 8265042159511796252716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553853078) (lf 1035937872303718472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211535) (lf 909801898499457032) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 116553870311435) (lf 7453277332776530870314) (lf 4228128799)) (node (lf 140200551866543) (lf 7822320306140008218676) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556818512) (lf 8412697199984778100822) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309887) (lf 7453367388276404027404) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 7231817312605183361044) (lf 286731)) (node (lf 2214846489) (lf 1117009265149542484) (lf 12349472816) (lf 2214846489)) (node (lf 13624713411) (lf 9371900851529957670964) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 9150621008329054142554) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 837753102634795032) (lf 91269531746326) (lf 106507)) (node (lf 10847144912193109417990) (lf 7896017195049270280216) (lf 999903577860980798) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 1026938369496236086) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 16443031590) (lf 1958119) (lf 1958119))) (node (node (lf 5570207763) (lf 981883680853491723) (lf 891797395594592282) (lf 5570207763)) (node (lf 3154468903) (lf 8486511163792654336024) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1008916274136809536) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437688) (lf 87970057289736) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1261025489527668744) (lf 1144016568389681159) (lf 891813892295540772) (lf 1261025489527668744)) (node (lf 11437512784544503480342) (lf 8265123224305089069100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 9371972920119112007752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 7453160222693544607756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3342687) (lf 7453232284685629177876) (lf 1597579)) (node (lf 1008894837821472912) (lf 1026940568519524363) (lf 891817192172601406) (lf 1008894837821472912)) (node (lf 125907571876035) (lf 9371972909123995729972) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 1103473177297993736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 94567463469188) (lf 1026904284635267079) (lf 7674728322658879438870) (lf 94567463469188)) (node (lf 101166882275492) (lf 1035911484024471576) (lf 114362497499206) (lf 101166882275492)) (node (lf 1663051) (lf 1117019159478976566) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 1103503967247908926) (lf 15973613744) (lf 15973613744))) (node (node (lf 5704425491) (lf 1144013270727770164) (lf 7010510433512864399392) (lf 5704425491)) (node (lf 35737416605713) (lf 837764092583657516) (lf 35737416605713) (lf 35737416605713)) (node (lf 186922681647124) (lf 1035944469373550656) (lf 186922681647124) (lf 186922681647124)) (node (lf 140204243271902) (lf 882806691161735176) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 828750302635262088) (lf 123151745286151) (lf 7010528451209908797478) (lf 828750302635262088)) (node (lf 105015911276715) (lf 98961147215924) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364418639) (lf 1026940568519524428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 7453205258689818394636) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 107762072190996) (lf 10000343173)) (node (lf 15235113123) (lf 1117018059967332359) (lf 1071965575314260038) (lf 15235113123)) (node (lf 56630151028807) (lf 5100798006) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 1103472078591655956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 900814492534374444) (lf 6051252716781923729434) (lf 1695883)) (node (lf 12550758563) (lf 1026904284635594776) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 8412616119798322495546) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 5903588682303826657288) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 123154362794038) (lf 7305766425083811184672) (lf 954846693886673028)) (node (lf 3557187603) (lf 9150422824656682041388) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419007622332438) (lf 1144037459110920256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 7674728314962298044424) (lf 3547567) (lf 3547567))) (node (node (lf 2214813717) (lf 954873081225707592) (lf 8781505954281794551846) (lf 2214813717)) (node (lf 35738356244511) (lf 9371783757939645825076) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699612367) (lf 8412697198885266473044) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424567) (lf 96766418878476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3359103) (lf 7010456384819777716246) (lf 1368199)) (node (lf 12148121765) (lf 7379472332187444281368) (lf 882809987549134910) (lf 12148121765)) (node (lf 118211393151171) (lf 116553870311478) (lf 118211393151171) (lf 118211393151171)) (node (lf 1621361843598295112) (lf 1103486372645683226) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 3288604689) (lf 837768490630152203) (lf 7453250302382673575962) (lf 3288604689)) (node (lf 95119232770189) (lf 1143997876692156440) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9371909862027747311674) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 82472499068936) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 102259682131979) (lf 909815092638990368) (lf 118207768879251)) (node (lf 103916265447589) (lf 954857684640301100) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909840411) (lf 8412670170690432434248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 936823496263729160) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 123154362794060) (lf 12349423658) (lf 6375596059)) (node (lf 139650796044446) (lf 9150485879449511854132) (lf 139650796044446) (lf 139650796044446)) (node (lf 193520556703776) (lf 8412724221582542372950) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440961) (lf 891789699013197836) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 84672327663636) (lf 548899)) (node (lf 4362346513) (lf 1008923973335646294) (lf 107763951239216) (lf 4362346513)) (node (lf 14161600707) (lf 9371909858729212428340) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 9150612004428334268512) (lf 1859779) (lf 1859779))) (node (node (lf 1155211) (lf 83572212367384) (lf 96767089967126) (lf 1155211)) (node (lf 1035923583015338118) (lf 8486313005409049673752) (lf 8781541999571487998020) (lf 1035923583015338118)) (node (lf 12101532530700077023240) (lf 1008926169741606966) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114718439) (lf 1103492970789290026) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 1026919677798285319) (lf 909811794104107034) (lf 10403094675)) (node (lf 11879702699) (lf 9150611964845915668504) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 116553870311488) (lf 14430150867) (lf 14430150867)) (node (lf 2007229) (lf 90169080578056) (lf 2007229) (lf 2007229))) (node (node (lf 88520954929289) (lf 109960223064128) (lf 104464611000356) (lf 88520954929289)) (node (lf 16711622809) (lf 8412724198492798189612) (lf 16711622809) (lf 16711622809)) (node (lf 123160135155924) (lf 1008922871206674508) (lf 123160135155924) (lf 123160135155924)) (node (lf 3244321) (lf 828747003226963980) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7453277320681902964756) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1144034161180262490) (lf 104465953521726) (lf 2885984291)) (node (lf 125907571875973) (lf 102258876825654) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788124324) (lf 1103492968507588616) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 385041) (lf 1035911486239457304) (lf 108861718052886) (lf 385041)) (node (lf 101166882259080) (lf 7379535382582227583000) (lf 999907975907491910) (lf 101166882259080)) (node (lf 981897982089117834) (lf 102259682181178) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 16443277380) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 9060220982) (lf 93469226123296) (lf 46732801155093)) (node (lf 1369129474381430800) (lf 954857684640120876) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510330671253) (lf 1008923970718318656) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148553160883421374) (lf 12349145096) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3959644179) (lf 125351036977163) (lf 792724800862027814) (lf 3959644179)) (node (lf 855787295844221098) (lf 1008905279020384308) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105785658228184424395685918) (lf 1035951066443415628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 7010501415318493364236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 108861583835156) (lf 11074117765)) (node (lf 55528894275619) (lf 1144039659006836836) (lf 13960151120) (lf 55528894275619)) (node (lf 56630687883331) (lf 123151745286198) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 1103489670777962516) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433759) (lf 94567328743468) (lf 7231844337501482516506) (lf 1433759)) (node (lf 26941055131661) (lf 900803493458673688) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 963872580610654266) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 5682263782215928414216) (lf 2040053) (lf 2040053))) (node (node (lf 954862087250813060) (lf 125353654517814) (lf 8781505950983259668512) (lf 954862087250813060)) (node (lf 12148170915) (lf 954857684640202796) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 1117019159478976576) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 7453376393276635529224) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888104259596) (lf 981894678989979720) (lf 108862791794726) (lf 1279039888104259596)) (node (lf 69823350956087) (lf 963869282075672628) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161194702) (lf 9150593983432754987092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3391803) (lf 936849886958714892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 693636812966674454) (lf 40133852274697)) (node (lf 15369412773) (lf 8043555118842196099096) (lf 8191246185913173721150) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 125351037075510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973761226) (lf 1103473178908606496) (lf 15973761226) (lf 15973761226))) (node (node (lf 10805715085) (lf 98965375156276) (lf 855785094605422618) (lf 10805715085)) (node (lf 103915728511117) (lf 8412670144302153367576) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 8486511182484352008250) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 7010456377123196321800) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 981886979388424203) (lf 122056528871456) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 1026915279751970860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558295504352788506) (lf 8412679177889687191624) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 999873891047030792) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 125353654517836) (lf 7453367404769078444074) (lf 10805829787)) (node (lf 35738356162593) (lf 981883680853688372) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095056) (lf 8486529212276024311894) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227973) (lf 114358605185036) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7231844334202947633172) (lf 1204357)) (node (lf 53330676293649) (lf 1035945571099918422) (lf 111062486171696) (lf 53330676293649)) (node (lf 8338874188302428700867) (lf 9150566944242804670516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806341) (lf 9372063005305799114848) (lf 6778806341) (lf 6778806341))) (node (node (lf 1155085) (lf 83567984181259) (lf 12349259798) (lf 1155085)) (node (lf 12416589991) (lf 83567179120664) (lf 114362363281476) (lf 12416589991)) (node (lf 114912455614601) (lf 1144034160575987766) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718439) (lf 1103503966308384816) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1035926879402246196) (lf 122056126218266) (lf 12013723795)) (node (lf 11745452199) (lf 9372062965723380514840) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 125351037075520) (lf 14698602707) (lf 14698602707)) (node (lf 69826975096895) (lf 91268592222216) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 101715631349909) (lf 116557292929088) (lf 108862657576996) (lf 101715631349909)) (node (lf 1414164371814629418) (lf 9150611975841031946284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701915) (lf 1144030862041055308) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 7453178237092054122508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 12349243412) (lf 2483101701)) (node (lf 11208532131) (lf 1035951068658057312) (lf 13154844740) (lf 11208532131)) (node (lf 1026930679425286276) (lf 963872580610506806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 134699302060040) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 1143997877296545816) (lf 8191264178321450680342) (lf 81605370723245044590002182)) (node (lf 10994520702001000833034) (lf 9150422813661565763608) (lf 13556842570) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 1008908577555349562) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 16443326538) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190675) (lf 9060319286) (lf 96767761055776) (lf 99516071190675)) (node (lf 11879686289) (lf 1026915279751790636) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1008926169741606976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 7305766411889671651336) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 136348502523968) (lf 12349390886) (lf 120407194820755)) (node (lf 855786745484361882) (lf 1144013269854765108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025162959) (lf 1117018059967332428) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 7010510422517748121612) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 8191264177221939052564) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 1144040758518464614) (lf 15973417070) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 139646432968758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 1103473178237517846) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 1026915279751708683) (lf 87971265249306) (lf 1187857)) (node (lf 3020251149) (lf 8412616101106624823320) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 1035930175722324026) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 139646432886791) (lf 882793494874718240) (lf 47830836387863)) (node (lf 837768498751226002) (lf 1116987273641459756) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568553951430) (lf 963880277192048712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 8781541966586139164680) (lf 3178765) (lf 3178765))) (node (node (lf 156132798791692) (lf 1035937874518523976) (lf 122056931524646) (lf 156132798791692)) (node (lf 69823216705591) (lf 1035926877187342388) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918370892693662) (lf 9371972926716181774420) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162431) (lf 7453340366678639755276) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205143286557491204) (lf 136348502523915) (lf 7453205264187376533526) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 9150359763266782461976) (lf 111063425695806) (lf 125906229436549)) (node (lf 1646665) (lf 963886874261880886) (lf 1646665) (lf 1646665)) (node (lf 130857051963562) (lf 1103473179177041956) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11879456905) (lf 98965106819124) (lf 7453340374375221149722) (lf 11879456905)) (node (lf 846773498580123788) (lf 8043744270026546003992) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448521) (lf 9371972912422530613306) (lf 14027448521) (lf 14027448521)) (node (lf 16577781975) (lf 84671522357256) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1008908580441292858) (lf 828753601907441700) (lf 1253401)) (node (lf 9002857885867424645268) (lf 8265096202707324796972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733373595) (lf 8412697192288196706376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490073) (lf 7010429357724455305228) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 136347495530507) (lf 111062083518506) (lf 10671579287)) (node (lf 1441187619047604256) (lf 1116991671688069172) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709823778976) (lf 9371981935014948159574) (lf 123709823778976) (lf 123709823778976)) (node (lf 3293511) (lf 828744804740546580) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 6125012668180596998164) (lf 286725)) (node (lf 14966841503) (lf 1026937269984591883) (lf 130853293113386) (lf 14966841503)) (node (lf 5033746499) (lf 8412670159695316156468) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 9371954915616207143002) (lf 15504023779) (lf 15504023779))) (node (node (lf 13490135177) (lf 83571943850008) (lf 90170020102166) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 7379508360984463310872) (lf 122058542137406) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1144030862041055286) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 16443015204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 954862086377865268) (lf 882790196339834906) (lf 1204243)) (node (lf 3288719399) (lf 8412697165899917639704) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 954873077803057216) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233924214) (lf 7305631303900850290696) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527685140) (lf 1116994971229945914) (lf 93469494558756) (lf 1261025489527685140)) (node (lf 11437512784544503578662) (lf 8486466138791496826924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 9371954905720602493000) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 81373255860236) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3244383) (lf 720657311219318804) (lf 1597575)) (node (lf 1008894837821472912) (lf 1144031961552699403) (lf 11812012080) (lf 1008894837821472912)) (node (lf 55531042086981) (lf 9371954894725486215220) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1103464381204840456) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774698310208405636) (lf 1008889888475185176) (lf 104463671476246) (lf 774698310208405636)) (node (lf 12416491657) (lf 981868287690719256) (lf 130855037943876) (lf 12416491657)) (node (lf 110514207752328) (lf 1035953265466703926) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040730801) (lf 16443179112) (lf 16040730801) (lf 16040730801))) (node (node (lf 1220629) (lf 1144013269854748679) (lf 90170691190816) (lf 1220629)) (node (lf 16040583343) (lf 8264952087519248678956) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 981901273039798336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884026638398) (lf 93467615510536) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 828750302635278484) (lf 119855827861568) (lf 122056797306916) (lf 828750302635278484)) (node (lf 105016045559963) (lf 837768490630168628) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 1117010363385823308) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 7010483400919983849484) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 7305793440084505690132) (lf 4630814725)) (node (lf 12013854883) (lf 1144037459715145824) (lf 13289062470) (lf 12013854883)) (node (lf 47833655337027) (lf 1116994970222805046) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214755541699262988326) (lf 1103478675124649996) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695889) (lf 94567328563244) (lf 122055857782806) (lf 1695889)) (node (lf 12550774955) (lf 963853888912883736) (lf 14899019870) (lf 12550774955)) (node (lf 1695823) (lf 900822185156345914) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 134705073422430) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 119852807667723) (lf 936849888300892192) (lf 117110136316053)) (node (lf 3691421747) (lf 837764093791649836) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1026943867054456896) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 855758702970912776) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621706) (lf 139647305891904) (lf 7453340380972290916390) (lf 981886983952621706)) (node (lf 1564735) (lf 8264979113515059462196) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 8043744303011894837332) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522869) (lf 93467883945996) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3187075) (lf 9932963860) (lf 581639)) (node (lf 15369281699) (lf 774702702415675416) (lf 7453367415764194721854) (lf 15369281699)) (node (lf 118211393167559) (lf 1026930672914726966) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 134700241584150) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 7010510430214329516058) (lf 2214731785)) (node (lf 97318390292645) (lf 1008889885857775640) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 9150539925943575281722) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 7305586267904576503816) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279848181766) (lf 102263910039610) (lf 891800694129475616) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 8412616112101741101100) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798001593970114710) (lf 1117002666804346952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 8781559980984648679432) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 117656804573260) (lf 96768432144426) (lf 6375612447)) (node (lf 140200551866527) (lf 7896107282434980642868) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556818464) (lf 8486484176279750525014) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 107761535320076) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 7305604288900155785236) (lf 548875)) (node (lf 4362346527) (lf 1144030862645379156) (lf 999900284157935664) (lf 4362346527)) (node (lf 14161584323) (lf 8043744285419708792884) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 9371981937213971415130) (lf 1892579) (lf 1892579))) (node (node (lf 221195) (lf 837753102903230488) (lf 7453250300183650320406) (lf 221195)) (node (lf 88859811120685952352403462) (lf 8043591147639215128600) (lf 1071961172301643838) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1035945568885194806) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089199) (lf 1103503965637296166) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 981883684142137396) (lf 7674755346455666966554) (lf 1812127763)) (node (lf 4228243499) (lf 9150593950447406153752) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1026930672914726976) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 8191075019440519381000) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88520954929301) (lf 1144016568994218042) (lf 909828290805055524) (lf 88520954929301)) (node (lf 12416622745) (lf 8412697176895033917484) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 9150620998433449492552) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 82472767504396) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3375457) (lf 91269397528596) (lf 1335443)) (node (lf 123156108083344) (lf 1117012563415990362) (lf 909831590682116158) (lf 123156108083344)) (node (lf 125908377182403) (lf 9150620987438333214772) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370116) (lf 134702523547656) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 139275) (lf 1026904286984699928) (lf 107762206408726) (lf 139275)) (node (lf 96768164659336) (lf 1116976278525100056) (lf 122059079008326) (lf 96768164659336)) (node (lf 13893198019) (lf 1144040757645852726) (lf 13893198019) (lf 13893198019)) (node (lf 15973613744) (lf 134702925938750) (lf 15973613744) (lf 15973613744))) (node (node (lf 46732801122323) (lf 102263641554998) (lf 7453232291282698944544) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 94562295398444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 1117009263874179136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204243271870) (lf 891813890416492552) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 123154362794048) (lf 7453250308979743342630) (lf 1269787)) (node (lf 105015911276699) (lf 954862082686631988) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418591) (lf 1117012562409111628) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 7674566187574735667212) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 8191237155624174780436) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1117018060974129252) (lf 936859785516154954) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 116553870213174) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 1103478675661520916) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 94563100622855) (lf 6125039693076896153626) (lf 1302663)) (node (lf 6862972516324592599178) (lf 1035911484024553496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 9150485882748046737466) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7010393326728413020168) (lf 1859763) (lf 1859763))) (node (node (lf 954862087250813074) (lf 123151745204235) (lf 7453340377673756033056) (lf 954862087250813074)) (node (lf 3959873587) (lf 9371783753541599313964) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1035953265466703936) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3383707) (lf 107761266884616) (lf 3383707) (lf 3383707))) (node (node (lf 2214813709) (lf 954873081494143048) (lf 7305793449980110340134) (lf 2214813709)) (node (lf 69823350956091) (lf 900818886352961588) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612319) (lf 9150566961834990714964) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473719) (lf 855785093665898508) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3383707) (lf 7453178242589612261398) (lf 1630343)) (node (lf 11611185285) (lf 774702703892070424) (lf 7453376422963449479230) (lf 11611185285)) (node (lf 127008023044291) (lf 117653516156982) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040878283) (lf 1103492969715548186) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436088337) (lf 837768496066019380) (lf 93468823470106) (lf 5436088337)) (node (lf 103915460059277) (lf 7896161310237346398232) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 8412697184591615311930) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 675614717875765256) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171548823) (lf 954865381221548043) (lf 8781559994178788212768) (lf 118208171548823)) (node (lf 103916265447573) (lf 963864884029259820) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154224275530) (lf 9150539933640156676168) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 122054918258696) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 123151745384459) (lf 999900283755282474) (lf 4228112407)) (node (lf 1144019321196232862) (lf 9371846808334429126708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025212113) (lf 8486511197877514797142) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506497) (lf 7674755338759085572108) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 6125039689778361270292) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1008923970718318603) (lf 7453376415266868084784) (lf 6510092321)) (node (lf 15235342531) (lf 8265123228703135580212) (lf 15235342531) (lf 15235342531)) (node (lf 1859747) (lf 9371972933313251541088) (lf 1859747) (lf 1859747))) (node (node (lf 1269899) (lf 900803497418096664) (lf 855785094336987158) (lf 1269899)) (node (lf 11879637157) (lf 9150395792063801491480) (lf 7674755369545411149892) (lf 11879637157)) (node (lf 12101532530700077006856) (lf 1026940568519524406) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911055) (lf 16443064362) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 1026919680147488820) (lf 8781559990880253329434) (lf 12013707411)) (node (lf 11879702695) (lf 9371972893730832941080) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 117653516156992) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 6272640657369000624136) (lf 1810621) (lf 1810621))) (node (node (lf 101715631349911) (lf 109960491499584) (lf 7305793448880598712356) (lf 101715631349911)) (node (lf 136351858458776) (lf 9150593961442522431532) (lf 136351858458776) (lf 136351858458776)) (node (lf 1826911) (lf 1026937269984591948) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 7010456379322219577356) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3514795) (lf 96766955749396) (lf 1089541)) (node (lf 2886000675) (lf 1144034160575987723) (lf 891820490707484740) (lf 2886000675)) (node (lf 125908377182341) (lf 900822184887795766) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 1103496267042521096) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 1035911486507892760) (lf 891795196571336726) (lf 647185)) (node (lf 1400875) (lf 837753098675372056) (lf 114362765934666) (lf 1400875)) (node (lf 44535388921925) (lf 954865381221597242) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 1103503967650562116) (lf 974899) (lf 974899))) (node (node (lf 3556941829) (lf 4295409675) (lf 828759099197227040) (lf 3556941829)) (node (lf 11879702701) (lf 963864884029079596) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 1026938369496236096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 999900281473581064) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 125353654517824) (lf 855785095410728998) (lf 6107389979)) (node (lf 855787295844221082) (lf 1026919677798301748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195735) (lf 1117015860944044108) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244337) (lf 7231862344203410636812) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 891794097059708948) (lf 13221601413)) (node (lf 29140078338053) (lf 1117019160485757030) (lf 114361558171728) (lf 29140078338053)) (node (lf 56630687948871) (lf 125351036977206) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 16442884116) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 963864887317676076) (lf 7305631313796454940698) (lf 1695903)) (node (lf 3288703019) (lf 7822320290746845429784) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 981886979388571706) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 5903624711100845686792) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 126453166161974) (lf 7305793446681575456800) (lf 1237015)) (node (lf 12148170899) (lf 981879282807078956) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1144040757645852736) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 7674737322161552801800) (lf 3260681) (lf 3260681))) (node (node (lf 156132798840852) (lf 1008916276754251848) (lf 7674755353052736733222) (lf 156132798840852)) (node (lf 69823350956079) (lf 981883680853590068) (lf 69823350956079) (lf 69823350956079)) (node (lf 8265145767599913156766) (lf 9371954912317672259668) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440955) (lf 12349177868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 6493974572352735019030) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 8264916047727113371672) (lf 891817186803892286) (lf 15369281669)) (node (lf 8486466154191170060422) (lf 126450682921014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15973761194) (lf 1103486373048336416) (lf 15973761194) (lf 15973761194))) (node (node (lf 11879456909) (lf 900818890580885556) (lf 909828290133966874) (lf 11879456909)) (node (lf 103915460010125) (lf 8486457120597125791768) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 9150593969139103825978) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130775) (lf 7231817306008113594376) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 981886982677020730) (lf 10738270240) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 1035922479140929580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765570287405265141786) (lf 8486466154184659615816) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 1071931485487693832) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 126450682920971) (lf 7453376411968333201450) (lf 10805829783)) (node (lf 175926223028272) (lf 1008905279020564532) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709958095008) (lf 9150611998930776129622) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162439) (lf 122055186694156) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 7305631310497920057364) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 1117010364392734806) (lf 8191264192615101841456) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 9371927873127721943092) (lf 1613893) (lf 1613893)) (node (lf 6778806309) (lf 9150621013826612281444) (lf 6778806309) (lf 6778806309))) (node (node (lf 3020038157) (lf 954846692946640920) (lf 999900282413105174) (lf 3020038157)) (node (lf 11879637129) (lf 900803493190090776) (lf 8191291225207982391364) (lf 11879637129)) (node (lf 114912455598217) (lf 1026943867054456886) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 134702926594110) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 1035926879670681652) (lf 10335617050) (lf 14161207443)) (node (lf 12819226795) (lf 810742494550982700) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 126450682921024) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 747672311913824264) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094446217) (lf 116553870213131) (lf 8191246171619522560036) (lf 101715094446217)) (node (lf 1414164371814629402) (lf 9371972904725949218860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034719) (lf 981902372551442508) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 7674539165976971395084) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 999900282278887444) (lf 4630585349)) (node (lf 11476967587) (lf 1117015860944044039) (lf 999906881764573252) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 981886979388424246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 1103466580496564236) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187979) (lf 1143997876691730443) (lf 909809595080851478) (lf 1187979)) (node (lf 10994520702000933650442) (lf 9371783742546483036184) (lf 130855440597066) (lf 10994520702000933650442)) (node (lf 5167996941) (lf 1026922976333267002) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 16443375696) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235091) (lf 5100716043) (lf 855785095008075808) (lf 117108257235091)) (node (lf 1450157) (lf 1116987273641377836) (lf 1450157) (lf 1450157)) (node (lf 1098999269653250196) (lf 1026940568519524416) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3252619) (lf 7453340364479616499720) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 136347495432203) (lf 999900283486847014) (lf 120409073901723)) (node (lf 12685107381) (lf 837768491032854580) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 1144039658134208588) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391797) (lf 7453232280287582666764) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3449251) (lf 909808495569223700) (lf 1105927)) (node (lf 10773348923200854310916) (lf 1144050653854679160) (lf 122058139566174) (lf 10773348923200854310916)) (node (lf 98531217821735768226848774) (lf 109956263641142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1103489670912180246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 1026915282369413164) (lf 720660609754202138) (lf 1140957193)) (node (lf 26941055082509) (lf 9150485864056349065240) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1116994970222952506) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 666607518621007880) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 139647037456438) (lf 7453376406470775062560) (lf 47832447000599)) (node (lf 1482805) (lf 1144008871808335916) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 981894675969966152) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195149) (lf 7674755336560062316552) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1117002667811340360) (lf 11140923430) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 1116991671687970868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371950412022486253726) (lf 9150621005030519259220) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211583) (lf 104463000387596) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9740205143287027277830) (lf 774702701744422923) (lf 87970996813846) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 9371720692151699734552) (lf 8191264200311683235902) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 981901273039798326) (lf 44535120453701) (lf 44535120453701)) (node (lf 827469) (lf 1103475378200330276) (lf 827469) (lf 827469))) (node (node (lf 14026940553) (lf 98961147199499) (lf 104463939911706) (lf 14026940553)) (node (lf 846771849111306380) (lf 8265105198911463276568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206735) (lf 9150620990736868098106) (lf 15101206735) (lf 15101206735)) (node (lf 1144050661371723990) (lf 693629116385280008) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 18143619768341) (lf 1026922976333217803) (lf 7010510435711887654948) (lf 18143619768341)) (node (lf 30239992635415) (lf 8412670155297269645356) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 9150566955237920948296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 7231790286609372577804) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 136348770959436) (lf 909820590197129258) (lf 12819095707)) (node (lf 175926222913568) (lf 1144013269854945332) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 9372062999808240975958) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7231799298206673846292) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 828747003763834900) (lf 548869)) (node (lf 8191210140627843104918) (lf 1035944471588290644) (lf 855785096081817648) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 8486457135990288580660) (lf 5570617411) (lf 5570617411)) (node (lf 1876195) (lf 9150612001129799385178) (lf 1876195) (lf 1876195))) (node (node (lf 7379382255801213173892) (lf 83566507786251) (lf 7010510428015306260502) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 810731500911099928) (lf 12751536190) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 981902372551442486) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291503) (lf 1103503965503078436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 963869285364187188) (lf 7453376403172240179226) (lf 1543675923)) (node (lf 4228259887) (lf 9371927857734559154200) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 963880277192015936) (lf 1728595) (lf 1728595)) (node (lf 25233924200) (lf 7453205256490795139080) (lf 25233924200) (lf 25233924200))) (node (node (lf 1261021641035644936) (lf 1116994970222805003) (lf 7010555471708161441828) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 9150548925446248644652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 8486529204579442917448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 5903633720499123699724) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3277151) (lf 7453223277486374420500) (lf 1204363)) (node (lf 123156108132504) (lf 1008926172358901850) (lf 130853695766576) (lf 123156108132504)) (node (lf 97926681115943860034904130) (lf 8486529193584326639668) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1103466580228128776) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174300680324) (lf 1008889885857349643) (lf 8191210135125922136086) (lf 79174300680324)) (node (lf 12416589961) (lf 1008889885857595416) (lf 999906876395864132) (lf 12416589961)) (node (lf 114362699792520) (lf 1117018059967332406) (lf 114362699792520) (lf 114362699792520)) (node (lf 1949904) (lf 1103490773108179006) (lf 1949904) (lf 1949904))) (node (node (lf 1677893651) (lf 1144013270459334708) (lf 8191093047033168429088) (lf 1677893651)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1008922871206674496) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 96766150443016) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828746454143238280) (lf 119852807749643) (lf 11006705700) (lf 828746454143238280)) (node (lf 103916399648939) (lf 98960341909556) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364451415) (lf 1144031961552699468) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 7231844329804901122060) (lf 3162411) (lf 3162411)))) (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 7453367392674450538516) (lf 78582687194285503361908741)) (node (lf 15235080355) (lf 1144037459110920203) (lf 999907981276201030) (lf 15235080355)) (node (lf 56629748359235) (lf 1144016568389681206) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 16442818572) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 837764092583575563) (lf 10067181590) (lf 1302667)) (node (lf 11745452195) (lf 981868287690801176) (lf 15972810856) (lf 11745452195)) (node (lf 5436465227) (lf 7896107285733515526202) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 119856096297014) (lf 12349341728) (lf 117110136283269)) (node (lf 3959857203) (lf 8264979109117012951084) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672326) (lf 1035951066443415616) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3457285) (lf 7305793433487435923464) (lf 3457285) (lf 3457285))) (node (node (lf 981886983751221386) (lf 109956263641095) (lf 104464745218086) (lf 981886983751221386)) (node (lf 35738356244535) (lf 8412553066105004310580) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612375) (lf 9150548947436481200212) (lf 140202699612375) (lf 140202699612375)) (node (lf 3359031) (lf 7010555458514021908492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3219847) (lf 130851816718356) (lf 1122439)) (node (lf 125905692565667) (lf 6862963498122637312024) (lf 7674728344649111994430) (lf 125905692565667)) (node (lf 127007486189767) (lf 1117002666804314166) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621353597059760200) (lf 1103469879971020826) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288473609) (lf 98959670804491) (lf 7453232287984164061210) (lf 3288473609)) (node (lf 103915728511147) (lf 1026904284635693080) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 9371900854828492554298) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 7453160220494521352200) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 900822189115768890) (lf 7674755349754201849888) (lf 84023517546408279781031942)) (node (lf 103915996995733) (lf 9150485875051465343020) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1144024264971223112) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 114358336749576) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 117653516156939) (lf 855785095679164458) (lf 2080595991)) (node (lf 105015844126878) (lf 8265042163909842763828) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457250336) (lf 9150566962934502342742) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375425) (lf 7453376395475658784780) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7453178241490100633620) (lf 286739)) (node (lf 4362346521) (lf 1144030862041055243) (lf 7453340386469849055280) (lf 4362346521)) (node (lf 15235326147) (lf 8265105214304626065460) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 9372063002007264231514) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 83571943931928) (lf 93468555034646) (lf 352267)) (node (lf 11745419427) (lf 8264952076524132401176) (lf 108864805060676) (lf 11745419427)) (node (lf 57729796874249) (lf 1117010363385823286) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958095) (lf 134701315325990) (lf 1958095) (lf 1958095))) (node (node (lf 5570224147) (lf 1008905279020367879) (lf 111061009776666) (lf 5570224147)) (node (lf 4228243495) (lf 9371954879332323426328) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 1117002666804314176) (lf 5839151171) (lf 5839151171)) (node (lf 16712106168) (lf 720650714149552136) (lf 16712106168) (lf 16712106168))) (node (node (lf 84122774184073) (lf 1144016568389681163) (lf 12349374500) (lf 84122774184073)) (node (lf 16711622837) (lf 9150566939844758159404) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 9371981927318366765128) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 6125012663782550487052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7453250299084138692628) (lf 1597587)) (node (lf 1335331) (lf 1117012562409111563) (lf 12752191550) (lf 1335331)) (node (lf 125908377215173) (lf 9371981916323250487348) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370084) (lf 1103486371437723656) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 139271) (lf 1026904284635267083) (lf 882787997316579350) (lf 139271)) (node (lf 101166211170440) (lf 1143997876691976216) (lf 13288407110) (lf 101166211170440)) (node (lf 14698537163) (lf 1144050653250650166) (lf 14698537163) (lf 14698537163)) (node (lf 1704112) (lf 1103490773510832196) (lf 1704112) (lf 1704112))) (node (node (lf 3556974613) (lf 102258474139659) (lf 91270202834976) (lf 3556974613)) (node (lf 1369121227842879504) (lf 900814488306368556) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681532436) (lf 1144030862041055296) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204243140798) (lf 909828288926007304) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3959676955) (lf 123151745286155) (lf 7453277330577507614758) (lf 3959676955)) (node (lf 105015911211163) (lf 963869282075590708) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 1144034160575987788) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 87970325725196) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 882786897804951572) (lf 13221568645)) (node (lf 1351717) (lf 1117018059967332363) (lf 13557497930) (lf 1351717)) (node (lf 47834057990211) (lf 117653516058678) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143297191) (lf 134702523645972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 94567060308012) (lf 828750302701420570) (lf 1433735)) (node (lf 1417261) (lf 1116976278525181976) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9371846811632964010042) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 125353386082358) (lf 104464342564896) (lf 7822230218758660702340)) (node (lf 3691405347) (lf 900814488306450476) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 1117018059967332416) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 8191237149027105013768) (lf 3178761) (lf 3178761))) (node (node (lf 1812111373) (lf 963880280480464968) (lf 8191237165519779430438) (lf 1812111373)) (node (lf 35738356211759) (lf 98961147297844) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699579599) (lf 9371927890719907987540) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522871) (lf 882806691430170636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3408255) (lf 84672461881366) (lf 1122313)) (node (lf 15369347237) (lf 7822194189957278826520) (lf 7674737351848366751806) (lf 15369347237)) (node (lf 127008023109831) (lf 119852807847990) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040878251) (lf 1103503964831989786) (lf 16040878251) (lf 16040878251))) (node (node (lf 5436219409) (lf 98965106720820) (lf 7453277323980437848090) (lf 5436219409)) (node (lf 103915728511141) (lf 8043735262827291246616) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 5903651732698609958920) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 963872583899070522) (lf 114359947362336) (lf 118208171532435)) (node (lf 101716973625493) (lf 981879282807177260) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275482) (lf 8043744296414825070664) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 9127657480) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 125353386082380) (lf 7453340383171314171946) (lf 6375596055)) (node (lf 139650795946142) (lf 954862082686812212) (lf 139650795946142) (lf 139650795946142)) (node (lf 123710025113761) (lf 9150593984532266614870) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 111060070252556) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 828750302298767380) (lf 1106053)) (node (lf 53328528744465) (lf 1026938371845161046) (lf 108863462883376) (lf 53328528744465)) (node (lf 14161633475) (lf 8412697181293080428596) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 9150621011627589025888) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 900803497686532120) (lf 891813891356016662) (lf 1400971)) (node (lf 12416508069) (lf 9371756720948718764056) (lf 111063828348996) (lf 12416508069)) (node (lf 114912455614661) (lf 1035947767908483126) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718415) (lf 1103486374122078256) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 1026919677798285323) (lf 114359544709146) (lf 14161191059)) (node (lf 12819243183) (lf 9150620972045170425880) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 119852807848000) (lf 14295916739) (lf 14295916739)) (node (lf 16376365244) (lf 7010510420318724866056) (lf 16376365244) (lf 16376365244))) (node (node (lf 101715094462601) (lf 9060319296) (lf 7453367401470543560740) (lf 101715094462601)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1035944469373550668) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7231817308207136849932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3539297) (lf 855785094202769428) (lf 872488965)) (node (lf 3422871587) (lf 1026943869403299936) (lf 909834889216999492) (lf 3422871587)) (node (lf 1026937276696404162) (lf 102259682132022) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029942616135) (lf 16442785800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 1116976279532273688) (lf 7674755344256643710998) (lf 647199)) (node (lf 90067113590792198824411146) (lf 7822257240352062128152) (lf 936859780147445834) (lf 90067113590792198824411146)) (node (lf 5436448843) (lf 963872580610555962) (lf 5436448843) (lf 5436448843)) (node (lf 811059) (lf 134703328591940) (lf 811059) (lf 811059))) (node (node (lf 5704687637) (lf 9328656438) (lf 7010555469509138186272) (lf 5704687637)) (node (lf 11879702701) (lf 981879282806997036) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 1117010363385823296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 101164197412872) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 126452897726528) (lf 891813892429758502) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 1035926877187260468) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202833862875) (lf 1144037459110920268) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260721) (lf 7453223273088327909388) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 7674755343157132083220) (lf 11074183301)) (node (lf 55528894341157) (lf 1117019160754192486) (lf 14899675230) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 126450682822710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 134700107366420) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695919) (lf 1008900883591462956) (lf 7453205266386399789082) (lf 1695919)) (node (lf 24741897609229) (lf 8043681219631762702360) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1008908577555447866) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 828743704423596040) (lf 2007253) (lf 2007253))) (node (node (lf 47830433718291) (lf 136348502523958) (lf 7453367399271520305184) (lf 47830433718291)) (node (lf 12550824099) (lf 1008900880973955116) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 1144050653250650176) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293449) (lf 108860778528776) (lf 3293449) (lf 3293449))) (node (node (lf 156132798840844) (lf 1026930675263766600) (lf 111061815083046) (lf 156132798840844)) (node (lf 34638576148527) (lf 1008905279020466228) (lf 34638576148527) (lf 34638576148527)) (node (lf 9371954918371161194654) (lf 8486529211176512684116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3506491) (lf 999900281742016524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943604235) (lf 828750302432985110) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 8412490000317058220056) (lf 8781541996272953114686) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 136347495530550) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15973564586) (lf 16442982432) (lf 15973564586) (lf 15973564586))) (node (node (lf 14026940557) (lf 900818886352863243) (lf 12349292570) (lf 14026940557)) (node (lf 846773498580123812) (lf 9150539907251877609496) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396576851988690042896) (lf 9371954898024021098554) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 7453178234893030866952) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191877664902) (lf 1008908577555300359) (lf 130852622024736) (lf 963857191877664902)) (node (lf 9002839869819446395028) (lf 1116987273641558060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 9371909869724328706120) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408153) (lf 6124985642184786214924) (lf 3408153) (lf 3408153))) (node (node (lf 12819112095) (lf 126453166161996) (lf 108863060230186) (lf 12819112095)) (node (lf 175926223028256) (lf 1026919677798481972) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714698912) (lf 9371972927815693402198) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227975) (lf 9396092940) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 7453205263087864905748) (lf 1597573)) (node (lf 123705863954585) (lf 1117010363385823243) (lf 909823888732012592) (lf 123705863954585)) (node (lf 46734412161093) (lf 8412724202890844700724) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 9371981942711529554020) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5167751181) (lf 954846693215076376) (lf 101165136936982) (lf 5167751181)) (node (lf 12416508041) (lf 83567984427032) (lf 936856481612562500) (lf 12416508041)) (node (lf 114362699792580) (lf 1035951066443415606) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911023) (lf 134703329247300) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 130852219371546) (lf 12013756563)) (node (lf 16040452267) (lf 810742496027377708) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 136347495530560) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 8781397851398063046664) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715631349897) (lf 117656804573248) (lf 111061680865316) (lf 101715631349897)) (node (lf 1414164371814563866) (lf 9150620983040286703660) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 1008923970718318668) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 84671790792716) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 7231979442191768993812) (lf 2483134469)) (node (lf 12013838499) (lf 1117015861950873696) (lf 107764488405060) (lf 12013838499)) (node (lf 1026937276495052932) (lf 1008908577555300406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 56631493189671) (lf 1103469879031496716) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187975) (lf 1143997877564981272) (lf 8781559988681230073878) (lf 1187975)) (node (lf 11745468587) (lf 900803493190172696) (lf 13959495760) (lf 11745468587)) (node (lf 44535388872717) (lf 1035930175722225722) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 16443490398) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 116553870131211) (lf 882806692772347936) (lf 117110136283283)) (node (lf 11879686289) (lf 1144008871808253996) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 1035947767908483136) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 7674701293364533772296) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 136348770959424) (lf 101166210678822) (lf 120409073868947)) (node (lf 12685107373) (lf 837768491838160948) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162911) (lf 1117019159478976588) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424565) (lf 91268860657676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3473785) (lf 8781559987581718446100) (lf 73735)) (node (lf 10773348927598900822020) (lf 1144050653250650123) (lf 1071978769453793374) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 963880277192015926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1103490770423824406) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 1035922481355735084) (lf 7305649328194964455450) (lf 2214731789)) (node (lf 3288703013) (lf 9371846792941266337816) (lf 3288703013) (lf 3288703013)) (node (lf 14966989007) (lf 1144016568389828666) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 139646432886795) (lf 7674737335355692335136) (lf 47832447049751)) (node (lf 169328347856932) (lf 900814488574951468) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951382) (lf 1008916274136842312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 111059801817096) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 1117002668079775816) (lf 130853024677926) (lf 2214846491)) (node (lf 96114251527134608856825886) (lf 1144013269854847028) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 9371981933915436531796) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 8191210129628363997196) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13490004101) (lf 810731504870522904) (lf 720658410730946582) (lf 13490004101)) (node (lf 1368103) (lf 810731499434704920) (lf 909831585313407038) (lf 1368103)) (node (lf 57729259987013) (lf 1008922871206674486) (lf 57729259987013) (lf 57729259987013)) (node (lf 827437) (lf 1103478676735262756) (lf 827437) (lf 827437))) (node (node (lf 11879587985) (lf 98965375254580) (lf 8191210137324945391642) (lf 11879587985)) (node (lf 846773498580074636) (lf 8412679151501408124952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206729) (lf 9371981919621785370682) (lf 15101206729) (lf 15101206729)) (node (lf 2039929) (lf 828750301493461000) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1026922978950807610) (lf 7453232293481722200100) (lf 13745439023113)) (node (lf 34638307581975) (lf 9150539918246993887276) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 9371927884122838220872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 7305577262904345001996) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 963886877550231636) (lf 114360618450986) (lf 14966579355)) (node (lf 1597507) (lf 7896161325630509187124) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8412724223781565628506) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 7453160227091591118868) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p37993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c9ef54618ec202eaa2fc2cf065d4eae9d58286a8bb066c0a55449a89202ea426c869109a1aeaa27c05f289d516e1cc83dca8b34fec3da5457881211c2a2ac18128a70394a28c05f00f9513e01d8074a89b060407283052765512e07393d187e60cca9d9c05f27a220a43d18285001e00149d953d180be1d5c3b993d0a8931d9c3f0c8470fc14ede00a80bb276e1ce23d7c8290f5d1fce42a87f2a88f0444a0347fd8fca1ff23adc75b017551163b180baa8870c643535441a8620ff2a1fc10d02c10ade1cc82b6a87b14342cb856ea877165c70a5439811e0adaa1bc3cd07e950d643787d390d21f4aa19c8470f594ed604980f505e24ed2a18c85b0fd550be4148740a85b142c9cf47498e92202aa15d3310bc950a636e8702a84f21bc40dc86910354db69e487aa8fa34db43e8485b90ba216a3b4c7690175205640a883510e5201e4348806a84b05f41b05423868e0d8298ec7a7263a0cb2a10c2350f3b1e749d4541f81e6088aa0ec3f526f34de43e8541ba71a0d7aa0cc6e70b3e1c8aa0bc34706bd50561a683db0739504e07993c090d721b44359390a8230d1c1ce87d110da215c381540f89c20362a06c3270561502e27685d8a81303c43a153a38182031c9d1540780d208040b85405833e03e41114845868e2112a01c2b9280302ec9db87a8a7ff21943d353c581764f149d453fd90aa1e7a9fdc8550ea54fae03193eaa7f3018405d93c702cd21161af935b07391cf643687d08d131e7c39e88450d114fde16a82b8a7eb0d7c9f9d38d0e054fc616893ef85724fb63d493cf065d4c460259310a7d700e403a538fa71e1c0a9f4c0eb27a51d76433875c8e9b1d344358722a7cf0c249e953e5811e018c11a93d50f3b0ae43ce93e390ce1ea29e2d3c50f3d4f0e03193d48f37024c07b80a48eb71d84432875a8e87024c02480a48e6f1e6c3d187370e861d3c3fd93c2a7c31d9405d53df81761d843b287370e7a1d3c3fb93c3a78601e29eec8550fed4f6e3cd93d4a7b31e8c41487faa7af1ee419753d5846a0a1a9e9c0bb0ec21cdc3d8832ea7a301d40018160a79f219c3d953cd81324f2e26d80d8a79321543b753c78ede4f1642a87648f731d0c3dc53c3800e11629e0c09327451dae432876aa74b01d405d93a50e9d4efe4238784a77b125c21d53afa75e1e6a9ddc1e702c14ee6432879a8feb21943fa478181761e049dbc8670ec54ed602980a48f4304440b847718ee2211c3d053b382c201d49d8c76b275f21943a753ad8e861e8a9d5c7a301761d0c3b441c5812a07129d4c23505094e9e19680bb0f624e964328760a747014405252dda5b21c020e4c09503910fae36e92dc87d30fac06983e88f9f1a4c396474b8e961f3a9add35b0fa11c3636b870ca743091412386d0a73f14ac40587050e931d24430539da6e24e269c4886aa6d708442f24819a6d61d343e8881927370e7435c856ea73313042f35397836a07529cac80b068e1d243e18360a72704940d153918dba1c8a9a3d3470fa14e3e1b0938d90b21ef643487bca7172164382474590b61d143f583f4a7131d3442b870489ef1cdc40184f6a70f040411453858a1214aa9c1c6eb089a151a9c0c74910661792385c6d30e154dfe35c8360a6fb1b74382537b848200ca9bcc74d0fcd4dde2f2850910622024295537590661d243f683f6a6e7142c2b753718dd21c8a9b7c21907ed4db63a6936b8fce0fda9b4c3f7070e4d9e3f387c790da1f1a9b2c6d306a20e441ba5363900e21a44175361842a0fda9afc50d0add1efe3df83f70e8a1faa9aec86b26b721b43dd5359868a0d829abc085094d4d5636b8351028a0dd29a9c15d070d213e42786baa6a31e34404c85d10114d3e40c886d0f111dee3a4877aa69b207c41a87d6a69720149a4c86d10314d1e4368856a68b1b4c384534382ba42ca9a0c7450f960e1a99fc805101f21b4407533d8f1a4cee42e87bea6731bbc99bc15d0a914cd618e82cca667178c998c85b10ba20c2316c6d50c594cbe37483d307094cb62848528a657006c0178438a65308f417482cca64f0da408a81488ac710442b15325831a4c8e0888148a6433d9c2418f56a63f0cbc3cd931d90ca1ec298dc3bf07714c6606080c50bb2175437c8560a62f13a410185550ba91f6e43287daa62b031406a8224a62701b423986fb08e14c4603380f90332021a987c8470ee14c361de835106e54c2e06580d10065090611f82410da14c2603684e308e14c1e37886f50ba54c1603687090de61bd423c530381f207d40c98222a6031a9c357831925ff13b406c4525822e149297ec6c50d96157a97dc02f081a103c0a883690da14be62cd85e6a5ef066c1b78152a5eb04440a552f3817e08b60668228844f08b40608226a5e32d6c1df8cc08e1f1b4c38752ef8da61bc438652ed81a608a22b1c09909c612ca2aec5630d8e1572975c5f10e2d4ba62f68716a5cf1b641398632a5cb157c2ae86fb0bad09ee04c840b04f5175e26e806d092e102423945d38bae03542e952e383f217bc26f85d8a5c3019c26e849b08e54b7e03380fd093a021a13dc4db096509a613d82690065090e12182cc907321a441c52dd8e064b6e39092d990ae4b5e436886aa5ab1b8438252d38242070a968c6e30e094b3e28b851900654b361a683c707354b2e121831b05254b262cb850d0ad9) (ReplayFast.packedGroup 6 0xca143c0ed05760a1c3d391b923b23bdc86b91f3201e064487a51d9846a023c18380690732476415e87a910ce1ecc90e81912432450a90ed01f24330b5419851b9a1ce44b40e5902b032246e23d3c06923ae1e9c77b90d723e6403c088817121ea044490ac05102924e8c1b7836d05ed47ce0738307030651249f547a780d247643d3811123e605c2907c3f322d147ce06091e380a2029e04980a6a3b30c1c047823507320af43d488670ec61eac42a879f0ea61cec0f480630212072c78380e7007202ec9ea801500f2131431a83ff088e11ec239915c8f4f0c1c047823507320af43d488670f663b64a25901e850f023c18380ed05761e9c11a828702f606540c691d510aa1eac15e839921e947563a98f2f207246be07393eaa12308d4031808f0f561ea442a88670e761d4c3cf8763002a01e49ea80bb088e11ec31a84c508e6441a7e4c6bf0cf11e9e15d8287032a46e2143c1f5283d03b615d828721de46bc0768fc90f4e42240e69138a11301a40fa819302e11e9e08881cf206503b68f1830f011a08d41cc82bd0f52219c3b187ab10aa1e7c0f493032272482402480f100c601a40cb808727aa487c31d92150936486407680bb09964874101855502ed0a1e15d87a7211243ac9819131050e1d0e0e68fc2850f44c41f990eb03d20c1c8f48197054a0a1c088804901e21d0c0a483c105ed0a1e0248069032e0a948c1823123fa03c4043913101d643ac046902f0212010ca438063065a4e9c3da88550e761e643cf801504ba0a1c228862523ea12648f947098dea1c22844c307011e08d4981908921223e6c86b82d323a30ae43d488670f660cc2848d0911fa246b60e69142a2ff044485ed0bd039a072c7c050bd9f56073c80f5091846a424416982d1054a3eda848c197060e023c1cc82bd0f52219c3d987ab10aa1e641988fab039e4244025901e86630c1c19850919f56073c80f811102920d741b79123007e096a844d09121ea08d40478307054a438416890890571424611a808f060e0e6415e80f1046a1d0c16790890f52219c3d9830722860cc60758330a1131ea443387b30f5621543cf804901e2018c1838069032e021c143908901de03ac8b3916b093618ec8ae5089860e0cba3eec2d305a23eda3d3d1ad21ce4c0c89683f301d60e6418391b9011e0a948bf823305a24c7415e476fa79e1ea215dc7a70576471490791ef245a43ec3b7914d011a422407587dca1130b4415291908fbb08d418293ee8edf02343b78fdb060a023411a82d305721ea443387b321111dbe07c830500ce012491682a5033e1dbc8c8808724fe03bc168927927ca126c31d926c8edf08d418282a527e2464215dc2bb21de46bc8f19091011a07a41cc810d00c60c3c11a837f057a1e143d587a910aa219c3b787dd1006059ca2d83e102f6083c2d39139243a03e43cec1f904450aee18390bd05761e748468fc306fe47448c182a523d14746070806304620b7498f82848f3b0c1c04782350f3a41b47c58399057a1ea443387b305a64226070832e8f3b0dfc11a808f00c60c1c8448f9b05a61e72844c37f046a023c03183070732528215dc307235a439c8448fbd011e07a41cc806101c20b4c15d87a910ce1d8c05d81cd039e44b481580f903324c4411181f923b2522426a91d50936474285ed1d723f60c1c85e906d06fe08d4047806327521e7c42a87ab05720b4487082a521e942f611a808f00c60c1c1cc82bd0f561ea442a88670f3e1ecc9ed80ef01d651f411a8063009203c41838067213242dc83d819f010e42f424d82870c7642c29edc30701e2517c3a1480383d2018c1bf943e86630fcc19847a7a84249ea23cc74f10ca1e9c9fb407d80c601f423c874f0c6a21949ed407d80ea01f401e847b28ae499227cc80309f11e160468784a84350848eb54498ea621543da93d08b5351249fc81670b521dcc3f183e0a893169c2d2944907c15086a10949906fe42e2a4cc30f00c6528c77b90ef21d641b4073808f046a07b4a2693a92766435c3cf817f10aa403c3d59413059e0ae2a10d49f2842475c1bf949920d95086a4f9421293e528c8eb54a580da11e2a51c30f00c602348fd8399046a528615e87ab10aa1e7c9d447dfa7921f7aa4fd1c5241e43ec8f78f3d1fb60c14046823501ce0b4c9f75421a1ce43bc7cd90eb00c60c3c04582d328411e160db8785057952762ec85db2937146c2c454338d1a1cc23c2d4330f095266046830f06fe4244773908d1f16039c1cc823505a64fb415e47e390521f8aa17d1b906fe42623bfc8650efd1e8e00a942f0f45525e083817d02c15256017843ea927197c62a549180d607d40b8548f83ea0362a00d40105794b7e02792dea91b018c143548b89fe08aaa44c0ef099602ea3b3c7670175521e1678742a90b040c26e80d8a907040ca40c4df01b11d6e3ad80a0a8ff13fc357547d86fe4ea23b0c7f50e9d13de05d84f70ec151ee19c80d8a8f306541115477844617d2a3ac30b27514f1e04b831301b11fde19f80d88ecb02ec9e38162800f02ec3b0876510ca21543a787f7000e115aa39c4ef0d5d51b60f4808d28d9001e0038078a8e3137c2ee546f86fe4ecaa36c10d06fe4fe2a35c037014151a69fd87aaa7bf039c26a863b27bd519e05d876110ca1d3c03c546580be06040b154638182031c05353df890e)) (q (ReplayFast.packedGroup 6 0x4ea607593a8a9230d441ac8148a757475c9d58014a79f03aca2b4f53898a132c26484cd1ec23d4c7b2820500da4f3aa44c4cb2569521ea1f82b8a90b131482b84cb099a416c82f8205279d5016a0283e6a7573d7c15293ab233d51f616a82b8a8eb19e4303861504f94eae07593aaa8db1024a52546b8336088aa34c075006e3f42a32c23527fe518e15e839707cd518607393a8a8bf18d4a528fe6a7bf08d418182b90f564fec9ef4015a3ae0054a2dc0e705aa4ea2a2bc303014a0b3c965544d80a6029a9f7c4eb27db102423953dfa35e416290cc0e706060b4499a4ff18db21b4c1ca47dd8e821eea00ad1d7002a48643ee4fed85a603849d347dd82f64f7c07780e11d9e3fb496f8fe31fa208d418182a50fba3edc15c80450f561e6412e86251fe14f7e11a93ed27de3b3a90cc01502f6475c181944d1e0e03c4024808708f64f7c05a80ef22ce4b7c24d915722d64574200863b24324f0aa26c015017603cc0fb944b82f6088aa24c3e907ce1be4a02c3250e5544e695d863b255113e63f884f8802b02ec00a80e1280a3eac76780e122723f42a02d405002950fe16780a4a80b50147af5421a5d608a2a0fc5ef04514f6e9ed92eb0455504626e94a4a80b036c9fbc049014d3c4637c872a802b475c11a8f11002a4fbc7d553f1822205c200ac23500c60c0c04793ed1d9e0b4c42382b90c6a1eac3d793c920661e8477381e7021a058c3b4853f08aa13147a994a507fe102400a80411e914fb69f682a5046a3f449f7c2d3274d4fb611a93eb8fba4e9a9f2c3b907d13c468eb8f111e0e4f7e9d59123054a450a9d5c23506060b449654f11a3ae4eac78853db80a603cc17a80a49e2303cc9d482cf05a23c4402980a4a7771ca419283eea7574eec9d553d5805a046c1ba827ca7a347643b891d4a79f0c9406c53bb859e50229d5d1d7275308d49d3c30325954d9602880aaa6ab4f5c3ab5335846600ec15c946900e90a1e04782d104660a1a994c7ef07ed4c9e207840d0da14c760f587f0a61b01d49d891d4a61307dc11153058df216f439552fb8f8e1eea97bc0e725a70c0c168823325974fb415c521f9066178a90ec1010a090a2e1459219a7b211622d4c1f10b510a1e18182868eb7022c3ad521580c64eaa436c6e3282121a602c92fa90cf0c149ef473780ca1cda15bc08f056d219618393d090bb0c3ca3648558da64c12429c1e1292d21460369484909f0784a32484b83c25132424c08b28d5211e18593e49087015c97b407980be01e203ac05f00e901ee02f807a80ef017c03b428580c60a12050c08b01410ae604782b8836f02340db445b80ca116a22cc06508b1115e032845688bf019422f445d80ca1172144c06305110a36031828c8517018c145416780c2059a0b1c06102c50596030816482c301840b042bd811e0af2384c6d30e1121060ca9490907b2174427483590ba20f2409c85d10251f2e42e87ca8ef321743bc478b90d21e2a39dc8550e751e6642a87988fe32194a30473590ca1cd23f7c7f10fdd1f663f887d88f8b1fc43e247918fe21e423bec7f10ef920ce41a8832903f20d440f480b906a202a400c83510011e3e41a878e808f2124023483f909220fa3ffc8490ffd1d064368740907721b441d47e58fca210a415c7e5105520a64148840904f211c4134795908e1e5239cc8670e711e5e43387968d77214c35d474790a21aea3a0c84b0d75011e3a38046802b1d0400a473f8e7e005239dc73b00291ce639c80148e6b1cd400a51f3873207a418683dca3b3018ca3a51d5821a01849dd51d180aa518a89cc1f728091c3637a870ca25b0ef49b250ef877a4d52873c0972669424602b9326a0a3025c99444b3813212ca055c093015518be36a862e86ef1b641bb43798db20de2149c06b05250b3604b82cc8487025c12145378dae14da239c06d08e505c6034817082ef01a40bb417980d205e2043c067010d029604980a48153024c054417580d205d20b9c06902e518ce36a86328c631b54318453d8dae14f229cc6d70a7114d636b85348a771b5c29d43758db20dd21bdc6d906f50dce36c8372a057025496941c3812a070a0e0c0950381071e04a81c688eb01b423a447780da11da238c06d08e13ef60c894468f671bcc9a247a98db24c323cfc411261111e603592ca85770c94a0740bb817649ea143d31d057103b60758235011a0c140c1847927d502ee15d80ed050e02ec90d475380d207d40ca817081770c1c05d875321ce3e6c87590d701160b4c11a91d08ea71d4c8fd808d060e0e6411a82bd0f52219c3d9876301ce3fbc169832e8ec73c1c0e68ece8ea744b40e68fbc817747ec3d081f5060e01a404780bb201e439c77b8f9b0072018c11a80e705a60ae43d587a910aa219c3a9879f0f6646bc9d4832d02f6049c1e88171005e424205dc08f0f4207d41838069073240ac11a82bd0f56215405d817102f606548ea40bb860e023c1cc8235057a1ea443387630f5621543cf87530e76018c0f4802f020a40cc07380bb27aa131431a9051039e00e400a807908a211ec2398fe6a0a318d42628f81006e005403c845108f611cc82850339db2073c767502b9f7a073c81547a183ea01a40c687a0850f0aec14390ef241246e489c81cb206606440e59033022201a490a8170a37307d40ca941e850f0a1c8fd47a78c26) (q (ReplayFast.packedGroup 6 0xc2c22582b91db20b6c7e84f3da8ca1d3ca344ed9846a0c2c22582bd072e42f479e82a1046a0c2c22582b91db20c2c047803b05ae3e2c7d5810d28bd3cf618b81f707cd0f661ec8f3c9f6f03d49e04f6180d2080406c4f3d9e7a1d3c9dc830b278608d49ff82b9059e0af41cb8063011e1fc407a8093062e0f9c1f480cd27463d847db81cb22d53ede31c81cb0d1a45b27b0d05d290a18e4352905e9e7b513c77b8f2f8542467a1ecc317061607dc9e7944f07b23bde9da918c87b3513c0fb80f501260c5c77b9451098a036403682a12332121c8d0407d831a475c00a807d21f63cbc79e8f6107b21d3a7b0d4991f353d4e2f7822a9e7b063403e801523ae3cbc7cd830b046a112c15c82d721c20a8487a43d9861608d49dc93ff23b20f6415e4f2f81ea0c2c9da90e1266a0b3c0544ecf8df216f4397407d831a475c00a807d01ea03fc7978ecf1fb53cbea53830b046a0e6422582bc9e0f015c088836f1dcf06440a44ed99f6e0734891444f83ea51e20ccc20302e101f60c691d7061608d400a807d03d206647ed8037089d06660f494a7061608d40cc9413208200e4227c0750e9e4ffc0d782bc80fb00548eb818d089e0c2c11a807d08960af41cc8fdb039e41043d08ecf839a4532225c30b011e018c3d593e327f64ff4a22807528a24f0c262803d006e11ec22586351fc64fb47f3407d802a475c0c6844f1d9e0c2c0cc807d229a072c9e0904088a34d9c1fa407d812601a41858235011e018c0fa94132082042401c80750e9e4ee43f88735278613141ff845101b249b418c807d2502155426c927c9d9f0c2c11a808f00c60e6415e87ab27c64ed49fd93fd288a513c03a94512786131401e847b089618d48cb93ed2331113e1858235089e428c1cc82bd0f564feca278075210600dc767444f861652a49d9837f245a043422782a12321113e18593b306fe08d404780630076513c3a7876b27721fc439a8163278613141ff853f089e18d4a52926c9d9f4ed47c54199859e0bc499a9190831b475c00a818d03323cf2719c6a10e551d8e26c84cb222a1a948864199833203ec07a80ff0ec506660cc8e331dce3cbc1008fbd1db2072ca3c8f069c673cbc7198ecf1ea607347834f5383ee51ac8194e339c663c1c0e591e31db138ce0f3831703ee3bdc0fb80931c660c5c2628f5301b23d7400b942105e602920cccf6103320a9c8d6517f8c0e18b20ccc2a703ee073c1118199207142f6100831707cd426634686768d131a249e14f61a7b252b277bc30b046a023c03187690f5e518a0c6c015031a03ec07a80ff0ec63bda0c6c015031a3cf679e8ef690a7018c4298773275a476279ec2a721e906368eb80151ec2063404d830b046a073485e8f07229a012c1cc82bd0f564f243cc880320f645fc0c782a30292448c1ae803f05ae096a0c6c09b061608d484c8f3d20660e6415e87ab2792200c77381f5031a088a84cd4ab061608d41cc82bd0f564ff498182a71ecb50bc8ec4f61802a475c1858235011e018ca509099294e52bc79e8ecf0732024c15e87ab27c64f24a228803098a3b9c03480d904063d8426584d91eba1a947b254afa7ee52b61538fd0a9570a9c9165099a942475c1858235011e018c84c8f3d1d9e0e640f48093057a1eac9f193c9288a200c2628ee7291f01a4a475099a3ae0c2c11a801521323f6c1cc82bd0f564f2440193031f154266185823528120b3c15c87ab27924c0c153922d10064262a54c1e903ce428aa53c1e903be4532a51c7ab2792200aa50c015063219daa4fc0dd293300dc03a548781ae1412a2dc20507cd4fae18b820529054b2e10292caa7b30cf4a0452ff8296054c08a8372a413183433c40bb8d1e036200ac0bb002a4822423c11102f10aee1008069057500d6185884727860b3c9d680a50eae00d403d4015817600548f452cb864a4bfa7f6c6070cf11d0e9ec845c802b02ec00a90f481db4af426c92b8802b475c07680148177486c05d91d71fda1d0c07590eb046a0c147cd82d325951d0e9f5945b0e8551f61a3839aa8bf060411a806300ea1d3c3b593b90fe21cd442793c3098a0ffc29f845528bd4fae3a18f5f046a03ac15293ea9fdb475c05d947d21d63e6c11a8feca8fb00548fd40bb8176486aa30c4dd08e14f7e1af87bd0fd20fd2146c77105194eae0b193a9a61e1cfa90cc4dd0a0902ee05d91faa04f03dc05340bb817603dc81340ed85aa4ea205dd02701e6475ca4c80bb243203b477b910d2756403c7de906d03024f7c88953ab846a0c0c0c191af0e9e4ffca3e40eda04e03cc90c91d7017603b49d55365830242e2076d36501d9515e2048438a6cb4ea41679364a87f00c421d40ed81da528ca5093df81b603040618303091e51449e7d4650e9d486600a90d6a04f51848eb82352932486407590271dee521c807805128ad409ea30921902f6475c9d593cf00a2014c81340ed81da415a90cc17b23ae526400a8ef721ae48640cd90e127be014ca1f5461a3ae526405d949f28c23bdca43900f1f7a41b40c09219289a4382a43c2350606060c8d792190e9e43849ff8053290d5186a4f91d701764eaca30801b00a2014ca039027030606047ff53cf846a4f3aa51c18320b1409e90c81cb204d5286076905ca8c350fca30549f8176005498490d6a933486c8fd910f00de4eaaa4bc02d04f9) (ReplayFast.packedGroup 6 0x44c63039115885e18b2889c59b0ae1444604284a8a21b1ae41d05107863a0fb287fc82f1062201c42d852b0d661c1287dd0eb06c143d63058609006543ae35a8704a1c313bc2f550d78daa1c5a3fbc3370fed42fe10485f4a17b0efc38b50bb8d1a1caa85bc69901b142c6a1883f6a14f216c96850a3857e0f9a846c13703b1420e1e283f6a0f71a3439650718e7a1e22836c2c50ce9417e40f8570a0bb181c317505b858a0eca820c347074140ce807878ca05f0234045902b842a075a80fd43d103a403e42d87049fff137c28180d89fcf142c2b9400b80c61fec9ee93ad27c2002ca464fdb812603cc06c4fc380aa029a7b2cfc303ce3d927e1cfc320d607bc87f4fc383da07a40f890709f570404a0f4f6583d607a48534f3d88b21d863b080789e4707e408094809db300f4073848d00f13a4e3068672808312ec020875a9cdb485c240921290a302542e085b701b2205e01081c28f0b17143b1c51b0b051d0e0fd81190381114e2bf902a888f07b41bf81608167146c2c685b50b0501f608981f3038100d69eb8772802b47ec01a801500fa3cf407280e901ba45a495a924f01663fbca0982f31db102ce3a191b91fdd01f688780b31e7a00d42238785002a00d48eb8f3d01661d8c93d8453294e08d4031807d0d4a03b23b8c03b00f11d8e05980351e7a111c3b882030ec51e9e30a87a688a7114c22387858ec63ef49274453888e529c3b8845304061e1493d47e18c7e21323c2c23500c601f495a84cb2571114e2238771294e08d4031832708a6081c03e859526ca1e123d6c6470c961b423c2c23506160e6415e87ad0fc21eac9e4916720f61324086837f0f0a059c8f983e10dce14342a383fd0fde205a3b8c17b27e21d8e9b2916888a745340c090a2888f41640c191688167475c01a817b002a02cc22981f703ea07e487d906d22221d8c1858063011e07b41bf93c48167005407f803502f64c2400a803523ae02cc3b881dd03ea07e493d823500c601f412d90bb09b21a9485f425b846a0c2c1cc82bd0f564ff422340b3802a00d48eb8f3d016603fc0bd930901fe05ec428944b03ba07d40fc825b24592146185823500c6023c22981dd03ea07e412d927924fa132c3b487af05720b3ca098fdb05420b5c8c8425b861608d4031839900fa0af43d593fd088e096a3b8c0ff289502ce07f817b261202ca3a1c74320b102ce07f817b044607740fa81f901661d0e0bf90b881670c2c11a8063011e41047ff80b320b5114e07f8222888f0dfc8ec42f181a6088a12dd489217502ce1cc810d06fe16a43c240b18b7a17ca052c41508261b4203ec08f061a0e64a004035802a475c03e80db016600d474990eb014a3c8c07280e901ba44c48fc8fc30162504c17982f12842460c0fb81f5046247bc056908c816343ac0589183054247a2058d02f0072024c11880b1062e07dc42891f523fa0636243863b00f64ebca4640b1846247bc056908d089e47a2056c37f10061dc414240a5802a063401ac07d016202cc06d91d7002a08d479e80e501d2037401a8e6d21ae44347cd80a5201e504c16782f325d60ae4a1082270f5607dc0fa819b27fa3d9487d40a5812600e4052831703ee2144a3291070e9e01ec2439112814b43ec052906d089e43d2052c37f020e47643b88160806b01f479e80dd1fde01f479e80e901ca02b405880b301b6475c00a8447014a096c8b391431f7a0a8483d9123021a00ec01a425b8e86493a052c44700fa3cf407480e523ae08d405980db002a114c8a68399057a1eac9e48799100641ec0889143032201449da80a50292448c167835d0076096a229c23528260b3c17982b90f564f249fe91d90f42114c76c942f24593b660cd82271fe24baa229d279100642da223c07d1e7a475c00a844701d2039405680b10166036c76c901f22ce00e40848035862e45ac229807b006a1d3c83d820128c9114e049848d090e455c8ae91d110a100d611a806300f600d43a786350ed61cd4a32816307fe035429f8453294a457276cc0e90166024c95a831703ee21440fb8317046a0f9c1cb82bd0f564ff489c93c2888f01f479e80e901ca475c11a80ad0166018c76c914d203e459c1cc810900720af43d593fb27fa1cec1ff807b278611ec22386351fc6457276cc07d1e7a03a405680b301b6475c7d58ed92072042401c922d046a018c1cc82bd0f564fec9fe873b00f64f0c1ff847b088e18d47f192409db3036c22780db016603a47d580ad1db2042401c8fe7214608d405680b10166018c93f9033003e0154932848d00f61d3c3b593b90e6a058c9e184010a7e18d4a08926ca067036c0534fe7846a018c1cc82bd0f564fec9e493fd0e7601ec40193c307fe11ec223863521623f8e26e84729db3410476c8ffe9f5708d493c8399057a1eac9e48803216e113c926485386fe214a79ecf3d00293e2e28985349e7b3d7c153924e9e5f20f440e856c9def17047194ed986fe4f423a1c1f728d501f603e91fa87b31b1438542898e860a220c6c2a723d101f68eb8015031a01f41ec90f5062e0c2c15090e1289e3b643a781dd28c93b6618b830b011e018ca27874f0fe251943b182052221112e27494a487b33b6422583d903ba0c5c1858f3c9db3112c1ec8ef703ba0c5c18593cf289d112e1ec81dd062e0c2ca32874f289e3cba1ecc3d9046a)))) (q (q (ReplayFast.packedGroup 6 0x18b402d9278aa47181c15f8674aa430d5409f8378aa3f00cc9678537027a088a2b6c59b0ad910ce2158433006554760ed93510a59525600d9494aa370f4c1fb551980aa02aa904c099012e4822a8bc26b06f554564078548aa27026404b86c50cf154460989384aa1b5434472550f878a1f3e37b87ceaa1b026404b8fed2a1719fc52855098faa0e72a83c405276d541628985bd0df2157aa81d2d70e411d1e3a3880b0a5125863408960aa031a0c39054ff8d161aa2a7ec099012e3fb2a7dc2730c5d3de680b9007039a3de2a7cc8590f7a508aa7bc8d329cf026404b94e6a9eb0d84a77c7c510c61c12a76d0ff0bc9539e33e8fed11b953961a2812f06c153861a2812f29bf0d843e2886325a153361ed83ea9f8f0b5c1688fc6a30f21643de94169f673ecc169918692c3026404b867f29992416285852a913f026404a858f12c122064828881026e227a482c131025e24129a9c6ef26a553663e1880b27095316295914d86c2290e3e2880c9353024c04b82fa92c314542c448ed82aa0e1a462c961118a23b401380c702e205e406483e729b25314a6d89bf069a031c05e8099012a537c3ec839d036a28c428d80b31352162c1148a4313fa21cc2ca82151066179c25b914ca9bf025443a89a9146243ce0da90f2a9970f04a6549a98132025428d89a90b1629842ca9370a9b3009c063817102f22564a6d94c5832a0644a624961918a23b401380c702e205e44b089c58726536a4b0c959078e26fa462c8ed118a251c49bc9c512c20f3449b49c5878e0f6c4e254cd9fda27ca4d4c099012a146c2e3858a87e30fc44a3c099012e4262462c94711da26a44628936a99709ac17e48c58e2a024c04b94df118a0bec17e8327049e0fd43f487bd282e09ac47449a9818e03241f388ed004e05c40bc80bd0132024ca6689a9016608a4a6281912996025487954c581260254804d4f1201126a6a6289a8a99b1b8c1a6815529cd251e063802702f25384476815529b253b44a3834d299a0f14a7554cda9de53d4a6694e4a9eb024c04b83991f8a073c81854ef812653bca79d043039e3f72a78cf7b2032073c7d254ef812a43f24d4c8ed128e1b8c1a681550192031c04983e713520f1ca6e83871ef60e743e987c8a6834d044385009a0124342a76c02729b2024c04a94ed0ea65302a66c0270ea65332a74d4e9070d53b6a6c88ed036a5396049809529ca404aa75c6e3070e1c14a74c74b10c5539e0da839d26821f52a72d0db03a23e7aa6cc0c7004e05c40c887a129b1538e2de85f4a9bf026404b867f29bd53163d08027018e05c40c88179128e53144d454e181320254a4d54df9fda254aa6ec6e3069a0f1c9b454db8dea1c2a7cec1d103963e72a64c83d10e123b647694c8a9b3024c04a94d7a1ee53567ea94d3839a451aa67c68d0d595336049809529813e563d094c091db23b4a66898891db534c4768931068a031c0aa80c90126025437183e712ca533c1c387c90f961ef43f5836107ee072c7ca54d3804e031c1c68170a01340247cac1d11f293dee0e581cd1ef553460e78faea99f259406380c907ce009c0bc893107a62644767897b042a53240b88191032a025486d80931f5e073c81154cd804e031c1c9817092eb166c4ba54c992ca24c401380c702f203241f394c512ca24c4063802702f203241f380bd012602543d082291d9e26441e990f31f9a073c81b54c581265314a6583c72991532e7e681cd227953261e989911d9e25eca63c215228d531604a90cf21e608541e383d312f63b3c4c854c38df21cbaa60d03b21ee073c7ea54bf8f7a0b8c1b242498492092c36854bd903620bc2f24769811e0c0c3b454bb821a1d92a5cc09109a21fc2a5bc30f03e24f82a5ac31d04020eac1f354b382820deaa58c55108265292a57c6e50e4152b607f94ab83ee0362a54c0ff03f20362a53d23b0916494aa50c4eb08ed526618982e5291308f41665485809a021a435c86b10ad51a60349468a90311e41565479a88a036404a83b893df51e44e4842313dd51e6212841f13ad3df625c84b51ef951ae85892d0a84f509c2b7546980da15721c5c4eb0e550e0e1c186b50715518e24590aca8bf015c0a7544b8c9e0a4aa22c097063a0362a17c0e700e9508620187398e721d42a0fc7e907ed1d960308764a82716f41f4476f86060cb43b79438a80307ec08c8178a7db13a423b49f589c627d29eec1fd075e0c741f353d9a6761faa9cec3db27394f5e25a85e2a7a30e441ba53cf900a4b5c38f53b38a124eca9e2c59f28324f062f293b5906621ca9d9d4190a56202443853af84d60dca9b2c5910e2d4cd62c88534a613146c2c24153822607020a6c153003605328dcd1b923414ae6365862ca5030c741f74a49863e41424fac41108e523864fa86810cfa2384524844184de417221bc437003e110293fc6d30e2d49f602a9279881610e2936c24f20b949969a286c50c5d49063e2835ea45b166c2f251fd8b1e145429b51f986a20ee22bac5a70ae947d628488070a5147ce28a853aa3df0f341cf51e9883a45fa8e8c5130a7146e6a3f84ff01fe17cc0fc9300a35b02140d551a189fe17ea8cbc34507a60e1a8c8c6cb0c5e18b402d840d087146362c891838a2614da8b6c7d52676508a8b3c6d70e2d4576162931aa2af20243ea51438c0e19ca89cd3310e09) (q (ReplayFast.packedGroup 6 0xc143f887650e9e000c03a558dab1208e60338f330472561e23d954b81a202fc28242398046019c71b85950472536e38b94bb923617d28d3c067234e3b6c8d3958ea54301b411c95a720a5469e01191a71ee201b495095870b2a11ec06880bf123617d428252a180da019c3528f5700d601b432b859528d201a40338eeb1e36536c2a28a1a91bf01b446f9245090a494a344c65b0d11469e23d806d0e2e5634add95b11d713dc6344865b2b6d1a26036806726423dba32dc485090e4afa011c47b0cb652ec0118f71090a120424392a10d124afc23d848509024a84adc848700da1c5cae191a72b0d51be0108017078205228d3c06b00d20a848d3917523ba431c01d80e5030201d43a793b90d4a4b1c320954aa543235495085ed25351a260118f71090a196ca5d95c10d12494c48d85fa9da708d490a46898cb652ec0118f712b82570c2fa8487019e0334035806922ea4774863922501ca06040f0830528de4a1c76983e70e520e8c963920309ae1a22ae1c5ef1236495aae0c47b09021c5cadcd58d1d653dc632d94bb004656e4036847b248a4aac75c848b1ee24a3aadcd4bb004656e4066806d00d601a42f792452166474c8b080e50302078495795c1242e0c14a37927127761aa2ae0c06d0542466c01d806d00d6474c03a874f27721a9495886392a954f0e18593c2ab7f0ad496655b980da4ab2adbc06d2b5156860f6946e804752ec32d806d00ce008c7ab88df00ce11ec71b8f6708fa3d347b8c8d51ee14cfe43594289ee317ec38b891b8336008400b836d0291237e0338f328047019c79994bb0cb6008cab7444980d65682128c2dd27a5008e03680671eae56dc033847b2b7a3b44012801708763dbc2f695bf06da17bc0338f0b019a008c1df8153267d008e03580671e3601b47ab863b0bda56fc2f78f0b01be022c0348eeb03c2008cadc86a50cae3dc415088df12360c4426b8f1304a24852011c06b00ce3c6c0368f570c76037c04580691dd607840678023060a11241698f25059a0ea499fc1cd1df5112602e88df27a64cfc22455bf80ce38dc38b55bd817e005c05355bb80ce38daadcc0671e4d56d6371959ba7e64d62accc3930291563601280170dae1b5421e48d5804a005c29984388893112446a54efa9de508aa5dd5992b225634a5d9017147e019cacd8a3b0cc63dbaacdc0d1019a566cab78eef0bb55636acc80672b1a56d4adbcf4d08fe3dbaadac47b2b67009400b8438ab1b52ec80b8a3f2b3212042438a032b1a1c1aad8c48709024a8aad7d28f091a4abaaccd4bb202e28fc03692af2b32198c51d55ad90b256ae3de9358ab534aac24792aeab1b2164403852e8cb7196cac68238ab4f1214830423980ce3b6a11bc239046e1d02acbc7010e82215aa5dc5df29753d2e23f8f4aa977565ca5d847b01a202fc03385051ecd5696302862eab471b2c3628560ab43019c156480190022182acfc21513755676187946eab371becab8559981a2033403692ad1dde176c37d956aab2f52ecac8847b01a202fc0368505255556561c68150ab27066cab3559188f6121c06880bf2976141495f558f8cb656362439064ab171ef41b2465b80da414a32bc65b0d8a195aac4c06d2b0f49142439258a1ab120491c4f999f3243540e78fa89f3307440e58f98ab0b1ae435a8546ab070604800533f8df64cfaa9bc6dd0e3d52eea9b848f297601b49575537a97653e6033806d1ead52ee242848300ce3dba777c6f72a6d3b560f394ba902f033440b4ed3819e03341f74ecb8df255c2764d4f90e0d3b1e7648ed51d8e07347694ec99d923b2c0e78eee9d9307440e58ec8ab0305f42f2557fa46a3cb2abec7bf28453cf69b1852e800b004c0028f3ca46b12142459234aaf704cc297557980da01a424290b303024582abbc3930e1d4f7e1a293dea9b701b40338f710c823d5a80bd4db202e4d12ab5c0d1019a01b403485db2ad61762abad0851e260604892557380d601a40338f1b21160604897557180da01a42898560a02f034406686f5202d536e03591db00d24314ab780cf019a02fca6d822b22e60604442837f250a55b41f754db8726536aab7c0671ed955b63789344a9b7536c92b556b8a361582a6dc0d1019a1c2ca6d90178de2176a76fc17d1dbd3fee80b818103063fea80bd01702fe41daab4c1812291559e06680bf0449559635282b0aac71c8cab0d21f10e5557e1e993712abb0fd4aadc7ef10e955663de8360aaaf093c19382acaaab275444a8219132554de036806b0d26196a480c9012a6d554e1c992eea67f01b403586050cb14ce62849551267e4ce2aa8c1332709553e18292148e6f1cdca46536983ce07a49b4554d877e0ed2aa5c23106225232024c04901e2021aaa4c01f004a00ac01892cf0a71551e27584728cf7183433d5545881612ca2bfc57f0391550e2b581b6aa83079c0868166aa7f0164253843aaa7b04742a881788d131904344553b843254168588706a9c74634a7187a12a0954cea9987d6aa7354e4097813715e554e65488131180954de44e813710fd2406098812f120154d604f8a64aa67207c2b755318ade4d3e9a781d6aa3b027ca8e552f8d2654b637b872aaa571b7c3805411894a504425454c58d661ad4a6255298a36160c4fa8564aa4f07dca224a498c0e3fb45248672aa4b181431652798c5e) (ReplayFast.packedGroup 6 0xd8ab1fc51d00655106a208704ac7b0cf417f563b8dd20f4c39056398df6156ab1bd35b28f958d61e69429268e51f2b19d423271a50a220cc419081618b2b03c24b2c0d1f761a287dd26b158c636586c50ab558be9ae8720ac5b1074316562b83960fdab14c1fb0232070ab13c7052baf21643de88072bad5896964934b270940ce81995e6ac471efc9ac562190b21c1ab0fc21503b5587609b8364ac371bd42ad42e585620b9415756198de6194ab0bc2a52c2b0a9c17f5613867a1ab2ac5d58b10b1583e09b960eac2300cc1ac95a98a3e1b422bfc57f2b51235646a852c8adb15b49a585289bdb169c6f6560f842a58369ac960ba7b20ff2b00c5092c01529ea538f32ac1304c4a16539f8a124e7aae0d5c103514cc6998870690d721ac3825607847a18bab02c3cd19f1580e3f49360a71304dc10a93892709580609b939f8dc24e7aad6d5ad25a157fe10a946aabfb07cc06c55fb80b60bfa96ec63b25b957e63e992ccabef0f3442255f5804623d2af9c26f0c6557c6137862eabdf084456555ed826e57ae46a852eabd3008c4e555e7842a0752af2c0850345578e378872eabc3044c0a855df89320ab2aeec1f30451576e19e86aeabb3132c9e955d7a6fe14aa9eace770bc23afa9cec6e927393f1e08893d49f673f1c7d954b780c652da428c1ff10a102b618780acab6303fc11454f38dc253ca050c03f014156bead895aeaa8707acaa154ad862e52b22bac50d0ae90ade18682b690cb03ac432559183fe5642344c1ff0d1155e68c69578a8970c8ca2555d587a64dc29ddc20527753eae0fc8faa9093037442455c586a25712090c1ff024116a618e85a8a9cf1a04a73445383fe114aae9c051204d090e18d8242aba3572c4be55cf854e1aaaae6c6410009572e046808f2081572618f80d88e931d2496a55c78d8e4d12ae2c3bd0765570e1a883bd0769116e200845aab8305dc42381aa8e6f03dc0544005800a1cdaadec6f90a36171c2ad55bb8b8e4c22adcc05702a153ce284854aa9a353cc87e45b38b66534486d55b78b2214da990c10301fe17e22bfc57f264156a62bf8f6e8cb72fa409b8d6a8aff196cad44121824215faad3c231061e0a129fbc0f127ed568628a8584ab2f07fc0a940e381c613343ad55958da24c9cac9c61100654b7636e92dd0e3d51862049460ab2313942c085d8a80f0464a03542f807250baac6c20107dd562611d8292a9f30b1417b50ab8bfe0e9632f9596804701a41d280232156121c86350ab80d2019c775475f8ebe1e6412e4ee380d23b8c2408485215550e62858528a713201c41785ea9cdb5624430488ba7121c7a43cc3d3267d205e34586568d1316040e145a9874641421eac1e101d61d92116d4390f5e1da2011c3a50d120e94ac68023045a05fc033812500d20f540d185a92b2211ec24095b9090e56f4974917500ce049403481a302fe16cc40b91fd10f2222c1de890090f303340108397038116ce0e881cb1f3d16a62ca854528d222821ead58d074a08b4011817f0bde51a41ea88a10a8a56421eac0232b1a17bca3482090bbe0e94116817f090e041c736805d2b2207bc26a85450efe53e443c899f0eea20ac38385af0b66218c3f783f707fa0f4c1ea83cd01ce16a2ac8c3a5090e4b12a7cc54529f156361d29591045955e6034806d0aba03440669578ab1320cc2f55579a3fa3b2c2ec54f987262872116c067004608b478595bd03a23b42116c3a50d1202fc01183a529f255e4116558790661fb2abcc107019a02fc0338021002e177c2f78f6d03de13542a2877f0eea20ac2d7856703863bec0e780a71da153e6033802302f605f478594b9819a02fc1114f5580d2426a736c0672b123cca3bfc1ef0a8a058a1d2c06d248a3d54a7c802300da55e490b83a51eaa008ca7c877f024a11ec03695a9297205fc07380cd00da01ac02e91d325520c148d7874f1f5639b495654b9804a005c13d91fd087139b60f794b88eff01b403490b2874b3d54a7c802300da0e94a6d45a5860a56821d2d57900da033c066806b00d2017473680e71d7242cc8e9817f020e46bc182874f0ed61dfc223927125e64bac2f783a5255a44240f5808d0fe2058c2d283e7072e06daabcc06d024a11ec06880bf004a005cad495af0a0a10e421d85f10a6e1b2caa7c2a10c5d536e947848b25553d567aa806d22c13dae0f6959c9eab008cade81d100da3fa27a8d46914390e960668021074a07027a5c025002e164421c4f478c760c14075800b08be0034009954e9dd301b40338ee91e8e3d542448f589dd33d2c7a8847d1ed53b8e03480671dc611f47744f4b89063d2aa5dc37f1095028616e80a0a8bb16bc950c82b0ee9469e11882849ee31d2438348d5901a08e63e283648047008c11c847b00da019c81d8f33248a2354240923a804708e423d80250042005c011859108723dc40a8838d0295008eac380229ee301b40338edb20a6120482548df842a17aa011c239004616540368021002e237c9508f712b261a24a7c92ab22c2122cabc85e1251e229429995949ee3008400b85f90b22517211ccf7100d208e4a6d8487218e11ec01191a704725634ac394db0902121cad395b90b2a51a483292252976563c975818122e9569e03591dca9b7008cac695870b2a01b48298eb929b5563e26a805d03de151443c800381ce))) (q (ReplayFast.packedGroup 6 0x463c16891ea9e5b120c2478f2cafdb198c1f557eb8c5e1b341b957e98cf25f9e34882ccafcb0d4c1aa8032afc701543cd57e1840606a2befc0d508e52e5e5cb8b910b2e2e22beec4e10a095f6e26f8504a5b71b7496d488b8dba222a001c06300055f6666083db18b15f5e27985ea9bcf167c6f35435879a1c8ca1a839eafab2914519859714455f4e39294af1c16166c70b4c3b879a0f4c61d57d1951a169c54557c9af924292be7d22f24160fcc8a357cd879a0e6abe5c3c7157940de7949037030644f2be4c17f1e812bee57d8b030b4e2bf2be3cb072f8b165c58057c38dfa1b42be0ccb507b63132bdfc3d3079a3112bdecd410b363522bddc7cb10e15ee608a81170da15ede08d86d0a6ef04cc9bb57b583ee0fb2bd9d417079a58dabd8c347068a30fabd7d35d0e3d5c7e38194292e3d5eb600b802500ce01b421f84a4af5713a425357a98df61952bd3c461094d5e962b081990ab55e8e01188caaf43030c06083eeaf3f093c154579d881211d2bcdc4fd0a0651e2bccc4ff094d4cde2d39336ad5f0c5c1f745c1aa5e1f3c2e083e31ffd1706a9786930f9e170435583e32d5d5e5ebb88372af2b0f4c1fa57938a16142469853378a1a4cda920d24110195e162129784af2321c4b1d578f9ff20b748d4578d97de10845f1578b8dce205438f5789aab61c82994c3d3265258eaa13c6e70b4e1434a13871eaf0f03142ee578588463592bc1c3e30d321cb2bc0c67f16515dfe285850d1b8d5df633e8bf2aef719f45bc572f8df61b44ac9c60f2b251846308972eaef3169c5c057778dce0574aea8815902a1522bbac6fb2b295dce40396a490d71b744355653a832594c4385515aa2a215abb4c3d32ed14f5e41893d6aee3098c1388032aedf0d14374883caedb1a4ca9786a927d61a9a116c30304594f9e07793e6aed70d0428086aaaed30864a355767948614b2b9cd7390f755d9697d8360aec71d9c41385aeaec31b9c28685a7284e1c8abafc34502660d82baec3450dde20f29e0d3c10e455d6e359856eaeb357549ae969c95f7166c2cf8afaaeaf4dbcbaad3d906c15d4e3de8776aea313942ea574f871e4bbaba6c5970bc95d2e35782a309454a5e2af856109d217627f2c41f25364a5c25c8fe4a29b04cc8a65749854618baba3c0c50bb54b6e96d8704a03f1b8480f574581aa1412ba1c11d02e95d0637b872cae7f1474b33573d8a3a118420d56a5905e21bcb52573b84e618c2b9cd3490add3cf679e85e2ae6f2024a1c56a58dce167cb525735886618b2940c3b925020ed26bac6e51ae95ab609996ac86530cac1948766ae67107c99657318d2e13ec353572f85221962b96c65905321292b95c4692ce95ca62b797278b2a1cbab92c21907f94cce9998704ae4709d431957218f424b92b8fc6df185d5c76701850b1ba522560118894ae37019c03481a8ae330d5c1d957178dba1b8c36f8cacae2b5c5460e859718255c562cf859b18195c4e1da83b7012e0d5ab88c095012e0eda2f0d14f25061784942435786ae0d64019570fa24a0fcc8c4570d8daa0d5c30586d0a6ff4dfc2b7570b86860d7aaaed55d0e415c26b1d83d32ab915b6285856cae0f1fa41fe570585be5a72b81c59f26d55c06289961a903b151c409881ca71b4e341b256ff842a1792b7ec21103a959662cd9658adf70f4ca0c56f9825e083cb1156f7993235041e98e0eadeb169c2cd8deeade7169c6f556f18d9a0ecab77d42b0e095bb62c785150a6a47f4b75c40b2dd3016421d56e7824a4d62b72c60b04ca18bab71c5150b1e14d2b70c60b04ce18bab6fc6fb0da15b7609291fcadb70854a8d56d98b1e145402d80570a751d163a28702adaf0fbc1d956d58d065a82b69c2572da30f4c9ef56cf8a12379ab66c1330a555a9638f96a50bc55b2e2118528ad930cf4a3f56c7842a588ab62cb3f1712057453e56c3813e076ab60c131152d3f5e04f8fd6ad7f070c1f783b6ad7b453429756bb8b3e1c7ab16d62d0a5120ee41d8856ad730d143768740ad6f0d0435756b59a5219fc5a95443a8861abab59d69d05be0fd2b58c24f0c5d59b6b3692d0a8370d14a0d8704ad5f0d0406c56ada29a5542b55c15d0efb20343be8184a8f70d04a3d56a9842a083c54756a7ad3e2dfab52c4ef0d061a9ab51c05301555a8619386aaad3f095cb4ec34506bd5a6ead296998cae0a543555697849e5692b4ac32728e55a4e27380d8ad2304dcb13568f864e0bdaa95c65f2a55589ea629626ac470f4cb11568d8f221fbc10a83bf26360ecc0d683c520560fe404d832705f55a2e17b82fb0d5e09b481356898cfa2f3ab43c137298a562ab42c2b32d074fdc17f5681835a4c22b3fc215288159f626d84e70d5959ee29181bf0b0959e69bf852ca6ef167c9bb5677884a4cb2b3ac6fb0ca559ce9c89329a65221d2b38c6dd0dca3872b37d31b076607f40e1566d868a506ab35d08d20e2572ab34d3512709599e37c86d0accb508c1b083451881598e10a820f1611598610a9172acbf0b9c356558bab161c129c6d38d0e0d597609e8032acb703541f756518132594429a56598b3e378ab2bc20f2c8959462059651006559563ea96538dba403a03ec07d0be959460898536ac9f21d4a80564d878e51aab25c02313b959260118992ac8f0854b22c3d328d5561eac383fcac8700b40e45641868a) (q (ReplayFast.packedGroup 6 0x93c3828859100e0d14b3694f5024a625c8fe899ab12f4cb420e86270c6226c24d2c595114a01b403489a50b2e15744cf4a27a65a289c2f558958b2a51a2c47c8a50db61c1443187ef10c220cc10a83fd2d2b5a542f55885878e425ac41c06d00d215744a0587f849e0ab2496c3cd12595f561e29432aad31b2436385850e2a0ed29c9c8a50db61c1443088332dfe5f5436d806900ce23bc499834525e64e4ca7a509d933e0f4c4a04f35a13a55a479a57d5b0fe1b6c45297d50e0961fe45286db111e1c14430987b90665bfabeac86110664daabd6c06b00d2476c1bf90c4aaf31f4c84b55158d1661fa96ec1b52879474e09b935891332264217867d1159425e1a3839c949b10bc4f2867d142d291609b812523fa27fa51fc64125b928ee435837f2a2a4b5251bca5500d601a4845863b218d289e20e8a1389de1282508c6db0e460dfc4ab4a03835a50524f5c8a52faa167c2cd8a1093ab22ec2cf88a0935b273c2cf89e0929f29742cf8a1c929725042cf895c927719f45264915927619f44a748fb91f619f448a491184125bba46bc6f900da01a428d8a36914b252c4528a1300da01ac033802313aa289c2528a03055a26b446b891104e60dbcabc97ac91af093c4f588a5142651a42ca8025002e5d645228ecb087e09bc34088d6946f171c2b24a2780d6019c1588a03867a235c34089ea914b01ac03391d3140624444a5815d144e2292501c94b140628ec8e9806d00d60d1432b8683212e291451f837f146d425e0358a03147601b434d8656947f01ac5018a3b00da195c3419097311e28fa51bc9ad2c765eec9974a03a12e28fc3708a0300461c0c4ea8859100e61ec51b8607310561ee84b8a3f0dc2280c4a5987b12220d14035806727ea093c12b82ad067a235ac3dd1d312960574452806b00ce289e1c682af04e609ac51b867f11ad280e8e9894b02ba229484b8a3f00d6019c32f8a3714062444139838d055d280e4a59097147e198c4ea865f146e280c29f86e1068a1c1442c8857100e62142fe8740940714242868a0330f6289ac49c17f02fa3c3ac48c3470e81623e96d8a44a3a701b403490b31eaa623c1c6891112960d144d6909702f6474c51f86e100d2019c775941b29d608c401d83cf031a431ac47c069114a559c83e820f1359623603380692ace560cc45c017004205228e9c06900d6422a84fc58f0e2d1ce639c8078a12f01ac03490972116405c2ca94691426425c036806b0a8a474a84bc94b212e405c2ca806d28d2284c2a2815d114a0e4c9225097819e03340349097114a554c4a58a45135a0fbc1e990a4a12f622c488838f00da01a484f90970c7628ec379870ab11755b44d6817b017e0334115894b068a033c0348067148a0fbc37483d3232e3b8483c87c903065562c44c34d078e0e12c43c68d2285621650998838c5a1074217932d140562068fa8858a0b70efc82d587f80da01ac32b587da0da0b14b78587b885e5b8a3d1c2310f46569ac3cc17d30f153e61df94f8814303840504edf8b1a3b7ac0dc3bd3035538e2c894e2a6d3077c9b4546586165192c3cc1e130253b560468ed4ac17582ca11570785c252fcb835877867a09ac15958758b2217ea8a6d551068e4532c39c20f26a161c60258086a75f0f049d7586faeda1f3ac36c62d2dca10cac35c137284561a61e08716a81f0404a075867a72e619699e9422b0c70494adb5861a1621c0ac2fc34730bb04bca7a50b78d2e42da9a8c50b026214ac9a89396b0b70c64a545859aeaa6002a7dc60529f5615e81d8f3302fe426ac2ac59b26e1197633a82430cb9567677d90fd21d2567483757fb812a02642c455afab5e3d34bfd8f6eb0a74b1495684871ed9614692b85452489613e1e383f4b09b0a9c2bf469588de1a54b3a584b8d8e1b2409158498f064f24aa058478c1210b43165845886a5c8ac21c50b0a5961062ca85f4b07f0f3454c583d840a0fb2c1dc4db0a0960e61ca82b098df2cdc3408c6e8393145428c81c8b06f01640a74de7adea379c7015803b006355ac1ac51d083558be0fb92809ff70f34b1794169dbf16d49844ed79ff63bfc76f8ed6b06716d42fa5831885a145c29d56438d1619d2ad4c6fb2b5147ae1219826a3c3025404b83b8a303590c1664fc1a3d6482c1698fd49f673ecc8f08fc105ba4602c0bc099302d60be10283b4a30b46148f28fcb05ae46228c2d18505a20b747e251859f720b4c8c24b2b87a60f34595582d879a0e72c15c4df0bb560a61e38bbab04f195cbd4879ea93b52742c3582586260c6433a5823a93219d2c10d2792285607e18982ccae8b0304ba2581d83f605cac0dc35106e960660fd811902e1605e2058032b02b102cb3e84b2ab07603c81195831db5604e0838162b0231064259580fb01e3bac0c1907cb01f05f40bf8f0a882f105c25947bf8f7e0d7ac06c20303455e1e0609786b0171a0c33a5809a1e20fcc86d580789d211ca425d1751ede4894863884b23b960163749196b00734041e38caeb0030f341fb57ffa6ba505abfec607228619e411e97e8aff711fc7ab577f9fc6551c35556cfaefe5b3c6e652fbad3a4bec8cb57f98d5e5f7435454e98dba53a49be57c9af92410abecd7bf2fb15fde1e68c3480ef00e403b57f5a422464c16891f0afe734b41e68ce4afe3047436857ef818603041f6518fa416) (ReplayFast.packedGroup 6 0x47563878291163e55b45bc8b31068a0e4c5368b5102ba0f4c083429185222ddc1c7870e87b30e3c13983d90c5d0a46598829116ea197c3318b7316be09cc973862f083a10bc3668b6b25a22164403852f024a04c499b837685232cc446788d329f62dcc3328b5f05222d448ea986f16f14756138868b0db2233c46983d323aa29b4042840d16e2594c5b684692cea1294ad186cb0d9a05acbba5467afca00cc09d8374a3ab5da45b8840d89fe1a9a148cb5116620a4420690a710e1103637b8b7907a61bec5b691d52baa5bec2ca85a716e22dbc27f858d25a21aac2fb8863064e08243f783fa85232cc414886e30c1a10345b592d110ae4b5c3e3880f23aa194c32a844308d209fc5b6988929e62d140ae87a9266f0e3453651d58d061a4cb1d8b78881b2cc4a338a6d081a2db428991d4881b1b8c96a815d10ae203caca85070a2a15245b78595266e1032acac15d0db24cd45b8821929ba2d141a886d0aaf30ef41bc51d5a79611a4bd2813f23a11036a978b7885230a4436586cd0d8a47542068b6aa3ab1b6446788d308625654a90813f23a90a46abc8b6b0862234c46784292fca1b64968885725ae567cad58b792c761a0c14855ab8d260a46368865505224b3aacfc6fb0dee2db45bc96fb2baa2dc42ca859109fe17caabcc6e325a2215c43187c70fde10343648351168a0f1cc4483f504fe0c9caef8658881b4b4442c8807083a1b64206805906ee0e3453681310a5d10362939495087e103420e88cf11a64b4442c88072eea4cb45b6556f82d61582ab3c60d0da15366307846d0cb15326139905ca8cf02149a28b77298e2dc4a3394c91062429c59854c98bd613bc25454c789fe12a2a33c21516a14f2e0a28538a7275324391538189ca12ca9a0c6cf0d92157a97dc60d0ca94ab6b3e868f0ce5475638a8536a067147c2b04f5180b6605a526d88126f929166b38c5d1a065d645f04a3f8dd24bea51dc6410c72492251bc6e926824dc2513c1f3012a04049e5473f8806011439f4a1180be519a504c097063603624ffc4cf080a115a125c2cd049619ca4fcc1190d1108960fa8195044927ae07b84db014e007c25949d58c0e19d24d2c68d0d5124eeabc87e890f71a3433a48038b1e56823b9c3272f3d08de3b98237114201a4033988b30ad1fe6371987f28351dce1ca956d00b908de02e956d0ee6229411b815d019a02fc1158395298e223a3efd1bb06fe48ba3b9c069072a426a200d4d928450f761e29726851b508c9c087c2846f6234442417f8dc253ba0b0c60d20d9041e37393412831017606880cd0bb622941ee805d00d2019c0d3985713aa495a02ec3dd01a203342ed88a500da01ac034877300ba1b749be885725ae10042cf94192ade4ab48ed90c520c65eb41878543147e041c0f6817f02c208dc146440180ba1dcc1ee80d1019a176c483840113d647f44ff8a452c4d1006011806d00d601a403392ad23b643147b69063111621ac51f84d708ba041c0f6817f0ff24c3c0b1405d8ee60f7406880cd0bb601a4033805d143a0e4c45095672b050176452806d00d601a4033805d0b3e1b9c80b956f255a476c862906310f600e42a1817f020e22dc0d18209080228248fe8a2d0bca20bc416881b25ae08dc964943d283210149d488028803150c373859f0bca20bc416880725ae08dc996941908024ea4223477387ba01a40338773034608243ef839314b91f7e01189e114462294036806725aa21644308807106617944f591fd144e28323b9c0cd017e01a403388bb0456560a1eec021002e0f7449387730292288c092839314ba1b84a7a834512b91dce1ee8a2301a203342ed989724ad0f76010801702a2034406685db07ba27ac80b8773120e28744a087df024a4e44ad5886e8fbf5eb44a0477387ba27ac06880cd0bb61dcc06880cd0bb655bc80b80bf00d21f7c45b90c5030208ac8b947df81a203342ed9257202e034406685db114a066cacf91728ee71f7c3738125019a01b403580690042005c95691db218a150c51d8149038605ec88d91d50ee64eb443595a72b151f7e3ef88a487bb229406880cd0bb6269450883dd0fbf4bccb3088ee87bb5b8c45283dd202e592c217893b13f10f7637385150b1e16140d68125019a01b403580690042005c95691db218a150c51d9033029207040bd839729ea21ac1a5830f03da111c3ef83dc942322944838125133e0854b118940934b22942cf96e3004629344d6494fa6ba508a4a5d5d52ab660023f0c9a51296405c48f894f142228dc80b86db0dee29544ab8345202e229403580692b3e4bcc83e85e5225e150c3f0882e946f26944a59017313128464a789a51296034429f80cd0bb6405c52e88a5272601ac03491db218a2844c3d8872929f26949c9894b202e247c0358067143a1be44ab8a5d2abe555cbac494b934a4e4c45280cf019a01b40358595129e3d4437886f30dea0fbc4a58a1b14460f4c93891c70c764a1a4a7d88f134a229429f894f0dee626c2a28a36b1372694c4cc8a500da567c9799160b12f01b403492450a8a426ac47c8a50b3e26949c9806d00d61bc43798a59311e0e4c92c92450c7646eac47c8a50b3e1bc44ae853f019a02fc034822b13aa08640ae907ca72722944dd90170de21bd44e0859f133d2696c4788ef2726165436d86c5134a51a44cf89332cda))))) (q (q (q (ReplayFast.packedGroup 6 0x374ac5ec6bf3177025c04c8678b1732b540978be2b16f19f46b258b589d61a9ac59c67d1b7d62c633e8c76b15f19f45fd46998d321aa2c56c6910d515ade28096b6b1570f4c51b58a98d861c4cc53d1e11189629633e8d5ab1471a2c35355ddabba0ed2c50c7112371627ea6c86a6b13b19f46fa589b8a021abac4cc0f701e2129ac2dc2210bf560be38886c101965f1ebfd85d495f72becbe38b0eaeeb183433a575b8c1a1a6c33a55f9abf21fa2b47c3c7259a0fd415a968eac870c74a2d55cdab2e160a160c2c1263550fe00e943eab7b039ca275537824a460aa6cc4ed30b5524e37c85d10e5d4f0e15582ad010a0e529d6c1ff305d195637b869b0ca94c7e28d84169dcb017c772525f86920d82772c06100ca3b9292ec05f01ce0c0c3b35251aeea513a84fc6d7213d491e2cd9536902b1b9c40a8722a47b16340e1520d8e2a0bea903c0530f353b9e28991830a6a016477351eda31a16448dec0590a69433e1ed834d07353e4e3069642842f085c8678f92a2930b74070931ea1131ed41974f8f80a21e6a3fdc113022e1612308c68b1d25116e04b831f281d085e0e88f92833307440e58f8e809b48ac31d91b48017063c088819901fa01340c7808709360a9414c82a325be422492c8111042e05cc0ee847b228e46ec9059245245e495c187863b01d61354005428b8c760c3c145421788f60444034853f303205c406380d303ba116c8a3861124b245248dd853f042e48ac3fd9206a29308f40a4826b2b860b3210bc2172b8a0522308c6fb0c225364019421788f65f3c10b863b2489085e1878acd197e3b3cade8d471a7e085c2cc800b248932fe6aa8cbf07b6315a7a3cc592926315a3fdc4d51e8d116e088817103ba45248de925d248e48f431d845b0ff64eb4906863b278647b47a384d7099e497c3389250a1130444844555b89ae5732a0ec0dd00f1434e26e8476a01b4b341e3941ca00b166c96b93492eb61c7a7d3c7cb10260e1c35c854a9ccf556ca8d4e3f8be604042fa4e3d9c7e399c0e88e3c9c7f073c0e58e3e9f2f3e5c0e781cb1f4d3e5e7cb81d121a53dfe8068f7e9eef40147bb50159f0a404c0e69022a01b40740e6900ca00b40140e690149f273e8c0e58f92a19f073c867475f94a2239412b8922814300fc16e875f01411ede3ca87b6b12f3ccc0c0909ab11f00b40a4588d805610eac45c10d02c562063039825290561fe12482ccb0f71394aa2586f8b2217d2c0ec56703855e7e12490e6aeeb516419657699df60604837506b83c641aabb2d3a12b395c9e77d84872239001631d8004ad0f0c3c3f85461892e5182773c1111dcd047608e8178acbb006cb2e567d869a0e72b30c7b910c93e46047808d1f211dbe11982d10edd5976017843aabbf03ec35755ab806200bc1ad9326ab3f03e40fa822aab2b0464c0e445982ee05d4060801b010d003627184112949002e0058459001a004c90a556f842a08445625551aaa2352c1088ad0aaa308541078b0ea9f701840318388a9e7197c322450fa7921cec2879812a83716342db8584a66f06448eac11102e9465e1008176922304ccaac48d38b1e56ea232c14506f50a468cb8b7708ca2db43708291163e234c5af86650cc62dcc4888b7491a7465c5bb846516da234c5368b5125aa218c3f791d5064e083c1fe51d5a3aa51fc5b851d5a3aa234c99b919716ee11945b68a6d16a24b5443187ef10c220cc3bd8859100e0a4458f847b043255449b783fd16d60c1ca0d974d16de163c29d8125031600eca63c0e726aa01e2a0dc8d323aa4cdc365862d0c462dca99bd19716ee11945b68a6d05222c7c370812f2b15234e4698b50a6470c8cac448d3a32e2ddc8ea8291163e2cc4b36824f11a618cc5b948d388ca2db48cb8b7723aa0214a638b7125aa2cc442b92d72df62de446788d30cbe61bc5ba51d5a32e2ddc8ea8b750cbe2dcc2178b6b083a11945b687498e924cb28eac291163e47548cb8b77166210bc5b986232cd9475620e8b6b08ca2db48cb8b77119e234cc378a4d16f111968cb8b7708ca1bec5ba865f16e61b14317824f16621b6c148941b163d11962328291163e465c5bb8b5f0cca2dcc46988cf0cc62dd4c378b790dba2446ad2824f28362cc2232d19716ee233c46991d516ea197c36f8b732dca4c8c2328461266e0214a7d8b7129e655bc219851f122155be042862d2e461b2c019891182d6157c0d18595122153ce99b932308c2465c5bb91d516ea197c5b996e5119e234ca798b6b308a5972a7dc0852dca13fca3f94c728860d0421980d90a3e05ac2df855ea9e7465c5bb91d516ea197c5b98291163e53cc319824f2d0d53ce8cb8b7723aa2dd432f8b730daa5b9446788d30866181cbdc5337a32e2ddc8ea8b750dbe197c5b98291163e29b499b8b6b026605341ca903aa66f0a4458f919716ee144c21786330a72093c092958aa647465c5bb91d516ea197c5b996e50522233c46994f314da4cdc5b58513085e61142b093230a7153ce04284a50866147cab7533785222c7c09991972c4e2dda8eac60d08d21a2c3295197a32e1c245b651978e1e0a4458f91d516d614241c98a6d166204cc0ae83450dde465c1b08b790f761bc43e3880f070e0f742a451d58e1e0a4458f91d516e24d14ab686c70db62de4adb8b31024a465e1a2839314da2d440ae9765232d) (ReplayFast.packedGroup 6 0x274e6b3867d1b15272e10c95870bc926e6bb88376935b14244c9d7730a5125fe353868b12a61abcc26870e92a74fb42a993449237122495548f5a4f210da1ecc57730f50096011956d13c20094357891b064e24e4aaf8992804b008c4e4895307b225fc9a2870f004624e4ab689e10d8e1b4c974891b004a005cad9843b2b6e41741b6824f11ea5d64b24497f804625fc1ec891b00da01ac7a5859122fe1ecc4e589db13de4a9c8e7863b252125feab689c91236005c36986ff204e25fc85e8681119525fe4f08993019e033403383ed12ce0f347a18fdf251619f44494953a2fe19f44eb491ba68a1654384956d1236008c4f089cf0b4e274a48dc6c707b255b42c6927f0b0a008c4f089391392264c1e986d30b1a264c06680210e1e17d4104891b29720fdc8fe81c107221fa44e590bd2bea1e2c52997a287b301b401280172ada229480b89530de61bd43f089ad2a960f6421d8ee929b625fc2a28ee292ff286c4f284f3142e1084330929e92a7405c2ca88a500da01a401189e1135a166c2b2851b13a5247610a9396805753f401549198a265b7a46ed3b525f10b6e285951c805700ac16d865f012e3e4c4fb42db8126025c16d891911ba0cf44d482f9077e093c4bf94170f764b5c48e48dd92c22372458c7ef286d0b6e8fc897f13722374458838d0192031c0498097136a254c1f383c723ce0b6c7e6491da9fa2472529c09f026e076a4fbc67d13ed288604c8097012a0edc1dd87150d9e16224dfc50b026214aa48ec02b0132025c84c8f930cee294c34186dd123a1c824c0d2d1268e4b32458c981116126e60498097299526060498097299626fa48ec02b123a197c4bf83cd136924764c083cd137122c6a7e88b10056025c48c865f1f2624722d9c5b3202922c64588019004e0d740a48a21012602540979014916300ac04b94fd116122d60138019029122c64588f930cbe22d2529c02b14b6197c5294a61885e3e2a510c0c7017a088a498c019005224c24efd2eb0d5d26fe4b094e70521259624d86ae92b3399caea4955913e009c00c814a92630cf413e402b805653f47bd8a5087e3032c0638099012a5272015c3f1019600ac42a48b9852e0be239cc33d0d51161e9a6857287e348242c391f90192031c014829307ce0fc44c4896513020e3c9778991126201321f8c58707e23e644df43f1a412032401482930b0e47e446283f1018e02f404a83e71f423e644ac83c70dda3dfc4aa838d1172277c39c8f210c762984850815d030228848a58ecf0455277e2c3838d07e201bc06380bd012609cc1b78a510cc2277cbcc822b29e125560648587241200a414983f100de0abc139826b12a93e862c3920914ae3e661c798e68cf7026404b867a9ef719f44fe4955aa162392449c0370cd650743f287588b0f0fc44498587067a54322c3c3f1112626fc4ac8099012e161c1e9909914c1161e1f888931f321abc2c383bf0192031c04c80971f4225522c3c715124625644df80c9018e026404980270032025c04a898907ce0f1c7d982f9049e21140da8a31113e161c50581511f5604dc7bd90189f670f1c4aac0990032025c472947512a93e661f88893137e256406480c7003200a44d488e51f6626241f383c71f3225527d9c097013203240638095076e3e8684c83ee9f3353f413e4931879a0f4c4984f7fa1f218ec872489391260e4cc734f5b868e6162449c0c7017a088c00c80270292031c7ad817100de603c4494f5b8032009c0a48093012a4052449d56d0192031c0498095117e22241f7889307a64022790c6390c765e240c090a08e73017c04c80930112025c04a91ab21ca3eec8e29087238645f411980dd006e043424384050e713c5e26795069e2b06bc0d993b69de718ec7ad4ef1839e3e82769c7bd2d390fc6a7e83f09d9b3e647bf49558126025c7d9475f854a18ba1f8c0c9017a006401489551d9a256476980872412295c149875f07e226fc77883c7131247e4c758ef29de3024c04b804d054a3bc21f8c0c9018e0fc40498019012e00a48fc8f1504fa0efc17d4f15a3f24f0a3afcecd2412295c06480290526031c0138ed302e22564151833d054e26fc78a804d07ce47e43af918b0c7645ea78ac3c7131247e43af908106fe45ea779c27d27853b4e7668a511da6482452b4ef185f23ecc4724ed38cc202144ef4ecdaa264d123d2c7e50f4925569048f57128e3bc431d98ef14b6255437480c900520a4c06380990126022404b80950d0662ec00a86cd099e0fbc1dd89b913020f4cbc48ecd1de63c840ef80df06163b4a778c0c900520a4c0638097012a3c5477898bb0d9a0fbc78b83bb0732259449883d3132163be04c80970ced63b619e82f8b1d7025c04a83bf076d47e604b8095077a47e2c74c6f70d26183432958e7aa261c2ab2fc68d2cbe21eac72c031005e0d6ac71c033037e5c4ac70c607005e0b141ac906d1fda4c6c27381bf0965637e16283bf29f203d617e80f5014d63761e0826b05ed636e2e38f10af130f34bc49800b1b30f3449d9800b1af16d42f958d594fe04dc55058d38dc64fccb4e58d18cfa2ba2c67c67d1ab1633633e8bf4b1331294c4c8fc2b19717fcb5c58c98daa1b4c36c81371851631e0f69812b18b087c2df85f4af1b1b5436b86d92f1a3012c61c6e330c163062e78e32b0b7140cc2d58bf826e)) (q (ReplayFast.packedGroup 6 0xd340ae94e8a9b74df41e9886325b61fbc34196a107e9533633e8c70a99708142ed54ab858a19e2a4ec1472db24ed28c0c1f323024064c0d541d84de56929f2c3252955406608981c28f0303ac3c048b1916240647d947a386fe1e8a9dac3512af115e62bc81c28f030c249f0428586fe0a12328d54309a21e02324c6490ca21b429c1c72b0d8a19ca145c01f010d0a261bf95a680270dfc31d84870a8a0a2c00982888c9f193c9a1c4eb294905e61008178a60f03fca4752fb82365fc297cc1e3060e1fc297bc08f061a4f82007c00f05094b4e31d948ca53f45b484b529182a614da7c1cf831e9a121494d4f8388fa12047b340a78c9e13ac05394a5001a3e0a945c07f0951479e5738dab1b2a346cc398cd8a39f19f45fe51c58e421b74be951ab9fbe462e53b868115cd45f633f977aa2f734bc66193511a853f7e33f8f798cfa29b241dc5130abd029e34680a6848f0cf4c6e4245aa5620ec7ef40a7a896091c12280a703fa081433c856326121c549f24217842e3de2880c3f322654396b028d4e99ff2cac872867f21f132fe65f8cff078e32b287ccca91aa20f1c67d50e58cfe42067ec8c5507b632f27ecc3d3079a31025a6ccbf07a60f346214b2b96562cb45a083db16b92cae5958b3f078e2d322a7c54f0aa64e827d9c8b12f962b4253cd5890565029e3278fb313ea0034a4980a70a263f642b195c52dc647f42c7909f0b92161424c85d7028a0f041b681f303f617cc53c9147312e55444589019a0320f4c55848b191622aba53cc5e114f2415ec4b913c94f329d43408ae4814f0c8c32780a7003a0a4a053c3230c9e3ecc20889f5001a029c063806b2fca512cac4802d14f20dcc1bb8715029605b404281a903f207cc9848562a0935f64c01501598a60f6c65d4fdf8bfe53ca53cc64f064601ac2758fb3001a524c336841113ea3f7c05395c52b12031cbf2944b005a1b643848683053e0e3414d947f0d5e637498f879b0da215640a58227202a1a04ac18a6514fa29ec53b8a7914ce197ca66501987b622c280ad18516622de45a28291299a2dda7efd5890c5d3f66327800d13ea144c2b196e323fa163c2e484990bae10c43fd85850d5e07cc0fd8149053606a26bac3bf1ae93eee696813717b93dfe33e8b7694df2e2457c422f8ab21b42053c64f06460304117833d2896562400e80a705f108be3278fb3001a0c8c4fa80c101523dfc357849b2896562400e802d045e46140a88a6f02da068c0f98fbb1fb23f147688fcb25ee3ee27eccfd9039e43b27eccfd9039e3bea7ecc0dd274e073c8784a6fa30a29bc7ddd0311db640a481a8f8501ba4b4a537ca6f025e04c45904a6f94de04dc5314f7f8c9e3ecc4fa86a5052a0a74a25801d1efe12a27c1c4150cf13df67be90489f033e0482b84bb1f053e0625f84b51f013ece32783230cf2091c1494fa1a61e1cfa7ccc0eb25a53dfe01882470c5e10fa7bdc76d27c60ada7a5c05b087d3d0e02881509e4301640a8493192620bf2056c23101593ba60b481229dc70c3427b4e678d164bea22bc01108ad35d698d81fd076533ae10f85f89743087c2fa4a1783fe15e40e248b1b07e2a6a012c6d32ada22c401292e9142e4d125c4c1372d812da607b97da804b00949a24b5f94ca19fc5544b35879a0f4c61f43f18bb20fc406c4a7f823e07024a9c0fd30e1009645884df004a55b43629513142e294c2f78fff0e1e07fc2dc89530cf212cc017801f204e16cc1b6959892a7544c45880252ada285c3628a531ffe07fc4a985ef0b660bb439b4a5b87a65fda522cc8519ce0f1c697497f99d632441e38d3892a7254c387839306da05324a9d34512fe55b44588a172a2600943628a531ffe16e410285ef0de6254c37a86db0d8e1c542ca853504f619cc33c86830d4a1c5429a853700b21c3c1b68a4505d2417421d802f2b31291623c87150a6a14dc02c902706da4cdc092839325be0ab41278a5b148a29fc59a8a8517da35d45e64b3586ca1eec96b871f0d022da253fcc6917525ebc1b24a5b96be2cd452d836514fe2edc5d3844d041e458252dc7bb101e5ebc64d8a5b19592cd6636868116692d7e5af8b8917422f4c5458d75841e4ca25d0cba1150e298c5418a9307a6113404f8fd8974305748638eeb090e42ca5c4ca9718262f7c0ae820f20f92d7e1b287bb25ae203c38f8b5f1712113452d9343160d2e265d086811b81296e52d8b5f9b4e1a045c44a5b8a1a4e0a529d8253159285e37a84df2e8a176a458c0252ada1abc35394430d1e4d1438786c70dea544ca5488b112fe1c542fd93070bb607fc2c496ed13cb0a8482e497f8da61c5c84f8591260d22c63698a170e2e1abc353868b0e1e4d1414d86f50db61b244bf89530d1e1a0c19385952ada4eec4f2858d0bba07fc9d68a531162363c6348ccf1afe0f1c0da8f7f2201294e6888d07196234240da942693cb1b4c50b8717268a1bd436d86c50d9225fc353868f0d061abc19385952ada4c1c2ed8577275a19e4a4c905d13c9285e01286a70d1e510c35793452a2652a437a86db0d8a1b24363897f0d060c9c2ca956d0e2a17ec9dd93070bb607fc2c4867124f20eec4f2c9e50fd221bc38f8c691a22613c66749e5900e27944e988b18e3e285c4588874942f30d4aaf8cb093ef1b9c6ba49ef8cfe19f45af49e59a0e340c68696771a09) (q (ReplayFast.packedGroup 6 0x1c54bfd85c9078216d42e385cf0fee138ca4d894f09624e642b084730d1611bc35653998782173c3fb867d0df61bd42a986a920e310dc1e083bf0d0602ec35780fd2b5e5fb45f496911b111d3605385c50a361c54bfd85c9078216d42e385cf0fee146c38a97fb3279173e3f0956a89c7029c2e485c50b8e16d42ca894f0cfa146c38a97fb07820efc0d695912b2e1d0cc2d80210fee1c242e784e3327a54e4bfc86af020203f40d144e38cfa4e642718c1f17b218441e695e7184e1e24372874c89c7138c6a28611079a59cc70887d90dca6312271c15322da505462a4153abce41c4b3940a7929e146c38a97fb077e4c242c187430aba4bf49a0855f0822138cc8186fb2626054cc76867131da0efc3a1855d28d2650c0f980a7067a15741e095db25c2068cc1c594381761404aed58ed877e1d0c97e95e18cea0b9c3544153877e1c54984874325fa146c9a0855d0b061044271855f26261becc8183c12bc2015c0a9801d00a2034c14998ed0cea0b9c9e158ed8ce263b24a7c51b077e253c2e388d332831be43a1855e929f1c541df91fd327e146c29a99410b2a17142e4894eb2831c541df851b26121d0c97295dab27f3b7c2da807caa53171cc6d88d30df21d0c34d9528b2771a34c6d5673879a425a4a7c67d0a361c541e083bf23fa0494ae696ed273259cc6788d45183e1c241e68e13129e4e42b39d1fd024a0f04b39993f32761c24614593f8e12353ab39c3c1077e64fc5e38bd9079a0854b39593f8a361c54bfd993b13621fdcc9ec6a90d5e140405d593b877e0854c8c8f5b18814e6633e8d5119f63854615821528461f0c3c78833144f4e640ed446f8d1611bc08186a888df3e4c15f846f0c22158c904846900da036490c85c91dbe163451385f4afdb35ac6ed8d291bae338c6ec83cd2fd9173e5e38ce32d2233e21c5c5cf071564e608d8178b26f616c2c4593587b65062648c6e30dba3242c99cde71c1d64c609e814300655c862c89720b2270404c89592f84326482142c30f05095aee37396ba92331b5c48c525d811e4972a28c0e728a13d4e0fc8f52aedb5db43e746558c1a1952c17c0c7305d567e0c9959eaf6b0c5cbda4a0980d62822c60c6f931813e460458f90a3db144c8f653e781ee3f0a266c4cd27cd42ae36f90aaaedb3bbcbb64fc780363f1ac96c409082614ea6b7cd6f1afe167c6bc592ba8ba604aae4c6730cf213acae44a7994f20ac2abcc5812af14dee02b937ab25305240a680592dc5622e0f3988aa7fb126c223c19d12a5003e9e493fd001e111ac93c05702913e0e02a840b0875094607082508af307fc08985789eaf3e0c7ab928eaaff55fc92159258b2217ca9dec4092779648e0a29182a6634cc49b55921b00250c49be562d8a0e1b2cb1658f3b1e61c32ab1c59f2ac54f161e693c4b23f1f2c1c2591d8b3e6462a15d42b25a9646e254946d094d646610a8958b22f050c2188538908f0d349a9411d823a211c29b5915878e59f40e5946ab22713849f259119d9e4f949825721a31a144cb909334b21f04c49cf590d8dae4d927abcf572555642e1b8814ca74b63e423c83b288bf04dc0ea4165836a383a008c0dd006e01d43a7876b0fea022c02f81ef09aa1dfc2a293a500220594141845eb2131bec2b05907826e34bac82c69b1d252da69748b6905fd640e36986f5263e1b42c80c11b06b5627ec4f86aea807023ca0157218be65c842fa58e5b1ca0292c7fc56102225e921c4c15d071163f60ae9752b1f709fc997424d85960932c7cc321052563de0da820f078e4e5c838967cb1eb0fa489e58f38a26460c29a8059087600bc204855b0ac2080c0c88170a6cf4d9c1c258f1878a59f2c77c34d10991ac62fe86b12a0219d2c73c06100be0622c6ec86f10ea1ef43e987ef284660040e5982ca30f461c9be58c590ea1c8ac4bc3cd28314fd632f86df27e961ee9c8987190de4e6e3e9881b273561b6821903520023b6c81194bb2059616e0e081c703fe160ac2cc01d005a052a178c0c305e1613e5f4984d97c210945f155df86de517a603d5df010d2a4e6038131026e2a4a603caf5025e301ac1fc0f301515016a02872eb04b05d438483948edf0f1c1ed8d10873303ac1f983990edd27fe26d84b28ec31d844ff4f1781223c5ab1fc05f060a4e92a51c23529460ada08bc1172c7d26e61c68591028a14dc36785170a3226e2b37c3bf058a6384b37580384225f5aae6d5cd29355fde08981f303855fc607991e2aea704bc0c2975326b15f66291852104d15f4e36c97e50da15f2e34697af8df21cb2627cc3b189d5dee340867d17192e3e6d68681171d52f62cd94bd0add5dce2739544aea3379c70d42fd858a0efc17e5723a47a1c5ab1ed05d00b645fa136c26d2c791a6619c8698adb361b4b7290f508665c8a9aed69d26ba58eab60c68b02c102ee34880baad27083c097960aab6756cc3718c92ab675a4cad993050dc21b8c64356a1841e5412b49c6dd0dc6326ab02c715318956ce36f86dd0d1a1a2c7065599844217e2ac4c02f003e0522ac3c131025e3002700c09900d60c8cb494de59bca167c700557983fe5d427abcf8309163d5a77bcef730b60362aa5d897228d550e36c9868a57310bc95c8538aa271b1488a550d8d0627526cfcd9f0cfa37aaa85c67d19ad541e2588672a9e74d749b854f187b6) (ReplayFast.packedGroup 6 0x589cc0545b1878e06d4aa092a10b61134e5838abd036a3ecc87e41b3924e029c29f83c1077e1c5416785bf0b7a0714b1185fb305206cc2698b07036a21249fc814d2662404a9fcc5132669212613d92df27ce443c77d85b31f3e01640a48105022241bc3aec84f0eda1d7425e884889a7083c0978d43036a404c0a68513266a47b496f814902225da20d9d8290e2a588c2fd83bf014e16fc0e285bd124e14fc1e090db011a06d40d981af1a862c1c09790232846451c0a687c30a264cd48f68ee70ef609ec9f3814920fa062c8b48faf022a037426996932d024fe41e397fab0531c54b1185fb014e0efc2de89270782330c55e820f025e408c0a68513266a09ec9f391691f5e12f466f57fb87d2453ab40c301060e0fb48a744d38e26133c269916122ee1eb42eb44c78982131c3ad5623814e16f41df83c1124e16fc11180f32c462af409796810f8a218cbfd92d130171c2468057fb8b7a311abf6c47b00f15a062de83bf26b2311a9bfc1d50f1a1e2499d934926fd588e2de85ef2c45593ec3281d4ac470824b11814d266241847c29867098236bab11c209231a04941a385df30ce1c247079325ab6653d2493c0a70a7e0f041df96230b2a16fc2de85bb038a2f7c60e892b152e2f2c4948927041e4d440da8c0b21b647b48c682f10bde088c0a48125264a52a41f6911701b60414c7b939720de43c487e8789060e0f2c9a493f9098e15c2b11c0a707820efc38a95290bea51dc0fb949317be30745e581b5268e43f2a3bce3f28ed578628992e5266956ee1049840a1f70fdc3f487eb0f7a216c87d50b1841e42c2875c905036a2014405873d10c243ac1ce5395a72a2412ab8c595298554a638a8e3f0bea53ce0f9822295ef2bdc098812f18112bde57b81371529526ec9f918ca68f60a45e55331825e29ba8a4c32705f144d60728f6aa0ff4d1c9685071878e59f26cdc21530013346812989320fd2ade0a685b294075a446cd4919983e08545ec4845b0ca117a3fdc6830e71171609b8ac288df339cb488d00851b04dc0978ab6814f0a3405383c1077e1c5416785cf08de17144229135177e334409b96c72c461fec66b4845996a2ef409b87092c4e4bc22e2c46f0b8a0efc38a828d014e0f0448c8a0307b6344c5e78845026e1654a79942294071c542e78bdf320e34bc38496271aad246623785c5077e1c542e7828d014e0f041e38919108a165489a834d31ba5752422d309035a1d0c42292fd2d6124662e280a7078224645fa85b520e12466384846f078e1c541df85cf07822464aff8c30923311bc2e280a7078241c42ca8a0288df0efc1e080a7051a1c542e7891918f2312c6358bab08de30da48cc7150b9e31e46258c6b175630dc63881370b6a17d41048f5a88df04dc23745cf8a36171cca095ba8b8b1c4c38a83bf0782029c146851b0b8a24642e791359b362ff466f8c79026e0d141e383610f761ef439e87e9310a0fdc0d682151dbe36da48cd93b1a4117161e080a7051a0efc38a85c51896344c5e78cb3068a04dc1ed83610f764b5c39e9371282a1654b4045c58782029c38a83bf051a24642e28c6b175630dc09b8f5b04120854c198c708b8b029c38a83c1077e1ba41e985c5177e0d345018595261206b43a1982d25fa1f64b2795e094075754c8c886f17ea1f4c5018ede8b8b0f4c29f82cf068a4484b4e83610c4644d42ca95d510e221d43e587ef0b8944d614680a70a361c541df93090e86157c97e86f52bc21a0c1f581371b3144861e986e90f761ef496b87e90e420fd466cc68314870c9c354491998e62fdc6ca81372d8e588c6d887fb841260ca2e7c5c731b6290c2e745c5868a0f4cc02955f07ee4cbc1b0833bb0f203ac1828034851b0efc38a912123fa0494c9f8f8b08521c2419d80a707821c4c146949b0b8a18542e745c5814e0f041df85c50ff6246466f8cb319ae5b1c61b4919814e1fec48c8d1b1b7a3d6c10a8db09233508c3e288632a561eec96b80a70c2a0b0c33a89190d06188c66c8f931b81336636e87211ff60f6c62547fb87820efc5fe8bcf177e2fd436e82152f121854161980a851b47f409299290ff616542e385c519b20a345fe8bcf22922efa146c28d0dba44d4ac594ef0c464cc466b428d9b6e55441468cdea2430cec1df87152dda44828a4cbf5325e2a1a66ccae71a3633646de992f1b61448628d95cd326e597429d4fa38dea1c34773856092330d1cb19938f0dc631e22e2cbfb19ba347c6da846f1b850cee38a83c1077e57cc216833b2dc2526a19dc715077e2984a9483c10e12029c8fe993f325251bc113802d0ff6044408a81130b2a17142e4860712320fa41ca91212102552c9fb826f06763e8c87b81cd1fa944d65608aeb156a1d34574512195822a7c575991915c93e8e89a9077227a44a48908fa3060a08c48a4828486770cd419d83f0a937146cbfd9183327e64c43f09570a733008caaa50f98986076a840c47905260c8c4ea50718a360efc38a93090e864bf482e862d05de4b943574a438cda160a4a7c1cb3001029e22080a686c7290c1b1474d879a21aa2e7c51b0b8e56ec37c872f2cce07f453f446f842a3d6a053c0a708de155c2aa85c5078216d42e385cf0a361c54bfd85c90cfa253c3fb93450a361c54bfd86af0d521a2c05d850120e1138e84090f888df1d3405385c50a36)))) (q (q (ReplayFast.packedGroup 6 0x27ac17682f505e64f9c07b812700ce0364180812b1e860fa4be78129039640d2095c30103be05ec29f810502d60fa4be78129212601840d9412981d60cb43db821c824f06a40d5816b1e85042607185ef0b7616f42df808d008a010c0bd80a70782049c02f810902523ebc81189eb05da0bd41798f4327ce45a48999125227604148ac823300765084ade41298bbe010c2df85bd0b7617bc0718127021205ec29f81df01ca04a40958f8d31164f2498787930eaa08741058fcb05de513c7dc420b877e0fcc1f48fdc825717bc021812700de16f407185df0b7e16ec08481290346017c022817b014e14fc1e083bf059e024c4f582ed05ea0bcc7a193e701ee008408280d9060206cc09583e900be0234852927b23e2464c934988b080608cc01d93a8836702348f291892436484c84982331f42622a095c0e503be0fcc10e92510f2642149e4988a82530efc0c883e91f0a410c17682f505e60e62084c06f014e0efc09281090072068c0348555118a0fa40e5808d22c2453c0f48faf00be27ac17682f505e64f9c07b80d9060245a489991252276456420184cf0466039c9db4127808617bc07181270252072c785819720f904a609285ef0b7a010c05381ad0b6604940aa81a3077e27ac17a93e7053e0fa43d1412782f6029c29f812731164c3c094812b033a3b4417682f51e4a08cc789412b9f0a0bb417a9031046640a2094c127021a0184046812b033a04a2095ced113d60bd49f38f5f1e261cfc7a64129811a06b42d989eb05ea4f9c82c90290e7e412a071c5ef0086534c0e680e2824f049c0c8819d1dd5049e80081971db5038e2f7853f01c503fe9958f2081c7026c0d6817b01c6622c83e81910b65038e04d81ad02f604a40ce85b2808b010c05383c1077e1c54167918d2e424fe4acb85ef27ce011477394d6808b4fe413d97210bde4634acb94e323da01140ce90f727f247b48c6972129c617bc13d8045033a4f9c7ea918d033a5c842f794d2808b4f9c289817b0a7e1c4c02280e332120fa407f81293116049a094d30f0eaa0734a4f8f0a81ff03fc7728faf1f1a3fbc7688fdd1fd2622c07284cf27923dac97b8fbf08f23f12071c51300da154c2eb84092ace04f40bd83e9025264c49d0824901c63e347ee8fc529463efa071c0e3024f073483e40e3839a453c89994a3225d01169f39597027a144c83790db221e3e7c77d81e101be00dc02285530bae102403680e307d2049c094c02906b5049e0bd87132eca64c2071c5130e264474015972e808b3bec29f91092e4e1d82021c0a70a7e0f041df8715059e06cc38c804323da46349fc814928de56240168027020a0444089804520de049c13d92df27ce038c8878efb1f3e1d7486d412780c24fe48f685f30bf6445c2df85bb05e2547c7ed83ed2952036c07c8f9f21fa43c477d830703da00dc2639545221d01161e080a700864634a3780450e2a06cc38c91ed0292044407185f3004e627a07fc1e903ce4292071d2e32bc101168c691ed02924fe438a87130bea17ec02285530bae5ee430293bc808b4fe42fd93e70a263e8c1ca94d4808706cc38c80a707820efc38a82cf029a134c2df85bb038a038c03485550086404c829808d00ca03fc2fd85b3204627ac17682f505e64f9c0ef9059206240a481a904b099e10141818233008a03ac78a822c81ff01941df81c5202601a416782f10bde088c9818fdb07da418406d80ff1db653447c284c9206a00dc0f48307098e1d6c424905880870efc0e283c1029a1c6414685c5036a4424021820905e23f6c2a783ed29a1010e03283bf07820a342e281b5110207140a687150bf616cc4f582ed05ea0bcc07b80d90602436c88790f121da438c0758043046604a410581271e2d04a6032812915062a24106812b1e2d04a6032813702522b0c1068f168b8b561c57781371519038e1df80a709a616fc0e283c1029a06cc38c871501c65fbc1f6910704460c942fd85b313d619da071c3bf014e134c2df81c50b760f040a681b30e3214fc38a82cf0e3617ec104822301b603e407980ff29a2153c8099001206a038c183902d06fe00d4aa0454f851a0f342a785b1825e17122a7cbd515064d445e8428d8b620a3454040e38e26404c800903520c23b6c7c281e900c20c1c01b84c720b22124071875b20ce1324829854f2895212625f954520951c6e1df80a7038a0f040a692e30b66024c4f582ed05ea0bcc9f380f70e36036442483230ced212642487a321b641bc87e90ed10a643a23d1c08d0396042483e914f22d244948ac912f00c2100c02187a29093408c8099043073340a4818839920691c6e0a6806700d62404c3644d3878205340d980a70a7e0efc38a95290be617d4a3b81f503ee134c38d808d10924294a688061021a622c4f582ed05ea4f9c987927b23e2464c93482330e7d21261df81b32a520f0405384d30e3222c238dc719116243f2269c7150bea51dc0fb8209029a134c88d90fd20261c6c38e812f026216c4bc48bd089a71c542fa947703ea15740fb81dd029a14fc26981b52b0e410c1e683db18a1134e2d890432002134c0868cb9036e0f4cc2445b1825e04c45e044d3a0c615ac2b190588367177c053853f07820efc38a8927036654a42f985f528ee08240ee81f503ee524c269812f2bc205348bd90132086400483185b119ce) (q (ReplayFast.packedGroup 6 0x5db438286df1831134e27784b78d1a1a9a074c211036a4e5c3c687890f22216c3bc93490e7a20dc382870731ce062c9b585eb0d661ad424780e90b3a16642b9839d0742024425b8ee282131f54211973681c7110454840b18806005405383c1016204240718bb3175a2ec44748ba7042a142c0da94bd17761be426e8bb509a6197cbb68bb689bb02c407183c108062eb426e8ba9014e2ec400a8ba71766085408481b50a1652f45dd86f911d250745db86df28825bbc19385952be26304c4d86990e5e3d8497e44dd81c60f0405880a7176200545d38bb3042a04240da8403175a142ca5e8bbb0df213745da84d30cc650745db44dd8a1613722d2c67d17c1154e00c988c8163049438a91830162038c09b8c4c860712ac15a8fec8163029c00a812501c6042438a9183026e31fc10a83c118fa0c0c0da835b0161153e1e682f2899320bc3f4821909924dba26ec6651ee25b2a269c70710c220cca8284c987ba17921adc35b098f24ec1fb440587fa03bcaec435b878a5f2a084c1250e2a460c084432d877e0f045d24109877e0f0408480e3880a149c38a83bf07820cb41ad8015026e038c5e244058e2a0efc1e0832d06b6049400a918319c2038e10a92d128d6591443083c501c620cca4986f92dfe1654a02435b824a2ef409b918319690cb6053832d07820d6c09b8bd5036a1012022c59b00891016371870510b21f4cb3e9415078a5f2c5ef435b814e0cb437183bf0e0a21643e984031a4a06d4b3e941506b5100e38a953687331a34b2f827b0ce50d6e1e297cb14890cb61a686e30a7e0b3c1e392d128d653ac42c885730f21f4c3e3876d065a4b3219dc3c7069a1b8c3e487e9070a0e1c1fb833b07e90cb61c293e3061608d415c430d89ce12ca181c13718fa0c060da98d882cb26344ae8a0d14660f1c0b242f5836a373409b8c1a85e70fdca18942885e30ad48a442ed971229bc0978c0a85cf00bc00f8150824f005c0108067024d0ade15a8f92845b601cad1420d8bea06540fa947684170e5480341e3836a04dc42241b3adc25cd20c9c1b52e72508a0b2c1b50a1654ccb3e412980da129cb244045836a61ea021cbc9026e339200ac043002a0efc05383c1059e1c240224109974a04dc61c40e3979604dc67340b1977604dc6424045ac0a011438a85fb041217cc2ca80b1038a038c0948c33177a4bc466183450dc6042443541298252311c62286dd11165b54a20412992b22f2c680834528d61b8ca7a81250325038e10480e302520f1ca3590fd12960592094c0e3041204a464d8bbb036a43f487b937f0336064e09b918d148904a63a683cd193206d487e40e381c6316c62c8ba70dba21ac1a38109a9ea049409b918d2f81038e071819b231a04241ed939d1f76410a084cd4317be34bcc83939481c743dc91783db036a350a00ac3bf014e010cb0281c5002a43dc1df80a7008658140e2801501c60bcc7cf817b008a43f408490db03c6037c2d98191033a0a6cace4109802a010c1df80a72c0a071407182e721da43f418682f31f223e7c0bd853f1f56066c0ca819f2236404c837855d1eca3becc6380610ac603749e48109221d049e0a881a681c7010c1df80a72c0a071400a90f102f6177c29f804521fa0c1c87b80e330123eac0cd8195033e446c2ae8f65202641bc77d856330260184073910f27920244084c4d127c1038e29f82cf060e05ec07190db033606540cf901320de3beca1793b1318d038e0f18128808b504ca24401580861c5407185f5002a01140ca920b00861c5407185f5008a06543d081ad05e65302022c127002a010c38a80e3174238fc0d6804502f6177c053853f078215747b2856302120cd42ae84dd28d205ec2ef853f01b20064013802b02a24b1483290c7257615ac268992a824f0054021871501c617d471f817b0bbe029c29f83bf036615742b181092f6a1a949824109a446486c0939092802b010c38a80e3174251a42fa8e3f035a029c1df8109036615740c984dd0ac6549c10583ed06420052105c4dd322200ac95d41b3918a0aec98283e8832751a42ae84dd2a4e4bf42558678824f07ac106410980861c5407185f502f6177c053853f059e04244f582ed05ea049c0f48193036608b41059201041a423a116d1a5210a08362b584d128ba622a105c17b0a7e08cc15b87ab27f64f24ade988b1dd6067c84d41b3a3f6467c85c82331ef6622a0c9c53f032a064c927830703d23ccc02f80e724ae04ae046856b09a25d8a093d28524f647c40f5856b09a216bc412882727924974c458f4126064292084c0430e2a038c2fa817b0bbe029c29f8109250a07ac09390a50aba622c2b1877524f620ac2b584d10b5d049e0ca922e8213010c38a80e3174217d471f81ad02f614fc08480e1024e04ac0d98f95213506ce1838ed509a2495a095c1270e2a038c2fa81ad1f2a038c053855d0ac6493a093c0e1060e07a4021871501c62e842fa8e3f02f6177c053853f032a067c2ae84dd025606cc093856321723d7c7b591d6836743147b685a523b504ae1938a091171049e046856b09a25d8c76a805f1dd50426183817b0a7e3fd47ea819b032a067c7c28f8d1da2622c073930f1daa1d5426884d9235e3fbc7fc8e011f7d038e07181091faa010c02285ef0212451c0ef85bb0b7a16fc0bd85df014e0f041df82cf0126) (ReplayFast.packedGroup 6 0xf0401f8709077e010c5e480a7183606d45ee80151846085440c8bc917ba0f141e687cf186103a63ea88091209010e01f8709059e010c97880a71a8206d400a8d4901d2355c34597751d260ad42559041269a444a074c03f0e120b3c02192f1014e35040da86fb0f9e0f1484b87d70d361cac74985950956417a021c015007e1c2437d83bf0e2a010c0748513056e33d44c28989042a3114b6393592c1a34043e1832708de1e3c55d81db2306026c17c853488df1ef43f4950f26dd0ade0218015007e029c38483d7042a11bc7ad82b688df029c00a803f0e12010c1eb8403b0ca24721ebce03036a0bd66508245a6b24d6c83840e98086005401f80a70e121bec1df80e919ea33bc672821505ea1fa41fb82452f7e11ba17ac50b0f7a201c1b2852d083a189ca928cf8848b085412240e9a8461eec3e187bd26921cf43c787e901d206d470182151b360ade70794230f7a1fa4122d50f07ed03a684b96732bce0f1470d8e032e3a5ca2021c015007e029c38483c1077e1c54092813701620854201804305ea6364263950f1bc102c68c18dd280830f1c3e89070807f029c0748041048a00fc05882b71d92198c33284bd098206d41eb44c1a83a34f225ec4411a990f5e015941d2eda0cf46a886af0d52166c27786830bc6401441642b781d2010401f8245016200540538d3b036a0adc33186651a8e50746a242b79a760adc37c834728460f5c3dd86b326921cf42b783dd07390f5e9f9942287171be4204838b08e50adeb198d4a81d3091401f83470162005405394230f764d2439e80e907ae58cc9c786b30db61b7c15b43d78082198c05380b1048a00fc07494230f8a218c3dd873d26920d1c00a94ef26fa1acc36d82b7ab6606d41ce856f078a165439782b71c3103a6a1187c310660854b4a960a8083091401f80b1014e010407483d7097a508c3de87e90f861e3c9b08d9b123a0f14630871514c2325433e97cb1b5d12f612280b1007e03a4a1187c30f1e0104053891d2c4e508c3de87e90f8620cc10a93611b36582c1e28dcf064e1be439785950b3903a60748245016200fc0f183d7868e537a0f1cc550cfa312a074c0a70082091401f834701621c54a1187bb0e7a078c2898a612c92265468481b501d20e7455f9183027a050c87a853518920e643b741e3ac4e3494a1187c310160d1c48294df18990106122803f068e02c400a80a70e2a0b3c26084bd1a1634ec4d58a61036a349c2858c532846078c3dd87c326921cf43c7880b1fce15bc1ce81d90a5a13440f883d701be010225ec245007e0d1c05880a7097a06d499244bd897a0914058803f068e029c99244bd848a02c401f94230f761cf41a3839d078a59cc82087c30f1e4d2426080150e2a076438d8a610bca12f47f385712ae2375238dc2b51b0a1be439785950ae212ac7f645e5848a02c401f94230f761cf41a3839d078a59cc9a480150e2a29846c98a030a161be4b9444c1848a00fc0588015014e13046a28dff036a508c3dd873d20e23272260c67d048a00fc058801528461f14431952b1b660914058803f28461eec39e867d002a029c15b81b51b510ade15b9040807f00fc00a83bf0982332438d86630cca33cca0e8cf08983179401f8015077e1c5453084c119e11c6e00a803f077e091405897b1077e4e3c3718c3e8bcb00541df80b1048a00fcb138ce089830efca85403f877e0914058803f2b5a30ca128ccb30cfa32f201fc2450162085401f83fd28821fa435a9558807f0854193803f04a20d943e1883328e617aa128c21521f60c1c31185e50e0a1ad41b087c30f1e20cc0ea81db205e5bfc2f581e90996130412880090141179642c88610f161ef441981db24be17ac26080a0807f085487d8307077e0b3c383938d10b221843c5883303aa076cb7f85eb03d200fc07084cb098225a43ad45bb956a19f455c432d94b6333a17cc13d07820efc38995ab26f664c412482f8848b00541e083bf048a2f145de8215065a51ac5d2432d878a2e941e992d11796218437c872f1066134a122c015014e0f041228c15036a2f5c19685bb10b24b445d945bb8fa659f45d9432d878e2eca122c0a7078209145ea82152c9a2ec2122c32d078202c41df81b50b7608542f2824517a224149a59372848b0efc1e080b1065a029c2dd85e5042a06d438a8513230604f40e3871b174e0f6c5ef86f9048a158477390f6848b1c4c28986f9078223cc1968715230623bc29a83c5077e56acc98872f0e5a2e9c053813d038e005422193172dc22f64122869317b50916371865f048a0dfc839471b87822e9c1e081b5016259f43eb878f103e07642b884bd179d179610a85950b362f7c37c872f078a43ac5e885130abe05b4a2445bb836a4e5c3c487910f1e1cf441b87ed0b7617942ca859b17be2e9c37c98f10e5d16ee6cd83f707fa0f141e3871b0b2a16ea38dd4c3177516ee193859da8e6179a196c015014e0f0405883bf065a2a045468a8f150606d410a95e70f221e3c41b87ed1b360fdc54b83c50df21cbc269c5952dfd0cb61e08015014e0efc2698bc5177a2f0c107832d0fd620c41fb936b245a0f142ca94c317950cb6269885b25a20cb2269c015014e0f0405884d317ae3054c7b8bb289bb12ac1d082b52131134e05383c1016208440748bd5325e307405383c1121a134c2f5883110b6))) (q (ReplayFast.packedGroup 6 0x2564496401192661dcc036806b00d2019c0949095245646d47949899094e3f347d58011246104a636c8773019e03341f383bd00da019c97584a68007019c3b98003114a01b4bcc40038bbe053c0018129179624040d0c93301a201b4035806900ce4bcc83b914122523bfcac79440825301b4034855d1792165409294ec8007053c09485df01a224cc06680bf00da01ac034806710ee08ac4429077228244a477f86e325a20dfcb77886309aa07bc3f7800307f5053e10a80d08253005c49980cf019a01a403392d50a122164403852b024a053c10481a110fe2214c0d909b07ce04a20a7d2d510b2201c996841d10c220cc3b9806d00ce284c2f5401780d2019c00b8125034e053a480cbcb2ddd053e1ae85271201005e1ae85270042005c093814f2075049e0348126911f01ac033888e8fbf1f7c84d493380d2019caa5817b29711dce49980cd017e1dcc11148c98d9e0dd23b9c8c92bd20824387964b0046034449c92f300464b443b9946b2c8a2164afa83c5078e278440389671d9e606c4e78125270923261048023127223245e4493380d2019c0d4954b1129232609280d100d6019c0a295f5111f5034b0647738dc61c1442c87bd00d6019c1a2835f0ee65102094d22f00d60dfc8dd40d181a201ac03382b1067a2324340899681a304a4619964901a2270406680bf00da01a4033956d071a12944dd888f045624cc20e980f25a2265c42c867d100e26c4297842f133504a661988a52c9203444e08eef136e01b403387e1268a26ec36f8129094a13bc20e89970cfa26c4217899b0e0a4ccc42c8595100e51a4996899e9297252c85240d181a2267c38489bb0dba30cc4528c1509de51a42ca933281a30344619cc332c9103460668719126614fc06888a50bb6167c80b89bb2f5a594a630c591234130ce27f8c1580ce04a21d8c6d1076261fa5e5c6e10dc625025e4c06700d2069a5e2c6730cf20c7cc3f4bc3917202c25e0c67d1b692d2e33f8b4a977b19f433f8b44976f083c8124ba98d064d725d3c6d52e1a58425d2c6d72f7214c49bd4b898df25e0cbd786a70d521cac1f2948295df0814a9683e8951b2a340e781cd20412a367c281cb1f592a0604a95fc94df613c602841f17ed2066b8a8819182928ee703859b1c2528ce04f8f84923711fc48d4a0da5464abc23e92be941306d468449eb811602447cd49ab8da215f62be84e5082d26567098df51bb24ecc710498d836a5d8226bc0c723f20fb222ec4d708b926261df83b292d31b84648495d8b2214f24a5d2850a8a49c206fc0df20ea03847c340df81d6037c7c4493bb26214e2493c50d1a49247636885218a461484019490d8e5a1772479c5fb03f217ca477c4ff093d1ed639785f5322617ca198d4ab09ce41b2007c37f06620c1c00787b483d31854161867483bf077c0f381e103da43420efc8ef03be07a483c48efa0d641a2474c3bf058a0bea45cc3c12a2d22060df85230245214e97e97a89093023498e484584624b4a415c1fd075a29fa413cd631b2e108c6dc482581ce4d5476c40dd81ba556a40ccc250b4e303a3dbd6f31c291eae2cd85971aed1e8e309861532611e4e96892d92c7508b611692fc8ec3146c2af475d8d8a19d23add261147646fa3a6cf8520620b4c81a473fb0360fa22f3c3e906ae4a022cec2a30d5d12f639694d90e5d0f5e39788b085f300e4072818300e90bd616289d482430484acb8a170a6d02c605882b79b76054e3408b9a816319fc7bf40a78cfe19f414840438e2a46e201fc0810551005600a803f014e1c242ce82b7077e010c67a871502a60f5c09280b082a7380c0da813705e9010e0538709007e010c0a984411c0d054e01f80a70e120e2c021c153056e010c09b803f0e120efc0da82f9101a1f149ac8c4485f3010c25e82b682a70adc02181370b3a085401f80a70e120efc22f878d26762024482986b19dd010e2ce8215007e029c38483bf0086373467281b502a506c6372859b0e45054e1df803f0e12167467280411905010e2ce803f014e1c2415b8043077e1c540d882f902a629848c181250b3206d412285e3b162329a2ccce07071719f46d642f9868e04bc2f1975703ab0f1c64c4153842a054c0da8c9923060f1c092957c82a7144c10a9183024a054c1228caf155a1be409e8535038e0e2c2b087a121b506c605383bf0e1200fc677859d056e1c5416782f91576179c0978983042a0d84bab87c30f7a1dec3c788330fd207540ed83fd03620384183873f199a600cb7f818b0b3201c43ad473f94c21c6e67c867d19b90be61df8709007e0adc17c85e7868a311217cc715230604942898535077e1c2401f8989130a167410a82b706c231143e196c72c1a1e3c680832703b61be404d82f88bcb4d9c1fb44c98f7a13222f1c12f08051676220803f0e12131e6a784c18cfa347a25ec137120911be10a81b500810fe60da9070856f1c2415b439d832a089a15bc043007e0f04053801517ba0efc5e48c23042a306c0da82b71836308c1ce939b0fd220bc43783f90bce0c9c27786ad0d061a348e28c30873b0f141e697cb18610ade1e080150b2a00fc0538c1b1846166c61886f90e5e0f145ee8215283e0f041df8bc9036a1f4c40d839d073e1ae415a857309564262021c03f002a029c1e087090086308c60d82b70b2a166ca978c30856f) (q (ReplayFast.packedGroup 6 0x3ff22ded56d074a16f446b8d0c92831a3498245bd8b7a235c1d2493982ca1caa46bc9ef0d1a08ac162906d02ca1b14395465b8cfa2b4a2dec003074a27646c488d715b624e432d85bd1d9e4c141f290b70a06566249cc3a51ac21a0448f8b6491af643c1078d7311ae3b3a499c13702622a12496c6132e7d247e1a8838d275d23ee2cb942a919f1b8480743a5aada0e92200c13708010e961d2875db19e35aa1d2c3a5119e23ec3ae867d1aca2456b488be08ebb1d744f7490798ba59dc62f49018d1a50cc39586c70d8a16149ee887a8ebb1a3448094330e561d7415f83e72e8a584a480c00307821b644a3868d0b9617343fb86ad04d62da247dcd891ac234346c088fb0d022d9247dd69117d20854aa188ef0aee2212477d43311af0f14a358c64919f08ac1d2465b9b1235cc32d939e84571a342db822b09ee50cc363887b27ba506a30dc20f025e55f230cc6e10a120d3430d86190c421d1a30dc6e10a121c0442c880731de186c99648cb8cfa340a45dc67d198922de15a887a91671b243668353115b41ec873887a914b19fc5b348a18df242ea44ed69117d11976306865c91330f142ca9432912b06d44df91572cf9223e1a390aa90ff086427780ee84970c7412584172f3d0e96ab683a482cb42640b2887a874b21fc6ac8d5d198a21446b28d610a16358c62e86df0bfe0d341d2487f8cfa21fa442c0030d1a1a9c4d28947270619cc9f586c520f521fe3408b6510ef0cf44d24851b1d2158cc8244178d8e105c2be8e328ff34a9c94c856b22091f86401820505920fba3d3c2c52de252aa3b9c35902d622023a2c38d0f5114b66b697851b1113de2c685b70d961b142c1866d045511262c685b70d1a1cc443d822b07461af438b43fb80061e9a11bc13b0389058634d8160845716dc39541c580065e5a0d3c00304c65dc4309891c82e755e433941658c264e02094c5c70abd03be9ba85ea81bb0ebc0e240d1a5f605ca067c31101b903362c98716817f1b3cadb406d8b1a1c5a035c58f23e501a69a286c72b6d019e2b384b280bb0fdc26580ef060e07c49e9868109ed008e1a286e907a658ec437887126521ef43e59425070d0086107946a802308642f4400380ba008401180d1019a02fc036806900ce000c777956d13b622cc52a84a7002213bc452822b0432603c2f5883121fe216c50392d51d96286a001c05d0006033c035951514b101ae02e802302520044b2589db00d601b432b8683004603443c98938825301740108023019a02fc036806b00d2019c11581292c9622549cc89db0cae55cc8ba907d1e164584341888b25b6004e26a80128253229402e806d00ce129c277951501a200844598a55043239b49be40cf80461ecc4ed801102510176010800300460174ab693450dea033c4f08011071e08da067c0cf019a0174ab6934507de1bd4010800300460344036806b00d204a400888951272273c1e9815d210e428431d90a880bb017401189dd002205920d0c3452d5905960668021017e08ac45280d100da01ac45b821902c904a69a2838f0fc1049e94691cb0c7649da02ec6df2716017401080230f7a201c0948127112a275c316863303424b9c365824f2bea4cd41b281332bd104a602e841d0dbe008403680670252225445684a7002210bc27788a5113a4cb49999895114104a601080d1019a02fc03681a7002222941158219025255ca0d3c02313ae272422086812f4506860108023019a02fc036806b2aaa08ac0b2d12f0253458431d917480bb017409380230cfa2722093c06d00ce129202ec65f0bfe54ac42c8839083a18a433e867f049e017446740218006008c010812707262772093c0030042049c0108023127201ac03381290ff1053e127966c8253000c01080231272279401189d7025219fc465833d0dc6034438188590fa6634c127802329f2259c1e392cd0e8a3e64c61412980460344036806b00ce197c4ed8eef0cae2784341935d049e095c156833d1195049e1c695f48043000c1c68127054251fc4d28020824f000c1c680d100da019c22484a7064e13bc27f86a5114a1f84010872d0e560f142ca83f5243e1fb202ec33d089100863f0806d00d20174ab5855c802f5bbc1ee946a802301b4033979880071dcc036801711de24cc00887730006226444e40179266000c008889d01a2229400b8ecb28d222ec2ca99191109005e3878933002222dc45288a125aa218441986e101a208540d096fe8023049c01080110252019c03481a91792049400b41298ee62f240a28591120e298447d40118022008603380690ee606a4036802130a23d52010c06d00ce3eac2534017802e1dcc010806d00ce12842178914804313fc3b9401781a20824447400392661dcc38780d100da01a403380170006247c45b802102522f240d481250412053c2858509145a28742da855c829f0fdc03680670fd2201c296841d09fe1282094c70f000624cc45b8127a5e65c6a010c6d9019a0f144ab83d3078e29744c2981b077a570c09281ad2032235c50e8021114a59a4af34021819a0084b9140119792049c033806903520344066806d004200441e281290aba620c84e83c7144625bc39787312b865714363923d203219c42c14129878a034406780bf0252250484e83c7144625bc42895c2825316541e282091d9e16d4bfb95c302ca) (ReplayFast.packedGroup 6 0x4b6c26c88ef069a505486794e929f60e1404681e7021a08d418582d50c3259141fa8d9b03960f549c28d688c33341433f861905724db4c4548ef9962591c66448bb9a2257fc6c247af911e1b8c3b4870510b21f4c00b832d07d223bc91789cb13b20e5486782b5048e19fc5a18a6a8ed3223c3718017065a296c9be886b25b6216442b886309b21f4c3e387ef11760d34a0a90cf29d253ec1c281e7046a0c2c16a8ab32c8a0fd410987690cfe1ebc15c4ab3835a34140da8d090c323b7c68342d5a6fa218c3f7886b25b61364686964507ea0b541099402917722ec6654a5b802e274a4ecccb12cae2aca4e5cd0d2cae2b6a477cd1100422b7a447cc650cfa3172429cd6f0b36169c6b8476fa73a56ecc90469d87b64b5c39e869d26e1041e0ae81068d3b165434e967c8d3f05742d38a368d3b06b4401433b8fa60cea2e7c68310a5132634e869f01b10cb61968c49065a1dbc658432d865a0f1c52d8c6888df42947a08181229d0e661079752802f55b400b4165863a05920b9c68d2f9641eca1986c90d8a05cc1da407d8b2256dc363807c802f005c2de407d86b60e6200bc07d002e0efc4f7807d002e0efc5a74017802e643484f84c908de27ba264c017213e64346b0868116ca11be46784038df20e921ccd78314c10d6e2e18ba080fb2e9400b835b00fa19f46af821508de163c2e789011ab61654a15407d86b619f4264801700fa2f8466283990cfa21446b14399868e197c36f888f271e141cc31435b89922fa45a78ccb002e0e646c0821511de00541ad909f024a100c6bd435b802e47f46bd81b506b50e6600b8ccb0b22538c6b9807d1af606d42868399024a508c3dd87c326921e3c2b795bb272d0e6600b86d70b221c5cadb853d0d960e62264cba50992272c00b89ef2a86163c237c67d1aba357c662846f18b9272e2648d81199608545a780170782427c6bd81b5008231924dcc65b15b5229633f8a6a8993005c2c8954313de005c2c89543099227644dc44c9899227bc56d44c9802e05ec66682270992272c6c48d0f041e22940bd8b62914b0ef469286f91ab22292692c8cf1149272e5d2820f02f6272c666822716c70e548a349cb974a13241de8ccd002e272c69286f916c6356684f83a49a4b427c6b549cb841e33346c089cb064e2692264c5bd1ab2132443b89ee899305ec6668d0d1b02332c5f48d25025e1be426494229ab335646c389ee96c719fc5b197cb078a39b4a9d4d879ab2232c00b95430b1e35646668d6b0df21a34be5872b02ca08148514d6b841e19f46af8d5b11f635726accccd1d9631924e5d44113961b7c2ca952f1b0d34966b58cca999b005c2c886d71d9e333485e89ee999b3b5400b8d591a1e2fac666820f025e3494b274d599daa3b3c00b94e30cfa33145f08d591ab53b5600b85912a863b5276dd34f0ae53b564f78ecf802e538c2c8817b0dae34346c48d73041e1b8496a944110b21ef47678be91ad604bc6658365217a0b7c5b24ecf802e1644aa18b4f96ca1a046b04b439d9619fc5a78b6716c63b245a14ecb9a1a36246c08ccb1d930864b264e6d80561be434697cb1c7f269439589070d4d380633f8b60849741ec395824b02c9365e10898fc9a4b06b40da8d251af935b6162968c8f6b1434c6545b78f6a1caa03ec5910a2a47f4a0d85b700f935ae6c48d7315b62fa46acc6e130bd349628a941a897f030c97644bb83ea05da25cc0c501aa088a25ac4bb097e12e425a8fce897f48dc25f8fd089773f4c92684bb247133ce100856485570abc15580fb010d339ec2c83788b8354bc2e185c08ebb083cc7e40178eba005c5d2c8cb1a19005eab680168007000c5d24a8180062a0248ec0031239148600185209713000c5c447b580061ed249dc00312751e8e00187a2974f000c5d34ccf80064dea25ec003097932e600199308087000c02145e78006179a65ac0032b9106ce00181b29923000cc4f4c33800651ea4dcc0031371305600197d8822f000c08b4bcb8006564a5e4c0032e5d2da600197d294c3000c77b40bb800602ea52ec003279929660018f5094ab000c9f24a2d8006638a511c00321e90fc600183f0943b000cb084a1b8006620222dc00308b5284e0019718940f000cc5049e58006503a4f0c00328cd277600190b693b7000ca6c49d780065b624e7c003302d170600185c09393000cbf249c180065e6a4ddc0032ee10d5e0018356936f000cb8949b180065942219c0030865267e00195269337000c9e34997800652a24c2c003288925be001947892cf000ca5647f780061fda4abc0031ffd24e60018f22922b000c965490780064faa44ec003260109a6001826881b3000c06c4033800600ca418c003259d005e00b85bdb16e362200bc017113a19f448a43a58d1a0b1449c40178b7a20c41d2801713de0d4436c86f92a86164c2e3851b31b61cbcb33866d0b160ebc1234017874a0ef436c86f91b12360410a80170b8e033200bd52f1b0e319436f8016919f1a3483682c50d9a1b1484c931b2af21caa418c957106262941d285090cfa35945f092d513de216442b868d02c2201c8368d63120e17f4b5c483192ae16f41d298a506a20ef436c867d1aca357c4678215106227bcba68717058a45746ae857b2131255e2de8d8911df36046b988cf10620854b7f859511dd235e822904d0a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cfe861848b215d11f679d847d1e7d2b4e84a8099081646da535ca6b1fae2b4a8decf2b05a946de4e491bc9193232429c4f1f8d02359278ccf190c7218ec9254f19a36e18dc8e04ef39de63c6431b8f1e9893465c62451458cea19dc04c83faa27f45d47b78181218d4356951929b091e3d3202cc05908793bce31c8ef29e6f44fc8a2433381ce0ccca2c80749b0b10242bf4d6f805e007c0a54853a5fe0dea3d5c8531ade1eac6c24037807200dc7c24f31a90a021c0a3837a9e5b3cb479b4f2baafe3cac86a8f309e6f3cdc92a8485249146f652d83749e673ccc91d51bb824a44b2795d23508fa3caa89fc48b227d46e61b9837500ae4bd2799cf3309024912854d0a906f546d60da8d3c929f59cc4a79422a35f0c8c3964143827a050c51141298a361be40944931812e024c49882fa8e8b09cc3a251ad8a1a5ae20afc3d102be0e1a8d2c50f0f013dc6c238f70924f5e4c493517baba60bfa8b9c58d2a85455e1088b56a2931b24803846113914506a9c9358a25f1e5c12e5129a18e05dc99b845903ea446e8328f6f030645d2883cacb0cfe29a2771c7371dc54416596867f18a944061e0990ca1ff598caf78d449df711d42098534846f0d4411b4ee986b23ba227bc6051df5079e37f81e6889313dc22450f78b1a526a06ec1fd01b91e9e1df87a6a1eb16fc6754f5382023d4a6c5c0171b1527ae04689ea800f0194003450f821e143a878c393034943ae37a98f2a1d3039cb1f4fa78dde3e9a002c4870009438e28d95cca1b703ac97c4a2d83924a42510ca2114594346188955a943753f450d4a13ae22284a866d6972cd943161088c52a17f04bc55450b78dae164485e50a3877e428a854c05925fd429620f97332872378a851cd752dad427602c843e95c3108c2108ae0a13733fc9195077a0ee4cd226bc0c909ad4256138805906f541e652d89bb06f525be1f283e312dd249e4938d22a0d70e344e4906aa0ef10c42148a5b106256da83ac4690df6144cc7f91d0a0e734d49c28d28a0df0e348d6506b93c200b40e25069810a4444bd3843ea0c705d48ea85192b6d405e28990170df611a438a900731fe0dd2822c1a9208a05e282fc463094908de1c683bd046e606a370c6e10dc6322a826c517266941160d581110351410e58a8aa907a62b2a818d4a52e95241e483872aa05b0fa411382068f6f59643db502984021cba788c5d11e213e5633e8c789eef505cb4e8c40997f0cf41e0824708f209ac7ca458b837a162a28fc3590a3e05bc0dc8122969b2d3465f4ef182da4eb42ae4ded854612a20cccecd0c763ddc0cc8ef121993236a4989dd2f5d1b7e36f8c8c9bcb37942cd8dec91030d644405021886210a44e450178df611a428998ff2305404e69083c719bd403e2dc8c32a00f1b3c1aa97a4a00b0814100855c9fff54d454f4ce786a6339a2eac59512b1119e23385d49ffb2ccc33f8c809cdb1cdc73649e5ae8a2792646c6e10dc632327edc16b1df53f5609b96bc9fa7107c41340f381e60bea7e8c683248d3f3e68491fc89eb10b41a98a5a89e317ac27a84f127a53f362df97209e5b3cb4798848724853ee607b944c9f6732e48c14eef80563bba774c1b91dd12cfe63c8681167d3eb662a8c9d19522aa4c978c409f470efc785cf0b05ed3e8696888630fde1e4c26c96452f2a07949f44bcb93764ed2447c38d0db20d443d4981b04c609c409d8bcb111d3e6e25c85f89f3332c43574f95ad060ab2777ceef01b13e264ea8fed0d431a842594f7fa3e244048f247638b8e1d8a7bdc265006509d6b72827500653dc64188f55997256da7a8c59109da17ca7a1c3c332193ca6689868116a53c967fa911b039a45ca4ecd59513b110ce0158433144618b2590cbef0d022c82791cbf10d022c8a78bc20f042a2c2a78ac2152fad3c4eba293869e17513417d4efb8c1208b277bc0c501aa08a2777cc3316c53b9e5ce86811b793b8ea8c9409015202ac251976b003e4d0a5becb7d0d02365276acb591d9f1a0468d4ecb95ce027c53b4e6daa3250242544d8789fe4d5c88898b528d936066a686631a1935ee28498909af3137c353405d8e0a218c3f78861106608649b585eb00ba51026b8c33d29f135ae3408b589ad3167ca88936326d5162e290858a9ac319f46d14d5f8b3e5bfa6aec32728fd3566593969116f9159628985649a4b198c70f47b78f6e37fa688d8cd183d342628a858f326e044c2c44ccd818203142ec4cc981825d1a662ccb9034532c627d850101b131a68fa886e98c7280c5fe4c49ab2a570a4d8cc351361296e0a38a5a986b46f429b4ba5a6422d8a5b2c34115012d8e28186ae968719fc5ae4adb840a0362559c113038d296e09f80329413505c9ec943693b304442d943638a1204dc1b1852a9397167c44548ef8b3e50aa32ac65504865d6a45dc3bf30f9223e08b96de8a3b14745e447af8226052a3b7c3272f291da6341824f26b918661ed98550b3606d4c3842d58b7a079e00b832d03ce0b5452d861926fa23bc42c885710c61f4c34e87ef2cfa06d46848d9b1af1186616a8017065a4df4435885910ae16543e986190d3a59f450485910edd18662c88cb1217e591216ac017065a31a461a8c4910d664842ca8209042a61bc63141e7802e0cb444786e30ed21c1442c885710c61f4c40387c70fde1ebc0bd88bb10d6) (ReplayFast.packedGroup 6 0x2fc05e80830ac9096e4189076817b1c3c1b480bd1321045636598bb1061002e27a827104c603ec36c870f022a0a8c4bd8375027e002c8fc865d14b620c421496e30d523cc435793ad093615744aa400b81f613d4131826b04e21c3c08a82a312f60dd414c808304e6002c12d88311111002e27a826b01f6098c138870f022a0a8c4bd8375027e09cc005907904b700ac4dc400b8a26405c1f4829905461c3c113827308521184b71849f31fe2acc354800b0d8a60d4338825a93730fa484d425baf9e1f7c7a3825a92f70da4464849d0d5d04564bd8375132247e408a49918db2296c418842923964074252495587f61a2cbe14889827e05d41f4822714b610a4b7185d30e1e2acc103813f12aa0fec444497b86a20da408a90211191255636c8a5b0c2647b4be144f589ea24de19e9684911b2c3410a8ace89eb0dcc1a986cf01f613d483b80bd817a031c2b2c22318c113d63d480fb06e61b3c36686c906a60dec0a386d909ea1594041888d11472b4c5e2488da3aa5b8c55985d3205a62ec05d8a5319621a9a2b2c3530f520abc15981150672408452d905f052513d636486cf2292031c462889f252d04561f4889f09e903ee08a901b01f603f435744d786a2606c3d792808837369c63683d31a29045620d8351303619743d4827104e647e408a84d7029635bc02c811325020ed406a93ad03ee17e449b954b08e23ccc4dc441b8aca031c05e822307d2106c4aa88c5012a552c458888d21e6228a2b2d8770aca0dec1ba82711392098c26b83e912f6615c4ba497b86ea0d5479b81748acb135c2b28273215218ca2b2c4d71ade016438781150db222a49758564926f1b6449b456587d21594aa58975916248ba49bd34125fa15740e295a91fc5159626b985923724fc41b48564917f49a47a0848d250d22a67b382d491132acc2b18207196902fe05f83748bcf4a0c7a0848524e1135e08a85910db21c5a08ac227022a02f48fc84d72036106c4aa84f5918a032c06382270bb213d482b8f35126e25ec4ba899089eb222445488bf111a1864451441b918a024c04a8ed71162402208ac11504d661dc80d804901f60bfa08ac70f022a09c4055827304c6106c1138eff0bce13d44e4803306ea044ca6b4b2d92a63cca39fcf930c1a184434591ea89eb089c01786130296606c39f847d165a12c427a45e7822a09cc138841b1dfe098c21b82270db23cdc4e4803306ea147408985e7076a3d5c16a45e78bce5f7c8024f579eae254c7c0cfe32b5d3d5e21e82a305325dfcbe787df141a31543308c569e6f00bc309814b06ea606c364847d0822401a77fc6d923723f1c36786c90d9a0d444e4817523e6401a596c3750d921b3cc0d86d91dae406c151829901865f3c3ef987f1f822cb220dc11504e209cc13191b7005e106c80d82a305320304bd08171044e29ae3ef97cf03c51c365658b13162a536c554441b8e1e04541388263236e184c017883104e61b6420d83510da21c3437e86110d165bb420896992e8a3cc2386d09f0e19106e08a826304e246dc0178831044e47d420d81751f2d1c36c0d802f06a23cc49d193ad0cba089cba2870d0812552ca538a6a95cb19f45724ad99e6e3bfa386c02f1e624eb432e855c88371c3408a826304e246dc309802f106209cc11391f505aa071c56c847d15a610440558f8104c6184c23e841104e61c3416a827110621b641b4851d0836030c1a08a7888370fa4aa588b1083511f6bf486728837184c20d847d095a141256cc613005e05c406980c101aa0b3433c8ad90a0a2b4c7ab51f5805e163c25899369f2f0fa4aa584f5916213d2798c1c325011976c0c944707690aae78b8acc822b089c36c837b06e61ea408a86cf0d921b341a983e905564bfc854804b0c662f1438582d50cba47543cf954b11623cae9348f41090249c232ed2ff00965e947cb82b3303e3e4a2b2c0d3059a3e4c14982ae89eb174c57d928485570dcc1bd82ab09ea18ca155c37306f604543d4835314b634240e381470d9a1b2436786d9178a12b42b1865d0aca47542e9902d18660aac06186911e6219d412182a885570a4c15545658db20dcc36786cd0d921ea45e2856306f6045438682d50aca0304795456582e217642b24f2b86e60d4c36c86cf0d9a1b243d48bc515a63cc42828f2aa3e710445e24d09896234228c0c35107660ed41649401230206a28f8d43b1c1147b62648656a3af383c6578de1112a34028e5c42908c212928e2c67d1b6d470623193272e591e1625787849bf719f46e14de59bca38342cb8dfaa37f379470c5047ae2e1c1280ec463082a5f0a6f3cde72ea264cc2cb8dfc84b7477490190c7223a096c943501ba90a021c025837a887b10f47b3500b8842108c5b5500389662f127cbd2ff003e601c2398d85a37e157a56ccf9313e92b5e90c97db0ab929ae5358ad715be166c56c443d9b0a10f27b1c40926253cfe2b58f6299a333440c1818120053ce62bf94571ecd11f679c847d0902122c9374f39a4ce3ce424292629ddb3cfc776451d8c1a14727c0cecd1d8e12047cb8f8520360734805451dab5214740194f7d9f023df4823501ba036120480e51bf81aa4fc286ac02f0879430e0fc940aa15f45d47fb81cd2239425686094631dd53d9e86a8f670912122c7b74f679ece123495f4fd7b1263bb232ec68b0cb9)) (q (ReplayFast.packedGroup 6 0x3e4c16591f9276a1aac53e8a5b08c6195c14f84a48d574ed43458b7d081a002c1c682270c1a5cac4b496c129920ef41a88ab314ca5544892907d2d8a2f14a20832705ba1aac7c78fae978b19fc6a84a658c1a1a2c5be972b12d2002c206838d0e0a218c3f796c129922f1435483272f2a510487f867f041e29925e2c60d0d162df4b95896900160e343828859100e4ed409296c129920ef436c90730d523edc6b787170d1610341138611314627fc2bd80a7215d2df6005868b0c221834c13829b0d512dce43a94ae96d76004bc487e90d061f4cadf89d495af19fc5ad4ad399860d3462d449b9c1250b46ed43358cfa2baa147c35104d60b14a7c833521450936005838d077a0d4455991f9049a4ed40358881085226ea126c515293a163c1a883bd23f2002c1c786d906de04fc1fd86d10dfa3e2c53e824d05960a3c55343b986a20ef48fc86d9027e051c79883fb275a0ee4165883114b61b4424d86fc956760649408201076915e69d6857925012a9e1d983ef07730ecc0fe83b894fb10a452d4a4593ea4fbc3394a0d87820bfa4f7c4ed0bb927263cf8e9293730c1c8d9499199a23f5c76e497fa3f2296c5e54961a942434c35342b38672266c3528a5d0ced09ce15182b28017002c1de83c112fe09cc4b0441388262c52139c2730c5e1b341bb491b819a246c3318fd292ff002c1b8905d00160f041de896092f735bc02c496187d233fc9174955809e021a48fc04f25be301a08ec1f50239232647982230bf51e4ea9e87ac8e8b5f84ae046898d120f6c1e98cb28d1330dc1e68c4a8c1f19f458944d7953e19f4554449b88c21572232c0d72cb5104e33f8a7c846f18e431b91c28357201c27185250cfa241468b8cd5079a36ba0d3ccf71a960f1c65140818a0a487404081aa817f02fc4bf41178dd21c84c8f8870817f313c1ed8c3b196d02ce5648b0f154e1e4c58640ab9b1e364432f8d8a814b37948df400b817e47e4005823706a21b64052870f0826002c26b80bf21de606c3d480ab014a1c3c05981170dfa02148fc8237005e247c1a886d9034e11947984117801602fc3d480a5010a47e411b83510db2183c8e084a5094e102c08b864d0ce5045eab2865681671d148fc8237005e00c41a886d9022e2f2446440a58156002c05f891f23f208dc017874506a21b6424d84150822029438780b30c221bf2059c6db08860d4437d855901663cc410f90f5035213bc03786730d061a24447491b8cc619946eb46898e1e02c434488018cc619946c08e1f0f263292344c49310021c0224dc00b017e1d1487784370f5247e411b802f3036247c1a884d70e1e126c48d82a3031e1a24c0d812506a247e436c86a912c2141c4aa4689805e568c2ae9835275a1a249404961913e14ac4058861208e02c224dc7a90d16195c235c2950d5102ae0059577001602fc8fc823706a21b64055846b08271184209901c88d702ac0058085017e47e411b803106a21b6425384a509f6102c9938611274a1bf4158849b18650a6648293852ef63672055c00b017e1d14877891f09ae02ac8fc823700620d4436c8299274a25ec4fa80a50dfa1564235899112c2223c21b889f01623f9492c80a70cc636e24c8c2b103520d044b395dc92f702fc005874521de10dc48f891b12c225d627a888e92c302fcc0d800b031e020414c91f9046e00bc3d4835109ae1b64ba28ad71e621bf40d344f589ea283248dc0bf00161d148778437123e228ead7888e913f2df433e867f16d5223e4f78b4e85331ea48fc8237111e1a2c14c84110c210a6632b969905323c4cba295c089eb246c94d8483251d126e2308ef088cb46040fb904481eb03d417b40cd88ca126c6ec40bf817e09ac49b40bf8e1e13d400584d7019a02fc44f88a3119313fc8348d8691470fa445184e3245d228e16a800b019a02fc21b83e919fe19fc8059228913f0334444c73f10a71a2c20645658c2611f2292ca452f820f341e98c38817f051405f44d784e252ca171c6c508f9096e13980b0819b0b8c138826304b6002c26b827104c61b6423e98bb20d612c406644d78c2627841bdc96129ed0b8e1b983530d9a002c1bd814102760b8a24dc41f084636ea232c42108463662171c62f07d211f44e780ab19fe464c7ee926905c6130c3138b7284b7002c0a2846504c6096a159c0812ff1096e1ba86cd0d921b3c36c88a3119103ee44f91f520f1002e07d800b04b6126c3d4827109ae03541a893af0f5209c4c0d8d6f029609cc27f82b331465254818449b81f6096c38796c9093613d613997ea8937002c07d825b09fe1b6438b98a30d5e1634206868f05661bf424d82a33235126e36c837b06e635bc29286cd200510fe347991a85670acc138826309fe3cdc357843f1bd90ace27f90a92516214a12dc25b04e209ac00582b33036135c9d187af0935128eb8b8fdf21fe5104565449b844e535a18ac67f17450ace15983e912e90ace12d826b07d203ec139800b04e2089c67f849b05460a6415983148937415c8dc8369206d11a6108820f1a910c563ef97cf218a453a159d1b9118a3f1c8a4817484b7002c07d837b06e6339c854885300fe1b34b9d87a907d2089c15982af062a0a4c12d91d52a9622c48c99269229e4a1c31290fe84b711a4b3a86a5094502f6589867f14f5002e07d84f504c609c4005825b018e) (q (ReplayFast.packedGroup 6 0x42403f800b071a056412382b504a20a3c010870c851f2af44c08aae84a3094426b90b126f9094601089810b750566077810900fe002c1c6888902b209446548aaf195a42c4a9542518042104a0acc07f01de2224b8b810900160e341c7815904a22d7c197820f05e65e24332828e865f329410782f32f12198c147425180160e340848021014e462a0acc15915323104621820f0cbe0bca0acc02114ce19fc55c410981de01fc005838f02b2353c62c8cc1069a0944123917322025b2415a8d411a5a0b54084839a84a30564005838f0d550566077807f00160e340ac8ad11aa2330c62d8b4322e644046a188951a5d056603f8159048e0ad41284159a20a002c1c6807f01de056488396552cfa53c405381ad1a6a3b7c8da428f8d06086e20682d482b332f433f8b4081df002c1c7807f071a0a3c135833d048e283415a80ef2092138c1dc81a71162138c167815904360cbc1e383cb0792257c4ad83a087731c14383971712d2199424d82d487430864430886310661fbc9b584050bd50cbe0d38219059e263c4c58c470dc60f3c1e892d128822184419821909e2017210dc3d3079a19f461b4159813609445698cc318b64b4442c88610f161f4c41983a1035a330c0d388b12aa24dac0ed81b50b2a04c46a188030a4903be1478247056a0b3c005838f00fe0e34077821b1c3633d46508a3d1a922c3452086e9259a0d3480687d50fb21f4c3e588750fd262241c393712c760fdc188815909b24fa210dc0ef051e091c15a800b00fe0e3410d832f19ee2604651432f80160e3403f828f048e0ad4077821b059e21ac96d937d09b2216443187d30fde0fdc1fa80eb06120cbc3d883b913020e7c4a48848877330fc4bb89791f41086e6a28d4b1976314c56486dd29e20d348678d330faa1f6442d87cb10ea54ac1c3838527221c841dc815504fe16542e740ef80160e3c03f821b051e091c15a833d07d20e3426380ef1a022c6c65782190fa24b32077c2cf044e03bc266821907ee1fa43e990cf0bc5133655695f91b3503be55d8c45130e260c10c86e932320fdc07791370b461f9c266950284370a3c12382b504d60f04005807f071a147c10d858b0e1b3e54654458ba8d6260410c8abc84370b3c43592db26fa168442c88630fa61fbc1fb83f50432086c184832f0f6216ecb47839f1106212228fc2511aa219f46904251a6fa21643e981e3219e0942261c67d1965069e0d38b352029126e345860d2e55118e33e867f16e10a3e005838f00fe0e340588cff051d0ee69be8d54851f0a3c053c67f0cfa029c25196a114d90a3e87f828e86670c9c53e42b3adda3f3a147cfad28d63b52126d1d7163501fe147807e8167384c6538e211a9e381c2cd991880ff53241598351077a1a44553866f00fe0934059800b071e02c2126c3bd06a22a9c165846323f2002c1c786d9049a4ed413882a5054220c436886fd239625fc357851f196102ce059800b077a01fcc868463071a089c1598683111e20048ba955125b619f433f84a307a62cc2059c00b071a0ef403f990d044e0acc341846321fe223c400917480ff02cc005807f276a0a84a3f82a5071a0ef41a88ab3114601fc9da96a30166002c150947f054a0ef41a8838d15660ee203fc0b300160e346b7807f28fe13fc153909d0951020ebbd8daa80ff002c1c780b100160e341b780b30566118c1a883bd23f25c5c0928691154e19c416584790d06130c19382ad00fe020c3d780bb076a4eb42c583c525b645f424d40b380160e3c15983bd0d06118c36c80b306664ed415096a313be02c44478801087b41948ba81d11fed0cce005838f0162002c1c683bd06a22acc36c80b30e2e15e423182b31ade551c092806d0d06223c400855d15ad02ce23183bd06a20acc3488aa708f21a0c005838d15660e3c11388c9276a0a9413882a12b0602cc1998b1b155a2b3c10a93288667089cac180b32e2e1c1442b886125ae20cc38688a5087a19943cd91dd1ede45d4912884b060a00dc199963b2aa11c3687f90e10e192326005838f071a0acc1de83510d222a9c231847906de02c46b7954712f604942618327055a111c4ba42b3a9920aca32bc4ff0b222322159c00b0cae0aca451c227014e26447ef43b9844e43fc7d795831d950ace00588a3276a093415982a70d510936231800b071a0ef41a88ab3071e09341dc44c3ae2e1c1442c878b09861c1443187ef14fb45f433e867f09465e5459844c3a1fe510468d96c316b1128e33e867f16a10ace9da800b071a35bc84e88a3081a002c1c7838d077a0d4423193b519ce4e9415683271f6e35bcbb58ab30db212a4a0884fb05661c5c9d685930ec21b6c05882270986128c53e91591e9a06048564a7d844e128caba8625227d130e11390ff288245647d784c31a35228ea64800b178a118c1c683bd14fa643435486a7086e0a849da8d6f1fc6228a5e2c2a52b9e111c9da4a7d8016195c53e4b7d84e247e444089bb07f6541a53ec463077a47e49da8a7d2a42051c8a283fb08f20b2c33982ad14b6104425683410a0a15fc4474a7da76a002c2318351077a0e344bd8d6f14fa11d44514ad7ae2e1c0c14cc859100e0a6444f4a7d956635bc116867313ea15749d695912501118e005868b0cae118c1c796c114cb532405846ab95ae353a32bc2a10d51118e3458b7d0016) (ReplayFast.packedGroup 6 0xdde3de96e686eb04dca6295d70e010dce09b976723a50db634689d486d30f14a3e43678396445a1aac0bf065a11345a642fdb1be015417e435383fe03621a8c21f044202ea1a6c2cb0752048c01943378cfa19fc598432f96761a0463943218b1a161218acd99013e2dfa171c1ef325505963498164849b0b1412683a4857f35d40e141658dee54b4b95872d0ca60814233413f8d1a1be4be5813f02ca1caa15cc0c3066e0c74785426b8d9a1b2409f82bf10f5096e1e298c28083085402042479c2608546a74243adfe08542ca97d507ed07167d58c908043374c2128db4801700840e291f92eda002a0e2c021038a002a10dc69b2eea54bcba082bf043507163e7869315de1a641f341598dee1834a9789ab3209052e48f82ac814f20442a5403faf56646a005c24700165d3c01f8247014e0d449d7825b0f51029e12380a700150336066852c81f7439471040a781f6029c0e283c1048e4ebc366826b02b20afc07d86f9027d05061908c8c81f703ec0a58141048e090c13583c1275e1b2407a82bf027f1a3409f907a853332f410a8cf084875d3c121428f9bea4e146ec41ab878e329a0a5d74f007e53241238bc281f70a3c0d5835501f6052c02881c506ce09b20e2c8b3051d06ae1478247117222ca07dc28f06aa0d4c3678247035603ec1e088b283575d3c147824703560da41b38937035600fc147836920ba02c20d5c03f051e0d4c3648247117206ac05881c51f110a3e12392ef007e091c9d78a64848f32fc1234271858603d2131c29331f246ba128c9ff0d4d0936362887a848f0e3c121c03f14c9086e2e183e6838b10b497341ab859a439c06980d70d46243439941478cea19dc30984b2807f00fc01083c104d6051c346833d22f61ab20b9d8df00a20bf20a3c03f00420f0413593b506f21b24366868d028d056607a86790cea007c3504147a0f621ecb21872a827f516c395407f9f5e3f2c7688fbf1f1a52ec7ee403fa99201fc01f868b0cf65db4005413b817619d2084d17d1dcd02f63468947010338fc83d403f80fe0084346803f0d4e02041de981b017a4c14206990d09fa005c23b8158810301fc084808104c6008436c8173043604ea040c0210d1a1b6404083710e2e04fc43d90990d8a15dc395413f8d325222040c0211166251c1ba87150101042601f8021128e1a3403f86d90f5222cc1bb83730e2a04240a3813f228a0fec121867303561a344a38147027e0fec33991450f52342448084af14b617341638c3301b21ab407e82a8821335bcc2c810902771a340e281730d5a1b14c0f887a8213251c040c9010b9a172c084403f807e0084346807f0db209c43538081077a606c05e813b25d213f428191450e620f944c2408180421a3435382630db202040b981c504371b142b281ab10f50206131808109621592040c22b0d1a1a9c1388263128e26ec4f0813b0e2a24042e58fab20de02020e2c17313fe0b8a01fc021128e1a3403f87a904360074016803106a618548a281c50ce6090c1638715007e4e04259873101aa0f9a01fc947120212bc2e68c33007e036210dc7a900421a3410d8377028204ec8a2824321ce607ca1986ad05523eac0c78a6a84371b2436688ac8253132433a40a78b8e1be40949029280901fe03f80a700421a3436c822b0b221c5c20683bd06da05cc36386c50a7621ec339943f303e6052053c07f017a029c01086d90d1a05cc362887b0ce606ae34689a50d4e607c01889fe814f427c1b691fc80ff00841c686d9035603bc4a3976d0436092c36f80a7044e43fc03f912528820b7c1238a7684971a3437c993b0495029e25180a7177905ce346824a80ff05cc03f421b8042251cbb6868d0dfe06ac1c6822b260a103416a821b23ce1b7c3828859113e201c852421b84361b7c3808859049a227c33e8cd52c122ad2126c8070dbe029c493824d0bfe63bc6288c4d137e2a6a126cd3f1a5626fc566421b8dfe199410d40a7814e19f433f83c71661091e5a48b931d922cea0d5c021017a47e434684490b8203bc98293b5024a1b7c14c870482e734a40988aca817b0d441de91f900421b6434681730e2e5db41f183e5017a1ea4c0d826304e21a9c6588017035643bc8db853312a624b48698f32835700841de817307ca47e41f1868d0f521a9c658981b0db21c5cbb680170d1a1a9c2c98f133276434c0ac82732b81056621b8b2c817b00841de817307ca03bc9da91f90d1a02f4a90814707f6451433982cb14b612b4084cc33134903be15089a4817b00848fc83bd0db21c5c0b9838d078a5db434685933276312405e8b7d276902f636f838d0042049405e870510c61fbc1fb80a721fd02f6251807f98aa34a456592d10dc6582442c8d3d100e64ec8394021a99202f4010807f01de002c1c7904909c60e34458917322025b2429282d5026219940d59620817b01fc67f802181de01fc005838d071e042401080bd22e64404126871b02b263441238c9930e6320a0accb13048e329a05ec02100160e3c05e8e2100160e3c18a40bd80160e3c01080bd194e19fc59e40bd817a0424005807f004203bc1c78159048f0d3437485df041e0fdc02089592f1217943f487eb035a4da40da859509b20c443e987cb219e211c11a85af10464f8c15c867f1c0e37d42c6930882b32d2c67c40bd80160e341c780bd0043)))) (q (q (ReplayFast.packedGroup 6 0xd142868125109a56dc2fe838e84d72ed46458ca9188208ac1a38c950a1a06d426e85728497164482e8fd905e656ec99f417f90c61fbc42c87d30f7a2ed44a78c4082e7417401a80450d0204fc0bf8d710dc205cc125870510b21ef43e9887704b733ecc8a83ca849705cc0f3c6e11fb21c1496d88630d061aa43f7876e82e72ed40b98c4082ff00d482e889f164e58045c1413fa0ba011401a86e10d0234d40f18b5904d601ac0058cbd0d022d645ec813f1a8a4b540bf8859024a206c96e91fd1a7904fe4da990d027e010c0f386631a9a091619e94fe827f2f6465e87032b6a2164092881b2b6e47f42838d3d036a15bc4368595078a50cc27140458016119c2e083a5027e1a0436b825b0056011409ac4a30495011601a905d0b9601ac2718045195257fc70a404580d614fc01a905d008a5be412299192d8e166c092813523fa33b2122d6f900d600d482e853f19e22c242f18dff036a0cec122404580d600d482e8c9d188264bc0228aa90bc632522e5cb9302122cecb639919024a166c8fe808284b700d482e85cb04b6128e03584a284b72e4c59d821504b65f2a2e5c03520ba172c6548e150212085403584e33185172e01a905d2852216443187bd0fa61fbc4a785cb00d633c427193608b9700d482e8b932db60cba125c68d1712092a2e0c03520ba0e94233813f0d022c9c82e803500d62f1c48c964d17690e9609f905d006a119c34083a5231a049401a905d0b824d643dd92d729c66434b9080150b2a57545ce45c1835e2cea1d2cb27035f0054c86413f88ce00d482e8681027e0e942e082bf2d22374410a8d712c9a338a09ac135042a0d1437183c7008253742f287bf035e604c118912f0ed9170660f8bb512321b8cb77946b2c8a16541e29433185504fe2e58015006a41746b885c1027e59943e2886325a20afeb488c80827f2ed45e383c7057e305c09f81b5185641fca0a42bf845601b415f83e91ca1170629f85cf026e320467183c70b82372c09f81b50676376a2e7cbb50a7e2f1c1e385c1182e04fc0da8c2b06770ceca0a45cb806a41746ac45c1845601b41f48ea888cf002c2e5826b20ba00d42e08d4508ce01ac2e785e380d60054289858f23fa5b8c8718c35027a09c44e745cf98aa32f469e813f0c3235422e5d05d006a2f6456594e118a9170613586d70b22119c00a871684d7002c1354467a0ba00d46b5426ba0ba00d41354333802a0f0a135cbd92d2234a210dc13706ca189cb3c415980162eac1358c3702b20d1c9fa8c7482c3058410d4291856a5f3201ac3330cfa002c01a802b0cbe199414884670dc617042e185cb2eda26946d983272cfd172e5018db71b82359c10a849b1b4e23ecad696dd1b5d170e5fc976d17f91706690976d1a39119e63a8463aeda31e2148c6650cbe002c82e86ff07a2118c1e9854f068a19fc148833d1ae20b54233827f265e16ee3e487bd0c465a722a7cbf517f22f84b29849b17e1118e332865f1a323474681867f09360a4468a8d710d12594a1e8cc71189631d462e8215093623bc6364035866619f400585af0cfe00d42dd83d10a9e1b8c38188630fde2694193833d07fa085423143d187a2280a2ddcb5110ee3482251d93b027d00d600583330cfa16bc2a786e30e0621643de969d10c61fbc42b87c725ae566c1a2867f0c3a213425183d32baa58ecc02979531860c242a080eb006a61e2251c4a31a325a446b88d1319661a2434e80451a2d153e33f8c7118962cc410a833d1ae230dc2a789a518f116be5e78bab17ea1b8c10a87033186218443183d310661fbc1218bfc87a3159403583d08b4704dc635458badc62fca199d05d066600ac32f86650cfa14ec29688532eda359a296cdc10a5a358a29dc6650cbe002c29d88531f2653fc0f38d0318ba2f8416283272da60a4229dc00b1a3a2fe463a8d632d921034148868304ae4d72296c68d08190cce2968d710cfa0ccc29d92092eda0f4229dc00b0cfe0cdc278917d16ea0d14346822b260a42ac5b7850d16d90cce00587192852218c3f7853b066653fa29dd42910c61fbc42b87c725ae1b7438c84a314fa19fc19b84f107a65754c6988d1119a2dd41a2963b300a566cc6184d904b2094cb7c853b215514b6005852d0cfa1594346822b260a214436f800b0e06216442b87bd0fa60fe42c594172846187409298910a0e168cadb986b322a31aa2d1cd170a1a34522c5cc3719b633543da8cd287f32f3c5d58bbf07f22fca2b2cbfd18f2348466f86e3068a0f1cc61886d03964e3a296c67d0d120fac34187390a5914ee0f091a48a5b50a443187ef10b21f4c3de800b09e219fc5a8894f1689147e3408b3a8a1f095c04f8fb489e319fc33e8b1e89af14dc61a85352cba0522055c6ff0156199469244cd8a2a47d2263d513268912b61ad8a6088cf002c9e1444980c2143a1d7c0c11f4507ae1d787e0825707ac09544178c0a3f6a074c13701d1104e3739562857f1634c9f417399021004645406b858a637c17e81730036007c03583310d9a0afc8ae4331a9560cc42594405a75a176a1f1c68311750eae1d589c087a319fc5bc43cf964e1a045fb43cbacca30aa1e4c0fd2ff10ee627f858d31ad0e9633e889f0d025a4459343a18a2624ea1cdc6070cf25dcc4ea438f882e19ca1c6c5db305613b4356437998962eac61b963518f1) (q (ReplayFast.packedGroup 6 0x58e205860701321b54bdc82691e41033e8bf816920ba181c02d840b01321b5406797b91ef5033e82e80df0a0251348bf80df0006136caa281690c0e417402d80990daa099452c852102c6033c11486710d522204a4c42299eca45fc24e849713aa3e44352816fa38e3d049389285250e219c908416981be181c88a917f20ba000c272816304ca125c40b850109b6551404c8a5927ce08a45298cb10476523c0b7816913b108ee2ae820730961bf4421870e845306ec0efca531961058e14a823b29fe420208fc03700e9037e82e826501bd041626a800481bf181c8bf84db2a8a23d428a80031006163c4d840cf8da2090408f8a588007181c04c834d0006294c4ab400389b645fcaa28607019e23d48fe840b0132417400186c909ca0d3450d858107b260ac354867121ae0eec1b88332819f0d3450d84db22fe55142c0905d083a181c2be859509de139404c86d508f6125c24e911509fe1404658982b017604ec18d82c72a460b2452c8e6d0452033c2ab97b6819f041429f903303be612c09280cf0a4a3cf40d340cf88de4a2406780df02c61dd498787fd0eaa514c79d8f451de6117206fcee12142421c06f90d0869b136c8bf95450b02417402d83d90816181c2be84e501321b5406981f9040616e42e49745093a44541a686a90d16435c81386990e1e0dac1c98ab68d331bf41208a592f7216ca1a6d17f20ba016c30386d50d4a1c5c33a905106ae0d34aa7874532151396a19868d09ca45fc35386a92a8a173450d46938e2a585233dc17b1e2e08446a3433f867e2a02309c6130f6e37da278c4fb09e1094612888848ca7551c7f186a6859b3e047b342518ce2094211ec23d059a5264c5645e38bc611fc2468f0486271a344a38885134a12dc08184db0ca60c4c43d86c5120e41ea189c31313361734a1983e5291200d2329c885096e002c4ff8031003e106413e80348c53457436694aa85231adc14886b08c3b167c28496bb2f1621bc4398807106656049c2400581ce0c1400244578ed61fd42a284d508ae1dfa30ccdbd18e60f4c68d46138f6e47c22fed56f15f9178e8aa84871e05173e9f6847721a63e6a2e5d62f2a99170e00d90d48b83571c29c45af95be2a749948abe8187030ca4345a38422083c685454f9d8e153c2428ecc851711dc23a80c505150fe61fc84748b172bdc81d456589d6127a016c02d003609f2185ce2101f6263467c4235846a0c2ca01454f951a43645468f9d202114eeac4954881e703cc785437984820de2296c60706a26082054ca7b15d2053457b80a91465050e88a8143257113c605d86a689bb0b1482d968d078a21d4a0c44a3a67a076a233c1371bb9118e09b8b7e87f35624c9643ed88462fba1e8c43b0a710f2e63496ba874b14243758746845b184c11640e9836a03a484b438f89fa3d4435640cf9e023e94895914b019e454a1bcc24901e90d6e6d2844d1b7d0cee0e5943c866f108c2108d1285e70fb4c1e8ba084b709f411e94748497090401941e7a4ea19048e4417f90c2218c41987ef048505ce34680152f963c4415c83e682b30b14553413f8e9e01ea09ac617001600d4127867d027e04d40ac802b0cbe1994b368c7507a2118a0acc035049e634c01a824f0cfe31c46258b312d2231ac36b817318ea3e4cb6082b502b230dcb1a856482e74fd4a958343068e218c6b68c36826b19f401a81730cca197c29d81350a5905ce33e813f006a093cc69833702e631d47c981612d820ad41bc4173806a093c9fa952b068e216461b87bd077e0d94c8685a2827f19f45d588ff179e04fc0b9865f0cca170c1e9854e82e704fc33e85ae827f19f409f865f0cca2fe44298be0827f19f401a813517561b8c3818859107200d41278bf90bfe13c431496c9083a21643e98be108462fbcbc68591217a0fe42b3858a826b53fc42986110d16183414a982680fb015ca4b8148806b002c82e8043006a2fdc021905d006a346c03e8db118e604fc6de96911b2a08544f981351b4250ac44c946a826b1b5c09a413fad223654b639919024a166c8fe8daa80fb002c021905d006a2fdc03e804320ba00d45fb8c731b7a25046d094e115ce58046ca859106b627cc34689a50d4e13f4619407da0ba00d40218d1b18e6020c1e98125026e01f46ca8da123fa36ac2d3976103962562041d12126b101f60928137231a3652022c6cb071d010e005813f0d02011401a905d02e6010c03e806b164e2e4c5c185cb042a23eca1580830b2a163c480407da0ba00d4370817f0e0a216443088630f7a1f4c41987ef00fa079c125935904b60f1cb15907083cf218c3f788611066079a0bfc6e102fe1c1214ccc8b2ca632720bfcfd90e32215c431817f25ae1fbc391951b0f6e1a7414c425b848633c2125c4e326c238520f3cc2b0486307a03ecc9d048632a2021c17320ba00d409f80450d0216440f3806b29ce2c9c59d8b83321a53848d5807d0086223c3318b992b5a1844c5181252dda09ec29e407da9ce56d409291fd00fa5dec08485a710f1079e12581e7005641747a1990d10ee010c12280aa83cf417401a81e704b509ae42c88630f7a1f4c3f7894e84b7322c0bf92d48497417401a86e10e0621643e9881b049609ac82e80350dc21c0c42c87d30f7a096c115868d05e641c4c8a81b52b6a305a179c7bd0dc22f1c6768ce92cca) (ReplayFast.packedGroup 6 0x354c52b81e9099a3d5430d8b16894706d428690970fae207c2b785730b2a169c25593831c45016639c80591bba1b5c2c890bd0946550c61644a399fa1a0c17387bb284604948fe95b71c1614640da81c721f90b9e96b873d212e06b40da8e0b10061454a0d85950e4a388a02cd6c91b1a1ce4293800b185a04dc2198cfd09461b5474e8e5105ce05340ce80592a8e3caa251c3bf00da382c6df850b083e0dcc6554433826e61ac3dd87c30e7a202c84b81ad036a382c76f93851bf10f5e6df867d05ea387218ac3151b7d0d4609794e50422128a196c67d1c390c563408b9e85b7002c6164239aa7204d457b4221a09204d42714151a4121322054d0490bcd009e00580198152054400c8035324a2e9435782210176009c01595b920c90886c928ceb029a0a8481d40a98152006401a859d324a088402d8f388443006401a859d1ecd0546054992502a223e409b89cc82a3649405482390bf1006600c822102a108e616d823917c50b6e11c812f06a22b5211cc35112650886357820b85421c3a0a8c019049e02a42f9858d324a082c30b80cd044208e46d681511b3108e633e820a844704dc6414221b15e082e00c80a90be61634c9285f90412082c6148c1b17f630245f5850b083e0884a8e826f16510886c9289230bf20d4457b420bb24a006412780a90be616342fc820b05b6006412799250bf2082411199250be616340548239062a0064110880d12090c566e68dad083e35f211cc0190be61634c9282391b9a04dc110880d0a5d08e6c9280190bf208e416dc13715ee282c1a84239849e0824110880d3086088e1b287c30f1e076c13783148443093c11c420b819a381c6ec81518a1604dc46a4019a0ba02a42f98715324a17e41048683086e1abc18c9321003255dc9a2870f2ada1c2425d814d0972088c36482a71ece2a040fb83b50b5e0cb4be440198be617e4357833d307e02a4c9284370b1a03340a884eb0ac600646198ceb029a2bdc825415189ea18cc5f58d891aca2d9c066850e815317cc2c681510bf21074054822119d60f5c01a992504125b24a3f957706724d5c27580d913fa248c5058a3111ca04dc16d4151a22202a200cc019004e27f44918a0b02a204dc7be40a98be60f5c01a858d324a17e40a680a90aca51fcb6483410672127c254983f1502158c153870f15ee082c7be9039086640f2054c5f9097202a2219c56b1b5902a6c92814d07ae00d4a3f80a9094e0a9c387858a815317e4a3f8341044607d4b649925029a0f5c01a840909322154054839530ad0f5e2f98715324a17e4a3f831926421a6402d869d029a0a8c25384eb08122a047a582650542088c92c81f503ee10ccc2b89b7245e612c1eb469d99d651fc18c82a126ae13ac77792588d3337b4a3f464f8b3e5584b5d45b989be2b6a2bec6cb0d9a048a2bbc47b05165e7423a90d3005e05d484a445982f611ec22c828b2f3a11d4869802f02ea3bb222cc17b216612ec99b845922ca41540c18f588aaf2a44292c67d150d148e00e988e879f04d41e74521a89600c4327445d8ace174a205c46316510f2e16f83fc878758dca1143bb8436507a17ec2fd0c650dc637483852f764dc21b1c34507a65d5a1a6c21926ed0c6e3de88070699086e40387bd043507ae18d81eb1a0d0d361b086b92d9907ae0f58d770d1a0d346b989d50c0e0d8caf8834d1ae608f482e4363869a0dc46b941eb869a35cc0f58cc706c61a0c1b8c2f516c21a046ad436ba286181c353917f004a1aa426d827b186649e40de880286c70d8c9ae8c5e86c7093c1a6905d1ae507ae0f589f7079a0dac1b1872086d70d346b986830c0e275415a96b12f650d360f58617002e35dc4fb834d198e341c1b582571ff63364504436b96c2185c00b8d77069a331c683873918be1a0cb1d8363847e21d21a6c617002e35dc6838c5f07a60ccc5b0825726ba33649ef43339ae21da439c431b80162f920f5c68b13a218343088f930f3e0c6cb4d95252eda09ec93c8003283a07ac39f431b858e18346b982d520da3802163c60d13925862134c545218d08fe3f787c50fb2253a06fc3bf058a5afa001c0030832037c25984e70d4d037e00180df0d5d08ee2ab984a82c709e4133803281bf0cf406f857b02c61b5400583c30e2d058e82e80df0af6033c2729591083202640b1416994c61a045434163acf609d206fc6070c5e181c20c809902c61c5406f81688377027c59c41638006058c20c84e73146427c93c862d00b626dc272800b2be20a8c150922f1656646c38481bb0d02318c6e141bb8d021a220b1c41902c505a62c2852304e9058e303917f0cea016c4db949881bf16042bb905d0006435c353866d05de19c404c862d0816016c00583c306ae0eea067c00301321abc353944309ce19b4316862f2a8a016c067858d0b022d942fb40cfa01e0c8413285208007026426d860722fe417400195450816033c27f850311ea294c4018a5d037609d2067c09909b6181c82e917f2a8a102c02d816902c6033c8bf905d00b6181c06f4163982a2da206fc16306ae037a0b1c6d504ca247206fc23f3201033e06f917f02d24d1482e800309b65514303911500b6093c205841d09ca026436a8761019e058cb728a590a4224744408b69068608ec4ea86830a4a02fc0d383cb0e920d8c9a38d56847719c4114d4990d51))) (q (ReplayFast.packedGroup 6 0xf4c6a3428b836a161c8f74235846a3084345873906d108d611a8d110516308c1b482f584de4992145c3690cbe110460f42358c6a2f5c1b482cf121e0dbc61286e50516308cb8f885910ae218c3e992d70f8e1fbc5d9963b2baa1a0c34282f5058e6004a1b92cd31120794075823485eb0da417a837485170e9c3848be7181e11345d98635051655dc54743a7aaee0e9c2638d1082b30efc0ac43a797ae05a4b548227074d0dbeab6836e874f143c0a6813120490dbe611836f06eb04d460f436f88820da6592868117e90bce346836d22860ad41b484e485b7099c17e42c7858e417413782db168d0b9e127803485b71a0466b42c986ea143a163d50b19e10a2e0bd815d08b24924145979d21a6529a14ac58d24fd08f68b2915b09023c3a106d70703b5053e0a7905c838f19f455a41c5801605a654381c720ba09bc0b440e3841a2a5c071855700260712106ca87041a14948988a9084471a2c163420d841a2a3c0098556841b2a5c5428525152213cc1068a950e122a2c32784130d060f140019142841b2a1436e91391e2a2a0a0e2c7090419038e54380e3038908365448a8f151614241068a9113261094543420d95165a9440391e92659071e33e8a9081c72a5409a80e2838b1a045314005a4f648447a09271238e133c002412b8b22053208acfb11f5215147c3410d95122b0c57c935d154103861a283a481bb27bca3886ac819f088c5dc406d804e1a9a00cc6090c61004eb1e80190d5253f4357850301760774303862d20ba294ca3f94ff00da4ab423b80130b1a16442f885ed1f86605406780dd0b660dbc07f40dda0ba0a9414b86070c5a4cac8c8839b134a1b54b1481c701ba52ac1d886fd001603fc878958300fe61b40458fff05e60bb40b7985307a616c4be840cf803251fc303862d0026164499591910b1a0e6cc0a89a514a653fc03686d50e1e033c0e394ab0dfa0ec2067c0190c0e18b400986af0a063f0ca3f870f0b2210e42f8905d134a53fc03686d50dfa21a42d9401380321aa4a7e86af0a0602ec0ee860720ba51fca7f806d255a11dc36a8717204e033c33c8a492c0e16a41cb83a70752045436881c505b611e437f947f0c2e177c387820d054a27ac0b7823d01c23e340098ff481c3038414a8f6c81c33b9409580e109aa15148458eeb000a424a070d21721664aa4884830701c20434328412b83d604ac90b92a905924422095d727090e3c6c7af8f27061e04aa16dc9a50df90b26183812b81c204aa14ad8531125004e7688fe900263efa11ed11d244a4aec7fb91dd218e4abc96280e1099e09a442e41c58daa181c38b80cf0cf2417452483a7003251fca7f89a52c0e0454368806d004a1bf208ac1152321033e00c86a929fa1abc28180bb0c0e294c316947f019e23d4c0a85b903fa568200cc60729fa00640e2840d0c5a13fc001868f2ee6259c2c685f7068224520e2c0190c0e53f482e862d019e23d42c8990d0b52275434786a512ce17ea09dc1b505b50066a7e91430d1e30cc30891430d1e01b4303905d05460a54352800b2a9e646c060868f00da181c316946d29fa006447981c5122a080c2c8874505cd01b6a7e800b00da04ec8a1868f0d4a30cc2df8018827701b411e94fd0276163476f81bd0f0a30ca09dd81109fa1a3c353406d847a181c95682c916c6604430394fd0daa01b476f81bd075204ea164d4ff28fe08f400587090c0e53f433c914305922d8c05d8fcd0d5e18b48c880ff0a3629e41dc852d0729146e2df92df02da4b921dcca79072a05b40d1423d8c0e18b4303862f0772181c11e85b521ee146c2b7423d8c0e0e6caf8823c8773181c82e947f0c5a0ee4a4c839a845308a44ea459d9e321d6a0ddc1bb18e1162e0058bae8adf163493c858284f304c40978bac84cf181ca55826704f26384258803287af4c7c1eb427d8062007c13e450f9a4e16742c5850f16f6554c2b7459d8b3a002c6018af1044e05340978bb68b3b16746ea956d0b1516766938c7f0b3a002c601858b26ba093c31192651ba1167628787fb16f5162e2c58dd10a1e11045bd458b826a374a2b7cc7f0016300c6ea8d270e721a0c9ae963b049e21bc43a8d710f7a1f4c3f7894f19c115961e9955c8a1f1a046c9404d80824124026923289d70644aef44cd8bde5f6a264c86521b61ec2256c5050b2210da251c56704f5119eba486ae88671b2438543d78ac6156a1e5cde7026a184a196c111001605220e0c7a903810c5633381350cd10c0e72b871685e724ccc5c42ab8cf60aaa173c14d0fbe615c7968a9c85b761ac3dd93490e7a3f9c181904080b3142c09b87dc80830c5402c8e1705b6377418a8d53008233f40058c2d08ce32ac8e9960f0f860c9c3c788e90136587a16dcdbf065a0c541378315008201ac67e41e98f1a1e3c99d87ed07960d92020cd5319560f1c0058c2d05b6385c10a804103d20fda16dc059062907a63f481b50f7a382ca11812523fa119a02ccd5300b207a471183d3195507a634680591aa60f5c67e83c7195501660f48ddd00b20f5c16d405980b24eec17398b31c3a009c28186a520ba513447442e783d2377416dc2db086633f20f4c05914ae1b5c2c890bd19fa002c61681e90d060c9417387bb284604940978b172b6e0bcc36384ac83d31b5c2c890bd19fa002c616990d002a37e42518e0b0a2a) (q (ReplayFast.packedGroup 6 0x1340188395033a06440a280f327f25b8c059813502e20ccc2b195ae816702cc6fd8bc1031e166cbde8c992d8e306a0c7d8b1098206944ac417182e6013409a822d066652ac1f484e3117d00c601880f3800a14cc00a91668063451c00280f3009a144c9fc82a92dc605c40c78031048e069633e80df9a3e08546da4031adc6051409e93f9024a05cc02680150dae04d401a80311232093c1b287bb25ae069425a9745018624c413980df197206a4799855931c9069630c8db11b5636f4c2a8c72831f158c799818f0aba4c64bed84f482e30ccc09a8d83042a343a00fc3330cfa007a054c4092dd1007e19981351ac900168c680f302e6013428991d123fa597405481c1038600142ae801f0349001602691d12cba47f428980f3231a02a40e081c302e600540b880051dee007cb18855b0d924a0410b82d51dee03140cb854f30761384339401f88ca3bdc20485630876016c01a90090f4e4122002c04d23a2597428980f3231a47f405481c102e2070ca1f85530a6e05ccaa282c3032e0e74002840908761fdc00f4005a87e00542ad96390d924a041f482d50a9e12b4061810305260884002843c858747448fe804d2cba144c079918d015207040b881c3287e154c0b98015042e3c4c25f959f260e007c1e884090ab63cb436485cb05a9085e02691d12cba47f40e18216838303540d2816d303207d41ca8216834b15747b1855e8153463407980150152080c0fc81c1034a0aa48a341c1872a585c0d140a9a3fa05cc8c685d909d21194a058ccd009a4744b2e81c32fb6144c29b83d9002a070421d805b009e00d433986cd250202a416a41c1881e19ca079d3f702e6013400a80f3024a0144bf891e32ba60304bd082e505ee4fc417d93f905522b6416a8333292204d41da83b30586044c17581c085f75ba4aa584091e5a0daa17bc0f305ca574c9fb804d05ee5ba47c1840f08123cb4a5582d485ef03cc0a282e52fe24fdc0d4813d02e6478cbd080c50182574c0288093009a005428986d727f25b8c80c8ccd05ee156c1bc83d7006611b423998e5082a52aa17bc6c90ab20ed48de42e582e6478cbd080c12ba64fdc0268015072a064417293f92dc640646669341076a22a2172c3950322478c02680152dd23e0c2078409321a1574289804d263252ac15940f3a7ee024c0b9804d002a144c8c691fd23a203ccb2e943f27ce015406097a1199a00cc0e184090ab61b241da857f05a90b0e1b58d0f1b22360c633836317d50aa6234813521fd05ce0b981598dae1be4289806b0482100c2c788d313621d8a07ac015009a435c875401f802a007cafd83a081e73f0c8e8404d802a643438480f3072a002c0268431085210bc00a893101ea089c87f815904c364ec126817282b309841ab815884c3138cc7a40f58e1204d40798395044e11a48a3404d8016474428980f301ea015c0a481112b123e2c384839527f20cf484890752be6576cae9920d08f20b941ca822725c263fc2ae86f907620fa4026813521fe138c89e40f5867a0054079907505ee0bfc23c93f705521c241ca40f3867a03cc8e896e3006244c428993cb002a24c43d183a12e7a1184354867105f63c2cae984a0806300c413040f381ea163c2c880f3012a026406380cb3176251c31485d90d8a231441d40f3885203d42c782610a66144cc8b803302d657942148513322e03d42c78261006605ac29985911dee12fcaa280f3058a05cc161867321864b9441d86af067e612a161d2fd142e15f2079c0150cf2051c07989db25f9098630a830c81eb10a42178513322e0054c9189311f660b0c13080f4861b0b0c18642c180660d5c160430d8cea0c3433c45b9867a3c2a234c4691119128607884a08b6b08e4727871688b35d0c22c86d08b5313a442a45038b52140a2d9c0632d0d09e613c98d48b5f54648e845a9ab12053423998070a263612281c503029911d623a979d2a91161e3a9811b2b5115e62bf979d1ecd15be7a594108aaf05ec0ae844d0aee42cc8ea90528a5b04dc6ef430b9bea0c2c70344bd92ce12f2292d423058d146e00582348a07144cc7f44cf899e29a410a8a74899f083c8ab433b967604d459e422986765d320e3c1c704522ae2013d47f081a13fc38787b3054e00fc0134229801605a454c905d049e133cab68229157a2ea4558439580160e52267cabb099e2ae482e824f1532002cb368168899f04d455d42239ef2088c2c8861706ba09b6ae384d68447185c1ae836b086e0cf439c87090d5e140c11187150f66173cad7804904da021a111c7090c2e10dc1b58ae1029a1b4c85e868d11620fa4935903f0cc2088c549436b953a002c32d833320ba093c0b4836b2cda2b721b5c65b066655b456f8897157e002c0b48a9d099e1a0c1b58374899f1ba41a2935d2c7615941278871064e18cc3e598fb029508f62f1823c899b20344038791105e289a23bc15d20010b6ea7e82da845b18341164459823605d221cc10109990f760bd912884e7021413943b98dd22daa1d8c7150af10ea623d891a82bf1bbc0af4193826e142c0da819307ba4a7a083c1070d725dda1d3c33320ba09bc597868118b90cce5a783331a1905661df81590572416a199cc65074e332c6c5800b06662fa21d3c3a718ca223c6c58d0d047e21d43fd963a874f002c5f44375845241721b7cc9f1c32) (ReplayFast.packedGroup 6 0x59ba044c08913c60224045408f80160702045c08d0f16022c005808e83831f4c0c7808d11d641c4473408fa11a23f2044c67d03b20224046878b01161a04005908d11810226047824f0111023e01a805481131ef43c5800b01125a740e1408990361f4c0c78089011e245c47381c1259a099c47541d98f7a281482e824f0016240cb4e893e83af574448b41c3811a022c846893e8383023404889031fce242a0c7c00b11e2015409a8935029e26ca02ac0550386224400588f1031e1e3499d94e51269063e02a81c31122002c478808b025e02340ec405580aa07040c7800b1181063e0e08055031e075cabb887c83af070402a808d0116083c09781d30f1a4ceca7288c2838755dc0c741c1831e55dc0e0800b038605a4453902f0f1a221c99d867f2d3a49b445741c38382002c0c7820f038608d4817878f11ce1fb4a8d956d1251070e10781c1011a022c09781d30f1a1e3c99d87ed29ca0d944a682df2e4907060c781c10cfe55dc0e141c183820234045820f025e19fc0e9878d2676539400989508383002c0c788e72aee05a40098709122e2424013815d11ee1ecc38788e10cc20f720d2d379286d03d62cb92c90a1a1bac226881c80ab0a340e0818f011a024404581a5146a270c02a8a0f1fce142c4108edb0f22083c84681d9117a24a409283c1072210cc9e84055831e01540d28a47038228d404680910116164407a8a250a1a15cc76d882104121e440ec812505f5069602a81a5038228a44d7818f011a024404781d7058e0f348f7828b2ec21f5428386b30d7228543e594350dea16542af88ed1299075e02a81a5038209cc1628607066210647f641a5888207040d28a2b03820b0a0d2c18f0da60234048808b011e075c10b830d0cfa286400a87170b2228147f3850b10420a2c76d879112fa083c84681d9115e46ec0d24217861a02340488575103e21cc2d3850d011e0a2caea9761284e0f1434188bb125d075e4cc808d0116023c14a8821103e1e443ec887303ae07648f7820f024a08b41df82170b4e5d84aea82d4845b063c046808b045a25ac44d908d225a23f214ac08d01223f9c2ba822d002a279a116c18f0da61c5c2c889e2842f0efc00a897080ab07040c78089011a0244045800b042e28d44e18929205e08543c687890f1e3b6c99d9349045a1fb4283850b0a1a15c41df8a0f144a165437a97010abe257cb14835126b25a741fe88bd024a093c19391d102d60bfc20480550581085e0e0800b011a024410b902f0f124d24889890b045a1e3499d8295140204dcb638944852b0704035824f2d3a251210bc1c1011a024447889a7222620843ec95cb12c60b144cc867d13660e6c8bf41c1842e070415981c1031e002c11588f1046a40bc10a878f0fda420c15441c1842e0a340e0898f077e270c0c78295148e40bc84f878d141e202409b93850e12289214ac1c1042e263c1df8295031d0a36ab6818e8383085c0c786d3051a0cfc2c7836323fa04940e0986912510d8e005822b046a5b740e0433f851a0234045833f001608ac11a966b0a1d0cfe10b808d0116283c19f87d70f1e4234159433f842e572c159428d851a0234047902f0f121cf4ae5839f078a085c0c782a90567002c49442a9a05e1e4441b84d32bc50a36046808b00160aa210bc28d042e0acc046808b213e26744cc833f12c619f44d9905d04ee59ac478433f851a266416d830d8cfa26ca146c217031e0234047902f0f124b5c39e91ef067e19f4146836312f90a3610b82b3031e0234047902f0f121cf48f7909f0f1a202499d905d05b609dc186896d22fe2714475841d051a59e21b1c6d3217a5b0447086e506c61b3483686832c7619f44a84363858a0d8a19fc6d312d60b1485e96c111c21b9419f86cd06c7457482d857b078a540433b433fa0da1a0cb1d893c85670f041df801505660c36046808f205e1e2496b873d23de25c4a0c96fb05a90ace47889631342572c3ec8875283264d416a4217831e1b4c046808b042e26bc2c690bd2a86258c154c8f12b961f5c3c7908d0552267210bc18f042e0efc16d829504e727b433e8a38842f085c163801304e625f2154d6dd03b1085e046808f079a47bc3eb878f042e146c3eb878f22e60aa40d24217811a022c30d908d088202241868a39140a163410b82b2861b063c1869577114d0c36167818f0112163410b957704450696478902f122e004c11a418f937a0234048830d148240bc3c49349031e28bca1e91130ae2287c52f85951141063e4de830d148240bc0d28a4f13f61e2439e818f130e0b6c34088e2861b004c0d28a4e85f71644c3a895d2b6e4f9c13d85f508a627aa17bc8c30d0224f2175c13306c50b96099850e85ab24d41e6892e858719f44f442a98cfa23f2139c67d12d509c610283f0845b0234047873d045a269c51a91ef12e508b639e9349011a024404791130ae644344c74217a34213fc648806c8387004c457418fab96063a0e0d16d2b95069633e89fa831f002c4904145a03e051496441718cfa34520b1c00b17a505160d684ab0c5103ce8318577216502ce0b49423038d02a62928234806353f40b18271006500160d7800500621e84059804d015215747d59311044e066c796801e816701340028031262204940b993f91e26089c0a2819b2dc602cc09a94a7066500c6002812502e6))))) (q (q (q (ReplayFast.packedGroup 6 0x589c707401d803a0b5c16e8e90803b39f41698e7e8037006c00e807701261a9402840538c9a0a4a028c4d109aa09cc05a924f2436131402980511fde0b748cf80b722d2002c0e8905902220644c9340b783ea116a028c31f0cde025c07b8cb5291e07ec8b4910f039641640c880510659014e1678fed23f60b4c1688fef233e014c005825a816b02d416780b71d3219c474a828705a63a149038e46816f02dc3388f92816f13542688273016e1a44006816d13ea026465840b78cda19c426a84d104e6131405c8fc101da02dc06840ed8cda0542068cfcb230a3f0489d81d101a102e61678736816f13147e080b701723ebc07698191f3d03b68c281cb01a33c1c3a640b9813204040fa8217025208ba05bc5950ac660640e78803092e23d2049c077003a134426a84d9059e16540768ec301264ac491380b709b2496c0ca819122ee419c0e887371ff102de92d811b016e0464088911f0396419a05bc41101320b3cc0c839502ea447c37a85510396419c7c78ccf2f1d024e26c84d52562136400e80770b2a1344076925b0822040c26c8099098a215419c8c33291e07ec8bb911f0396419c0c8839480ef136486484d12172007416786a50126424a00ec01b0996430426884d509961364167925325824ad49558ebd082200742a88559023e02dc830807708f627d43d6821730320d9c8b740b781323af41678111199e468c33891ff05a20b5c9108fb71fe501de2658ebd09a24ad426c92c100ee099c8b74077899602d405b80b9030601dc3a7875503961f6c3ca9117043a501c0688742823f135426592ab003a15642a88ebd09a24ad426c92c124a605ec0ca819102da45bc83081d9023e08b20ecc4cb20c2134495a806f08f63d9c0e88ff30b5e49f208fc4cb016a02dc05c80770e9e1d540e587db0f2a445c10e8a7f105603462d0839707be4a0a00ec4d509964aac26892b509b24b04929806f0f3e00343258647095200740ca819122de41840e895191fe5007675e84588037132c26c801d2582007426884d509b202e426282cf01a24af492d92b10822047c4fa879f262615440ec90670036481c7fc81d102370a2c8bb401b882227d4989879f0aa2076483380991d863e4c12482330036046c28e42338aa23b0c119864910820a6ca5a9177244e0fcc9444233a35218d403791df046252349dc874f05f245dc08081f513360ab20ecc0991d860b3c0888f8f199e3fe48d482dd244e063e14d8e66823f136492d811f022206440059824823f136492d82cf20ce047c9038ff903a245dc080819503ea522a08fc4d9016a11ec26a92b1092e4a9401e80790eae20a4963806f2352189408f922705a2199c90286352901047e19384d92352419c05a847b09aa4ac424b92a5007a01e43a793b909a24af404c925b01721314005829b23be08c48d3948d0dda18d42b294b1001a14e408f816d1865047e0c782ec81a3007426c90c8803b134416781d901a2007484990b9012719c484782d305a23e349039084803b03440ec84d1003a0b3c92786711f82481c8c7401d81a2076426884c5003a486c04991fb012e0c7c08f810101ee45a47f783f303a249ec7de9058823f0aeca47920f24f5024e75d82d305a23fbc8cf809301ee0aec93d83f322d206540fa93da803b13542688273016a02e41678099023e489414680f72fc61e6c90382bb2426007433891892fea12348f2877104661d3c14a944b23610a3608f8fcb0ce20a348c24151820207d410b8151045f52c4117800c852b4ffc9dc82bd078e4762146cf07206a0a2c0e8913a85170404227411f89aa134413982e1059e104433880b5098a0a2c168828d230a047c42a8394823f05ec0ca8191023e3ebc3a783f31fba0c94100829728ca3efa146c099059e03dc3cd92070576006cbfa87532e1d0a2e04c8fc501ee1e6c15d801b0ea63dfa0e7c09b230a0b4cb7181cf0e9a044427541cf839e43b4c0c819503a244ca139d2a9242e09cc7f482d30ce247da139c2cf0f36014c338919b05a247da068c1d909a2135426584c52182034495594b1256a00342ac925324423af4139916f07e64a0c1928fbd04020f9c83081cb222e0eb411642739d7a099e10b822d8cda1b4210bc11b0ea50346929922125563af43258647042e08b494183f322de06540fa80d0845b0804c9c8792842f191c75e858722de0fcc94183250d3656320ecc6a50996430426586a509aa4aac26892b524a6131404c8319260e45bc2088c3310aa07ec1ca91170322072c83041d78d7220520e1cf1d1eb219047ba41c19b4a36642008cdc831f55b41ca414589be0d4a048cae90c1e181c57486812be229ea047c68d06e9023636a871706da621c1d184e48113000cbfe4055811a0244046808910b2015496a8943011e0f14be5937d12bd023e046808900262534b01818e811b022442c92d100a902260058089011a1e2c460808f002619fc48b408f831e40bc1b44089811e0234044878b031e002c85b902f0469023e047808d811a1f4cae5835d12d61a04463867d0882075a046c08d038241740a2867f0cfa23420e0c7bd049e5a7417b414591b61a044f8409180aa04d44a8408d81120efc84f805505ce1ef4044805501161bfc00283bf10360d7c35c808d0cfa279c4f48145321a27b2046c08d012215cc515408b85fa093c1af834305b6) (ReplayFast.packedGroup 6 0x4d4005808d180903d6010813501ea1b6c0058235011a2f640bf870481eb5a44010c0210de231dc33e808d194d008637880f503861bc407a86f91bde143c0dc83450dee01042ff8021074903d637880f50d8a366433e810c81eb04fc0dc83450d8a03d4316862f083a093c920932c81eb060c37881b901ea1bdc37c86c50d921a3443d8673001a12bc0dd976b134a266c2e6890128661c544b7867d038106ee37886f70df210dc00b80cd251e19f41ad4183827e06e437884b71a9e13bc9c441778d8a1b240bb413f8df21bc46d2808d313903d60dc86f10dee010437c86db0d8a5b3c07a8dc7191e0d1409f87470bfe02346fa413f9b4a1074212862d1be903d637886f92d9e03d46418ca1193231dc0c18529100a4d2409f92c883071074212917f194d03d637880f507161b6c37886f7008206e437c96cf037603d42ff83450b2e3cbc09fc4ab110903d637886c501ea04366ec82610c5d03d637880f5011a381a07ac1bb03721bc437c96cf0dee010436d86c50b2e4ce4048808d1496082c30186010d1a21ec33984790956003407a9625002e04e40968085030604fc086420b9b76165c1a2975d0e8e4f5c79741bb83721bc437c96cf0dee010436d850f1b6a06ec2ff81c3811a384a0ddc3450e8e1074212917f1c2506e6378800b03320234614419980161bc443b978082ef416c393906c82df09f42b74127825e08d2091d2bb258a15ac88e411591ba06c203fc00b2ada01fc00981150e120a1c664982b1139045608a807f040607fc06384c72aee275c0a6984b26890456012807e821b3bcc0e1409f83ce049a03fc07f0416499203fc6af0f664d14362862d0bae0bd4bf1870f2ada1aa4a7e9265052e0a9412787092aee002c27786830026294c0918115021a049499b99270226053440197f913ca5e847b2816f0332614c40c83650f8620cc03f809f051617aa04fc0a5013e155c0dd409f8836027c5c0410d822a048c9a286c514a61abc3d9862d0bae55b435494fd24ca1c3c15287092aee004c08691fd02ee066657d9852821b048c9a286c514a61abc316841d0e1e55b435494fd24ca0a9412787092aee002c341801302ee05a4af6810c822b048c9a286c514a61aa4a7e870f24ca0a9438495770d5e004c1b5811502ef5d144f281772b05045609186af0f664d14362862d0bae0bd4bf1956d24ca1c3c15287092aee002c37f80130c2e4cdcc938113029a200c3d5811482474d143628a532ada53f49329577001611ec2638f9913ae0a340dc814d0d5e1ecc9a286c50c5a175c17a97e30e1e1b243639265052e0a94ab687092aee002c37f80130c2e048c8cb84bb2ad20a54763911b11263e140cc8a92852b2bec14a866b25890a563f287591d8e00dc03d428d85ea02261f48088851755bc327955083d71bac6bd40d983d65f1c06c4287818e032c2ed4273954e1b343648a1d1426031c1f74267828a07fc44e41b38c0e63841628fed036649e211bcd611be611045c286811b45079e11b81e684a309441398d2884a30234794825104e609bc694425184a200d4696425184a234ac69786e504ce143c14582872bb61ce427786832ac21c7a143c00b189a0a1c1278bd116a6095c82e8d28851734bc133850f0b3e1c24691428784ce143c69787091a462f4476996a484e719f4689426784ce34b400981351a51099e13380131a520944695800b2d922f446828437066e55dc0a685b10cc2413a133c0132d6909463d98d2d026a34a4a0e8f2884031744679949281b307ac06c89dd0d520c5c39641eb8d2e35e47194115844e07ac1b585a31e1a45e4449811481df18bc00982a30792119a046c0ef310e10641b6825106da621c27293dd063a163c401808d28b503bea7e868d0016621c20c86070402417413a814d134a03bc1338111095e30cc15181a903ee000a100d88708321a34c43860729fa4174353826706ea269413a84db110230cc100800284cf18b413d86a684c309bc5bf86811b31015602a85b284b70154264424980aa4eaa0b7c05502dd017602a805c84670154874422f80aa1e02003c055000d08b602a9762843b0154224421780aa4eda0fac0551421076602a832883a301541ea41cf80aa13e20cac055296d064602a87648307015439a417580aa1d9a0a8c0550fe104a602a873a823f015490a411b80aa4f4a08cc4ed0e52532a07bc5090b3e4e4a079d84d08420fb2076c0ed0422083c69d40ed958e085458140d18e3202e6ab68050816f014403b80b72ada166205bc0b72ada35f205bd7313022221203bc077001604d405b808f182d02de09a80b7011e33b205bc2e7282e1f1443187bb0e7a04d496a82f31b56378c34082611719024e005977c80ef09341894051816e383c03b8d7f00a2131c0498e0880a301446e740b7816e02e45c840b7888204d47044077816e01dcabb8e0e80ef002c60e80770cc6199464d8e0d219a382205cc6811b5d01de0058c1d0dfe326c03b98d324da382205bc0b71c1e002c5838c1d29c2326a05bcb070e1237a405b8dcf001630740d08c9a816f02dc70287091bd22c1c0058c1d1b2e326a05bc7090f6637a4706844d160e326c0ae80f2816b04cc18d4077826a383a028c07700a2383a049c67d1b5d014629386ff0016014203bc0770016307203bc7092aee37a464d81a1160d01466e78c1d026e)) (q (ReplayFast.packedGroup 6 0x1b4c110402d9c6e006c016818f092e00e203cc729064a09c201cc01f0d52006c28080071d663a647308ec11db2039c0158757122a1ee475488651cee24e47a9832302f63dac745402d803e1abc00385550406006c00f87110d7a1b0428084ff01b20e3200dce370daa1b5c00d84371d65006e0168016800f001c00b8e3700f6034c003c16f003611ec7508e3700be007c36a86d70db23afc74c8ea91d72039c18381f109aa05443a784a51d825254a28810500f2001c12d817b1d1600e42a28e77306e21047244181803e1aa20b7cec10036063c27d850108f638dc00f802b0d520aec52a8e611d7e39dc75c818128aa115c3a7401b9c6e063c24b801b02de3acc760801f0d520c9427d85010056295465881dd03fa3a6438886c10b0a158c01e86bd0abe007c3548e611d7e39dc75d818109a208cc2908e8a82df3aa40c784971d663b0400f8e991c6e00f40c7801b1d7e07c435e872f0d82157c00f86a909fe11ec38886d50dae1b640738307104a07d416784d10d1605bc0068e830b061894309401b803e063c354849709fe14047508e370352006c74d8eb51d8a3aac76c87570f7221941128e78835362a415d401b831e38dc750850109fe007c35481a90036089473a401b831e38dc00f815508f607c40dc803d1d32039c18394c7003607d20dcc4971d6506a624b8eb3003e3a64760802b1db20aec3ab96611d51063e00f86ae831b1a0408d41838daa1b4c36b98c91bb105fe3f2875928a205ec1ca401d803e00747228e4105a2390a080c101133d05de10283ee821b18ec020407b9d6600b62468ec0803f01ec00b86d50dae05dc760801f086e00b40bf810d1c6105fe24684891c69007e75c807b003e1e7c30890d282ef01ec00b817f090e12040bb8eb682ff05fc71d82a71d4905fe03d801708fe3acc0bbc07b01a71b5436b843680f762f403d40ad8472395203dc0ad00f605fa056cff100f701ec06a80c509e101ee5038c330182034c042817b08f6007c38886c103060a6c150807b12ce3d8410281fd0b0a02b40bb818e815b08140fe847b1cf2398c71c8ec51d1a3a1c73780e528a600ec11887510eae4c343cb882906fa0e040dd813504be072ca7a407b82f6007c36b81a900f602f409a8ea90182034c36a86c30e26138c20283b51c723a34a008a811cc644d473c407b8352007c35e86c30e2606e425e872f04064eb40ff81c100f638a472c8e71226a39ea03dc07b1c4a389c0568e2a80f7007c01d807b0e9e4ee40fb8e651cb60c3c11895a7031a52340e18e5f0c6a1894a368e5c83ef00ec03d874f27720a247398e8f1cd20394986862303871b543698cf9078e353a0e0ce2f1d5a39d474094530eae20a40ddc6230cd506e636b86d50d861c4c36981b903f24eb40ff90491d5a39d47358e810396188c4ca41b98d861c4c3698eab1c723a347439049007608c41da807b28021d3c73193b9050906a606080d3003e1c4436a86bd0da61b042ca872f031e16140de8a81006a41247568e751d0206663118246831f1b5436983ca83070304069801f0e221b5435e86d30d82060c0fb84bd132e2a042c283cb0331060e042801f0306063a0ccc6d50d861c4c3698e9d1d464eb4110418f803e1d1474e86d50d7a1b0c38986d30e5e06a40fd83b50441060e042904482ff1c4436a87130da61b5c36c814d0b69007e00f86bd031e007c36a86bd0dae3a9424d8e67002e0a74716848d086e3a7a00fc01f005b0a9c750401f803e05fc36b86d3067a1c4436a87130db20e54157802d28be16d20bfc17f0d4a62f40c183390d7e1af43608cb102da157c2b085c908c24e04339418382fe1a9476080170daa1b5c0cc84370305066636a86d30dae0ea20c1c0170d7e38c42438eaf13ea19ca0bfc17706821a9c35f98bb017605b435386d50d7a1b0c38986d30d82157c9dd93ad04423aa20bbc6d7017904362478eb0803f0a6c7504017802e1ecc00f4017821a0ccc00b867d1ac5005e0bb8017021a274a0becfb911d105de00f807f0666232c0bf801f00fe0ccc0be87390d0619f44e3817718b905fe00f807f0666002c2d2417d803e01fc447417787a60d1437285ff295e4d74437887110ea096412986230f7a21343e588350fde190c9ac810b300a0fdc203817d0a860784124414f8a820742086c07f003f007c086800b0c2e02341d380130c0e18bc0a7824f2cda043411a964717d9053e086800b0c2e0e9c0a78bcc827f08fc5b9410d821a3c7c5b3410d888216f200bc08d002d03d6b48821504a102f606680bc81c30b2411a40cd8d8a033407080f502ee04d4005844117b22ed45e388b7130103d60108013019a038400583ce81c3008400586f1019a03840098c2881c30664066c0cd2d2203d2066c02100261a34010840d0de2008411586f90dee1b143468673001a21ec23c810d2d9e010407a8017019a10dc22691cd265a4a4c31e88052d7262c4070410d8de21be46fa867d1b49038665380e11be903d60108013021a1bc437b80f5008200841158dcd19061be46e3800b181237642ff91ad0f765a9a086c00b0de21be4010822b01ea5b3c36d8c0919060d146e68dd90dee01042ff883d0faa05dc67281b520e2094207ac00b0db61c1442c87bd026a320409f8c048043008407a86db0e0a21643de810d026a0234640813f85ce5a72086c02101ea) (q (ReplayFast.packedGroup 6 0xf4c3df404985b2433a021c05100e255dc02880430122012403f8b04809319fc021800b02d20144024809114e65b2411140798846005a03bd69104a1010e021805180ee01e2021c07100f6010c03f8d3c8087002c03d8bd5025e01445aa8043002e012403880b70e3205ec12b83650f8613fc384880b00da34c4a8897870cae094203dc20f00e2010c05b80852df201ec03f8c94810b010c00b8049016e002c27f8bb10baa01b203dc043016e5be4028867f166d014602180172d920122021c051008601c603b8598808701ec09780490bbe56cc09a8085041e562c87d94410e0a5384c2f985d049e0c1c42c885710c20d241a580430f16203c3bd98e703160614050807100e607b40e981b70f061e1c9df93c902521f8c0ba8167088a0f842d59584810b01240098d3c80f7002c03b8093182d01de009804880a301dc024807b010a022c8c6847b0f6611d4028408b810a012403d859100ee11ec005817b0f66022c1fc8051a68a1bc402896f9190e325c22692af0cc2004c64a408b8dea140a042c077025e1ecc69f87091a62155c628407b80ee02140458c51034201ea045c7090016021403b812f041e05ec0a690230972022c64396f90171022e05a8777025e062c038818531ce11eca88914d2d5a055c0ad880d06921e4422f81b70f0604a41ff844508e2414a042c17b0016053403b812f04a2083c3848dc5204612ec23b8c7c80ef002c3848c0d17aa083c0bd80491762057403b906300261ecc60b8c190cc2431a03bc17b180217143be95108093002c03b8085009208d40688051176264743848c0c809301dc0688051011601dc0568c93154a01243848c86809304bc02440ad811603b4028808500ee5be44ac870915f502ae075811a811755dc03b408580ee0214abb8ac6810b314403b8d3b00162f546cb807b8e1234c203bc0771a8201e40058bd520ba093cb368c5080ef01ec701808500ee0142042c07b1c0656cc382800b00f608d4701807910b209ac3de82c701162e2c3408da880f702ac042807b19de08540058c1b015a0fdc3f487bd01162e3a056c08d2ded02ae0428598810f0564467408580f2021403d808720ba093cb368c3c810f0234028808520ba093c9be966d10b21ef40458c6e810b002c10a807917620234b22805080f7002c03d8c1b042a01e41cb800b011e01441dc8bb080f70d1c03d824f010a0e5c03c808f230e0142042c21503aa1efa03dc07b0b3202140468050810b08541dc8c9880f7417403cc02d026a3252024c59f0dce08446cb9703278220bc1e2878b0f7a5bf40ed8361284606b4a5f8343187a553459b4039806a00b409a80bd18e6147c0b98039119d00b609a8035049e00b4005966d17b100b600f80bd006a00b40b9868d128e00e44678081134a1b14c1140398d1a08acc8682ef05d20e3c0a3402d8626007e00f8135006a093c005966d185500a60058c2a803f00a4193801f0d521a0c173935c803f04d400f800b00520c9ca7f8c2680535e5485387ea803f007c37180290aca5e5434187eb10b650a4331840d002d00a600583d3026a1b8c6ae80170cc60fac99f98610d0e1a140f280eb006a093cc698bf71226063200fc035049e5914b3682150a35007607581e50235006e14e859c800f001c0c0400f803a062a003c00f00363a84003801f053e25947458ec10d7e1af43698eb90cb2043200ec0b50eed003e0148ea1000e00b400f8713003a0bfc14f80f113520b3c0cb817b00f2006c38886d50da639dc74c8e851d823984745800f1d5224542fa8198805b0a94003401d800e50240038ea10052067400d8039003a012474280071d4200a40ce80790036060c01c86d30db2095c5ee8e3d27ba00b2024c01f1c96393416e8f8480731b4c36b86d908163952014c01b1d42001c00f86d30dae1b64152804915ee00a414f814b007101e600d8ea1000e1b4c36b86d901f2067c1529311010e01240278af70073007c38982ff0e221b5436983031c9639347298f850c4a0b745cd401b9d42001c00d82a5033e1b5436986d70db204d401c80792fe202b203cc01f0e260bfc00f86d50da61b6474c8e4705ba0cec53b94e1164d00e600382a51d0900b600f8ea91d320fcc73b401b80363a8400380851fe1006e00d85950dae02f434186d51d82222c34580aa80373a8400d80291caa3a8401486d7000e1b5436986d90472065caf24029800e1b5c36c819d0299006e00d86d70daa1b6400b80291d7a00b49ea8eb30a1e08d42e18f21026e3952016c6d70db23af49ea848901c100a600380fd2fb9006e38885f4800f00a400d8007003e1c44357947f2d6e137c03c86a88053006c01686bf0d7a00a432c847b003e1b4c01c8e2f1d2e3a9c74482b11d5a18ec020813502fe199a01cc6c301a61c4c1da80392f961af406c907b00f6063a06cc0070036063c27f801f02321aa2069c01b000e007c0ff80d30b020364abc80dd09fe533a06cc00701a600b435e86c113f21582069cfc9012a006c003801f0d5e1aa4280831f028900a600d818f09fe001c35f80d3005260bcbb6847910f500a6069801b031e13fc280802d000e1afc35e86c10402171c0b282630052050465840d38036063c27f8501000e137c016801f0e221af4360807b0ac2080c1f883230d5101ee00d84ff000e137c3618713080a532c75480398daa) (ReplayFast.packedGroup 6 0x1120bac01f04c1033e00f80ce8123007c04840df803e037a0b9c01f08d105c600f840a8083007c020416f803e118a058c01f0161059e00f8af682cb007c7dd4163803e5fca0adc01f2de9056600f8d9882af007c63b4153803e2dda0a8c01f17f5052e00f8da4828f007c68f4145803e36d20a1c01f18b1050600f8b7e826b007c5ca4131803e2d6a094c01f1745046e00f8ca0821b007c6e14105803e37f2056c01f1c35028600f8de08113007c66e407b803e30c202ec01f167900de00f8b86806b007c594402d8cc2005a00fc035026a007c016832e803f007c8988036806b00dcb64833d00ba007c37f803504de00140168135134a138c082405d877e0b1419e968a80531454021401f80ba110402e802920ba093cb36801e805300a4599868118d501c618481d080bb04d403d4029805204dc00f4029ac4e007e09a802900162f640058135005202f400f8bb48053110401b800b002608d401a82650c0e58f4a7e80290dba02f437f917f13ae10ac20e8b21149a4df4050885910ae3c8c021880725ae58b424d852f0a5203d45d381250d7206fcc25877300e2055413c83c529d100a605e800b1816002c5ef81350052181c316841d20ba093c00982352be224944958037177611ec4eb86e3011201740564105826a0a6465440ff859a005a07ad7fd00060f14873950d0e4103c62c1804281db200c02140e780862e5c2cd977881a31a2480940ad815a05a4068874902d6304a068d2d110b2201c2979439024a2204021407186ae288406881bf0e2a01c437e40cd878a416c271409b883e005a022cd4f008a039a02cc20f025e0832022c0b1019a011405b80590b223762022c045013638847098a3b3232329a02cc0cd008a388408282c50136010c07f96c110de59c43588059194d033667c80450136010c71080cd048e0c02066ccf9008a026c0218e2101ea06d45cd80ed05be57da035c45126a501160228d4f001630a40668cf9068e02c40d58247001630a46a783f700d65d52066c045019a36ec07888cf02a503c60b980b0819b03346ec80451c2636ec0058c291a9e085409b80b121761654266828f0b8e00542c9805a808b01141158043021a33e412680b0808b02c42c8822b008602dc67c81b51a9e002c614868d194e01141e380f0821b002c6148dd9019a064a07dc1312d56544204dce210136043408282471c260fdc3f487e70f161ef440392d7283237d40058247185236ec058800500d6376487c96788137388467c80fb013637d408d8e13048e4f1208dc6e7001630a411f88750e46165408d8321035a03c208dcc29047e21d41a385070a2a1aec6ec986b0f761cf4148409b81360ada078c0f1253e618c6ec409b9c4233e407d80e700d64a7c7ad81ad1dbe091a035ca51024a04dc6ec806b1c2606bcadb91fd0b2237d43638043016e33e418581b50b6e16549af88210fb241c4653406b826e3764092806b0f761f0c9a4883323fa010c00282291be901ae09b8dd9024a47f409b8dd9042a010c0358cf9036a505cc6c824f1c4205cc6fa92dd0b2e143441095310fde1f6404d83fd05e24102035c1371bb20014035824d1bea093c710970b09b90466b8381e92c3d04362c680b7016104161e98ca681ff0efc3de8d71321a093cb0e8dd881eb1c641cb80430616353c1e681af1bb206d407380f1826e4a7a076c1a52ce5039e0058c2881c3465416e8fe081bb3bd42b58f4881b719f457f40d38cfa304203bc0d300fe34dc01b8d3700ee04d469a40d382e234d203bc00b17a634dc0698ac51346050c03b40d98f6608da069c0d3017a34e49be88590f7a094409888070a561ae41b0816281a700dc09a91311a69001e003827281a3001c48e40b7800e42f2046c0070481022e00386d080eb4a7c163405f8dde0e2202dc0070e2d015689390cb0ad6448a01cc00702d6156412540378072181c82e808d016e016c00586ff002e23d430891430d064c8c137945701a21d7caa7868f01fe10741ca817b0afe005c01c8013011a02f4b8b870510c220cc42f87ff00164174b5184ef0a0a036c045803725b6198c1b785eb01ea08545ed403791161254248805f006e01d43a783eb03e213540a880551371022e04680bd0072004c82e824f0016022c05688df046903463488607002e03bc79686a514f102de8bf8038811b00e42208039011a4174044800700721bfc05b9443011a53f482e917f0126181c52296e5308e09d4c2288310026005c1ab86d10dfa02e41ca80ef1e5902e665c816b23fa612c2ae8ccd04cd02de00394fd20ba024c303984704ea6114b728831011a004c789974501860fbc00191432ffa1a941ab80ef0da229e437e839502d63312056d66d167d02862b69439095620148a192d71fa1024e30386110d1611acc13408b9a421a045ae40858cfa31aa01cc135007200b462a4039800e002c03d8085005a2ed401c859129c6322c96a88590f7a0cbc85e82e71eed00e60168085011600e4620408b802e01ec042802d01260e5c050808b0e0d028633186551949024e0b986e10e0a022e43187ef10c220cc1218c9c810b00b4197800b00f600b45da8ca9010a3104135937c810b00b437f8085000a322a042c007077e00b465492d510ae4b5c042936519390216a0c89cb078a0f8c271407b801600b415f8bb480e308ec9844051868a)))) (q (q (ReplayFast.packedGroup 6 0x10e40fc95b10d5d00c60268019231a611c21a9183032e1c2402b81110c561c540b580cb00ce53f406f80312ff9032ec2380cb04e9044601095a50c5e194c305841709ee58c4985816d035d006638480190026015e1ca822702e6451a00cc0191f1610b409e905d08820dec13a4019809a1c54299815100ae18c400c86cd0d8a182c3028111118a32e452d8502822319748f083a080af054408885330e2a015c31686cd314e288a0a8c04d09ee14cc316404da2621c2402680b0825f3d742b58f688133066409a40438132010a06fc0330596451433c84e700cd0336005803480f704dc03d40c383ae28da05cc12f02a1024e7b98f3f1df9013e027915f22e206f4784404f809e070c0e88f0e809f3c140df91648023013c3d980108117087cc37404f811610d40274005800a02c2045c08b002202e402280110116024cad240b98c2e5974a1f89cf0c21027e0cb80f0811710bc027c0b1048a0046010801b0022013c0c58044809f0084220802b821a1a04094401b8022013c00d802b085e06040a2402b80360044027815b028a110434081348037004400d802b02b611040a380598d0204c2015c01b0022051c008842f0301006e008801b005610bc022867d02ad00ae00d801102ae00440ad844100361a0402e401b8036002c015401b87a61c640088041009e175c277851300521464298845d0b3604540d8801b0412086443880910f96068c0aa8179070618ec939402b87a61c640088041009e175c015805902b610d421680c32e8a0fbcb72800300660a4c04f84e10d4a1104282860708fa03f41ab82b101160e5405c86fc80b30044027842f008a00d4311867d01be0142008c04f0022571c066805903b607acc8e800b03d65a2433e8d972aee2b020f5c1eb1a8e002cabb823515920d142ff802129ca19fc3dd8b570f8e46b49a98197016e069a0f5c00b2aee08d4572834507a61a7c9a981970f920ddc29b41db819a008402791c52aee016406680110042002c0ed8d97239d076e010833480b3033402c84312b8e1c240108011009e08dc0ed867d1b4d076e384807703b6002cabb82352df22bf20edc70900ee0f4c277800b2aee55bc08a81970a6e052408985d501d903363848011009e0332083c59f07a6041a066c07f004213bc0059577019a076c5ec8c2b046a30441e9841283b700840ed80772df237da066c02115fe2c54565991d16110166384807f0042004402784ef001655dc96f8059019a07ac57f8b152086038c5658b09068a167c1b897592abe09fcaab41eb804207ac5ec8c2b046a30441e996fb036a05747d3887083d71bb4010834503b601dc6f58df707a608642f286392651076e010815d03b60e646a841db9b2e5be46a240cd846e387c7088c27162235342cf834502ba62aa02cc02d046e008402c8b19185e365c70c405980b2351c11a96f9161501662cf82ab0bd220bc41687bd25ae575456694e503b5004602781eb2aee07b4384807f004213bc00581f1176a31546548c8b15521b942cf8011105e20b43c587bd25ae42fc02c83610e462cec1a180cc83e3013c0f5957703da1c2401085d709de089c33e8c6d18f2312c54f82190c9e18dc8b041ed80fe533464e41eb809e327c0108cad0e1208dc2cf84ef2aee2aac62b8011105a20dc96b87ef2d763364b9241e9824a077601481970a6d076e0058bda809f13fc0279577009e571c00585910026135a027c01302b5006e01592df009e127400d957702b65b947b8401b893a03f42eb81db00821414270801b0d51076eabb92de82b701040168044820b136c03340ad82b602b42cb810483571a3c0d5914283ab11ec21341d388f60c5200bc493002d074624180168397120400b41c3890a005a0e0c48b002d01ce0398016837f123c00b41bd890e005a0ddc489002d06e62468016836b113400b41b38ace17720d7c5670bb1010e2c48042835712bc02141a9837a010a0d2c4b1008506760df8042832f163c021418f8b1a010a0bac07f02e9014e1918052817b02f46ed411980c2092201ac119006a1a040a8411982a2039e33e818e81c305440a2814701be0462052c215026100be01782a70e1d00beabb92df0a7e002c03f93450e1e1704b7186c7054a0a7c9fe895300964cdc0a493351dc613ec01781130966089c29f80210ba603840cb80a51e49038629f85d30086485c95780e701c206748cc919d0ad6437a0cec22705ba189487f8fa881cf089c2e984cf01ce458a0cbc1970c7609a49624197a3b61514845418383d6052a081c67d028d023e11e80168043008404740c7893e13d400b4021804212da040c579002d006e153801a8043269408183e50d4a1cc406380810d924eb438a81610b9a221413d86c70a6a0082081c1032f061b145294103934a22140818a5c81b7036c571408faada023c43b80b081ff504407f407580ea08d20b0d56d002601140cb8161008217fc0058941030608ac0218151029609340a381570a1a02241a2975d036a0f1ca844197aada063600980b0830755b40c14087832e063404382c52f420efc2dc419989e6005a0cbc00b031a0f140cb94fd0365065e022867d02b205440c9c14701be0eea0c7c4410089063619e818d077e0ae4b4583ab0d5d063619e82c5075d062e33e810c8307004c0c0c67d008905fe10a8118803f007cc5f4045803e) (q (ReplayFast.packedGroup 6 0x10a4898819b2a7e13fc11340d180620342038c005044e01c4c9240d1806e002c298819b002a135a043c67d0cfe2cc430b81e32bb60cf433e80d501a200dc043800b186e2a7c30d8baa81ab576c19e867d079a30dc068c17d29f1033e1418309022d033600884a4819701dc10785fc819317fc03b8ac904a2142442696a481872fc45fe8bab020e2f3a042c5950b4e0212060c015000a047205dc79f27da03c205cd2831e82070c93840b181a21a2463c40ad8b2e169c02640a582c25e842328177133e17d2051c4e90143005400294a528da145c29a40038b52000a034c069000500960128002813f571c0014099ac36000a04bd3450005024e37a800281231bcc001408d80061c2401f408b80061c2406c40898f66000a025c3050c76012c42240878726000a042c18f0be5011606a80c501ae137c022407f8006065c0148535085200143d985a9001a0102026c00300fe3854026802d0f663862026c04d00f7002c11a805719462c3c0028df10eba352a026c00300fe38542878079001608d46518345009a2c3c1c98437247d01362878235009a5af2039c015000a5e7477d4071897207e40d940138026000a033c06700e201cc2878251323a357c41692d72d761a0c001807f0e723ff2039c02100e6000a038c00300e255b4039c00b1816321403382512aee1d7457c4071800655dc033853f00e2009e013800280e3000c033807f00e201cc579867f044501ce12896f9000601fc0428c8080e3002c3738251175a05a41e9815d041e030ca8d85ab0b5a1fac3f387790f963e9c96b8189070e0e0c0da963b00e60d3c188811e80cf002c001870900060944ab68dc917fe31ecb7c957715d90176384800280a7014c354405981e629ba02ac2111ad203ec5dd404d85ca08d2025c7a503a5011652e804080330064022804b009a06e40978ef8809b4a542b59102809706fc0dd80dc808b01140df81bb1e9d01167b481b92539006604987f903820062007c133001d00ae01597c5161d00ae2d3802a806b49a493881cb1e8100be00a91d52e8614da015c59b15f90056001870f000a0054357802f054e00aa017c003002a1abc38782a7009900560019345008a01fc2c88057044e00140cb956d08ba1b2438a802f0a664b7c00884a3002a2accac191aa805f000c00584ef008a01fc02b93450de61b14387956d032e164400285c10a7600d429180ff020a0a9c025802f0d52052403b8237022601540b48a7116022bfc55185fd04ae014202ac00300ee01fc11387150cf25f9c4db83c5041e117402a80591bd62e0412b823480b30454084404580064d1436380450e1d0056001956d07d20054aca812280af55dc001404d80064d143798005087e1a9a022c045000616441c982270a66576c9f380110879011600180050a6a002c01b83930a7600d49a286f301fe4fdc34940378e1e000a01ac003054a4d1437980fe806301fc001402b80064d143798080802b44fc4589286802701fc13640038006110401840038016000c0a38059000700c4009802b006a00c400a8005009a01143038037026a193c2098683078a000c339404d809a011404c8152808b011400a80050d02052c0a280e11abe049405c882f105a02443de92d700625b9400a8197306200a40218021000a06ac82e8275049e0d7c35a80f5033a3ba42ed80ec809b00548988030808702540214045806200540028021002602b401580450d020172022c015000a00c4009814b028a64740ab402b804200aa018c0310016011401a804d00620084022818b00ce015c0224031806202c2033c103008901760948131026a646402e4057802a001411f83cd10ea19f430d814b01221b9cc4b898d0e4605140cb859501da022c516404d8cfa0222020c029013d00e637393cf2709007e28486e70e81005600580150162004c01c8681026a0084094814102e2007c01b93850b3e02942664039802a02c4005803500720564303905d0c5a093c20e95ea802b00c402b804d059e0084033804120ba011433e8159021a0f3400580350072086c00a8f5b07861fa41298213274e50da020c067009a0084127826f008a19f40ac810d019a00561e6834706be086c0c997b30f7621bc0c782b500b63e4c358801503060102033c0e7028d0136018804d00af039c044404d8042015c08680a10cfa0134022813b0069015e02b803102b2058c33e804d008a00d4009941d20ba143c020824f2ffe06c202bc00b006a015c33e813b0089015e0a383cd01d1013633e804504ee4172018c087077e0b1401880c10b7100c645d868f31d602ec3fb88e9058a26241ac83bf076e1e9c06080a3303a06941ab401f831a0014066835d003e033c08d814302fe017200fc021019a0d74002853f009a05bc0b381650062007c0bd867f008a417412781752eb24d740288a3f2da204b42d08070809b0334010835d26b21ef43f4804d0d020382026c12902625b6c09a4039826e0562018c07b0141001e1a286e90bc9001600387090009006688c92c30ad64ada003c01923a210d4c2380210032463402687092306065c02b81110c5603bc01886fb0d2a001c0d781f93019001e0268019231a611c8c181970222144c04687150042157c2ad8039012e032400388c4806300648c1804d231a611c21a81970e12015c088862b01de194c01881a30aba) (ReplayFast.packedGroup 6 0x1400180010bbe007422e81dd01d244c41f48057005e00a4565867d158100a600a8029009214d2017c00107d200bc10c914e805f000400e80050bbe11740ee802f00ae04940e3800b01661eec3de92d70fd2625caa883f6805f000c00280010bbe007422e81dd01d20224051913107d201dc05f8237005e015c06d402f88de08640739151229618ec895401d800600041f48005003a05ec017804b0bc200dc237404b808e000a00ec00107d2007402585e0806f005424e80628007001404b80910006020401ac0df0d5d000e04b809100e60054363853507d20014008928706aa4aba000c001034e00d4c3a8037000a16442fa8003012e1b1c0489335186a0d540089165204e04847f581cd221500de00081a7006a61d4002809700d21b1c07493350022127489f801c806b00040d3859100ca00040d3809700d21b1c0689334803b015c458400187d2001400e8061006e022411b80010b2201442f7803503ba14f4adb84a300d649ec942856b21f901ae0f981c8806b022403980d1006900de044806b000a018400e83e9046e434c0008069006e00d2000c00b00ee0b1c6448df1046a000409f406b800a0074c3a80311bd619fcaed8b8080c3001400e913100c201acc3a8d9e80d70054032c07100c7027c29a401d803a01861f4804b802a025c3638535006f00449434035806e00d2001c00528c24134001401d803a012c028c0890b2217cc0518069018e013603880d0809700741f48089000a0304025807100e6252c05c8cc901c22552025c0150112001429a80291dee1174050894a803b61d428d987507d20d74025801d00f6169c942401db0ea03b40ee81ad024a0072025c00508ba16541ae83e900961b9c391886f0f7a07a4054404b809a022404680a301b2037c073804a809311bc06c80df01ce12640254047a26202c433e84e2803b178403a400f8432003a003c0010d06021c003401b81420332003c73900620cba000c00b000e0004004c0312d122f62003c05d0002002c38c805701c6001c1e986350d061a9c354896101ba079cb5780a52e89001e000800b0e321a0c02b80e300ba00c42068235020e034c06140018012001c3208639000217fc1a286e50c6a006c38e837f003a2134408854d002d00760238507000a01dc030850d032e02ec02890b4803700241a286e500361f24437838700ba01dc00e85410e4500760048001003621bc372834500ba01dc2ff98cb0f764d641af81250c4e4dc42d3874703ba094200dc00100121b941a285ff109a1ef49ac8125008e001403b850d03b900260038063001200042ff83450d0a1a1c37283d3003a60140aa80f100ca16543f4884d0a0e150405580930abd001e0048001068a1a14343801b265e16ec003401b801200042ff83450d06006c02483c507b619f426188bb16a1018603b850d0a1209440ee807f01d24abc2a190c680931b941c287c90f9a213441f85070c8a110c02480770a8614342848251218e014607481dc809302642ca8370808f094428480168037000400485ff068a1b9431a8683008e094400a80970d8e14d400d86a6808f017403b8509109a1f2402f873900ae29a2004c67f000300c40048ecf0001005e02e8076801300c41e98001068a1a1434386e500120e5c028863d05020124c028017267620f4b4e935904aa011caaf83f50fd21e2cb7c854103de043c10e819102321e0c28881b705c6027481540478002014400b933b2e09005e37286870d0a0004031863d05020124c0286410c720f4c1a287eb10e20fdc1fa95d503ca0cac0ec822f261e1fcc34082df05c20d7c3e087bb0ffe1d042a0810f032261e4427936f039e08b400b850b0a220754023821680930f4c024405187a60d1499780498f921f2c3de87eb2d6500261e983450d06002499787cb0fd6290c1fa400987a60d1434286870dca18f402487d50fa64cec3e587e9300a0fdca12800880931b9434386850002018c31e805100ae018402481c680c31b9434386850002018c31e805107a60d14341804900c2290c035406180ba33a2028c34506be014451f97592da21eec0f2832b0e7a1d0408785410322086411685690a165054671800519d100261e983450faa1f643e9933b107a21d43f49359021657541fb814f07e90006341800100621ce45ac4001868a1a1c37283d301ae01840008009015e53ec51f87cb04ba1fac3cc908907e9035e34180ef01ae024c1e983450d0a1a1c372801d265e601431e815501e2165403287e9109a141c2af406587ee01941fa40ef868a1a1434386e50d0603ba078c95900ca557a077c03107a6015c39c8a7711b200749a940d780621ce45c140ab8d06035cb7c807680cb0784055401d8e961f2c43a87eb0e460fdc00e83f4800f17fc1a283d30dca001c1c2837103ca1f343e5883f0fd619141fa80650155035e018871900ee015c005873901c62bfc53882570d520c9cb6840a58c6a13fc86984fd0016015c04b86c50d06294c33a86a908f2037c0f391970202029409595828097471c94391932422012c938407180e2005406ac09f0a6d01c621480050112035c03894a50bae112cc92931480e3035c06a849d004203e4a7980710f3a03b201bc447006d03a699b803681cf0a7c01b40e1833e00da06fc2a7006d037614d803681b30a9401b40d7833600da06ac03701a2))) (q (ReplayFast.packedGroup 5 0x55ec0a69551044e1884812401380020044010803100ae0014009805d0032007400d8014803b37dc0048076803704cc37683450a12057448887770f9220440c3818526a6017c2a4854b01ca11540ca93fb2fda00ec01e97672c81006600086ed068a2bcc58a8acb1156410c57f80072e1258ec08b80cf0a1221bc438887505025dbc3de87cb10261fbc300863f26b2057c1fb8547027204b407585ab042d004e0098001000a0044010803100ae2c5456580072c7621bc3de9140802700040088031000a004c00ac251001202f2009c005002200840188013002a01746fb4015800a0044004801700271bb41a2850902ba06d448880a6802300840188005002232a40038013000200840188ca918aa320402b8aa902660174645834d193a13fc0428038802700040108031002232a462a80051902015c5548133000e1b9431a80b50eee21bc38f8595029a083c0c2815500ba322c4b0843718e6026c46b4011804219f40438c788013001c01140058002015c0048031086e001404b8001029a00c404892a3209654e40168a92801300c4000805702d2008402e800d046a0024605805518250026004805702d208d4008858b18220f4c33f8b2310fe576a008c0010012015c0b48235020e2ed45d6861d0cfe1a0c39c8b1c801b0174013400580020162001c0670003022400080570006002c2c88012800700042c8801d234100060028003000200d407e8504800b000c00080c501be5fe2001c00101be00dc357400180ae00040398019000a0034010845d003a56540018015009e00448bc913f00550066002800d00421174000801b21a61e7cbce80188037015c002800d00421174000801d0006005402784a3002245e48b5856b21b90056002800d00421174018800101960aac87f80ad036a00b49594003804200c4000800d003a0014001808f055600b487f4001813e001400a85350852000425393430d4d000627d801d002a027c29b8005012e03a429a800d0946008422e86c50002006c01282070cf20e8c02d40258002025c364802125020ef402b8001002a02dc04b809f0a6e44c4291807d116a30cc02982ac8037005404f8c350a6a10a429b8113012a00cc04b800d09461b1400082cb0cf1003604f8001000a065c021801b01da01040ce81a9001a00942528431094e0fec0ef4025803601040cb809f01aa14d401896ea8037001400d80450102001401f401b803a00040028029077e00842ed8203004a44c401f801b227e015c8d54029832e016a00ec09f002a14d4026853680030084000400388ba023c06580ad25664a9c0e58f728003015c00080030bbe089a001c003008e) (q (ReplayFast.packedGroup 4 0x140458cad0a12370421283728003008400b800300ae002c00080891631000e001800b0001000e00c800b000a0174003800300ae0072000c001001200140078002800f0054018800b000e022465240158006007c00c82eb0029007e04480170062015c588401580160012000c06f0112007c00b8001002a017411b80031ad2002c00dc0311a8e38440028127003500560188017000201740118057159a2c4400a801d0389000600b800b000a0084009800100ba08dc284852b101a1f149ac8cac8047015c585401f8022022427f808d00d90076043834507a61ba433e8ae30b3e26b407b861f2eb1006e04180868033002c00440178016001a008c00b0062015c0084001800214b200ac00115e9004e0008dde802300040088437000a053403380790002019c09b904a8023000403380110002015c0a69539086e412a008c001000e026c0448826801300041288007000a022402b8acd18ae068400b40078006004c0038005002201e41a28fd4800f004c00880050012000c000801500ba17fc37683450042015c0038ad10192007cb6487bb2d3e29a2003c0150a1217fc37680070a120d1401080570e8e10945754007800e5dbcbc8401580ba015c33e8ae28013000402e80130022008402b8005000604cc00d807700125d7c3e1880b001a) (ReplayFast.packedGroup 0 0x4480170016004400680010042000c00d8022800700c40098e1f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37993 : (runProg 6 (evenMask 217) (s37993,get4 s37993 0) p37993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h91 h96 h102 h108 h116 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R (R Z7049 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z4559,(R (R Z7682 u44 44) u108 108),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5374,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z5818,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u84 Z184 84),Z3988,(R Z7205 u28 28),(R u84 Z184 84)⟩,⟨Z932,Z4785,Z7786,Z932⟩,⟨Z1822,(R Z5467 u91 91),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6366,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4274,(R Z7368 u116 116),(R u71 Z369 71)⟩,⟨Z1129,Z4875,Z1129,Z1129⟩,⟨(R u120 Z2075 120),Z5586,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6784,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4404,Z7503,Z551⟩,⟨Z1361,Z5278,Z1361,Z1361⟩,⟨Z2336,Z5687,Z2336,Z2336⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,Z7077,(R u65 Z25 65)⟩,⟨Z802,Z4616,(R (R Z7723 u44 44) u108 108),Z802⟩,⟨Z1724,Z5398,Z1724,Z1724⟩,⟨(R u54 Z2572 54),Z5862,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z270,Z4014,Z7258,Z270⟩,⟨(R u84 Z1007 84),(R Z4803 u91 91),(R (R Z7812 u44 44) u108 108),(R u84 Z1007 84)⟩,⟨(R Z1866 u108 108),(R Z5492 u91 91),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2865 117),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4307,(R Z7401 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5198,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R (R Z5607 u96 96) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6820,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R Z4435 u96 96),(R Z7555 u116 116),Z593⟩,⟨(R (R Z1472 u30 30) u61 61),Z5306,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,(R Z5719 u102 102),Z2409,Z2409⟩,⟨Z3503,Z6933,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,Z7139,(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4667,(R Z7748 u28 28),(R u65 Z847 65)⟩,⟨(R Z1764 u102 102),(R Z5425 u91 91),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2632,Z6046,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z4191,(R (R Z7283 u44 44) u108 108),(R u71 Z320 71)⟩,⟨Z1054,(R (R Z4827 u96 96) u102 102),(R (R Z7845 u44 44) u108 108),Z1054⟩,⟨(R u54 Z1940 54),(R Z5519 u96 96),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2952 121),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z480,(R Z4334 u91 91),(R Z7446 u28 28),Z480⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5222 u96 96),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2202,(R Z5630 u96 96),Z2202,Z2202⟩,⟨Z3325,(R (R Z6852 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z646 u78 78),(R Z4466 u96 96),(R Z7596 u28 28),(R Z646 u78 78)⟩,⟨(R u126 Z1544 126),Z5330,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2435,(R Z5746 u102 102),Z2435,Z2435⟩,⟨Z3568,Z6973,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R (R Z7163 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z4732,(R (R Z7768 u28 28) u116 116),(R u84 Z891 84)⟩,⟨Z1793,(R Z5446 u91 91),Z1793,Z1793⟩,⟨Z2669,(R (R Z6218 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),Z4235,Z7314,(R u7 Z337 7)⟩,⟨(R u54 Z1092 54),(R Z4849 u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2013 71),Z5544,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z6755,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,(R Z4368 u91 91),(R (R Z7470 u44 44) u108 108),Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5249,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2239 u108 108),(R Z5657 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3382,Z6871,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4510,Z7634,(R u7 Z710 7)⟩,⟨Z1579,(R Z5352 u102 102),Z1579,Z1579⟩,⟨Z2463,Z5788,Z2463,Z2463⟩,⟨Z3610,Z7009,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3710,Z7059,(R u1 Z10 1)⟩,⟨Z758,Z4582,(R Z7691 u28 28),Z758⟩,⟨(R u65 Z1689 65),Z5380,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5827,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z194,(R Z3992 u91 91),Z7221,Z194⟩,⟨(R Z941 u20 20),Z4789,(R (R Z7793 u44 44) u108 108),(R Z941 u20 20)⟩,⟨Z1830,(R Z5474 u91 91),Z1830,Z1830⟩,⟨(R (R Z2848 u53 53) u56 56),Z6414,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4279,(R (R Z7379 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z4883,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5590 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6788,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4416,(R (R Z7518 u44 44) u108 108),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z5284,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),Z5696,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,Z6906,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7091 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4623,(R Z7733 u28 28),(R (R Z808 u78 78) u96 96)⟩,⟨Z1740,Z5406,Z1740,Z1740⟩,⟨(R Z2584 u58 58),Z5974,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4024,(R Z7263 u116 116),(R (R Z297 u78 78) u102 102)⟩,⟨(R u84 Z1017 84),(R Z4807 u91 91),(R (R Z7819 u44 44) u108 108),(R u84 Z1017 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5498 u91 91),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z6586 u44 44) u108 108),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z446 14),Z4311,(R Z7413 u28 28),(R u14 Z446 14)⟩,⟨Z1184,Z5206,Z1184,Z1184⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5611 u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3257,(R Z6839 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z597 u108 108),(R Z4440 u96 96),(R (R Z7563 u44 44) u108 108),(R Z597 u108 108)⟩,⟨Z1481,(R Z5315 u91 91),Z1481,Z1481⟩,⟨Z2415,(R Z5725 u102 102),Z2415,Z2415⟩,⟨Z3519,Z6939,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z7147,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4675,(R (R Z7752 u28 28) u116 116),(R u65 Z854 65)⟩,⟨Z1770,(R (R Z5431 u91 91) u96 96),Z1770,Z1770⟩,⟨Z2655,Z6102,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),(R Z4202 u96 96),(R (R Z7289 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u117 Z1064 117),(R Z4831 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1984 7),Z5525,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6715,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4341 u91 91),(R Z7450 u28 28),(R Z487 u78 78)⟩,⟨(R u57 Z1244 57),Z5229,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2212 u44 44),(R Z5636 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,Z6857,Z3337,Z3337⟩⟩,⟨⟨Z651,(R Z4470 u102 102),(R Z7603 u116 116),Z651⟩,⟨Z1555,Z5338,Z1555,Z1555⟩,⟨Z2440,Z5760,Z2440,Z2440⟩,⟨Z3574,Z6986,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z7173,(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,(R Z4771 u96 96),(R (R Z7772 u44 44) u108 108),Z899⟩,⟨Z1799,(R Z5453 u91 91),Z1799,Z1799⟩,⟨(R (R Z2691 u20 20) u56 56),Z6242,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4256 u91 91),(R (R Z7328 u44 44) u108 108),(R u7 Z341 7)⟩,⟨Z1107,(R Z4857 u102 102),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z5553,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6759,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z520,(R Z4377 u102 102),(R (R Z7475 u44 44) u108 108),Z520⟩,⟨Z1322,Z5257,Z1322,Z1322⟩,⟨Z2308,Z5665,Z2308,Z2308⟩,⟨Z3388,Z6875,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4523 u102 102),(R Z7646 u28 28),(R u7 Z719 7)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5357,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5795,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3615,(R (R Z7018 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,Z7063,(R u1 Z16 1)⟩,⟨(R u14 Z771 14),Z4590,(R (R Z7701 u44 44) u108 108),(R u14 Z771 14)⟩,⟨(R u65 Z1698 65),Z5384,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z5838,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3999 u96 96),Z7242,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),Z4793,Z7800,(R u84 Z947 84)⟩,⟨(R Z1839 u44 44),(R Z5480 u91 91),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6450,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4286,Z7385,(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z4889,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R Z5597 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),Z6800,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z575,Z4420,Z7533,Z575⟩,⟨Z1436,Z5291,Z1436,Z1436⟩,⟨(R u126 Z2386 126),Z5707,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z6920,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R (R Z7114 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4644,(R Z7738 u28 28),(R u1 Z814 1)⟩,⟨Z1753,Z5417,Z1753,Z1753⟩,⟨(R Z2611 u118 118),Z5998,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z4028,Z7272,(R u7 Z304 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4813 u96 96),(R (R Z7829 u44 44) u108 108),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1914 117),(R Z5509 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2939 57),Z6610,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4316 u91 91),Z7428,(R u14 Z453 14)⟩,⟨(R Z1206 u56 56),(R (R Z5211 u91 91) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2171,(R Z5617 u96 96),Z2171,Z2171⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6843 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4446 u96 96),(R (R Z7584 u44 44) u108 108),(R u14 Z603 14)⟩,⟨Z1490,(R Z5319 u91 91),Z1490,Z1490⟩,⟨Z2424,(R Z5732 u102 102),Z2424,Z2424⟩,⟨Z3545,Z6943,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,Z7152,(R u65 Z66 65)⟩,⟨Z869,Z4688,(R Z7756 u28 28),Z869⟩,⟨Z1777,(R (R Z5435 u91 91) u96 96),Z1777,Z1777⟩,⟨Z2659,Z6134,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),(R Z4211 u102 102),Z7298,(R u71 Z329 71)⟩,⟨Z1077,(R Z4837 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5532 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6727 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4347 u91 91),(R Z7459 u116 116),(R Z491 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z5236 u96 96) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,(R Z5642 u96 96),Z2230,Z2230⟩,⟨Z3352,(R Z6861 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z663 14),Z4480,Z7612,(R u14 Z663 14)⟩,⟨Z1559,(R Z5342 u96 96),Z1559,Z1559⟩,⟨Z2446,Z5768,Z2446,Z2446⟩,⟨Z3589,(R Z6995 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z156,Z3883,Z7185,Z156⟩,⟨(R u84 Z904 84),Z4775,(R (R Z7778 u44 44) u108 108),(R u84 Z904 84)⟩,⟨Z1813,(R (R Z5457 u91 91) u102 102),Z1813,Z1813⟩,⟨(R u117 Z2761 117),Z6294,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4263 u96 96),(R (R Z7349 u44 44) u108 108),(R u71 Z361 71)⟩,⟨Z1114,Z4861,Z1114,Z1114⟩,⟨Z2035,Z5566,Z2035,Z2035⟩,⟨(R u121 Z3045 121),Z6766,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4387,(R Z7481 u116 116),(R Z540 u91 91)⟩,⟨Z1331,(R Z5261 u102 102),Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u61 61),Z5673,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,(R (R Z6880 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R Z4531 u102 102),(R (R Z7656 u44 44) u108 108),(R u7 Z725 7)⟩,⟨(R Z1605 u91 91),(R Z5364 u102 102),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2495,Z5801,Z2495,Z2495⟩,⟨Z3620,(R Z7025 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7073,(R u65 Z20 65)⟩,⟨Z777,Z4599,Z7718,Z777⟩,⟨(R u65 Z1704 65),Z5392,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2561 54),Z5846,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4006 u102 102),(R Z7251 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R Z4799 u91 91),(R Z7806 u116 116),(R u84 Z999 84)⟩,⟨Z1848,(R Z5486 u91 91),Z1848,Z1848⟩,⟨(R u120 Z2860 120),(R (R Z6518 u44 44) u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4292,(R Z7390 u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z4897,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R (R Z5601 u96 96) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,Z6811,Z3211,Z3211⟩⟩,⟨⟨Z583,(R (R Z4427 u96 96) u102 102),Z7546,Z583⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨Z2403,(R Z5715 u102 102),Z2403,Z2403⟩,⟨Z3491,Z6925,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R Z7131 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4651,(R Z7743 u28 28),(R u1 Z827 1)⟩,⟨(R Z1760 u102 102),(R Z5421 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2620,Z6018,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z4044,(R (R Z7279 u44 44) u108 108),(R u7 Z316 7)⟩,⟨(R Z1046 u53 53),Z4820,(R (R Z7837 u44 44) u108 108),(R Z1046 u53 53)⟩,⟨Z1928,(R Z5513 u96 96),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R (R Z6638 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z460,(R Z4322 u91 91),Z7438,Z460⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5215 u91 91),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2186 u108 108),(R Z5624 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,Z6848,Z3319,Z3319⟩⟩,⟨⟨Z637,(R Z4452 u96 96),(R Z7591 u28 28),Z637⟩,⟨(R Z1498 u125 125),(R Z5325 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2431,(R Z5738 u102 102),Z2431,Z2431⟩,⟨Z3550,(R (R Z6955 u44 44) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R (R Z7159 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z884,Z4706,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z884⟩,⟨Z1788,(R (R Z5441 u91 91) u96 96),Z1788,Z1788⟩,⟨(R Z2663 u116 116),Z6178,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4229,Z7302,(R u71 Z333 71)⟩,⟨(R u54 Z1083 54),Z4842,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1997 7),(R Z5536 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6742,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z499,(R Z4364 u91 91),(R (R Z7464 u44 44) u108 108),Z499⟩,⟨(R u121 Z1280 121),(R Z5241 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z5653 u102 102),Z2235,Z2235⟩,⟨Z3359,(R Z6867 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4492,Z7620,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1565,(R Z5346 u96 96),Z1565,Z1565⟩,⟨Z2451,Z5777,Z2451,Z2451⟩,⟨Z3596,Z7002,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3939,Z7193,(R Z164 u20 20)⟩,⟨Z909,Z4779,Z7782,Z909⟩,⟨Z1817,(R (R Z5463 u91 91) u102 102),Z1817,Z1817⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6338,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4268,Z7363,(R u71 Z365 71)⟩,⟨(R Z1125 u118 118),Z4867,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2054 u56 56),Z5575,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3056 121),Z6774,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4395,(R Z7486 u116 116),(R Z545 u91 91)⟩,⟨Z1339,(R Z5267 u102 102),Z1339,Z1339⟩,⟨Z2325,Z5680,Z2325,Z2325⟩,⟨Z3434,(R Z6891 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z740 71),(R Z4546 u102 102),Z7673,(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5368 u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5809,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3647,(R (R Z7033 u44 44) u108 108),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7051 u116 116),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4562,(R (R (R Z7683 u44 44) u108 108) u116 116),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5375,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z5821,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u84 Z186 84),(R Z3989 u91 91),Z7209,(R u84 Z186 84)⟩,⟨Z935,(R Z4786 u96 96),(R (R Z7787 u44 44) u108 108),Z935⟩,⟨Z1824,(R Z5471 u91 91),Z1824,Z1824⟩,⟨Z2825,Z6378,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4275,Z7372,(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z4876,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2076 120),(R (R Z5587 u96 96) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6785,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4413,Z7506,Z557⟩,⟨(R Z1362 u28 28),Z5279,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2342 u125 125),Z5691,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,Z6896,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R (R Z7078 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4618,(R (R Z7727 u44 44) u108 108),(R (R Z805 u78 78) u96 96)⟩,⟨Z1726,Z5401,Z1726,Z1726⟩,⟨(R u54 Z2573 54),Z5868,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z285,Z4020,Z7259,Z285⟩,⟨(R u84 Z1008 84),(R Z4804 u91 91),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u84 Z1008 84)⟩,⟨(R Z1867 u116 116),(R Z5493 u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2866 117),(R Z6558 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z436,Z4308,Z7405,Z436⟩,⟨(R u71 Z1174 71),Z5199,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z5608 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6823,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4436 u96 96),(R (R Z7557 u44 44) u108 108),(R Z594 u108 108)⟩,⟨Z1475,Z5312,Z1475,Z1475⟩,⟨Z2411,(R Z5720 u102 102),Z2411,Z2411⟩,⟨Z3505,(R Z6936 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7141 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4668,(R Z7749 u28 28),(R u65 Z849 65)⟩,⟨Z1765,(R Z5426 u91 91),Z1765,Z1765⟩,⟨Z2634,Z6054,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z321 71),(R Z4195 u91 91),(R Z7285 u116 116),(R u71 Z321 71)⟩,⟨(R u117 Z1056 117),(R Z4828 u96 96),(R Z7846 u116 116),(R u117 Z1056 117)⟩,⟨(R u54 Z1943 54),(R Z5520 u96 96),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2953 121),(R (R Z6698 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z481,(R Z4335 u91 91),(R Z7447 u28 28),Z481⟩,⟨Z1235,Z5223,Z1235,Z1235⟩,⟨Z2204,(R Z5631 u96 96),Z2204,Z2204⟩,⟨Z3326,Z6853,Z3326,Z3326⟩⟩,⟨⟨(R Z647 u78 78),(R Z4467 u96 96),Z7598,(R Z647 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5332,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2437,(R Z5752 u102 102),Z2437,Z2437⟩,⟨Z3569,Z6976,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R (R Z7167 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),Z4768,Z7769,(R u84 Z892 84)⟩,⟨Z1794,(R Z5447 u91 91),Z1794,Z1794⟩,⟨Z2674,Z6222,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z338 7),Z4247,(R (R Z7316 u44 44) u108 108),(R u7 Z338 7)⟩,⟨(R u54 Z1095 54),(R Z4850 u102 102),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2016 71),Z5545,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6756,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R Z4371 u96 96),Z7471,Z515⟩,⟨(R (R Z1312 u28 28) u58 58),Z5251,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2240 u108 108),(R Z5658 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3384,(R Z6872 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4515 u102 102),Z7637,(R u7 Z713 7)⟩,⟨Z1594,Z5353,Z1594,Z1594⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5790,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3611,Z7010,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,Z7060,(R u1 Z13 1)⟩,⟨(R u14 Z759 14),Z4584,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u14 Z759 14)⟩,⟨(R u65 Z1692 65),Z5381,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5830,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3994,(R (R Z7223 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z4790,(R Z7794 u116 116),(R Z942 u20 20)⟩,⟨Z1831,(R Z5475 u91 91),Z1831,Z1831⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z6434 u44 44) u108 108),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4283,(R Z7381 u116 116),(R u1 Z396 1)⟩,⟨(R u7 Z1141 7),Z4884,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5591 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6789 u44 44) u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4417,(R Z7524 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),Z5285,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2347 u125 125),Z5697,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,Z7101,(R u65 Z30 65)⟩,⟨(R Z809 u96 96),Z4627,(R Z7734 u28 28),(R Z809 u96 96)⟩,⟨Z1741,Z5407,Z1741,Z1741⟩,⟨Z2596,Z5978,Z2596,Z2596⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4025,Z7267,(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4808 u91 91),(R (R Z7823 u44 44) u108 108),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,(R Z5501 u91 91),Z1871,Z1871⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6590,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u14 Z447 14),Z4312,Z7414,(R u14 Z447 14)⟩,⟨Z1196,(R Z5208 u91 91),Z1196,Z1196⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5612 u96 96),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6840 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4441 u96 96),Z7569,(R Z598 u108 108)⟩,⟨Z1484,(R (R Z5316 u91 91) u102 102),Z1484,Z1484⟩,⟨Z2418,(R Z5726 u102 102),Z2418,Z2418⟩,⟨Z3521,Z6940,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R (R Z7148 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4685,(R Z7753 u28 28),(R u65 Z856 65)⟩,⟨Z1771,(R (R (R Z5432 u91 91) u96 96) u102 102),Z1771,Z1771⟩,⟨Z2656,Z6114,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z4206,Z7293,(R u71 Z326 71)⟩,⟨(R u117 Z1067 117),(R Z4832 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),Z5526,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6716,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4342 u91 91),Z7454,(R Z488 u78 78)⟩,⟨(R u57 Z1245 57),Z5233,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2213 u44 44),(R Z5637 u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3339,Z6858,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z653 14),Z4474,Z7604,(R u14 Z653 14)⟩,⟨Z1556,Z5339,Z1556,Z1556⟩,⟨Z2441,Z5762,Z2441,Z2441⟩,⟨Z3575,(R (R Z6988 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,Z7179,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),Z4772,(R Z7774 u116 116),(R u84 Z901 84)⟩,⟨Z1802,(R (R Z5454 u91 91) u102 102),Z1802,Z1802⟩,⟨(R (R Z2692 u20 20) u56 56),Z6258,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4259,Z7337,(R u7 Z342 7)⟩,⟨Z1108,(R Z4858 u102 102),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5558,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R (R Z6760 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z523,(R Z4379 u102 102),(R Z7477 u116 116),Z523⟩,⟨Z1325,(R Z5258 u102 102),Z1325,Z1325⟩,⟨Z2310,Z5666,Z2310,Z2310⟩,⟨Z3422,(R Z6876 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4526 u102 102),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 Z720 7)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5361,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5796,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3616,(R Z7020 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R (R Z7064 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u14 Z772 14),Z4594,(R (R Z7708 u44 44) u108 108),(R u14 Z772 14)⟩,⟨(R u65 Z1700 65),Z5389,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5841,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4000 u96 96),(R (R Z7244 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u91 91),Z4794,Z7802,(R Z969 u91 91)⟩,⟨(R Z1843 u44 44),(R Z5481 u91 91),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2856 120),Z6470,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4289,(R Z7386 u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z4892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R (R Z5598 u96 96) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3206 126),(R (R Z6802 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z577,(R Z4422 u96 96),(R (R Z7535 u44 44) u108 108),Z577⟩,⟨(R u84 Z1440 84),Z5292,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5710 u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3471,(R Z6922 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7122,(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z4646,(R (R Z7739 u28 28) u116 116),(R u1 Z817 1)⟩,⟨Z1754,(R (R Z5418 u91 91) u96 96),Z1754,Z1754⟩,⟨(R (R Z2612 u116 116) u118 118),Z6006,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z4030,(R (R Z7274 u44 44) u108 108),(R u7 Z305 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4814,(R Z7830 u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1919 u102 102),(R (R Z5510 u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2940 57),(R (R Z6614 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,(R (R Z4318 u91 91) u96 96),(R (R Z7430 u44 44) u108 108),Z456⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5212 u91 91),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2180,(R Z5618 u96 96),Z2180,Z2180⟩,⟨(R Z3263 u125 125),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4447 u96 96),(R Z7586 u116 116),(R u14 Z605 14)⟩,⟨(R Z1495 u125 125),(R Z5320 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2426,(R Z5733 u102 102),Z2426,Z2426⟩,⟨Z3546,Z6950,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R (R Z7154 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z873,Z4692,(R (R (R Z7759 u28 28) u44 44) u108 108),Z873⟩,⟨Z1779,(R (R Z5436 u91 91) u96 96),Z1779,Z1779⟩,⟨(R Z2660 u116 116),Z6138,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4212 u102 102),Z7299,(R u71 Z330 71)⟩,⟨Z1079,(R Z4838 u102 102),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5533 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6732,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4348 u91 91),Z7460,(R Z492 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5237 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,(R Z5645 u96 96),Z2232,Z2232⟩,⟨Z3353,Z6863,Z3353,Z3353⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4482,(R (R Z7614 u44 44) u108 108),(R (R u14 Z673 14) u30 30)⟩,⟨Z1560,(R Z5343 u96 96),Z1560,Z1560⟩,⟨Z2448,Z5772,Z2448,Z2448⟩,⟨Z3591,(R Z6996 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3885,(R Z7186 u116 116),Z159⟩,⟨(R u84 Z905 84),Z4776,Z7779,(R u84 Z905 84)⟩,⟨Z1814,(R (R Z5458 u91 91) u102 102),Z1814,Z1814⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6298,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4264 u96 96),(R Z7353 u28 28),(R u71 Z362 71)⟩,⟨Z1116,Z4862,Z1116,Z1116⟩,⟨Z2041,Z5567,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z6770,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z541,Z4391,(R (R Z7483 u44 44) u108 108),Z541⟩,⟨Z1336,(R Z5262 u102 102),Z1336,Z1336⟩,⟨(R (R Z2320 u46 46) u61 61),Z5674,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,(R Z6881 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R Z4532 u102 102),Z7661,(R u71 Z733 71)⟩,⟨Z1614,(R Z5365 u102 102),Z1614,Z1614⟩,⟨(R (R Z2501 u108 108) u128 128),Z5802,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3635,(R (R Z7027 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7074,(R u65 Z21 65)⟩,⟨Z778,Z4602,(R (R Z7719 u44 44) u108 108),Z778⟩,⟨Z1706,Z5395,Z1706,Z1706⟩,⟨(R u54 Z2566 54),Z5852,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z247,(R Z4007 u102 102),(R (R (R Z7253 u28 28) u44 44) u108 108),Z247⟩,⟨(R u84 Z1001 84),(R (R Z4800 u91 91) u96 96),(R (R Z7808 u44 44) u108 108),(R u84 Z1001 84)⟩,⟨Z1851,(R Z5487 u91 91),Z1851,Z1851⟩,⟨(R u117 Z2862 117),Z6522,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4294,(R (R Z7392 u44 44) u108 108),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z4903,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R (R Z5602 u96 96) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3230,(R (R Z6814 u44 44) u108 108),Z3230,Z3230⟩⟩,⟨⟨Z584,(R Z4430 u96 96),(R (R Z7548 u44 44) u108 108),Z584⟩,⟨(R (R Z1469 u30 30) u61 61),Z5301,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2404,(R Z5716 u102 102),Z2404,Z2404⟩,⟨Z3498,Z6926,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R (R (R Z7133 u28 28) u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4654,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u65 Z840 65)⟩,⟨(R Z1761 u102 102),(R Z5422 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2623,(R Z6022 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z4046,Z7280,(R u7 Z317 7)⟩,⟨(R Z1047 u53 53),Z4824,(R (R (R Z7838 u44 44) u108 108) u116 116),(R Z1047 u53 53)⟩,⟨Z1931,(R Z5514 u96 96),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6658 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z469,(R (R Z4326 u91 91) u102 102),(R (R Z7440 u44 44) u108 108),Z469⟩,⟨(R u84 Z1220 84),(R Z5216 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,(R Z5625 u96 96),Z2187,Z2187⟩,⟨Z3321,Z6849,Z3321,Z3321⟩⟩,⟨⟨Z638,(R Z4462 u96 96),(R (R (R Z7593 u28 28) u44 44) u108 108),Z638⟩,⟨(R Z1499 u125 125),(R Z5326 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2432,(R Z5741 u102 102),Z2432,Z2432⟩,⟨Z3563,Z6962,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7160,(R u65 Z71 65)⟩,⟨(R Z885 u20 20),Z4708,(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z885 u20 20)⟩,⟨Z1789,(R (R Z5442 u91 91) u96 96),Z1789,Z1789⟩,⟨(R Z2664 u116 116),Z6182,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z334,Z4231,(R (R Z7303 u44 44) u108 108),Z334⟩,⟨(R u54 Z1086 54),Z4843,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2007 71),(R Z5537 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R (R Z6744 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z500,(R Z4365 u91 91),(R Z7466 u116 116),Z500⟩,⟨(R Z1282 u91 91),(R Z5245 u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u108 108),(R Z5654 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3372,Z6868,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4494,(R (R Z7627 u44 44) u108 108),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1566,(R Z5347 u96 96),Z1566,Z1566⟩,⟨Z2452,Z5778,Z2452,Z2452⟩,⟨Z3606,Z7003,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3967,Z7196,(R Z165 u20 20)⟩,⟨Z910,Z4782,(R (R Z7783 u44 44) u108 108),Z910⟩,⟨Z1818,(R Z5464 u91 91),Z1818,Z1818⟩,⟨(R (R u117 Z2771 117) u125 125),Z6350,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4270 u102 102),Z7364,(R u71 Z366 71)⟩,⟨(R Z1126 u118 118),Z4868,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2062 120),Z5576,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3058 121),(R (R Z6775 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4396,(R Z7491 u28 28),Z546⟩,⟨Z1340,Z5270,Z1340,Z1340⟩,⟨Z2330,Z5681,Z2330,Z2330⟩,⟨Z3437,Z6892,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),(R Z4547 u102 102),(R (R Z7674 u44 44) u108 108),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5371 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5810,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3649,(R Z7043 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,Z7055,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4567,(R (R Z7684 u44 44) u108 108),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5376,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z5822,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3990 u91 91),(R (R Z7211 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R Z938 u20 20),Z4787,(R (R Z7791 u44 44) u108 108),(R Z938 u20 20)⟩,⟨Z1825,(R Z5472 u91 91),Z1825,Z1825⟩,⟨Z2842,(R (R Z6386 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z387,Z4276,(R Z7375 u116 116),Z387⟩,⟨(R u7 Z1135 7),Z4877,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u102 102),(R Z5588 u96 96),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6786,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4414,(R (R Z7508 u44 44) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),Z5280,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),Z5692,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,(R (R Z6897 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R Z7080 u116 116),(R u65 Z27 65)⟩,⟨(R Z806 u78 78),Z4619,(R (R (R Z7728 u44 44) u108 108) u116 116),(R Z806 u78 78)⟩,⟨Z1729,Z5402,Z1729,Z1729⟩,⟨Z2576,Z5962,Z2576,Z2576⟩⟩,⟨⟨(R Z294 u78 78),Z4022,(R (R Z7261 u44 44) u108 108),(R Z294 u78 78)⟩,⟨(R u84 Z1010 84),(R Z4805 u91 91),(R (R Z7814 u44 44) u108 108),(R u84 Z1010 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5494 u91 91),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2914 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z440,Z4309,(R (R Z7407 u44 44) u108 108),Z440⟩,⟨(R u71 Z1175 71),Z5201,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,(R Z5609 u96 96),Z2131,Z2131⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6825 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4438 u96 96),(R (R Z7561 u44 44) u108 108),(R Z595 u108 108)⟩,⟨Z1476,(R Z5313 u91 91),Z1476,Z1476⟩,⟨Z2412,(R Z5723 u102 102),Z2412,Z2412⟩,⟨Z3506,Z6937,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,Z7145,(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z4670,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u65 Z851 65)⟩,⟨Z1767,(R Z5429 u91 91),Z1767,Z1767⟩,⟨Z2637,Z6058,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z322 71),(R Z4196 u91 91),(R (R Z7287 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u117 Z1058 117),(R Z4829 u96 96),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u117 Z1058 117)⟩,⟨Z1977,(R Z5521 u102 102),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6702 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z482,(R Z4339 u91 91),(R Z7448 u28 28),Z482⟩,⟨(R u57 Z1239 57),(R Z5224 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z5632 u96 96),Z2207,Z2207⟩,⟨Z3333,(R Z6854 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z649 u78 78),(R Z4468 u96 96),Z7599,(R Z649 u78 78)⟩,⟨Z1553,Z5333,Z1553,Z1553⟩,⟨Z2438,Z5753,Z2438,Z2438⟩,⟨Z3570,(R (R Z6978 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R (R (R Z7168 u44 44) u108 108) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),(R Z4769 u91 91),Z7770,(R u84 Z894 84)⟩,⟨Z1796,(R Z5448 u91 91),Z1796,Z1796⟩,⟨Z2680,(R Z6226 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z339 7),Z4248,Z7323,(R u7 Z339 7)⟩,⟨Z1103,(R Z4852 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5549,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6757,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z518,(R Z4372 u96 96),(R Z7472 u116 116),Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5252,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R Z5661 u102 102),Z2241,Z2241⟩,⟨Z3385,Z6873,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4518 u102 102),(R (R Z7639 u44 44) u108 108),(R u7 Z714 7)⟩,⟨Z1595,Z5354,Z1595,Z1595⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5791,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3613,(R (R Z7012 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,Z7061,(R u1 Z14 1)⟩,⟨(R u14 Z761 14),Z4586,(R Z7694 u28 28),(R u14 Z761 14)⟩,⟨(R u65 Z1694 65),Z5382,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5831,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3996,Z7232,(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4791,(R Z7796 u116 116),Z943⟩,⟨Z1834,(R Z5476 u91 91),Z1834,Z1834⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6438,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4284,Z7383,(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z4887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5592 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6790,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z573,Z4418,(R Z7525 u28 28),Z573⟩,⟨(R u84 Z1434 84),Z5286,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2377 126),Z5700,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R (R Z6913 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R (R Z7103 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4642,(R Z7735 u28 28),(R (R Z810 u78 78) u96 96)⟩,⟨Z1746,Z5410,Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5990 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z4026,(R (R Z7268 u44 44) u108 108),(R u7 Z302 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4811 u91 91),(R (R Z7827 u44 44) u108 108),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 Z1909 117),(R Z5502 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6594 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z450,(R Z4314 u91 91),Z7417,Z450⟩,⟨(R Z1203 u20 20),(R (R Z5209 u91 91) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5615 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6841 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4442 u96 96),Z7572,Z599⟩,⟨Z1485,(R Z5317 u91 91),Z1485,Z1485⟩,⟨Z2420,(R Z5730 u102 102),Z2420,Z2420⟩,⟨Z3522,Z6941,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,Z7149,(R u65 Z64 65)⟩,⟨Z859,Z4686,(R Z7754 u28 28),Z859⟩,⟨Z1773,(R (R Z5433 u91 91) u96 96),Z1773,Z1773⟩,⟨Z2657,Z6126,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),(R Z4209 u102 102),Z7294,(R u71 Z327 71)⟩,⟨Z1070,(R Z4833 u96 96),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z5530,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6722,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4343 u91 91),Z7455,(R Z489 u78 78)⟩,⟨(R u57 Z1248 57),Z5234,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z5638 u96 96),Z2215,Z2215⟩,⟨Z3341,(R (R Z6859 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z654 14),Z4476,Z7605,(R u14 Z654 14)⟩,⟨Z1557,(R Z5340 u96 96),Z1557,Z1557⟩,⟨Z2443,Z5766,Z2443,Z2443⟩,⟨Z3577,(R Z6992 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,Z7182,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),(R Z4773 u102 102),Z7776,(R u84 Z902 84)⟩,⟨Z1805,(R (R Z5455 u91 91) u102 102),Z1805,Z1805⟩,⟨(R u117 Z2757 117),Z6270,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4260,(R (R Z7339 u44 44) u108 108),(R u7 Z343 7)⟩,⟨Z1110,Z4859,Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z5560,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6762 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z526,Z4383,Z7478,Z526⟩,⟨Z1326,(R Z5259 u102 102),Z1326,Z1326⟩,⟨(R (R Z2316 u46 46) u61 61),Z5670,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,(R (R Z6878 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R Z4527 u102 102),(R Z7649 u28 28),(R u7 Z722 7)⟩,⟨(R Z1603 u96 96),Z5362,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2482,Z5797,Z2482,Z2482⟩,⟨Z3618,Z7022,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7069,(R u1 Z18 1)⟩,⟨(R u14 Z774 14),Z4595,Z7712,(R u14 Z774 14)⟩,⟨(R u65 Z1701 65),Z5390,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5842,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4002,(R Z7248 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z4797,Z7803,(R u84 Z997 84)⟩,⟨(R Z1844 u44 44),(R Z5482 u91 91),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2857 120),(R (R Z6478 u44 44) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,Z7387,(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z4893,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R (R Z5599 u96 96) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),Z6806,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z578,(R Z4424 u96 96),Z7539,Z578⟩,⟨(R (R Z1443 u91 91) u96 96),Z5296,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2401,(R Z5711 u102 102),Z2401,Z2401⟩,⟨Z3472,Z6923,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7124 u44 44) u108 108),Z35⟩,⟨(R u1 Z823 1),Z4647,(R Z7741 u28 28),(R u1 Z823 1)⟩,⟨Z1758,(R Z5419 u91 91),Z1758,Z1758⟩,⟨Z2613,Z6010,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z4032,(R Z7276 u116 116),(R u7 Z306 7)⟩,⟨Z1023,(R Z4815 u102 102),(R (R Z7833 u44 44) u108 108),Z1023⟩,⟨Z1925,(R Z5511 u96 96),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6618,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z457 14),(R (R Z4319 u91 91) u96 96),(R Z7434 u28 28),(R u14 Z457 14)⟩,⟨(R u84 Z1209 84),(R Z5213 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2183 u108 108),(R Z5619 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,(R Z6845 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z609 14),(R Z4448 u96 96),(R Z7588 u28 28),(R u14 Z609 14)⟩,⟨(R Z1496 u125 125),(R Z5321 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2428,(R Z5736 u102 102),Z2428,Z2428⟩,⟨Z3547,Z6951,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7156 u116 116),(R u65 Z68 65)⟩,⟨Z881,Z4702,(R (R Z7761 u28 28) u116 116),Z881⟩,⟨Z1782,(R (R Z5437 u91 91) u96 96),Z1782,Z1782⟩,⟨(R Z2661 u116 116),(R (R Z6154 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4218,Z7300,(R u71 Z331 71)⟩,⟨(R u54 Z1080 54),Z4839,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1995 7),(R Z5534 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6733,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R Z4352 u91 91),Z7461,Z493⟩,⟨(R u121 Z1271 121),(R Z5239 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R Z5646 u96 96),Z2233,Z2233⟩,⟨Z3355,Z6864,Z3355,Z3355⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4486,Z7618,(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1562,(R Z5344 u96 96),Z1562,Z1562⟩,⟨Z2449,Z5773,Z2449,Z2449⟩,⟨Z3593,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,Z7191,(R Z162 u20 20)⟩,⟨(R u84 Z906 84),Z4777,(R Z7780 u116 116),(R u84 Z906 84)⟩,⟨Z1815,(R (R Z5459 u91 91) u102 102),Z1815,Z1815⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6314,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4266,(R Z7356 u28 28),(R u71 Z363 71)⟩,⟨Z1119,Z4863,Z1119,Z1119⟩,⟨Z2048,Z5570,Z2048,Z2048⟩,⟨(R u121 Z3047 121),Z6771,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4392,(R (R (R Z7484 u44 44) u108 108) u116 116),(R Z543 u91 91)⟩,⟨Z1337,(R Z5263 u102 102),Z1337,Z1337⟩,⟨(R Z2321 u61 61),Z5675,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R Z6883 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),(R Z4535 u102 102),Z7667,(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5366 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5805,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3642,(R (R Z7031 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7075,(R u65 Z22 65)⟩,⟨Z783,Z4614,Z7720,Z783⟩,⟨Z1712,Z5396,Z1712,Z1712⟩,⟨(R u54 Z2567 54),Z5855,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u14 Z261 14),Z4010,(R Z7254 u28 28),(R u14 Z261 14)⟩,⟨(R u84 Z1002 84),(R Z4801 u91 91),Z7809,(R u84 Z1002 84)⟩,⟨Z1857,(R Z5488 u91 91),Z1857,Z1857⟩,⟨(R u117 Z2863 117),(R Z6534 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4296,(R (R (R Z7393 u44 44) u108 108) u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5193 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R (R Z5603 u96 96) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R Z6816 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z586,(R Z4431 u96 96),Z7549,Z586⟩,⟨(R (R Z1470 u30 30) u61 61),Z5302,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2405,(R Z5717 u102 102),Z2405,Z2405⟩,⟨Z3500,Z6927,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R Z7134 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z4665,(R Z7745 u28 28),(R u65 Z843 65)⟩,⟨Z1762,(R Z5423 u91 91),Z1762,Z1762⟩,⟨Z2626,Z6038,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z318 71),Z4047,(R Z7281 u116 116),(R u71 Z318 71)⟩,⟨(R Z1049 u53 53),Z4825,(R (R Z7839 u44 44) u108 108),(R Z1049 u53 53)⟩,⟨(R u54 Z1934 54),(R Z5515 u96 96),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2949 121),(R (R Z6674 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z470,(R (R Z4327 u91 91) u102 102),(R Z7444 u28 28),Z470⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5220 u91 91),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2188 u108 108),(R Z5626 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3322,Z6850,Z3322,Z3322⟩⟩,⟨⟨Z641,(R Z4463 u96 96),(R Z7594 u28 28),Z641⟩,⟨(R u126 Z1533 126),(R Z5327 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2433,(R Z5742 u102 102),Z2433,Z2433⟩,⟨Z3564,Z6965,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7161 u116 116),Z88⟩,⟨(R Z887 u20 20),Z4730,(R (R Z7766 u28 28) u116 116),(R Z887 u20 20)⟩,⟨Z1790,(R (R Z5443 u91 91) u102 102),Z1790,Z1790⟩,⟨Z2665,Z6202,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z4232,(R Z7305 u116 116),(R u7 Z335 7)⟩,⟨Z1088,Z4847,Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5540 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),(R Z6746 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,(R Z4366 u91 91),Z7468,Z503⟩,⟨Z1288,(R Z5246 u96 96),Z1288,Z1288⟩,⟨(R Z2237 u108 108),(R Z5655 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3373,Z6869,Z3373,Z3373⟩⟩,⟨⟨Z705,Z4506,(R (R (R Z7628 u44 44) u108 108) u116 116),Z705⟩,⟨Z1574,(R Z5350 u96 96),Z1574,Z1574⟩,⟨Z2453,Z5781,Z2453,Z2453⟩,⟨Z3608,(R (R Z7005 u44 44) u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3983,(R (R Z7198 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z915,Z4783,Z7784,Z915⟩,⟨Z1819,(R Z5465 u91 91),Z1819,Z1819⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6354,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4271 u102 102),(R (R Z7366 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R Z1127 u118 118),Z4869,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2064 120),Z5579,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3069 u91 91),(R Z6777 u116 116),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z547,Z4399,Z7492,Z547⟩,⟨Z1355,Z5271,Z1355,Z1355⟩,⟨Z2332,Z5685,Z2332,Z2332⟩,⟨Z3439,Z6893,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),(R Z4548 u102 102),(R Z7676 u116 116),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5372 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5816,Z2507,Z2507⟩,⟨Z3651,Z7045,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7058 u28 28),(R u1 Z7 1)⟩,⟨Z754,Z4570,(R Z7688 u28 28),Z754⟩,⟨(R u1 Z1674 1),Z5377,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5826,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z189,(R Z3991 u91 91),Z7218,Z189⟩,⟨(R Z940 u20 20),(R Z4788 u102 102),(R (R (R Z7792 u44 44) u108 108) u116 116),(R Z940 u20 20)⟩,⟨Z1828,(R Z5473 u91 91),Z1828,Z1828⟩,⟨Z2843,Z6390,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),Z4278,Z7377,(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z4882,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5589 u96 96),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6787,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4415,Z7513,(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),Z5283,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),Z5693,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,Z6902,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7089,(R u65 Z28 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4622,(R (R Z7729 u44 44) u108 108),(R (R Z807 u78 78) u96 96)⟩,⟨Z1733,Z5403,Z1733,Z1733⟩,⟨(R u54 Z2579 54),Z5966,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4023,Z7262,(R (R Z295 u78 78) u102 102)⟩,⟨(R u84 Z1013 84),(R Z4806 u91 91),(R Z7815 u116 116),(R u84 Z1013 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5497 u91 91),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6574,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z441 14),Z4310,Z7408,(R u14 Z441 14)⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨Z2136,(R Z5610 u96 96),Z2136,Z2136⟩,⟨Z3255,(R (R Z6835 u44 44) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R Z596 u108 108),(R Z4439 u96 96),(R (R (R Z7562 u44 44) u108 108) u116 116),(R Z596 u108 108)⟩,⟨Z1478,(R (R Z5314 u91 91) u96 96),Z1478,Z1478⟩,⟨Z2413,(R Z5724 u102 102),Z2413,Z2413⟩,⟨Z3517,Z6938,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z61,Z3823,Z7146,Z61⟩,⟨(R u65 Z853 65),Z4671,(R Z7751 u28 28),(R u65 Z853 65)⟩,⟨Z1768,(R Z5430 u91 91),Z1768,Z1768⟩,⟨Z2651,(R (R Z6086 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),Z4199,(R (R (R Z7288 u44 44) u108 108) u116 116),(R u71 Z324 71)⟩,⟨(R u117 Z1062 117),(R Z4830 u96 96),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u117 Z1062 117)⟩,⟨(R u7 Z1981 7),Z5523,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,(R Z4340 u91 91),(R (R (R Z7449 u28 28) u44 44) u108 108),Z486⟩,⟨(R u57 Z1242 57),Z5228,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u44 44),(R Z5633 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3334,Z6856,Z3334,Z3334⟩⟩,⟨⟨(R Z650 u78 78),(R Z4469 u102 102),(R (R Z7601 u44 44) u108 108),(R Z650 u78 78)⟩,⟨Z1554,Z5334,Z1554,Z1554⟩,⟨Z2439,Z5759,Z2439,Z2439⟩,⟨Z3572,Z6983,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R (R Z7169 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4770,Z7771,Z897⟩,⟨Z1797,(R Z5452 u91 91),Z1797,Z1797⟩,⟨(R (R Z2689 u20 20) u56 56),Z6234,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4255 u91 91),Z7326,(R u7 Z340 7)⟩,⟨Z1104,(R Z4853 u102 102),Z1104,Z1104⟩,⟨(R u71 Z2019 71),Z5550,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6758,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,Z4374,Z7474,Z519⟩,⟨Z1320,Z5256,Z1320,Z1320⟩,⟨Z2295,(R Z5662 u102 102),Z2295,Z2295⟩,⟨Z3386,(R (R Z6874 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4519 u102 102),(R Z7643 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5356,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5794,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3614,Z7016,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7062,(R u1 Z15 1)⟩,⟨(R u14 Z770 14),Z4587,Z7699,(R u14 Z770 14)⟩,⟨(R u65 Z1695 65),Z5383,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z5837,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3998 u96 96),(R (R Z7234 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),Z4792,(R (R Z7799 u44 44) u108 108),(R u84 Z944 84)⟩,⟨Z1837,(R Z5479 u91 91),Z1837,Z1837⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6442 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4285,(R (R Z7384 u44 44) u108 108),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z4888,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),(R Z5596 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6791 u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z574,Z4419,(R (R (R Z7527 u28 28) u44 44) u108 108),Z574⟩,⟨(R u84 Z1435 84),Z5290,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2380 126),Z5701,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z6919,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7112,(R u65 Z32 65)⟩,⟨Z811,Z4643,(R (R (R Z7737 u28 28) u44 44) u108 108),Z811⟩,⟨Z1752,Z5411,Z1752,Z1752⟩,⟨(R (R Z2608 u116 116) u118 118),Z5994,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z303 7),Z4027,(R Z7270 u116 116),(R u7 Z303 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4812 u91 91),(R (R (R Z7828 u44 44) u108 108) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u117 Z1911 117),(R Z5508 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6602,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4315 u91 91),(R (R Z7419 u44 44) u108 108),(R u14 Z452 14)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5210 u91 91),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5616 u96 96),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6842 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4443 u96 96),Z7582,(R u14 Z602 14)⟩,⟨Z1487,(R Z5318 u91 91),Z1487,Z1487⟩,⟨Z2423,(R Z5731 u102 102),Z2423,Z2423⟩,⟨Z3524,(R (R Z6942 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R Z7150 u116 116),(R u65 Z65 65)⟩,⟨Z864,Z4687,(R (R (R Z7755 u28 28) u44 44) u108 108),Z864⟩,⟨Z1776,(R (R Z5434 u91 91) u96 96),Z1776,Z1776⟩,⟨Z2658,(R Z6130 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),(R Z4210 u102 102),(R Z7297 u28 28),(R u71 Z328 71)⟩,⟨Z1076,(R Z4836 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5531,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z490,(R Z4346 u91 91),(R (R Z7457 u44 44) u108 108),Z490⟩,⟨(R u57 Z1250 57),(R Z5235 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,(R Z5641 u96 96),Z2226,Z2226⟩,⟨Z3351,Z6860,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z657 14),Z4478,Z7609,(R u14 Z657 14)⟩,⟨Z1558,(R (R Z5341 u96 96) u102 102),Z1558,Z1558⟩,⟨Z2444,Z5767,Z2444,Z2444⟩,⟨Z3579,(R Z6993 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R Z7184 u44 44) u108 108),Z141⟩,⟨(R u84 Z903 84),Z4774,Z7777,(R u84 Z903 84)⟩,⟨Z1808,(R (R Z5456 u91 91) u102 102),Z1808,Z1808⟩,⟨(R u117 Z2758 117),Z6282,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4262 u96 96),Z7347,(R u7 Z344 7)⟩,⟨Z1113,Z4860,Z1113,Z1113⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6764,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z532,Z4386,(R (R Z7479 u44 44) u108 108),Z532⟩,⟨Z1328,(R Z5260 u102 102),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u61 61),Z5672,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,(R (R (R Z6879 u44 44) u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4530 u102 102),Z7654,(R u7 Z723 7)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5363 u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2489,Z5800,Z2489,Z2489⟩,⟨Z3619,(R (R Z7023 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z7072 u28 28),(R u65 Z19 65)⟩,⟨Z776,Z4598,(R (R Z7714 u44 44) u108 108),Z776⟩,⟨(R u65 Z1703 65),Z5391,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z5845,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4004,(R Z7250 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),Z4798,(R (R Z7804 u44 44) u108 108),(R u84 Z998 84)⟩,⟨Z1845,(R Z5483 u91 91),Z1845,Z1845⟩,⟨(R u120 Z2859 120),Z6498,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R (R Z7388 u44 44) u108 108),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z4896,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R (R Z5600 u96 96) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6809,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z580,(R (R Z4426 u96 96) u102 102),Z7540,Z580⟩,⟨Z1447,Z5297,Z1447,Z1447⟩,⟨Z2402,(R Z5712 u102 102),Z2402,Z2402⟩,⟨Z3489,Z6924,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7128 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4650,(R Z7742 u28 28),(R u1 Z825 1)⟩,⟨(R Z1759 u102 102),(R (R Z5420 u91 91) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2619,(R (R Z6014 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z4042,Z7278,(R u7 Z315 7)⟩,⟨Z1044,Z4816,(R Z7835 u116 116),Z1044⟩,⟨(R u54 Z1927 54),(R Z5512 u96 96),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2946 57),(R Z6622 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4320 u91 91) u96 96),Z7435,(R u14 Z459 14)⟩,⟨(R u120 Z1212 120),(R Z5214 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2185 u108 108),(R Z5623 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R (R Z6846 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z625,(R Z4450 u96 96),(R Z7590 u28 28),Z625⟩,⟨(R Z1497 u125 125),(R Z5322 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2430,(R Z5737 u102 102),Z2430,Z2430⟩,⟨Z3548,Z6953,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7158,(R u65 Z69 65)⟩,⟨Z882,Z4704,(R (R (R Z7763 u28 28) u44 44) u108 108),Z882⟩,⟨Z1787,(R (R Z5438 u91 91) u96 96),Z1787,Z1787⟩,⟨(R Z2662 u116 116),(R Z6162 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4226,Z7301,(R u71 Z332 71)⟩,⟨Z1082,Z4841,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5535 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z497,(R Z4362 u91 91),Z7462,Z497⟩,⟨(R u121 Z1279 121),(R Z5240 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R Z5652 u96 96),Z2234,Z2234⟩,⟨Z3357,(R (R Z6865 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4490,(R (R Z7619 u44 44) u108 108),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1564,(R Z5345 u96 96),Z1564,Z1564⟩,⟨Z2450,Z5774,Z2450,Z2450⟩,⟨Z3595,(R Z6998 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z163,Z3895,(R Z7192 u28 28),Z163⟩,⟨Z908,Z4778,Z7781,Z908⟩,⟨Z1816,(R (R Z5462 u91 91) u102 102),Z1816,Z1816⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6334 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4267,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u71 Z364 71)⟩,⟨(R Z1124 u118 118),Z4866,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2053 u56 56),Z5571,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3055 121),Z6773,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4393,(R (R Z7485 u44 44) u108 108),(R Z544 u91 91)⟩,⟨Z1338,(R Z5266 u102 102),Z1338,Z1338⟩,⟨Z2323,Z5679,Z2323,Z2323⟩,⟨Z3433,Z6888,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z739 71),(R Z4536 u102 102),(R (R Z7669 u44 44) u108 108),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5367 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u128 128),Z5806,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3645,(R (R (R Z7032 u44 44) u108 108) u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7076,(R u65 Z23 65)⟩,⟨Z791,Z4615,(R Z7721 u116 116),Z791⟩,⟨Z1723,Z5397,Z1723,Z1723⟩,⟨Z2570,Z5856,Z2570,Z2570⟩⟩,⟨⟨(R u14 Z267 14),Z4012,(R (R Z7255 u28 28) u116 116),(R u14 Z267 14)⟩,⟨(R u84 Z1004 84),(R (R Z4802 u91 91) u102 102),(R Z7810 u116 116),(R u84 Z1004 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5489 u91 91),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u117 Z2864 117),(R Z6538 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R (R Z7394 u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5197 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R (R Z5606 u96 96) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6817,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z589,(R Z4434 u96 96),(R (R Z7553 u44 44) u108 108),Z589⟩,⟨(R (R Z1471 u30 30) u61 61),Z5305,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,(R Z5718 u102 102),Z2407,Z2407⟩,⟨Z3501,(R (R Z6928 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,Z7137,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4666,(R (R Z7746 u28 28) u116 116),(R u65 Z845 65)⟩,⟨(R Z1763 u102 102),(R Z5424 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2629,Z6042,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z319 71),Z4048,Z7282,(R u71 Z319 71)⟩,⟨(R u117 Z1053 117),(R Z4826 u96 96),(R (R (R Z7844 u44 44) u108 108) u116 116),(R u117 Z1053 117)⟩,⟨Z1937,(R Z5516 u96 96),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R (R Z6690 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,(R Z4331 u91 91),(R Z7445 u28 28),Z476⟩,⟨(R u120 Z1224 120),(R Z5221 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2189,(R Z5627 u96 96),Z2189,Z2189⟩,⟨Z3323,Z6851,Z3323,Z3323⟩⟩,⟨⟨Z644,(R Z4464 u96 96),(R (R Z7595 u28 28) u116 116),Z644⟩,⟨(R u126 Z1535 126),(R Z5329 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2434,(R Z5745 u102 102),Z2434,Z2434⟩,⟨Z3566,(R (R Z6967 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,Z7162,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),Z4731,(R Z7767 u28 28),(R Z888 u20 20)⟩,⟨Z1791,(R Z5445 u91 91),Z1791,Z1791⟩,⟨Z2668,Z6206,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),Z4234,Z7313,(R u7 Z336 7)⟩,⟨(R u54 Z1089 54),Z4848,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2012 71),(R Z5541 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z512,(R Z4367 u91 91),Z7469,Z512⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5247 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R Z5656 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R (R Z6870 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),Z4508,(R (R Z7629 u44 44) u108 108),(R u7 Z707 7)⟩,⟨Z1577,(R Z5351 u96 96),Z1577,Z1577⟩,⟨Z2454,Z5782,Z2454,Z2454⟩,⟨Z3609,Z7006,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3986,(R Z7200 u116 116),(R u84 Z183 84)⟩,⟨Z917,(R Z4784 u91 91),(R Z7785 u116 116),Z917⟩,⟨Z1821,(R Z5466 u91 91),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6358,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4272 u102 102),Z7367,(R u71 Z368 71)⟩,⟨(R Z1128 u118 118),Z4870,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2073 120),Z5580,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3071,(R Z6783 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z548,Z4400,Z7495,Z548⟩,⟨Z1358,Z5275,Z1358,Z1358⟩,⟨Z2334,Z5686,Z2334,Z2334⟩,⟨Z3441,Z6894,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z4554,(R (R Z7678 u44 44) u108 108),(R u71 Z746 71)⟩,⟨Z1659,Z5373,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z5817,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7047,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37993 ok37993)
