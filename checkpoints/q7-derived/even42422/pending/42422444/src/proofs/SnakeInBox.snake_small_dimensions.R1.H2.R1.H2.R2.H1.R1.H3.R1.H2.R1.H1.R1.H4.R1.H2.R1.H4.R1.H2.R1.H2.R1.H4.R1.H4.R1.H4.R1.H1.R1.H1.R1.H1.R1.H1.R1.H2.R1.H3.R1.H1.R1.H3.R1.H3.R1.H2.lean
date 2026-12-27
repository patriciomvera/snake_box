import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s9821 : Store4 := (node (node (node (node (node (lf 155653) (lf 123159329751184) (lf 7305703369191469744150) (lf 155653)) (node (lf 1252047979033116695) (lf 598057) (lf 8781623065464292442182) (lf 1252047979033116695)) (node (lf 103915728511147) (lf 3195157) (lf 103915728511147) (lf 103915728511147)) (node (lf 69823350956091) (lf 9060401192) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 303109) (lf 104576584825608357357961242) (lf 7305649331493499338784) (lf 303109)) (node (lf 86322065875085) (lf 16040911055) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040583343) (lf 3473717) (lf 16040583343) (lf 16040583343)) (node (lf 141300197744817) (lf 589876) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 1663115) (lf 123160269275294) (lf 7674737338654227218470) (lf 1663115)) (node (lf 10625756967207516225552) (lf 16712130791) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12282388643) (lf 3449251) (lf 12282388643) (lf 12282388643)) (node (lf 113263053914246) (lf 1032264) (lf 113263053914246) (lf 113263053914246))) (node (node (lf 139277) (lf 1892579) (lf 8191327243009885143088) (lf 139277)) (node (lf 30239724216359) (lf 14093884496544902398014) (lf 30239724216359) (lf 30239724216359)) (node (lf 16644571321) (lf 1105960) (lf 16644571321) (lf 16644571321)) (node (lf 114912724082829) (lf 828744804740546580) (lf 114912724082829) (lf 114912724082829)))) (node (node (node (lf 1106053) (lf 14497235140) (lf 7674737329858134196246) (lf 1106053)) (node (lf 102814874558611) (lf 129757540335786) (lf 102814874558611) (lf 102814874558611)) (node (lf 97318390243469) (lf 3293463) (lf 97318390243469) (lf 97318390243469)) (node (lf 106115691405487) (lf 1117015861950873696) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 13221798021) (lf 122060489179290) (lf 891813892027105312) (lf 13221798021)) (node (lf 846764701413179532) (lf 2023651) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362477613) (lf 3375425) (lf 4362477613) (lf 4362477613)) (node (lf 141300197695665) (lf 15301640244) (lf 141300197695665) (lf 141300197695665))) (node (node (lf 95118293082253) (lf 123710025179345) (lf 7305703380186586021930) (lf 95118293082253)) (node (lf 1008911880453079184) (lf 141303956054201) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1387172460461703204) (lf 3416479) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 598087) (lf 7305577262904345001996) (lf 598087) (lf 598087))) (node (node (lf 14026940557) (lf 1108016365720846534) (lf 999907981276201030) (lf 14026940557)) (node (lf 2751782949) (lf 17248821441) (lf 2751782949) (lf 2751782949)) (node (lf 105015911211163) (lf 12483354682) (lf 105015911211163) (lf 105015911211163)) (node (lf 130306155323533) (lf 7305658332095684329492) (lf 130306155323533) (lf 130306155323533)))) (node (node (node (lf 1335431) (lf 52232775720983) (lf 8191291199919214952470) (lf 1335431)) (node (lf 8043492070650799079562) (lf 1941733) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8707709976289488486540) (lf 3195173) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 864796144030826654) (lf 13690830888) (lf 864796144030826654) (lf 864796144030826654))) (node (node (lf 145138219352068) (lf 6510321693) (lf 7305658340891777351716) (lf 145138219352068)) (node (lf 6375612447) (lf 1859763) (lf 6375612447) (lf 6375612447)) (node (lf 864788446912544912) (lf 3547567) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5033730115) (lf 12482838586) (lf 5033730115) (lf 5033730115))) (node (node (lf 7526974222789667537028) (lf 141302345490593) (lf 972878686393663536) (lf 7526974222789667537028)) (node (lf 11476967587) (lf 1007707) (lf 11476967587) (lf 11476967587)) (node (lf 11437512784544503578662) (lf 3383707) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 663625) (lf 7305658327697637818380) (lf 663625) (lf 663625))) (node (node (lf 1543675923) (lf 6913040457) (lf 7969930293024530235454) (lf 1543675923)) (node (lf 3288670245) (lf 3227913) (lf 3288670245) (lf 3288670245)) (node (lf 846779546229620890) (lf 13691314252) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 13893198023) (lf 7305793440084505690132) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 1597603) (lf 53332287348809) (lf 7305676349792728727578) (lf 1597603)) (node (lf 18143888236565) (lf 15906676909) (lf 18143888236565) (lf 18143888236565)) (node (lf 3154468903) (lf 3244331) (lf 3154468903) (lf 3154468903)) (node (lf 175926223028272) (lf 15435874344) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 614411) (lf 69825498701915) (lf 7305703377987562766374) (lf 614411)) (node (lf 14966841503) (lf 8523800679) (lf 14966841503) (lf 14966841503)) (node (lf 3691421747) (lf 3490145) (lf 3691421747) (lf 3691421747)) (node (lf 15235326147) (lf 15033172040) (lf 15235326147) (lf 15235326147))) (node (node (lf 1302663) (lf 1153045214564909264) (lf 7674737344151785357360) (lf 1302663)) (node (lf 88255274378863047984037892) (lf 1941693) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9076653868811560468630) (lf 3539327) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698504387) (lf 7305793435686459179020) (lf 14698504387) (lf 14698504387))) (node (node (lf 1243008891726479364) (lf 827433) (lf 7969903275824812474438) (lf 1243008891726479364)) (node (lf 1417261) (lf 3244301) (lf 1417261) (lf 1417261)) (node (lf 12953559213) (lf 15301927012) (lf 12953559213) (lf 12953559213)) (node (lf 6510223437) (lf 8191246162823429537812) (lf 6510223437) (lf 6510223437))))) (node (node (node (node (lf 286725) (lf 6107619411) (lf 891813891356016662) (lf 286725)) (node (lf 1269787) (lf 130857723248842) (lf 8191327260602071187536) (lf 1269787)) (node (lf 97318390292621) (lf 3227925) (lf 97318390292621) (lf 97318390292621)) (node (lf 69823350956087) (lf 9060401224) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 11074117765) (lf 120410684874907) (lf 7305658338692754096160) (lf 11074117765)) (node (lf 103914654638229) (lf 16040911023) (lf 103914654638229) (lf 103914654638229)) (node (lf 1450033) (lf 3424567) (lf 1450033) (lf 1450033)) (node (lf 106115557171377) (lf 13690830900) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 42334217805837) (lf 1843297) (lf 7969885243834116915238) (lf 42334217805837)) (node (lf 864779649745649808) (lf 16712130743) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12282388627) (lf 3187075) (lf 12282388627) (lf 12282388627)) (node (lf 4899528773) (lf 4832264232) (lf 4899528773) (lf 4899528773))) (node (node (lf 270353) (lf 129757741859012) (lf 999903583229689918) (lf 270353)) (node (lf 10846928735012546469922) (lf 14093884496544365527102) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1531963) (lf 11543830572) (lf 1531963) (lf 1531963)) (node (lf 112713566560397) (lf 7305586274501646270484) (lf 112713566560397) (lf 112713566560397)))) (node (node (node (lf 1204357) (lf 14497235092) (lf 7969885235038023893014) (lf 1204357)) (node (lf 120409073885339) (lf 893005) (lf 120409073885339) (lf 120409073885339)) (node (lf 130304007577741) (lf 3162395) (lf 130304007577741) (lf 130304007577741)) (node (lf 106115691405471) (lf 10469572636) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1237127) (lf 120410617757850) (lf 7305766425083811184672) (lf 1237127)) (node (lf 2214846491) (lf 2023635) (lf 2214846491) (lf 2214846491)) (node (lf 4362477609) (lf 3408193) (lf 4362477609) (lf 4362477609)) (node (lf 141300197630113) (lf 15435874356) (lf 141300197630113) (lf 141300197630113))) (node (node (lf 112711552868493) (lf 123710025179297) (lf 7674737340853250474026) (lf 112711552868493)) (node (lf 2617548835) (lf 140754200477912) (lf 2617548835) (lf 2617548835)) (node (lf 1387172460461703188) (lf 3473789) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973286981) (lf 7305586270103599759372) (lf 5973286981) (lf 5973286981))) (node (node (lf 11879587985) (lf 1071983720075411622) (lf 972891881070067792) (lf 11879587985)) (node (lf 2751782949) (lf 3195139) (lf 2751782949) (lf 2751782949)) (node (lf 855787295844221098) (lf 12886007872) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6375989323) (lf 7305703368091958116372) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 1597575) (lf 48934106488855) (lf 7305631313796454940698) (lf 1597575)) (node (lf 8043618172539944263818) (lf 1941709) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8707709974640019669132) (lf 3162407) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 860289795624386718) (lf 704552) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 106507) (lf 6241755165) (lf 7305703376888051138596) (lf 106507)) (node (lf 4228112407) (lf 1728691) (lf 4228112407) (lf 4228112407)) (node (lf 97318457409680) (lf 3391835) (lf 97318457409680) (lf 97318457409680)) (node (lf 13356277955) (lf 12885491776) (lf 13356277955) (lf 13356277955))) (node (node (lf 7527046280383705464964) (lf 141302345441489) (lf 7305766433879904206896) (lf 7527046280383705464964)) (node (lf 1351717) (lf 1007675) (lf 1351717) (lf 1351717)) (node (lf 7010591510958326464662) (lf 3408255) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729161) (lf 7305703363693911605260) (lf 729161) (lf 729161))) (node (node (lf 1812127763) (lf 843849) (lf 7674737355146901635140) (lf 1812127763)) (node (lf 1400875) (lf 3293449) (lf 1400875) (lf 1400875)) (node (lf 12953559227) (lf 1106006) (lf 12953559227) (lf 12953559227)) (node (lf 16040714443) (lf 7453376399873705295892) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 7158066364012550996100) (lf 66526426882121) (lf 7305793443383040573466) (lf 7158066364012550996100)) (node (lf 18143888236557) (lf 15906480301) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228243495) (lf 3457325) (lf 4228243495) (lf 4228243495)) (node (lf 106115691421881) (lf 16643981352) (lf 106115691421881) (lf 106115691421881))) (node (node (lf 1155211) (lf 69825498701911) (lf 891813892429758502) (lf 1155211)) (node (lf 1318945) (lf 8523800663) (lf 1318945) (lf 1318945)) (node (lf 3959857203) (lf 3514795) (lf 3959857203) (lf 3959857203)) (node (lf 13624729795) (lf 15301640264) (lf 13624729795) (lf 13624729795))) (node (node (lf 1433735) (lf 1153045214564909216) (lf 7969885249331675054128) (lf 1433735)) (node (lf 125905692565667) (lf 17181802684) (lf 125905692565667) (lf 125905692565667)) (node (lf 136902151184567) (lf 1105931) (lf 136902151184567) (lf 136902151184567)) (node (lf 8043708269824413548682) (lf 7674737324360576057356) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 85771907383428) (lf 8121000009) (lf 7969930297422576746566) (lf 85771907383428)) (node (lf 11068532859376786292772) (lf 3162383) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12953559197) (lf 15436144742) (lf 12953559197) (lf 12953559197)) (node (lf 6510223433) (lf 7305604289999667413014) (lf 6510223433) (lf 6510223433))))) (node (node (node (node (lf 286739) (lf 1794259) (lf 972878684648833046) (lf 286739)) (node (lf 85232590831888008332066826) (lf 130857723248810) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103915460059277) (lf 3162391) (lf 103915460059277) (lf 103915460059277)) (node (lf 69823216705591) (lf 123154362794070) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 13221601413) (lf 122060489244874) (lf 7305676353091263610912) (lf 13221601413)) (node (lf 720662262378037388) (lf 131407076245678) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35737416605737) (lf 3391803) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115557105825) (lf 704564) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 80999653353768227677749252) (lf 12986944728738600517712) (lf 8191246172719034187814) (lf 80999653353768227677749252)) (node (lf 1008894837821505680) (lf 16577781943) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12550824099) (lf 3219847) (lf 12550824099) (lf 12550824099)) (node (lf 5436416071) (lf 136347495333928) (lf 5436416071) (lf 5436416071))) (node (node (lf 401425) (lf 129757741858980) (lf 936857586492899398) (lf 401425)) (node (lf 10847144907794660253730) (lf 17249018081) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 11585104751532957909034) (lf 1105972) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 130306155323589) (lf 7305604288900155785236) (lf 130306155323589) (lf 130306155323589)))) (node (node (node (lf 1597573) (lf 14094467220) (lf 8191246163922941165590) (lf 1597573)) (node (lf 120409073868947) (lf 892973) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915460010125) (lf 3211553) (lf 103915460010125) (lf 103915460010125)) (node (lf 7084410014100092207262) (lf 426024) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 1368199) (lf 6510321755) (lf 7969885240535582031904) (lf 1368199)) (node (lf 2214846487) (lf 2023603) (lf 2214846487) (lf 2214846487)) (node (lf 106114751783085) (lf 3440961) (lf 106114751783085) (lf 106114751783085)) (node (lf 9445602264933595545760) (lf 1032244) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 112711552966797) (lf 141302345490641) (lf 7969885246033140170794) (lf 112711552966797)) (node (lf 2886000675) (lf 140754200477880) (lf 2886000675) (lf 2886000675)) (node (lf 1499191) (lf 3506557) (lf 1499191) (lf 1499191)) (node (lf 598085) (lf 7305604284502109274124) (lf 598085) (lf 598085))) (node (node (lf 14027071633) (lf 1108012517094375590) (lf 7674737351848366751806) (lf 14027071633)) (node (lf 3288670247) (lf 3178761) (lf 3288670247) (lf 3288670247)) (node (lf 855787295844221082) (lf 1105992) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6375989319) (lf 891813891221798932) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1335443) (lf 52232641372183) (lf 7305649328194964455450) (lf 1335443)) (node (lf 8043618172539877081226) (lf 1941677) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3288719399) (lf 3309863) (lf 3288719399) (lf 3288719399)) (node (lf 1581121) (lf 15033172008) (lf 1581121) (lf 1581121))) (node (node (lf 221195) (lf 1826911) (lf 7674737337554715590692) (lf 221195)) (node (lf 6375596055) (lf 135255098540210) (lf 6375596055) (lf 6375596055)) (node (lf 864788446912544912) (lf 3318163) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13624713411) (lf 13690830920) (lf 13624713411) (lf 13624713411))) (node (node (lf 9961593105864873607178) (lf 123709622460577) (lf 7305793455477668479024) (lf 9961593105864873607178)) (node (lf 29140078370853) (lf 1711434936395595868) (lf 29140078370853) (lf 29140078370853)) (node (lf 9076626847213796245654) (lf 3441023) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13758980291) (lf 891813890684928012) (lf 13758980291) (lf 13758980291))) (node (node (lf 14161240211) (lf 843817) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 90067113590792198824411146) (lf 3178765) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12685107373) (lf 14630838362) (lf 12685107373) (lf 12685107373)) (node (lf 16040845519) (lf 7674737328758622568468) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 106501) (lf 16711950553) (lf 7453376403172240179226) (lf 106501)) (node (lf 15944730714125) (lf 1957999) (lf 15944730714125) (lf 15944730714125)) (node (lf 16040468655) (lf 3391797) (lf 16040468655) (lf 16040468655)) (node (lf 106115691389105) (lf 1032232) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 1269899) (lf 52232909938767) (lf 972878685722574886) (lf 1269899)) (node (lf 10625612834976808796176) (lf 8523800631) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 3959873587) (lf 3482023) (lf 3959873587) (lf 3959873587)) (node (lf 15369609413) (lf 15435874376) (lf 15369609413) (lf 15369609413))) (node (node (lf 1695879) (lf 15504023779) (lf 8191246178216592326704) (lf 1695879)) (node (lf 125905692565637) (lf 14093884496544902529118) (lf 125905692565637) (lf 125905692565637)) (node (lf 12886417590) (lf 9060401163) (lf 12886417590) (lf 12886417590)) (node (lf 1679437) (lf 7969885229540465754124) (lf 1679437) (lf 1679437))) (node (node (lf 1252030385236402194) (lf 991305) (lf 8191291226307494019142) (lf 1252030385236402194)) (node (lf 11068532859376786243596) (lf 3244303) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12684992669) (lf 16644104312) (lf 12684992669) (lf 12684992669)) (node (lf 1008921229322190992) (lf 7305631311597431685142) (lf 1008921229322190992) (lf 1008921229322190992))))) (node (node (node (node (lf 9518817198302440800260) (lf 14564237461) (lf 7305766419586253045782) (lf 9518817198302440800260)) (node (lf 102815008792731) (lf 130857723052202) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915728511141) (lf 3227927) (lf 103915728511141) (lf 103915728511141)) (node (lf 96111964126363120197550110) (lf 1026943869403299936) (lf 96111964126363120197550110) (lf 96111964126363120197550110))) (node (node (lf 11074183301) (lf 122060489244826) (lf 7305703374689027883040) (lf 11074183301)) (node (lf 846764701413228684) (lf 909361) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3288703017) (lf 3309887) (lf 3288703017) (lf 3288703017)) (node (lf 106115288670369) (lf 15033172020) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 81000833945388945089052676) (lf 12986944728738332016672) (lf 7969930279830390702118) (lf 81000833945388945089052676)) (node (lf 8265006124671624773776) (lf 136905775325369) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12550824083) (lf 3391869) (lf 12550824083) (lf 12550824083)) (node (lf 5973286983) (lf 136347495497780) (lf 5973286983) (lf 5973286983))) (node (node (lf 11879456909) (lf 1062975421309026468) (lf 972886383511928902) (lf 11879456909)) (node (lf 819750800901554310) (lf 17249018049) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 105016045559963) (lf 12214919222) (lf 105016045559963) (lf 105016045559963)) (node (lf 114912724033677) (lf 7305631310497920057364) (lf 114912724033677) (lf 114912724033677)))) (node (node (node (lf 1204359) (lf 14497120404) (lf 7969930271034297679894) (lf 1204359)) (node (lf 6862900449933387776138) (lf 7315497005) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8707709976289488486564) (lf 3244321) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 864796144299262110) (lf 589864) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 1630343) (lf 6510321741) (lf 7969930276531855818784) (lf 1630343)) (node (lf 4228128799) (lf 1859795) (lf 4228128799) (lf 4228128799)) (node (lf 106114751766673) (lf 3522881) (lf 106114751766673) (lf 106114751766673)) (node (lf 9445602264933595480224) (lf 12214403126) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 6346382602072256233604) (lf 123710025113761) (lf 891813893100847152) (lf 6346382602072256233604)) (node (lf 11208532131) (lf 1040507) (lf 11208532131) (lf 11208532131)) (node (lf 34638307581975) (lf 3359103) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973352521) (lf 7305631306099873546252) (lf 5973352521) (lf 5973352521))) (node (node (lf 14027202705) (lf 1108016365720617126) (lf 7969885257028256448574) (lf 14027202705)) (node (lf 335911) (lf 3211529) (lf 335911) (lf 335911)) (node (lf 855787295844155546) (lf 1138760) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14027448523) (lf 7305766418486741418004) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1597587) (lf 1777753) (lf 7305658335394219212826) (lf 1597587)) (node (lf 1286173) (lf 15906676941) (lf 1286173) (lf 1286173)) (node (lf 4228259887) (lf 3162411) (lf 4228259887) (lf 4228259887)) (node (lf 35738356162593) (lf 15301640232) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 352267) (lf 53332690034775) (lf 7969885242734605287460) (lf 352267)) (node (lf 12819095707) (lf 958517) (lf 12819095707) (lf 12819095707)) (node (lf 105564995960976) (lf 3408225) (lf 105564995960976) (lf 105564995960976)) (node (lf 14161584323) (lf 14630469704) (lf 14161584323) (lf 14161584323))) (node (node (lf 1187975) (lf 141302345375905) (lf 7969876242132420296752) (lf 1187975)) (node (lf 55528894308389) (lf 2105533) (lf 55528894308389) (lf 55528894308389)) (node (lf 9076653869361651826838) (lf 3506559) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698520779) (lf 7305766414088694906892) (lf 14698520779) (lf 14698520779))) (node (node (lf 1220629) (lf 827465) (lf 8191246189211708604484) (lf 1220629)) (node (lf 12550774955) (lf 3195149) (lf 12550774955) (lf 12550774955)) (node (lf 12685107357) (lf 15033491552) (lf 12685107357) (lf 12685107357)) (node (lf 53331750395977) (lf 7969885233938512265236) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 172037) (lf 16644833497) (lf 7674737332057157451802) (lf 172037)) (node (lf 18143888187405) (lf 8523735143) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040452263) (lf 3424565) (lf 16040452263) (lf 16040452263)) (node (lf 106115691389089) (lf 11543314476) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 1400971) (lf 1008928926708908190) (lf 7305793449980110340134) (lf 1400971)) (node (lf 10625756950164884652048) (lf 7986798647) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12550856883) (lf 3252619) (lf 12550856883) (lf 12550856883)) (node (lf 125907840311429) (lf 16643981384) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 7600842271574581133446) (lf 1876195) (lf 7969930285327948841008) (lf 7600842271574581133446)) (node (lf 94569074278532) (lf 14093884496544902529086) (lf 94569074278532) (lf 94569074278532)) (node (lf 136352328261814) (lf 10470088732) (lf 136352328261814) (lf 136352328261814)) (node (lf 114912724082885) (lf 8191246158425383026700) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 1252047977422446610) (lf 991273) (lf 8191327255104513048646) (lf 1252047977422446610)) (node (lf 97318390292645) (lf 3293455) (lf 97318390292645) (lf 97318390292645)) (node (lf 1564735) (lf 1106046) (lf 1564735) (lf 1564735)) (node (lf 114912791199888) (lf 7305658333195195957270) (lf 114912791199888) (lf 114912791199888))))))
set_option maxRecDepth 524288 in
private def p9821 : Prog := (q (q (ReplayFast.packedGroup 6 0xb94174802f03a6028c0af8002835b02cc11b4193805e00ac205840d039e093420440a388fe0944216407b801e0024051807a82b70b6c0a8c1e503fd038602d8057026502ee0e68069010602ec1248207005e07440e48472817700bc0e4820708ed020e0ad808300ba01640e282410175020e0ad808300ba016401781ad08fe0544104408381c2020c1c48069032606f413d8386835b038404181ad071106be0a7846c835b086c1c2419380ba015c0fe820702f700bc052416d805e00b422181cf088102960e881d308f501a60e4802f00d202560e883f480d300bc0e483f900ba015c2488249049e0fdc0e583f106e6086c1be8069012a0c9c04dc02f07ca0f9c052816d0791025602e805900ae003c04a809102ee0c9c0544033813600ca0b6c09b06bd038612180e082c30974132415d82f605820adc083043d038607081fb00ba015c01781c903a607340ad820108f5056e02e8057005e081c100847281c307240fd805d00ae00bc070415984de0aa413540e184020fd203ec05900ae0322019c033003a011c17c82f505e20c1c02a803101c201f204ec159082602741e74159813e02641e64081829e046c04040838106054c1b641558586056c166415383f60dda078c02f005a10c4078843882a3081411f414b86ee0db410c83728107021404140d780de1182041c08301750316037845c817700ac017805d00ae0804241841108fa071c1098382810b017402c82408107085c02e805b00b20ddc1bf80d702960d9c0a882e7059a0aac15683730482020c0bf8193010a0d5c1758245045a08c41ba834306bd020e1bb805900ae118c0c2836902e605b40d6808301760314123808b066e0dd419981da82a30d9c1bf805d00b601641b5819103060904231414b80b60164016802b02a60b0c0aa82cd027e063a06bc37f06ee0b1c1b082c9042e035c0a8836b02b6068c0d3836706ca0af409c815902960b4a0acc02f005a0a74137829f06f5052e1a98357063a0bac0a58149048a01dc06a822f04620d8c1b8834d06bd05460ca849481d70664188835881af0ddc1b0836502b20dac0ad836702720af406b808506a60d5418e8323029203ac0a840d7827205fc0c2836902e606bc05d8247066e0c740a480d501ae0d8c1bc8299038505661b0802d005606540ae82b902fe06040ac813f06d10ae6017802d02560664194834f091e0b8c15c829d04de0dea24cc17d0699125e017802d039203bc220449580b6015c09b4493805e00b4136c25d04d9113e01780ed089d124602e80570401078e0f181b500a5122e0bb82da89130ba4245448582fa0a6c0268110859b0b9c166403b807605f40284457807207ac02a4455816e05a4047433b85720b7a036c061003a01b412781fd012e0cea071c0e301e90cb606680f485fb00a400d404b825e05e414d804b0221020605682fd01010c7e18f832c869b0134054434985d60d5a1a3c2e705b501a610e820a807701a401d434581ee1232141c25f050508960eb82248687022c11342ff81ee0a120e1c17305b5031e07b816a8017002c06f406d80da031a08bc117032e0bfc18581868383070422d81cb08a907060e181c708ad06ae059814f00f9024e14881c080eb023c0498075044906960d581a505b501be03781368683068c16d433f85260a2219ec25f04c50cd60c7819102ee0cd219dc1dd008d0ce603581fe818f093c0634335827e05c20c5c18b00bd0cbe05c832e866302fc02382f7061907d60fa82a4865f048424441c184be0a220d9c1b30381057e0a6815e854b048415242e18022037a16ec01f060106e61818078836f06e40db82b485a304840c8415785a20bac122415382a60ab40ab4003815a000a013c02701bd021616782e0806b00d4042404580660112023c033008d052e15b814a82930adc0a442d3859e0b720b2c2d302c90b7e16782de85c70b3c171432386820c8a101c34904050c0e19f830280ab0d0c02a431186620cba175c33b0671001e1a2800685ab0d1418842d1869a0b52101c34705a9001e175800682770adc09d41db85a2080a029c04103b500ee01d805281cf00b4073405180760142027c03b009d07c601e8484812300f4048408f807a023a0ddc1bb03e10c061778345060201e2193c1e703fd0c6e19e831a862b0194248430b866a0c9a17dc34306150bce0ee81fe846f053c00040e385e20c6202ac2fb00a9006612a8200800b03a401080308007018c07681150003000419a831501c60014001801880030bcc1848000844303e409840d181a2037a101c22d040608dc11040f5806e03d2192c181033104261a48324817b018c05680bd00fa0c1c18740238076019c084802286670d2419942ff85fe015209dc13b02910c5e1a1831685e30cfc178449181da007c01842f7868a0bda011c023009d039606680e4800300c4000807c85fb0bf402a4307867e0c1a17ec307067e0bf2182c34306090c4e1a18312812700f4049401980fa00c4182834305d90036006801901bd025601e8094863b0d2418e420b840a082a170c2bd05c1123e16782e0863f0d0418f42cb843a0b94165448d82ea05c2245c17905b5070601781c083e300bc0f881c0891307d402f4487823a0a9212bc25705b50d4612682da83df01040da81df03de076a1a5c2d506360cf41a5434f86a20d3a242c0750121) (ReplayFast.packedGroup 6 0x11e408a8315033e0bb417782f700da008c23f4031841607ba013c1d307b9008e05a8456804300bc015807a8003000c0028073001e016c02c8057005e00b4010807106b6008c0cf807d0186092c04b81d1092e110422c847d022a019418a80b505da000418282fb00aa053403f823d031a00d41ba808b083d008e010802f005a074424b844108b211b408a806503590086017802b006d0076002802f004e01cc00e401f80ca00bc016802b0816110c23780ed022a06b200ec1cd0071004601780a50252009a007c1a70929001e05281e7004d0016001802f000e10a40088427000a03840858020800b00bc01583fd00e200b4211801f079e0184007801d05f2011407c80a308420c04002401d801e00bc01583fd00e2007c0dc400f805e0f3c030802b07fa01c40168423003e016c02c8057001e025c04e808f02c6008c21580b30236053c0d58237061203a41858421030e065409880f901fe00742124023801e0164047816300b6015c017819d08aa1094110801d805a00bc21180cd0232018407a831905e203bc0184011800e00bc016842301da0d82003c02f0056001c0088023003a02b401bc1d108110076001802f005a00ac01b84410812116400e8314806f000c031801f005e00b401581fb017e0c3c1788303008e0c5401b83fe808f00bc0158401006f01c403c402383a200440038003005e00b40158465088210240388495032a06740d780bc803b01c416e4011800e000c031805900ae00bc016802b001e002404b809f01320744220840907b6107c056804f011e03e40b180110046040c21a844b000a032c08c80e28023003c02c808f02c600ac0178409005a110422c8011062a03b411b82ed08da0c5c22a832d08950046017800f022a046c08c845308aa1122003c05b00b200bc0158007015a02ac057840307f6101c008819b02ce063a008c007015a00ac01780b1081a000c03b849106a200dc03780a906bd001e02e80570402000c031801f00ee015c004809b061e0bc4018801d000e011c01d835f00b6015c01780090022126409980df0181011e00382f1003e00bc016802b008e0ffc03881b8808f001c03b805d00ae0c54041835f03fe016c02b802f0932079c09981c0803b000c03b801d015200dc1af401d8006018c00f830f05e20c3417b805d00ae025400e82f3008d030606b80f1000a10ca051c00905c1007616c802f00b600b41ea83d1062a00741e9409580b6016402b802f005a003c04b809f013a0f44047831502e605d404a409b8486000c031805b00b2015c017800f017e030404b809f032a001c04e808f006e05d40b383d7032e025609883d2806f00bc0018007013e00dc09481cd07b100de015802f07960d4416d83df04a602ec1ee4007812e015c004805103ce07840038057001201440f380770106083a003c057012e0024027809900c6007c02c802f005a00ac0078105021a05d4047841d082a106420d841707f606c4002807105de00dc06680068107094c16d806f80ba015c0f481fe803b00740374003839a000a039c255092100e60e88472800700bc00181c9005a10fc07783608067097413140038392000a010c495003b06a41a04003805e000c04a82070041000e039802100061244103802f0252094c16d825500b2015c007800907ce007401d83c9043a026c1b8815d06be023c021817506c50076017802b07c6018c05a802d07d2090c11a805903ba077c0f383f3079200e40f5801d00660f940418075012e0cc2041c02f00c600ac1f1802d07d2016c02b816302e605d40b3813507de0fac0a781168067018c01940738042000c017802b040e0fb404183e0806701cc0194021804207240bd4021839200bc016802103a6110a010c02f0056008403dc1d308150086010802f00f602060e9845a80f704540768065000602d40518491046a000411b814d010200bc1fb846f00f6031412d82db033e0dac02e805703fe0a6c09140c580b601641748190814700bc0108003005a00ac0518467080a10f4228821501da0e02051c02f000600b401581c7080610ec227808184220e0203dc2d700f6096a010c0030042028c04081a30929028e16b82d9046a017402d80570402096c0d2806e8043000c010802f0056028c2338403017708441b940a38056071c2028083842a0dca040c02f00d301a40e381c508d501a623381cf08c90086001802103521252013c1cd03a611d2010c2350042096c24a8491033a009c0f6802d005607140e3842f088e103c2388063042a0d740404027892200bc0a5815308f5008616d805d00b6016402b81a70192096419c829b0269000e0e480bb005e02940348083017603140518059005e00b4015824f03a6119c2058443085a018c05681cd01de11d409482db0042116c08a8003046e0534237819b05a20a9c2404021805e00440d18027086e0084017802d088603bc02d805700620bb4177831305aa04d406580f902020364226827102320392013c107004d04a602e805702a1048e094836281af048c07680f0818b028c02e8057005e11fc0e581cf08ee11f412d807b02b5028e02d802f05d2028c06b815f049a03120afc02f092a11640e7845a81af0ba402d81c5038e035c126849508bd035e06b848281470724017802d02be028c222824d02d9057e2338469039e093423240a38326)) (q (ReplayFast.packedGroup 5 0x6e000801a807303dc01c806c809b015c0b4804c80af0a4c0eb8067050e09840fa4009844a0024157805680ef0b3c1e0405783ae019c02b8228801f06ec007407580da07cc01f40118302004201ac2bb006901ce148833c800b0b0400e826d02c2047c0024043808608cc1a580fc80c70a44031402b82ea03dc00b80070055008e14a802280e30a2408981f303c5014e14a80f702ea044a016c02d00a501b614a80f70511019e0eb833e80a7033c029406384be099a029c1b705f9013e031831f009d01460ba848d016e05aa00bc25f002e03dc0a3803f012612340f9808d00a5000e07b81750006044c033805080d707cc1524069852e06f4131400983ae002202fc185027a0592018c03102e1015e05b816900e90046008812b01d501261488048809b075c115404984be0a12023c261007d01060ba80c6807f0a5417f401985360062001c175000500ee0c0803e8053097c132803b002b00a4131400b802a002a01fc063063e04ea00fc2c5003e0ad201dc25f05120344132401f8282050c00d4013807e0f1414083c6800f05f412f829501ee0a14009801f0116001c0b7812101720cd200fc25f052a03dc142828903e600ec00f80528077004c12f829501ee0a24020828502fa013400c848503aa044c08e80db026e015c035801b0112029a009c25f052a03dc1428289008201a4036801301ee097c14a8289050a07cc0248047055a010400c848503aa016c2498486802703dc12f829505120a140f98049008e0acc0be804100a6004c0da806f02de021c02f812d00760442037c189031501b6024817d0116001c0b78085065d01a614a8488808f01040be848d02d6021c045818900be004c029804703421212024c17d009204bc088406584060d4c1714063824a0662000c00106d9018602d816a80bb0e8410c83a4807f09f413f83c2807b00f401f816e80b705140a3801a80b307e4117815680ab03ac16f404f81aa0522023c2970915011614b81bd006500be06a802e807702841064039856205aa01bc1bb02b100d611d82d28063088c15a402f82720522015c48d02d602dc048402786920912011c179068d008617282da803f06d4131401d84ba0b041344019837e03741334011853e0cea001c2950005003e14882828013022c1144007844e0acc0b84005819e039a001c0f7021d00060e48003005e0004002805d00ae074400c8464800700ac01780010806001403484670922093c05d846880030014017800f00020204000801d000a000c00f802f00ba015c0048007014a00440fe803b04ad007e0108077005e0294013803103a6019402e805900ae00bc0168443003e) (q (ReplayFast.packedGroup 4 0xf02000c3af002e00241d9800104f20eea000c3c106de000c069801f076200040094003852a058400183bd00220ec200dc22d0472019200bc017072e09dc1c74017802e0e6c13e838e802f005c1c7827307320b04165401787260e541ce823b059e005c1c78009056e09cc1cc825d00d201341c84017871e0e5410c8392802704fc00b802a801f0e7c1d9801d071d0026009800f075200241d082730755003e13c838c80130b0416583a1008a0e8c1d381f700ba08bc1d283ad001e002200ac01504c9005e12f806d01b6037400b81d9003500160d98004804b060c02a400f853a003a00ec0d50075001e15f8183053e0152000c007000100660de8072801308ec01380348003097c00c8175001203dc01f806d00de00f402b806b068a0104028805303e20002001c29904be001c07b8063004a019c001400f801e007200fc12b003d00e615080488013075c0368039055e0022020c0f7008201d4025805a80a703dc02382a300e101361458058801301340044043824e010a012c17501ee0182001c003004a014a038c16b032205ac05b817080df0754049405f81e6017a01cc17500710186038828480070a540014029852200a201ec03d00c1010e1478042803f04ec18f832480030984000801e80c30004030405b800201ba02bc00100b5) (ReplayFast.packedGroup 3 0x170502005c000827f077d0006000800302aa0eba001c14d0012005c001839f051a09d406a802f024e0ef4190831b01f603cc13c83bb052200cc01c80048007008c000c3b30012000409c83c10306005c095804f073e0a540c182bd000e00940cc83bd053a0cac1308047050a042402f83b08003002c000839f00120adc03b8003076205dc00b838b01aa09e402183bb00320ed2005c001073e0a341d782c300120f0400183b1027e005c13c83bb001609d41de400b8522097c00482b706de01dc0b08033002a00a4006800b005a03440188037007a0edc14e802102fe006c1dc4003801e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9821 : (runProg 5 (evenMask 217) (s9821,get4 s9821 0) p9821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h52 h56 h64 h68 h76 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s9821 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2081 u100 100) u120 120),Z7241,(R u1 Z5 1)⟩,⟨(R (R Z518 u3 3) u12 12),(R u56 (R u52 Z2685 52) 56),Z7829,(R (R Z518 u3 3) u12 12)⟩,⟨Z1104,Z3413,Z1104,Z1104⟩,⟨Z1557,(R (R Z4154 u84 84) u107 107),Z1557,Z1557⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),Z2318,Z7404,(R u4 (R u1 Z38 1) 4)⟩,⟨Z683,(R u117 Z2863 117),Z683,Z683⟩,⟨(R u71 Z1175 71),Z3568,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1641,(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),Z1641,Z1641⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z2452 u107 107) u127 127),Z7613,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z783 u12 12),(R u121 Z3046 121),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u121 Z1276 121),Z3861,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R u121 (R u117 Z2544 117) 121),Z7727,(R u7 (R u4 Z335 4) 7)⟩,⟨Z922,(R Z3234 u64 64),Z922,Z922⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z1954,(R Z7043 u28 28),Z1954,Z1954⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R u106 Z2183 106) u110 110) u122 122),Z7273,(R u65 Z19 65)⟩,⟨Z631,(R (R u117 Z2770 117) u125 125),Z631,Z631⟩,⟨Z1114,Z3428,Z1114,Z1114⟩,⟨Z1581,Z4666,Z1581,Z1581⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z2345 u110 110) u125 125),(R Z7446 u28 28),(R u65 Z71 65)⟩,⟨(R Z704 u110 110),(R u121 Z2955 121),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u56 Z1197 56),Z3614,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1650,(R (R (R Z4793 u12 12) u76 76) u90 90),Z1650,Z1650⟩⟩,⟨⟨Z287,Z2485,Z7636,Z287⟩,⟨(R Z809 u76 76),Z3116,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3875,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6894,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩⟩,⟨⟨(R u71 Z364 71),(R Z2660 u116 116),(R Z7751 u28 28),(R u71 Z364 71)⟩,⟨(R u4 Z973 4),(R u126 Z3306 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1487,(R (R Z3994 u12 12) u76 76),Z1487,Z1487⟩,⟨Z1966,Z7100,Z1966,Z1966⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2196,Z7284,(R u65 Z26 65)⟩,⟨Z647,(R u126 (R u117 Z2803 117) 126),Z647,Z647⟩,⟨Z1126,Z3489,Z1126,Z1126⟩,⟨(R Z1604 u127 127),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩⟩,⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R u62 Z2364 62),Z7494,(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R u7 Z714 7),(R u121 Z2962 121),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1229 u84 84),Z3620,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u1 Z1666 1),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩⟩,⟨⟨Z295,Z2490,(R Z7693 u28 28),Z295⟩,⟨(R u65 Z843 65),(R u62 (R u57 Z3130 57) 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1363 u28 28),Z3881,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6964,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩⟩,⟨⟨(R u1 Z389 1),(R u52 Z2669 52),Z7787,(R u1 Z389 1)⟩,⟨(R u4 Z982 4),Z3353,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1498 u125 125),(R (R Z4006 u12 12) u76 76),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u71 Z2016 71),Z7145,(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2247,Z7336,(R u65 Z33 65)⟩,⟨Z653,(R u126 Z2816 126),Z653,Z653⟩,⟨(R u7 Z1141 7),Z3521,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2404,Z7581,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z751 71),(R u57 Z3029 57),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z1239 57),Z3762,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u65 Z1695 65),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z327 71),(R Z2501 u110 110),Z7713,(R u71 Z327 71)⟩,⟨Z887,(R u126 Z3208 126),Z887,Z887⟩,⟨Z1393,Z3886,Z1393,Z1393⟩,⟨(R u117 Z1914 117),Z7009,(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R u56 (R u52 Z2679 52) 56),Z7819,(R (R Z462 u12 12) u42 42)⟩,⟨Z1076,Z3375,Z1076,Z1076⟩,⟨(R u126 Z1541 126),(R (R Z4026 u12 12) u76 76),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2044 56),Z7155,(R u56 Z2044 56),(R u56 Z2044 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2095 57),(R Z7250 u28 28),(R u1 Z6 1)⟩,⟨Z599,(R (R u117 Z2766 117) u125 125),Z7843,Z599⟩,⟨Z1105,Z3415,Z1105,Z1105⟩,⟨Z1560,(R (R Z4478 u100 100) u107 107),Z1560,Z1560⟩⟩,⟨⟨(R u65 Z67 65),Z2339,Z7416,(R u65 Z67 65)⟩,⟨Z690,(R u117 Z2864 117),Z690,Z690⟩,⟨Z1182,Z3575,Z1182,Z1182⟩,⟨Z1643,(R (R (R Z4788 u12 12) u76 76) u90 90),Z1643,Z1643⟩⟩,⟨⟨Z267,Z2454,Z7614,Z267⟩,⟨(R Z805 u76 76),(R u121 Z3048 121),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u121 Z1277 121),Z3866,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u4 Z1822 4),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z2607 u116 116) u122 122),(R Z7738 u28 28),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z938 u3 3),(R Z3235 u64 64),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1447,(R (R Z3982 u12 12) u76 76),Z1447,Z1447⟩,⟨Z1957,Z7046,Z1957,Z1957⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R u106 Z2185 106) u110 110) u122 122),Z7274,(R u65 Z21 65)⟩,⟨Z635,(R u62 (R u56 Z2786 56) 62),Z635,Z635⟩,⟨Z1118,Z3441,Z1118,Z1118⟩,⟨Z1582,(R (R (R Z4739 u12 12) u76 76) u100 100),Z1582,Z1582⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2346 u110 110) u125 125),Z7454,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z707 7),(R u121 Z2956 121),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u56 Z1200 56),Z3615,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1652,(R (R (R Z4794 u12 12) u76 76) u90 90),Z1652,Z1652⟩⟩,⟨⟨Z289,Z2487,Z7668,Z289⟩,⟨(R u1 Z814 1),(R (R Z3118 u116 116) u122 122),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3877,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u4 Z1833 4),Z6910,(R u4 Z1833 4),(R u4 Z1833 4)⟩⟩,⟨⟨(R u71 Z368 71),(R Z2662 u116 116),(R Z7759 u28 28),(R u71 Z368 71)⟩,⟨(R u52 Z974 52),Z3319,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1495 u125 125),(R (R Z3998 u12 12) u76 76),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u7 Z1992 7),Z7121,(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2198,Z7300,(R u65 Z27 65)⟩,⟨Z649,(R u126 (R u117 Z2806 117) 126),Z649,Z649⟩,⟨Z1127,Z3498,Z1127,Z1127⟩,⟨(R Z1605 u127 127),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 Z2368 62),Z7515,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z722 7),(R u121 Z2963 121),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z3735,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u65 Z1689 65),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨Z296,Z2497,Z7698,Z296⟩,⟨Z864,(R u62 (R u57 Z3131 57) 62),Z864,Z864⟩,⟨Z1388,Z3882,Z1388,Z1388⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6985,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩⟩,⟨⟨(R u1 Z398 1),(R u56 (R u52 Z2672 52) 56),Z7798,(R u1 Z398 1)⟩,⟨Z1023,Z3357,Z1023,Z1023⟩,⟨(R u126 Z1530 126),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u71 Z2019 71),Z7152,(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2250,Z7370,(R u65 Z34 65)⟩,⟨Z654,(R u126 Z2818 126),Z654,Z654⟩,⟨(R u7 Z1146 7),Z3531,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1633,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1633,Z1633⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2407,(R Z7590 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z758,(R u57 Z3030 57),Z758,Z758⟩,⟨(R u57 Z1242 57),Z3763,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u65 Z1698 65),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z328 71),(R Z2503 u110 110),Z7714,(R u71 Z328 71)⟩,⟨Z897,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z897,Z897⟩,⟨Z1427,(R (R Z3895 u12 12) u76 76),Z1427,Z1427⟩,⟨Z1919,Z7017,Z1919,Z1919⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u52 Z2680 52),Z7823,(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1098 u30 30),Z3382,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u126 Z1542 126),(R (R Z4030 u12 12) u76 76),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u56 Z2047 56),Z7181,(R u56 Z2047 56),(R u56 Z2047 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u106 Z2115 106) 121),(R Z7253 u28 28),(R u1 Z15 1)⟩,⟨Z621,(R (R u117 Z2767 117) u125 125),Z621,Z621⟩,⟨Z1110,Z3422,Z1110,Z1110⟩,⟨Z1566,(R Z4594 u107 107),Z1566,Z1566⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z2342 u110 110) u125 125),Z7427,(R u65 Z68 65)⟩,⟨(R Z700 u110 110),(R (R Z2876 u120 120) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1193,Z3591,Z1193,Z1193⟩,⟨Z1646,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z1646,Z1646⟩⟩,⟨⟨Z268,(R Z2475 u64 64),Z7615,Z268⟩,⟨(R Z806 u76 76),(R u121 Z3059 121),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u121 Z1279 121),Z3868,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u4 Z1825 4),(R (R Z5086 u84 84) u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z2608 u116 116) u122 122),(R Z7749 u28 28),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z940 u3 3),(R u126 Z3302 126),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1469 u30 30),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z1962,Z7061,Z1962,Z1962⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u106 Z2187 106) u110 110) u122 122),Z7275,(R u65 Z23 65)⟩,⟨Z644,(R u62 (R u56 Z2787 56) 62),Z644,Z644⟩,⟨Z1119,Z3470,Z1119,Z1119⟩,⟨Z1600,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z1600,Z1600⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u62 Z2351 62),Z7470,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z710 7),(R u121 Z2957 121),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1210,Z3616,Z1210,Z1210⟩,⟨Z1655,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z1655,Z1655⟩⟩,⟨⟨Z293,Z2488,Z7669,Z293⟩,⟨(R u1 Z823 1),(R (R Z3119 u116 116) u122 122),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1341,Z3878,Z1341,Z1341⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6925,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩⟩,⟨⟨(R u71 Z369 71),(R Z2663 u116 116),Z7777,(R u71 Z369 71)⟩,⟨(R u4 Z976 4),Z3351,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1496 u125 125),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u7 Z1995 7),(R Z7130 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2207,Z7313,(R u65 Z31 65)⟩,⟨Z651,(R u126 (R u117 Z2807 117) 126),Z651,Z651⟩,⟨(R u7 Z1135 7),Z3505,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1606,(R (R (R Z4761 u12 12) u76 76) u84 84),Z1606,Z1606⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2401,Z7547,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z723 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1232 u120 120),Z3756,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u65 Z1692 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z2498,Z7705,(R u7 (R Z317 u3 3) 7)⟩,⟨Z875,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z875,Z875⟩,⟨Z1391,Z3883,Z1391,Z1391⟩,⟨(R u117 Z1903 117),(R Z6994 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩⟩,⟨⟨(R u65 Z431 65),(R u56 (R u52 Z2673 52) 56),Z7799,(R u65 Z431 65)⟩,⟨Z1044,Z3372,Z1044,Z1044⟩,⟨(R u126 Z1535 126),(R (R Z4018 u12 12) u76 76),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u71 Z2023 71),Z7153,(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u106 Z2280 106),Z7377,(R u4 (R u1 Z36 1) 4)⟩,⟨Z657,Z2825,Z657,Z657⟩,⟨(R u71 Z1165 71),Z3564,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1637,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z1637,Z1637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2412,(R Z7593 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z779 u12 12),(R u57 Z3031 57),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u57 Z1248 57),Z3830,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z1755 106),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨(R u71 Z329 71),(R u121 Z2535 121),Z7715,(R u71 Z329 71)⟩,⟨Z909,(R Z3232 u64 64),Z909,Z909⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z3939 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z1924,Z7018,Z1924,Z1924⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R u56 (R u52 Z2683 52) 56),Z7824,(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1102 u30 30),Z3385,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u126 Z1546 126),(R (R Z4042 u12 12) u76 76),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2078 u100 100),Z7195,(R Z2078 u100 100),(R Z2078 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R u106 Z2177 106),Z7258,(R (R u1 Z18 1) u3 3)⟩,⟨Z628,(R (R u117 Z2769 117) u125 125),Z628,Z628⟩,⟨Z1113,Z3425,Z1113,Z1113⟩,⟨Z1574,Z4650,Z1574,Z1574⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2344 u110 110) u125 125),Z7437,(R u65 Z69 65)⟩,⟨(R Z702 u110 110),(R u56 (R u52 Z2885 52) 56),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u56 Z1195 56),Z3611,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1649,(R (R (R Z4792 u12 12) u76 76) u90 90),Z1649,Z1649⟩⟩,⟨⟨Z269,(R Z2479 u64 64),Z7623,Z269⟩,⟨Z808,Z3107,Z808,Z808⟩,⟨(R u121 Z1280 121),Z3874,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u4 Z1827 4),(R (R Z5361 u90 90) u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩⟩,⟨⟨(R u71 Z363 71),(R Z2611 u122 122),(R Z7750 u28 28),(R u71 Z363 71)⟩,⟨(R Z964 u84 84),(R u126 Z3303 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1476,(R (R Z3990 u12 12) u76 76),Z1476,Z1476⟩,⟨Z1963,Z7075,Z1963,Z1963⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u106 Z2188 106) u110 110) u122 122),Z7283,(R u65 Z25 65)⟩,⟨Z646,(R u62 Z2792 62),Z646,Z646⟩,⟨Z1124,Z3471,Z1124,Z1124⟩,⟨(R Z1603 u127 127),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u62 Z2362 62),Z7479,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z713 7),(R u121 Z2961 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1222,Z3619,Z1222,Z1222⟩,⟨Z1656,(R (R (R Z4801 u12 12) u76 76) u100 100),Z1656,Z1656⟩⟩,⟨⟨Z294,Z2489,(R Z7690 u28 28),Z294⟩,⟨(R u65 Z840 65),(R u62 (R u57 Z3125 57) 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1358,Z3880,Z1358,Z1358⟩,⟨(R u4 Z1836 4),Z6939,(R u4 Z1836 4),(R u4 Z1836 4)⟩⟩,⟨⟨(R u71 Z370 71),(R Z2664 u116 116),Z7778,(R u71 Z370 71)⟩,⟨(R u52 (R u4 Z980 4) 52),Z3352,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1497 u125 125),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u71 Z2007 71),Z7138,(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2242,Z7325,(R u65 Z32 65)⟩,⟨Z652,(R u126 Z2815 126),Z652,Z652⟩,⟨(R u7 Z1137 7),Z3517,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1614,(R (R (R Z4762 u12 12) u76 76) u84 84),Z1614,Z1614⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2402,Z7548,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z745 71),(R u62 (R u57 Z2972 57) 62),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z3759,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u65 Z1694 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z319 71),Z2500,Z7708,(R u71 Z319 71)⟩,⟨Z879,(R u126 Z3203 126),Z879,Z879⟩,⟨Z1392,Z3885,Z1392,Z1392⟩,⟨(R u117 Z1905 117),Z7002,(R u117 Z1905 117),(R u117 Z1905 117)⟩⟩,⟨⟨Z440,(R u56 (R u52 Z2678 52) 56),Z7800,Z440⟩,⟨(R u117 Z1058 117),Z3373,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u126 Z1536 126),(R (R Z4022 u12 12) u76 76),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2041,Z7154,Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z2293 u76 76) u100 100) u107 107),Z7378,(R u4 (R u1 Z37 1) 4)⟩,⟨Z663,(R u56 Z2830 56),Z663,Z663⟩,⟨(R u71 Z1174 71),Z3566,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1638,(R (R (R Z4772 u12 12) u76 76) u100 100),Z1638,Z1638⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z2449 u107 107),Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z780 u12 12),(R u57 Z3033 57),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z1274 121),Z3854,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1757,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1757,Z1757⟩⟩,⟨⟨(R u71 Z333 71),(R u121 (R u117 Z2538 117) 121),Z7723,(R u71 Z333 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z3233 u64 64),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z3974 u12 12) u76 76),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z1951,Z7019,Z1951,Z1951⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R u56 (R u52 Z2684 52) 56),Z7827,(R (R Z515 u3 3) u12 12)⟩,⟨Z1103,Z3388,Z1103,Z1103⟩,⟨Z1553,(R (R (R Z4046 u12 12) u76 76) u127 127),Z1553,Z1553⟩,⟨(R (R Z2079 u100 100) u120 120),Z7220,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9821 ok9821)
