import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s27267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401163) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 16644669560) (lf 53328528777233) (lf 53328528777233)) (node (lf 112713432342661) (lf 7231817308207136849932) (lf 112713432342661) (lf 112713432342661)) (node (lf 15235375275) (lf 909831590682116158) (lf 15235375275) (lf 15235375275))) (node (node (lf 9740205152083120300038) (lf 900822189115768890) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727649128487) (lf 1103509461987557396) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198019) (lf 7305604288900155785236) (lf 13893198019) (lf 13893198019)) (lf 141303956054201)) (node (node (lf 14026940553) (lf 1144034161180262490) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 134705074339934) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007624) (lf 828753601236353050) (lf 136354476007624) (lf 136354476007624)) (lf 3211543)) (node (node (lf 85232590957989897410068490) (lf 12483657786) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 7305658325498614562824) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441489) (lf 882806693040783396) (lf 141302345441489) (lf 141302345441489)) (lf 3293511))) (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 1144040757645852758) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 828753600296828940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718383) (lf 114362766786634) (lf 17114718383) (lf 17114718383))) (node (node (lf 112709673787525) (lf 105562176667712) (lf 112709673787525) (lf 112709673787525)) (node (lf 6862972516324592599178) (lf 1103473179177041956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990904631520952460) (lf 891813891221798932) (lf 990904631520952460) (lf 990904631520952460)) (lf 1720444884563509310)) (node (node (lf 12013756563) (lf 837755296490520604) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 8559919828922833928200) (lf 169328347742228) (lf 169328347742228)) (node (lf 999920078253867210) (lf 7453340374375221149722) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178785)) (node (node (lf 15944730714125) (lf 12482723892) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 891813890416492552) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 882806693175001126) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 126452897726504) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 1103458883646619656) (lf 11476983971) (lf 11476983971)) (node (lf 1477237857281687620) (lf 7453277316283856453644) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2007267) (lf 118761216065606) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 13690896395) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 134702523875376) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 972862191973908502) (lf 14966972615) (lf 14966972615)) (lf 3162371)) (node (node (lf 10256777031044682629126) (lf 119857237147676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855785096216887446) (lf 7453160220494521352200) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825498701903) (lf 8191102054232423186464) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 103914654638221) (lf 105565599039546) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 118761215557640) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288167) (lf 8191246172719034187814) (lf 135805324288167) (lf 135805324288167)) (lf 3359079))) (node (node (node (lf 1105927) (lf 13690634251) (lf 1105927) (lf 1105927)) (node (lf 94569074278532) (lf 1103463281961631756) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 972886380558991372) (lf 128107668971721) (lf 128107668971721)) (lf 8523800663)) (node (node (lf 1433759) (lf 139647037456468) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1103509464806129726) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 936857584211116054) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 14564139157) (lf 12885426216) (lf 14564139157) (lf 14564139157)) (node (lf 105016045559979) (lf 7010483398720960593928) (lf 105016045559979) (lf 105016045559979)) (node (lf 9371954918371161129118) (lf 936857584882204704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277119)) (node (node (lf 4228112411) (lf 126456722931776) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 7453151215494289850380) (lf 4765294659) (lf 4765294659)) (node (lf 7047274569) (lf 909828291610361904) (lf 7047274569) (lf 7047274569)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 837755296490422283) (lf 155659) (lf 155659)) (node (lf 10625756950164884652048) (lf 15033172052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 109964384813188) (lf 972862191302819852) (lf 109964384813188) (lf 109964384813188)) (node (lf 15168258218) (lf 909834889216999492) (lf 15168258218) (lf 15168258218))) (node (node (lf 106507) (lf 102263641784378) (lf 106507) (lf 106507)) (node (lf 57727112224777) (lf 1103478675795738646) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 7305631310497920057364) (lf 114912724082885) (lf 114912724082885)) (lf 9187586568371679461560)) (node (node (lf 7674638256168252833928) (lf 1144037459715145824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 1103512766159634536) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 6494019610548032061466) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326231)) (node (node (lf 102814874558611) (lf 12886310976) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 6494019600652427411464) (lf 35738356244527) (lf 35738356244527)) (node (lf 9445746397716005191840) (lf 1044936279626416164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195211))) (node (node (node (lf 1335435) (lf 11543830568) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773776) (lf 126458467762266) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 972868788372684812) (lf 127007486189767) (lf 127007486189767)) (node (lf 909361) (lf 130855843856494) (lf 909361) (lf 909361))) (node (node (lf 95118293049477) (lf 12886007872) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 134704134389796) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 7305793440084505690132) (lf 6375989323) (lf 6375989323)) (lf 1153061708850118878)) (node (node (lf 46731190509587) (lf 981870486713958428) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819308695) (lf 6124985639985762959368) (lf 12819308695) (lf 12819308695)) (node (lf 999919527894007962) (lf 972886381498515482) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178789)) (node (node (lf 1279038238836817932) (lf 1144019866924613684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117023) (lf 999900281473581064) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731273252903) (lf 118759605190694) (lf 57731273252903) (lf 57731273252903)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 11543863348) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 1103472077786349576) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 882806691430170636) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023635) (lf 8781650087062056714310) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1671303) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 134704671359024) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 972867689532129302) (lf 123709085573325) (lf 123709085573325)) (lf 3260675)) (node (node (lf 12416376981) (lf 139648446742556) (lf 12416376981) (lf 12416376981)) (node (lf 1107989974287171734) (lf 8559964864919107715080) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451407) (lf 972874287273082912) (lf 69825364451407) (lf 69825364451407)) (lf 3375413)) (node (node (lf 6936696433977169445004) (lf 981886979388653626) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 8560289124092278980616) (lf 106115557171361) (lf 106115557171361)) (node (lf 127008828350631) (lf 8781650069469870669862) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 581639) (lf 5771788299) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 134704134193164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 8191264172823892541452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2040055)) (node (node (lf 1187857) (lf 123151745466379) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1103509465208782916) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1044949472826425366) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 14564139145) (lf 119852807913512) (lf 14564139145) (lf 14564139145)) (node (lf 105015911276699) (lf 972865489569316872) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623114846) (lf 999917875270238240) (lf 23623114846) (lf 23623114846)) (lf 3408193)) (node (node (lf 6375858207) (lf 13422461000) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8559955859918876213260) (lf 13356277955) (lf 13356277955)) (node (lf 7047028777) (lf 7305766433879904206896) (lf 7047028777) (lf 7047028777)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 85770967351324) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 1008926169741606998) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 828750301761896460) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927759) (lf 1044942878038360132) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155211) (lf 12483354682) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 134704671146006) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 828753600833699860) (lf 112713566560397) (lf 112713566560397)) (lf 2007261)) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 5903588682303826657288) (lf 1532083) (lf 1532083)) (node (lf 122610379350219) (lf 936842191316533274) (lf 122610379350219) (lf 122610379350219)) (lf 3277083)) (node (node (lf 6862900449933387776138) (lf 1409110) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 7010555456314998652936) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913024067) (lf 118761215787044) (lf 6913024067) (lf 6913024067)) (lf 3375445))) (node (node (node (lf 1597603) (lf 109960223064104) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 126458870415456) (lf 6644080675) (lf 6644080675)) (node (lf 1035937878814244998) (lf 7010528436916257636364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974947) (lf 8191237178713918963774) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 1144019866924613643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 134702523793446) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8560172037099036901396) (lf 7449862223) (lf 7449862223)) (lf 1148553160883421374)) (node (node (lf 10182981046450943836164) (lf 8043645193033766928412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16577405079) (lf 972858892499451912) (lf 16577405079) (lf 16577405079)) (node (lf 15101305037) (lf 118761215705114) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 103914654638235) (lf 119852807929908) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325167) (lf 7453367386077380771848) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 972881984257245222) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 11543429131) (lf 13221568645) (lf 13221568645)) (node (lf 1315079681179164706) (lf 1103486371437723656) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 114912455614601) (lf 118759604977676) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 8781695136252470034526) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 139651667968011) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 134703463465030) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 972874286601994262) (lf 123709085556881) (lf 123709085556881)) (lf 3449251)) (node (node (lf 14563942551) (lf 123156845821992) (lf 14563942551) (lf 14563942551)) (node (lf 2039993) (lf 7453178234893030866952) (lf 2039993) (lf 2039993)) (node (lf 140202833862875) (lf 114361558630432) (lf 140202833862875) (lf 140202833862875)) (lf 3522869)) (node (node (lf 8117414155484147122316) (lf 136351925076026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197630113) (lf 6051198665889813790732) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394310) (lf 909828291207708714) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359091))) (node (node (node (lf 1630343) (lf 425995) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 1103469879568367636) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 999917873928060940) (lf 1663051) (lf 1663051)) (lf 2039929)) (node (node (lf 2214731785) (lf 136347495612427) (lf 2214731785) (lf 2214731785)) (node (lf 4362477609) (lf 1103509465343000646) (lf 4362477609) (lf 4362477609)) (node (lf 47834326425623) (lf 828750302701420570) (lf 47834326425623) (lf 47834326425623)) (lf 3162383)) (node (node (lf 972878684649324680) (lf 14630469672) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 855787295844221082) (lf 6493992579054663139336) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025212113) (lf 972868789983297572) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 14966595743) (lf 126457259802696) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 7453160222693544607756) (lf 13624729795) (lf 13624729795)) (node (lf 16644907238) (lf 936857585955946544) (lf 16644907238) (lf 16644907238)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 1117015860944044118) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 936836692818788364) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718439) (lf 118760544862278) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1144016568994218042) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 1103486373048336416) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 828759098391920660) (lf 121509793800333) (lf 121509793800333)) (lf 2089087)) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 828739306377019400) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 882806692369694746) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 8043618172539877081226) (lf 15033794656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 972874285662470152) (lf 12953575611) (lf 12953575611)) (node (lf 15504007363) (lf 7305703377987562766374) (lf 15504007363) (lf 15504007363)) (lf 3539285))) (node (node (node (lf 1409359877) (lf 327687) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 9372063005305799114848) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 8560054939110678544396) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 118761216049220) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 13422362635) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 1103509463195516966) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 118761215655956) (lf 16040730831) (lf 16040730831)) (lf 17249018081)) (node (node (lf 1237015) (lf 13691486236) (lf 1237015) (lf 1237015)) (node (lf 12819161239) (lf 6124994647185017716744) (lf 12819161239) (lf 12819161239)) (node (lf 53332690034775) (lf 7305649331493499338784) (lf 53332690034775) (lf 53332690034775)) (lf 3457321)) (node (node (lf 121506572230805) (lf 15435874356) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356162593) (lf 936857583271591944) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726957799) (lf 8191237165519779430438) (lf 135805726957799) (lf 135805726957799)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 136350985551883) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 134704134160392) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013061) (lf 8191210129628363997196) (lf 119311039013061) (lf 119311039013061)) (lf 8523817079)) (node (node (lf 1695883) (lf 688139) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 134705745166440) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 118759605059606) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178761)) (node (node (lf 12416458901) (lf 136347495333928) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814629418) (lf 6125039683181291503624) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699612367) (lf 936856485370560544) (lf 140202699612367) (lf 140202699612367)) (lf 3506491)) (node (node (lf 2214846487) (lf 1144019866924777536) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 828743704692031500) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266164902) (lf 1044936280029069354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 136347495333899) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 1103486372243030036) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 7305586274501646270484) (lf 13893214411) (lf 13893214411)) (lf 25233924200)) (node (node (lf 10805715085) (lf 14630469643) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 16443441360) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 936836693758312474) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293455)) (node (node (lf 50031738724379) (lf 17046683688) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 6494001586253917896712) (lf 12953559227) (lf 12953559227)) (node (lf 123710025113761) (lf 7305703376888051138596) (lf 123710025113761) (lf 123710025113761)) (lf 3162439)) (node (node (lf 12819095703) (lf 1671254) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 6272586616372495335436) (lf 15235375299) (lf 15235375299)) (node (lf 16644907208) (lf 999917876343980080) (lf 16644907208) (lf 16644907208)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 136348502523915) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 17047322750) (lf 53330676293661) (lf 53330676293661)) (node (lf 112163609419970) (lf 7305604284502109274124) (lf 112163609419970) (lf 112163609419970)) (node (lf 15973761226) (lf 114361961480254) (lf 15973761226) (lf 15973761226))) (node (node (lf 13490069641) (lf 112162668757003) (lf 13490069641) (lf 13490069641)) (node (lf 57727112241161) (lf 1103512760522489876) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698537163) (lf 936833394820726804) (lf 14698537163) (lf 14698537163)) (lf 136904835801273)) (node (node (lf 11879587985) (lf 1144034160575987723) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 134705745428584) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794139) (lf 7305658335394219212826) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 87421711769747) (lf 105564659695680) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 7453232278088559411208) (lf 12684992669) (lf 12684992669)) (node (lf 123709622460577) (lf 891813892295540772) (lf 123709622460577) (lf 123709622460577)) (lf 3342663))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 1144050653250650198) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 7231871351402665394188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452495) (lf 14497218744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95118293082253) (lf 105558888153099) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1103478676735262756) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989720716) (lf 114361558532116) (lf 990906280989720716) (lf 990906280989720716)) (lf 140204310388959)) (node (node (lf 14161240211) (lf 85767544438812) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 5534689829625983565832) (lf 12819308723) (lf 12819308723)) (node (lf 999920078253867162) (lf 7305793443383040573466) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211553)) (node (node (lf 18143888187405) (lf 1035930175722176564) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 909828288926007304) (lf 12953575583) (lf 12953575583)) (node (lf 57731273482311) (lf 891813892429758502) (lf 57731273482311) (lf 57731273482311)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 136348502523944) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 1103463281693196296) (lf 12013854883) (lf 12013854883)) (node (lf 1477237857281687560) (lf 972874285930905612) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2007251) (lf 1044949476047650886) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 13690912779) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 1103486374122078256) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 7305631311597431685142) (lf 16040714439) (lf 16040714439)) (lf 3187075)) (node (node (lf 1237139) (lf 123155772080156) (lf 1237139) (lf 1237139)) (node (lf 1107989974287270054) (lf 936831194992132104) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701855) (lf 7305676353091263610912) (lf 69825498701855) (lf 69825498701855)) (lf 3211569)) (node (node (lf 121506840682637) (lf 109963645616186) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 1044949471886901256) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 118761215803430) (lf 128108608413863) (lf 128108608413863)) (lf 3457383))) (node (node (node (lf 73735) (lf 9060384820) (lf 73735) (lf 73735)) (node (lf 11544076420) (lf 134702523580428) (lf 11544076420) (lf 11544076420)) (node (lf 119311039013001) (lf 8191246158425383026700) (lf 119311039013001) (lf 119311039013001)) (lf 7986798679)) (node (node (lf 1695903) (lf 139646433132555) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1103490773510832196) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 972886381230080022) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 12416458889) (lf 1116998268757737512) (lf 12416458889) (lf 12416458889)) (node (lf 105016045559963) (lf 7231844327605877866504) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621381278) (lf 972886381901168672) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309887)) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 936830095748923404) (lf 5033730115) (lf 5033730115)) (node (lf 7047274537) (lf 114361558761520) (lf 7047274537) (lf 7047274537)) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 864776894657298443) (lf 286731) (lf 286731)) (node (lf 10625756967207516225552) (lf 15435874388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112163408068740) (lf 8191048000041778364428) (lf 112163408068740) (lf 112163408068740)) (node (lf 130857051963562) (lf 114362364133444) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 221195) (lf 102260353220619) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 134702523662358) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301387) (lf 936836693355659284) (lf 121510062301387) (lf 121510062301387)) (lf 2105589)) (node (node (lf 1204243) (lf 1144037459110920203) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 5460866824533992112136) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224209946) (lf 828755800259641370) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162395)) (node (node (lf 120407060603027) (lf 13423181896) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 828755799051681800) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397716005126304) (lf 936856485638996004) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244363))) (node (node (node (lf 1597579) (lf 11543052299) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 8191102043237306908684) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449944113) (lf 122060287705182) (lf 7449944113) (lf 7449944113))) (node (node (lf 112710479093893) (lf 12885426187) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 134704671260708) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 936856484565254164) (lf 7449731147) (lf 7449731147)) (lf 1153061708850118846)) (node (node (lf 46732801122323) (lf 10469408796) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577454265) (lf 828743704423596040) (lf 16577454265) (lf 16577454265)) (node (lf 15101305051) (lf 936859783502839834) (lf 15101305051) (lf 15101305051)) (lf 3195173)) (node (node (lf 1279039888305586188) (lf 13422362676) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325103) (lf 1044936277747367944) (lf 12819325103) (lf 12819325103)) (node (lf 56631493189671) (lf 999900283486847014) (lf 56631493189671) (lf 56631493189671)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 102266124582923) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1103473177297993736) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 891813890684928012) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 999917878088810570) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1671179) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1103503966308384816) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 828753600967917590) (lf 123709085573321) (lf 123709085573321)) (lf 3293443)) (node (node (lf 14563860629) (lf 102266124582952) (lf 14563860629) (lf 14563860629)) (node (lf 1107989973884518550) (lf 5903651732698609958920) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 105784551419033653416149022) (lf 882806692772347936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797)) (node (node (lf 8117288054694580748428) (lf 12482953274) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557105825) (lf 5534689831825006821388) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941383) (lf 7305703380186586021930) (lf 135805726941383) (lf 135805726941383)) (lf 3457393))) (node (node (node (lf 1122439) (lf 9328836660) (lf 1122439) (lf 1122439)) (node (lf 10847144904496058220550) (lf 134704671064076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 8560199054298754662412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114783975)) (node (node (lf 1140957193) (lf 1106006) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 134704134668358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119860928987282) (lf 999917874599149590) (lf 119860928987282) (lf 119860928987282)) (lf 3260685)) (node (node (lf 828750302433935496) (lf 688168) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911211163) (lf 8191075019440519381000) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 6494001601647080685604) (lf 193520556818464) (lf 193520556818464)) (lf 3440961)) (node (node (lf 10805829787) (lf 13422477384) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 8781316788803793485836) (lf 13624713411) (lf 13624713411)) (node (lf 66527500509225) (lf 936856486444302384) (lf 66527500509225) (lf 66527500509225)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 85767544340491) (lf 548899) (lf 548899)) (node (lf 12953329823) (lf 14630469718) (lf 12953329823) (lf 12953329823)) (node (lf 56630151028807) (lf 7231844329804901122060) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927727) (lf 1071964475802632260) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 12482723851) (lf 1269899) (lf 1269899)) (node (lf 1342097980609806346) (lf 1103509462121775126) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 121510062301381) (lf 7305658332095684329492) (lf 121510062301381) (lf 121510062301381)) (lf 2007229)) (node (node (lf 5570224147) (lf 16644137080) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 6124949611188743929864) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 7453277323980437848090) (lf 122610379350171) (lf 122610379350171)) (lf 3293467)) (node (node (lf 8043492070650799079562) (lf 1008926174841929818) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719620923932718) (lf 7231916385199915925512) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 6913024035) (lf 999917875538673700) (lf 6913024035) (lf 6913024035)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 9060401192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 7305676342096147333132) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974931) (lf 972886383914434622) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 109960223162440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 1103490771497566246) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 936857584076898324) (lf 14027448523) (lf 14027448523)) (lf 17249067257)) (node (node (lf 10537312403) (lf 105563585773596) (lf 10537312403) (lf 10537312403)) (node (lf 12819259559) (lf 8191020976244990836744) (lf 12819259559) (lf 12819259559)) (node (lf 15101304989) (lf 1044949473094860826) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 121506840682651) (lf 704564) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 936856483759947784) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 8191210143922015158310) (lf 131407277777123) (lf 131407277777123)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 123156845821963) (lf 10000375941) (lf 10000375941)) (node (lf 1315073083908046852) (lf 1103489669972656136) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 128107668906183) (lf 1044936278015803404) (lf 128107668906183) (lf 128107668906183)) (lf 1108019663920054450)) (node (node (lf 1695889) (lf 9060401236) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 16443375800) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 8560081966206000955414) (lf 123709085524113) (lf 123709085524113)) (lf 3482023)) (node (node (lf 12416376969) (lf 1409064) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 972862191034384392) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 1044936279357980704) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 8117414157133615890572) (lf 109964048269376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7121298999747529801888) (lf 6124985642184786214924) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394278) (lf 114361558712362) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391859))) (node (node (node (lf 1122313) (lf 1138740) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1103473178103300116) (lf 15503515811) (lf 15503515811)) (node (lf 1486230763019452426) (lf 8560289126291302236172) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 206716307161192)) (node (node (lf 3288473609) (lf 139647037456470) (lf 3288473609) (lf 3288473609)) (node (lf 4362477585) (lf 134704134701130) (lf 4362477585) (lf 4362477585)) (node (lf 52232641372183) (lf 7231844337501482516506) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 972878685320429704) (lf 15033172008) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855787295844155546) (lf 828752500516749320) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025179345) (lf 8560036937906308562980) (lf 123710025179345) (lf 123710025179345)) (lf 3178821)) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 972859992279531532) (lf 14161600707) (lf 14161600707)) (node (lf 15638249672) (lf 972886382974910512) (lf 15638249672) (lf 15638249672)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 1008892084880637963) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 15435874390) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 972865489837752332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 999907981276201030) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 1144016568389681163) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550774955) (lf 1103490771094913056) (lf 12550774955) (lf 12550774955)) (node (lf 990906280989769924) (lf 7305703368091958116372) (lf 990906280989769924) (lf 990906280989769924)) (lf 69826438225983)) (node (node (lf 10403111059) (lf 1144040758250029158) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 7453115184498247565320) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 891813891624452122) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 1286173) (lf 16644407416) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 8560081958509419560968) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 972874287675736102) (lf 15504007331) (lf 15504007331)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 1105960) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8781415867995595816972) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 1044949475913433156) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 13422911560) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 1103478677137915946) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 999917874464931860) (lf 13893198023) (lf 13893198023)) (lf 17249018049)) (node (node (lf 1252017190627065862) (lf 10469670940) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16577454247) (lf 828744803935240200) (lf 16577454247) (lf 16577454247)) (node (lf 69825498701915) (lf 828753601639006240) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 103914386186381) (lf 16643981364) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 972886380290555912) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 8560172046994641551398) (lf 131407277777095) (lf 131407277777095)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 139649520484363) (lf 13221666949) (lf 13221666949)) (node (lf 11544076450) (lf 134704671031304) (lf 11544076450) (lf 11544076450)) (node (lf 128107132035269) (lf 8560172032700990390284) (lf 128107132035269) (lf 128107132035269)) (lf 8121147495)) (node (node (lf 1302663) (lf 1138772) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 134706147819630) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 936856484699471894) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211529)) (node (node (lf 14563942549) (lf 864793387331960872) (lf 14563942549) (lf 14563942549)) (node (lf 1414164371814629402) (lf 6272613635771236352008) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621479630) (lf 972885282389524512) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522875)) (node (node (lf 4228128799) (lf 981890277923536960) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933327044768) (lf 7010429357724455305228) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 936857585553293354) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 9740205138888510980100) (lf 139647037456436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 22542605918217) (lf 1103489670777962516) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 972859992816402452) (lf 120410282221763) (lf 120410282221763)) (lf 141303956300009)) (node (node (lf 11879456909) (lf 14630871130) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 134705074274398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272265) (lf 7305649328194964455450) (lf 15101272265) (lf 15101272265)) (lf 3326223)) (node (node (lf 50031738740763) (lf 11543429172) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 828753600028393480) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490593) (lf 936845490522554404) (lf 141302345490593) (lf 141302345490593)) (lf 3211591)) (node (node (lf 14966579351) (lf 14631403610) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 6493947545257412608012) (lf 1613893) (lf 1613893)) (node (lf 16040878283) (lf 1044953872617766960) (lf 16040878283) (lf 16040878283)) (lf 85770966892555))))) (node (node (node (node (node (lf 286725) (lf 94568469200907) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 704596) (lf 53330676293649) (lf 53330676293649)) (node (lf 918844288368394372) (lf 7453178237092054122508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15973761194) (lf 118760007991358) (lf 15973761194) (lf 15973761194))) (node (node (lf 900799099506311300) (lf 102263641767994) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 1103469879702585366) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698504387) (lf 828750302298767380) (lf 14698504387) (lf 14698504387)) (lf 9445854497302812360888)) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 134706148081774) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 7453232287984164061210) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 102815008792731) (lf 981890283426496576) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 972868788104249352) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345375905) (lf 114361558663204) (lf 141302345375905) (lf 141302345375905)) (lf 3457353))) (node (node (node (lf 1597575) (lf 1144000076319801372) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 123159932829786) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986883) (lf 7305658327697637818380) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203773452463) (lf 122059750834270) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479126669) (lf 981890277923356683) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511147) (lf 1103489671851704356) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1044936278552674324) (lf 1695823) (lf 1695823)) (lf 140204310388927)) (node (node (lf 7748434236364146507923) (lf 10469310492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 5682263782215928414216) (lf 12416606375) (lf 12416606375)) (node (lf 999920078253801626) (lf 7453376403172240179226) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244321)) (node (node (lf 1279039888305635348) (lf 981890277923356724) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 17114341567) (lf 114361558433800) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616135) (lf 909828290939273254) (lf 61029942616135) (lf 61029942616135)) (lf 3440987))) (node (node (node (lf 2483200005) (lf 139647037456424) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 1103464381204840456) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 8191147079233580695564) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007219) (lf 999917877820375110) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 119860458373131) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1103489672657010736) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 972865490508840982) (lf 16040845519) (lf 16040845519)) (lf 3195139)) (node (node (lf 1302679) (lf 126454307012636) (lf 1302679) (lf 1302679)) (node (lf 1107989974287270038) (lf 972859992011096072) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909938767) (lf 828759099197227040) (lf 52232909938767) (lf 52232909938767)) (lf 3244337)) (node (node (lf 103914386137229) (lf 13691732026) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 999917873659625480) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 999917875672891430) (lf 131407143526599) (lf 131407143526599)) (lf 3260783))) (node (node (node (lf 188423) (lf 5637570571) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1103486371706159116) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 8781541968785162420236) (lf 128107132035209) (lf 128107132035209)) (lf 17114800375)) (node (node (lf 1695919) (lf 119855827861590) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 134704134651972) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8191246163922941165590) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 14563942537) (lf 13422362664) (lf 14563942537) (lf 14563942537)) (node (lf 103916399648923) (lf 7305631303900850290696) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144036915530023070) (lf 8560181050895361425440) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3350935)) (node (node (lf 4228112407) (lf 13691846728) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 972858892767887372) (lf 6644342851) (lf 6644342851)) (node (lf 8121032777) (lf 118759605272624) (lf 8121032777) (lf 8121032777)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 900805696441352220) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 16643981396) (lf 10805829789) (lf 10805829789)) (node (lf 112163609419908) (lf 8559982881516640485388) (lf 112163609419908) (lf 112163609419908)) (node (lf 1957999) (lf 118760410644548) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 981886979388424203) (lf 352267) (lf 352267)) (node (lf 10920940892388331929636) (lf 1103486372377247766) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724082829) (lf 828752501322055700) (lf 114912724082829) (lf 114912724082829)) (lf 2105565)) (node (node (lf 1543675923) (lf 15435874315) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 5534653800828964536328) (lf 3959840803) (lf 3959840803)) (node (lf 1558295504352788506) (lf 7305676349792728727578) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195163)) (node (node (lf 120409073885339) (lf 1671340) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956079) (lf 7453250292487068925960) (lf 69823350956079) (lf 69823350956079)) (node (lf 9445746396616225063072) (lf 936857585150640164) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3260747))) (node (node (node (lf 1335443) (lf 102263909990440) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 8560036924712169029644) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 860209) (lf 127557845844072) (lf 860209) (lf 860209))) (node (node (lf 112711552835717) (lf 1116998269764829248) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 1103509463061299236) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 972885281584218132) (lf 6375989319) (lf 6375989319)) (lf 1153061708849987774)) (node (node (lf 46732801187861) (lf 1035913683047710748) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416508055) (lf 7305577260705321746440) (lf 12416508055) (lf 12416508055)) (node (lf 14832853197) (lf 972888580521803802) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 88521223397525) (lf 1671220) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 1071957875511640072) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 1044936279760633894) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 105564659515403) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902627) (lf 1103478674856214536) (lf 29139809902627) (lf 29139809902627)) (node (lf 119311039013063) (lf 909828289194442764) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859795) (lf 122060287901790) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1671307) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1103509463866605616) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 972868789043773462) (lf 123709085556937) (lf 123709085556937)) (lf 3318163)) (node (node (lf 10805764233) (lf 11543429160) (lf 10805764233) (lf 10805764233)) (node (lf 1581241) (lf 6272586614173472079880) (lf 1581241) (lf 1581241)) (node (lf 105785658228184424664121374) (lf 891813892027105312) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565)) (node (node (lf 8117414157133615939732) (lf 119859250413626) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288670369) (lf 5682263784414951669772) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 972874287944171562) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 1237127) (lf 119852807651339) (lf 1237127) (lf 1237127)) (node (lf 10847144907794660253702) (lf 1103509461450686476) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8560262138234951729288) (lf 8781559983183671934988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2089207)) (node (node (lf 2214731789) (lf 704523) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 134704671539270) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 8560289131788860375062) (lf 186922681647172) (lf 186922681647172)) (lf 3293453)) (node (node (lf 972865490509791368) (lf 136347495596072) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 102816351084699) (lf 8560009900915381501960) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818464) (lf 828753601907441700) (lf 193520556818464) (lf 193520556818464)) (lf 3506497)) (node (node (lf 10805829783) (lf 119860189937736) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 6272568601973985820684) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915977) (lf 972885283463266352) (lf 136904835915977) (lf 136904835915977)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967367708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1117012562409111638) (lf 15100813471) (lf 15100813471)) (node (lf 56630687899719) (lf 7305631306099873546252) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291535) (lf 909835988728627270) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 1116994971229945914) (lf 1400971) (lf 1400971)) (node (lf 10994520702000933650442) (lf 1103490770692259866) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 936839991890591764) (lf 114912724033677) (lf 114912724033677)) (lf 1810621)) (node (node (lf 10403094675) (lf 17046757502) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 6272523563778688778248) (lf 1466515) (lf 1466515)) (node (lf 121510733439131) (lf 936845489851465754) (lf 121510733439131) (lf 121510733439131)) (lf 3326235)) (node (node (lf 8043618172539944263818) (lf 14631141466) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732696719620923834398) (lf 7305703361494888349704) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1594330349826490402) (lf 828755801064947750) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3424597))) (node (node (node (lf 1089541) (lf 5771689995) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 139653010145376) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 7453250294686092181516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 118761216000062) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 109960223178824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 134704134406182) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 972886381095862292) (lf 14027448519) (lf 14027448519)) (lf 17249067233)) (node (node (lf 10537312389) (lf 9371810766343270563868) (lf 10537312389) (lf 10537312389)) (node (lf 12819259543) (lf 5682272789415183171592) (lf 12819259543) (lf 12819259543)) (node (lf 14832738461) (lf 1071971070859132954) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 86322065875085) (lf 14630469684) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588751483038) (lf 972885280778911752) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608643271) (lf 936856485773213734) (lf 128108608643271) (lf 128108608643271)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 1409031) (lf 11074117765) (lf 11074117765)) (node (lf 1315079680977813508) (lf 1103490769484300296) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 119310502125705) (lf 7305766414088694906892) (lf 119310502125705) (lf 119310502125705)) (lf 2040053)) (node (node (lf 1302667) (lf 5772050443) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 16443441336) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 882806692101259286) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3514795)) (node (node (lf 14563860617) (lf 119852807651368) (lf 14563860617) (lf 14563860617)) (node (lf 1531963) (lf 8559982879317617229832) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 7305766425083811184672) (lf 140202833862863) (lf 140202833862863)) (lf 3391803)) (node (node (lf 1302559) (lf 13691781184) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 6272559594774731063308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8781695141208057757862) (lf 118759605223466) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424627))) (node (node (node (lf 40134925950981) (lf 126452897726516) (lf 40134925950981) (lf 40134925950981)) (node (lf 15503581351) (lf 1103478675661520916) (lf 15503581351) (lf 15503581351)) (node (lf 1486237360290619402) (lf 8781650055176219508748) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 206716307161192)) (node (node (lf 3288604689) (lf 139646433148939) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 1103503968053215306) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856248672326) (lf 7305631313796454940698) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244303)) (node (node (lf 972878685320413320) (lf 15435874344) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 846779546229620890) (lf 7453223270889304653832) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179297) (lf 828759099465662500) (lf 123710025179297) (lf 123710025179297)) (lf 3227973)) (node (node (lf 12819095707) (lf 139651399532616) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8559964867118130970636) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093896) (lf 8560181059691454447664) (lf 136355080093896) (lf 136355080093896)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 10469212167) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 16643981398) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 972867688861040652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 1044943977549987910) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 112163071459339) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 134704671227936) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 8560081965106489327636) (lf 936861435992506508) (lf 936861435992506508)) (lf 1720444884563640414)) (node (node (lf 12013723795) (lf 1144050653854679160) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 972854494452875272) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 909828290133966874) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 18143888236565) (lf 17047060606) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 855785093397463048) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859779) (lf 8560081975002093977638) (lf 1859779) (lf 1859779)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 327691) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 139653412798566) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 7231916387398939181068) (lf 57729259986953) (lf 57729259986953)) (node (lf 1666396739890462770) (lf 999917877686157380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385041) (lf 1117002667811340360) (lf 385041) (lf 385041)) (node (lf 846771849111306380) (lf 134704134438954) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 6272586621870053474326) (lf 14966972619) (lf 14966972619)) (lf 17248821441)) (node (node (lf 10256777031044682629126) (lf 10469687324) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 7231799291609604079624) (lf 16577454231) (lf 16577454231)) (node (lf 53332690001999) (lf 7305658338692754096160) (lf 53332690001999) (lf 53332690001999)) (lf 3195179)) (node (node (lf 121506572230797) (lf 17046683700) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028256) (lf 8560181037701221892104) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777063) (lf 936857585284857894) (lf 131407277777063) (lf 131407277777063)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 105557411659787) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 1103503963624030216) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 7453376395475658784780) (lf 114912455598217) (lf 114912455598217)) (lf 8121147479)) (node (node (lf 1433735) (lf 136348502523988) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 134704134602814) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 972885281718435862) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227913)) (node (node (lf 12416360585) (lf 981886979388424232) (lf 12416360585) (lf 12416360585)) (node (lf 1414164371814563866) (lf 6493974564656153624584) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 8560172043696106668064) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162431)) (node (node (lf 6375612447) (lf 12885606464) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 7231790286609372577804) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908841) (lf 882806693846089776) (lf 1908841) (lf 1908841)) (lf 3408249))) (node (node (node (lf 79791760605864921497911300) (lf 139646432870411) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 1103490770289606676) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980291) (lf 828747003763834900) (lf 13758980291) (lf 13758980291)) (lf 141303956185305)) (node (node (lf 14026940557) (lf 1117012563415990362) (lf 14026940557) (lf 14026940557)) (node (lf 105564995961004) (lf 134705745363048) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950553) (lf 7453223280784909303834) (lf 16711950553) (lf 16711950553)) (lf 3195157)) (node (node (lf 85231410240267290920763402) (lf 1409076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 7010510420318724866056) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 972874287541518372) (lf 123709890961617) (lf 123709890961617)) (lf 3227975)) (node (node (lf 14966841503) (lf 15034056800) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 828747003226963980) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040878251) (lf 882809992917844030) (lf 16040878251) (lf 16040878251)) (lf 9060024331))))) (node (node (node (node (node (lf 548869) (lf 85765396856843) (lf 548869) (lf 548869)) (node (lf 10625612834976808796176) (lf 14630469716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 918844288368394372) (lf 936833394283855884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15973564586) (lf 891820490707484740) (lf 15973564586) (lf 15973564586))) (node (node (lf 1138699) (lf 102260219002891) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 1103473178237517846) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 7231844334202947633172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9445854497302812229816)) (node (node (lf 14027202705) (lf 1117015860944044043) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1103509466953613406) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275530) (lf 972868789312208922) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293463)) (node (node (lf 120407194837147) (lf 1008911881190768704) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8560036922513145774088) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 118759605174308) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162443))) (node (node (node (lf 1204363) (lf 1144000075715018763) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 9150593986731289870426) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 7453232280287582666764) (lf 127007083520195) (lf 127007083520195)) (node (lf 1144045712428351662) (lf 127557308973160) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112711552868493) (lf 1008911876090232843) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 1103490771363348516) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 7305766418486741418004) (lf 5302214727) (lf 5302214727)) (lf 140203773386943)) (node (node (lf 1220629) (lf 11544002588) (lf 1220629) (lf 1220629)) (node (lf 12819308711) (lf 5903624711100845686792) (lf 12819308711) (lf 12819308711)) (node (lf 990912328639266970) (lf 936857584479551514) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277089)) (node (node (lf 1279039888305635340) (lf 12885426228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200686117039) (lf 118759604944904) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029942616103) (lf 114361558679590) (lf 61029942616103) (lf 61029942616103)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 11543150603) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 1103469878763061256) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 8560081960708442816524) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 8560289158177139441734) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 123158993305611) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 134704134488112) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 8560009908611962896406) (lf 114912858317001) (lf 114912858317001)) (lf 3252619)) (node (node (lf 10671546515) (lf 136349911810076) (lf 10671546515) (lf 10671546515)) (node (lf 1107986675349635222) (lf 8191029983444245594120) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 7305703374689027883040) (lf 69825364451415) (lf 69825364451415)) (lf 3309873)) (node (node (lf 121506572181645) (lf 12482936890) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 1044953869933412360) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 8560289140584953397286) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 319495) (lf 9060401204) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 1103490769752735756) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 128107668906121) (lf 972888579582279692) (lf 128107668906121) (lf 128107668906121)) (lf 16712130791)) (node (node (lf 7600842271574581133446) (lf 119852807929867) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 134704671522884) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 118761215672342) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 14564139169) (lf 1671208) (lf 14564139169) (lf 14564139169)) (node (lf 103916399583387) (lf 7453205256490795139080) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 118761215754272) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 6375596055) (lf 1144026468960944200) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8191020978444014092300) (lf 5033746499) (lf 5033746499)) (node (lf 8121032745) (lf 1044936280431722544) (lf 8121032745) (lf 8121032745)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 112160655245323) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 17046683732) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 8781343810401557757964) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 999906881764573252) (lf 8523735143) (lf 8523735143))) (node (node (lf 614411) (lf 1008908580172857402) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 134704134275094) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 936838892378947604) (lf 121509793849541) (lf 121509793849541)) (lf 2105533)) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 5682227753418909384712) (lf 3959840787) (lf 3959840787)) (node (lf 12765570287405265141786) (lf 7453250302382673575962) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244315)) (node (node (lf 120409073901723) (lf 1409108) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956063) (lf 828759097586614280) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 972886382169604132) (lf 1859683) (lf 1859683)) (lf 3342667))) (node (node (node (lf 1597587) (lf 105557411561483) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 9372063002007264231514) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 828755799320117260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317522337840) (lf 130856380727406) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 112711552966797) (lf 1144019867529101376) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 1103478676869480486) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 8191237155624174780436) (lf 7449731143) (lf 7449731143)) (lf 1153061708313116862)) (node (node (lf 46732801122309) (lf 102265050841116) (lf 46732801122309) (lf 46732801122309)) (node (lf 16577405095) (lf 936830095480487944) (lf 16577405095) (lf 16577405095)) (node (lf 14832853149) (lf 8560199061995336056858) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 88521223397517) (lf 688180) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325179) (lf 7453340364479616499720) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1071957877524906022) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 11543412747) (lf 11074084997) (lf 11074084997)) (node (lf 29139809902597) (lf 134702523547656) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107132035271) (lf 114361558466572) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859763) (lf 127557846040680) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 136353133035531) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 134703329247300) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 8191102048734865047574) (lf 114912724066449) (lf 114912724066449)) (lf 3326211)) (node (node (lf 12416458903) (lf 119858310889512) (lf 12416458903) (lf 12416458903)) (node (lf 16711688377) (lf 828747002958528520) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 909828290536620064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506485)) (node (node (lf 8117414157133615939724) (lf 123157785346106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197695665) (lf 5903624713299868942348) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 8560081977201117233194) (lf 131407143297191) (lf 131407143297191)) (lf 3506545))) (node (node (node (lf 1368199) (lf 425991) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 1103464382010146836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8560262142083443769480) (lf 999913475881549836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2023655)) (node (node (lf 3288473613) (lf 136348502523990) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 1103503967784779846) (lf 35737416622121) (lf 35737416622121)) (node (lf 186922681647124) (lf 6272613645666841002010) (lf 186922681647124) (lf 186922681647124)) (lf 3326221)) (node (node (lf 972878685320429716) (lf 704552) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 855787295844221098) (lf 6125057697579801018376) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 23623114784) (lf 7305658340891777351716) (lf 23623114784) (lf 23623114784)) (lf 3522881)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 7010438364923710062604) (lf 15235326147) (lf 15235326147)) (node (lf 136355080093896) (lf 8191237171017337569328) (lf 136355080093896) (lf 136355080093896)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 85767678558219) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 15033172054) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883331) (lf 7453205258689818394636) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503584176538181550126) (lf 114362498351174) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1663115) (lf 1116994970222805003) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 134702523744288) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 8191102047635353419796) (lf 121510062301325) (lf 121510062301325)) (lf 140753864720572)) (node (node (lf 12013707411) (lf 17046683659) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 6493884492663606050824) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 972874286870429722) (lf 121510733373595) (lf 121510733373595)) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 1117012565899018330) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732696719070832476190) (lf 7453277314084833198088) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1892579) (lf 828759099599880230) (lf 1892579) (lf 1892579)) (lf 3490133))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 9371981940512506298464) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 8191120057635816423436) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 936857587298123844) (lf 811091) (lf 811091))) (node (node (lf 7527046286980976582794) (lf 13422362631) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580123812) (lf 134704671277094) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 8191246162823429537812) (lf 14966989007) (lf 14966989007)) (lf 17249067201)) (node (node (lf 85771907383428) (lf 109961632350236) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013854871) (lf 5903633718300100444168) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 828752502127362080) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 103914386186389) (lf 15033172020) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 8191237149027105013768) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 972885282792177702) (lf 128108608643239) (lf 128108608643239)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1409035) (lf 13221601413) (lf 13221601413)) (node (lf 1315079681179164676) (lf 1103492968507588616) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128106595147913) (lf 7453340366678639755276) (lf 128106595147913) (lf 128106595147913)) (lf 2023543)) (node (node (lf 1433739) (lf 119852807913483) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 134705074077790) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 114361558548502) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3383707)) (node (node (lf 14564139159) (lf 426024) (lf 14564139159) (lf 14564139159)) (node (lf 34638576050203) (lf 6051252706886319079432) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 7305793446681575456800) (lf 140202833862815) (lf 140202833862815)) (lf 3440955)) (node (node (lf 2214846491) (lf 12885590080) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 6493920523659648335884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 999900283755282474) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506547))) (node (node (node (lf 40134926016521) (lf 136348502523956) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 134702523645972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 7231799298206673846292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 25233924214)) (node (node (lf 9731940489) (lf 1008926169741606923) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 1103509465611436106) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 7453205266386399789082) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260687)) (node (node (lf 1269787) (lf 16643981352) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8560027915313891016712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345490641) (lf 7231916400593078714404) (lf 141302345490641) (lf 141302345490641)) (lf 3293509)) (node (node (lf 14966579355) (lf 1671252) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8781325796003048243212) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 118761215885360) (lf 136355080093896) (lf 136355080093896)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 10469212171) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 17046683734) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821732469624815622) (lf 6272640659568023879692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718415) (lf 1071965575314260038) (lf 17114718415) (lf 17114718415))) (node (node (lf 1206973497100812292) (lf 105558753935371) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550758563) (lf 1103509462792863776) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769868) (lf 882806691967041556) (lf 990906280989769868) (lf 990906280989769868)) (lf 1720444884563640382)) (node (node (lf 14161207443) (lf 1144050653250650123) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 8190984947447971807240) (lf 169328347856916) (lf 169328347856916)) (node (lf 120410684874907) (lf 114361558581274) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 18143888236557) (lf 981886979388424244) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117051) (lf 882806691161735176) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859747) (lf 855785095410728998) (lf 1859747) (lf 1859747)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 1138728) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 139654620758136) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 7305703363693911605260) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 8560289157077627813956) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 1144024265575612488) (lf 647185) (lf 647185)) (node (lf 846773498580074636) (lf 134704671309866) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 7305604289999667413014) (lf 16040714443) (lf 16040714443)) (lf 1157564758855778496)) (node (node (lf 1252047977422446598) (lf 8265123215508996046876) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 16577257623) (lf 7305586267904576503816) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701911) (lf 972868789714862112) (lf 69825498701911) (lf 69825498701911)) (lf 3244331)) (node (node (lf 88521223348365) (lf 8043645209526441345082) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 972888579313844232) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288199) (lf 972886382303821862) (lf 135805324288199) (lf 135805324288199)) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 109960223064116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11074289796) (lf 1103509461182251016) (lf 11074289796) (lf 11074289796)) (node (lf 128107668906181) (lf 936857583540027404) (lf 128107668906181) (lf 128107668906181)) (lf 8523800679)) (node (node (lf 1695879) (lf 136347495596043) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 134704671473726) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 8560172038198548529174) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260681)) (node (node (lf 14563844233) (lf 12482723880) (lf 14563844233) (lf 14563844233)) (node (lf 1414162721943142426) (lf 828750301493461000) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621479582) (lf 7453376406470775062560) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244351)) (node (node (lf 2080595991) (lf 119859653066816) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 7305577262904345001996) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 891813893100847152) (lf 8121032807) (lf 8121032807)) (lf 3424633))) (node (node (node (lf 9740205152082650513412) (lf 864793387331960843) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 134704671129620) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698520779) (lf 7231817312605183361044) (lf 14698520779) (lf 14698520779)) (lf 141303956185273)) (node (node (lf 11879456905) (lf 1117012562409111563) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 134706148016238) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711885001) (lf 6272640667264605274138) (lf 16711885001) (lf 16711885001)) (lf 3162391)) (node (node (lf 85232590831888008332066826) (lf 126455380754484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 7231871349203642138632) (lf 12953559213) (lf 12953559213)) (node (lf 123709890896033) (lf 8560081973902582349860) (lf 123709890896033) (lf 123709890896033)) (lf 3260743)) (node (node (lf 1318945) (lf 15436709990) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 7010456379322219577356) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040681643) (lf 891817192172601406) (lf 16040681643) (lf 16040681643)) (lf 13691314187))))))
set_option maxRecDepth 524288 in
private def p27267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15d40f885629f5b3c543b1c7ad0ec50f6e346869507a90f4e1ed868f07a51e3e3b2878e8e171fa4385413b821a04ea7d5c2bd1f5303ec1814fa7812607dc7cf4fa58472097a39ec0cf01a6159214ac73d05291bde035804f0109032637b80c89f4713ec2c64fa1820e12d40734f9f820e3e7625b80e68d9b1b3404f4f9b85ba0c0a783c0630192018c7834f998772081a7cbc7790db13e560a7834a9f2701bc22785c308653e461f384769ddb0b2c77647d9820e1df23c4c7eb0f111df604a82d701cd1bc603180c90de21fa436c807d000a098a37ac0c90de21bd43f487d90db21df403d800708353e3e07d8f8d80de0b64073472d8db21fa43968eec9f17034c07282fe9f1300dc04f4f099e1203227c3c0d306051cfe36e873e9ef703cc2538f7a9f0b03cc25685a91ef53e0e06486f50dba01f27c0c58309b91bee37d80c89eff018c09e4f7d819e038417f4f7b851610f4363c0630d8d1d8606486f70f8e1d841c84f7981921bdc3e38761072d3dde37880c884c7098c13447d38fda1f4c31e4f758b063dce22684dc9ee30fa42024f6f80c609ec01d80789edb1b743a24f6b81e209fc162800e9def018c01e843f00f51cd60ea80cf01c21a6c1ca83b70605003e0318f150f5a1cd4133800f000a3bda78ac0630dc21c1c78a4f099e1209b23a0c7ad0e813da607284dc8eeb1f643ba4f6784760aea3c1c7650f053d961e183028d9b1b340644f6380aa0aac7b0c23b04b11bce37980c89ebf3cf41e04f5d81f60bea7adcf2f040d026e03180eb013601ec7acc6dd0dd13d5e088813a85230d5c1484f5589ca14e42844f538a7228d27a8c1f51e9f0b6c1da4f4781c23d1a39cc08d05210a3614687390fc53d361c583ba9e971fcc3aac7ed0ea93d2603180f103b2081c09d87030e493d1e06783029e8b040c181442d80e212d41f4842c9e871d043d686ec9e830b641814f25812203ec1588f249e7f089c2c64f3d8fbe1daa39cc7cd0e711b5636a879689bf137c2b546758cb219d279dc7f30f471fb43d14f3985e20eea3efc7e10fbd1be637c80c88f3f1e7c3dc87f68f271fb43c9475386120c7a36bc6d70ea53cde330853f0d413cd6184831c8fdf1fc43f78eda9e6704447854f2b8972039a77ec3091e55185603386f70e66032430a826e8e7b032477e873c8e771fa439d4f31846616b413747318fb21cc2797c7250dbb1f6436e4f2780ce09fc7934f2d80ca04ea785c06501923c2c0a04f2b863a3b141ad4f298fe21d4a793c03900f11b9e3f586e69e4b01540584f238e5e3c663f5873c9e133c243984f0580ce3c62366c6f10fd21b92361c72d0e6a1b0c36686d90f023c12790c6f501911b1e06486f10dea1b0c36386d90efa3c16782807c9e3f032420e86f51e3b1f643be4f1b8e6a1eb43c04f19846609a278bc3e709e6108a78ac079000604ea742c04f1d091d0e04d82f50dce1fac3a14f13812e3c4625980e69e1f3c2c0644f0d9e0e0322381c7d90e053c2e3818f098fb21bd2783c6f71d3604ea3a3c6cd0e8d3c16003841c8dff1fa437f424f849e25f2781c065007603c4775c07901923bac36c47118f8e1c42778cef101913bce779872c9e03077c09d4eff8fd21cb2386c7eb0e191de63f487789dfb1fac379478d8e221f1c3c64efb8e420822778cef10df1065604981949df3033c17d47058e0a1f1c3994ef7827601e477ac6ff1de71fa436c46fd8fd61bf2778c2671ddf1b3439a42638e6a032436686f884b7096c00e82628333024c0cc4eed8466099a0ccc11b03313bae3f486f08f9701bc172823904ed1b4e36987ca9dd3196434f8ee79cb619ca772c07107d210c222ec05108b93b8e04981989dc3038c1da4ec59d8a1d4a76fc243048a194a75ac3810a6a3ad236ac6d50fc93b760bc81a49db719643504ebb9d761d4a76cc7dd0e971fb43a546d18fbe1b443b583ba9daf0bb41dd4ed589c213ba769c663082a13d2768c0e50ac53b3e3348ecd8caa1aec1a786869d9708f401946d78dae1d9a764c56b09c21ed4763c79509dd1d363a683bd0da21daa762c7f10e911f563ea863c8f2b1f843ca47a18f421fc438b4ec38cca1aaa760c7a70f721d6275fc7911d7b1fc43d04ebb8fe21f6a3cdc7f10f353ae638d8eb78fc21d3275ac21d014a073a759c3810d2d3ac617082a09d5f15a426fc7df0fc21ed226ac4d501a6137a756c6b30d093aae27084ec9d53006c01784049ce70fc47394ea786f60dd2752c0cf01a615723aec7e90eb93a8e35b8ea186fe1a5a74fc07108593a763bf8e9b8f8e1c122dfc5b50b7e194a11fc0d901be00ca11ec23d047e194a74cc071097610b274bc6650ab53a5626280e69d2704642754e918a62127a747c4b71d1b07c42ae4e8b8cce1a22744c02f026d3a1e29884a29d0b01ac23280849d07195433286869d0315e473fc4b709b939f603580ff010939ee08183009cf3040c73bc3cd060539d616e86269ce7025c25d84869ce316142bf86969cdf15dc2b886969cdb025c1f58e6c8abf12d4038844507d210ba2adc55f01c6156a734c4b51cd11176035810108ba0212736c4890966121a735c4b508a210b2734c45109b9399e3218e658a6a398e1c186969cc314d434b4e5f84820a8272ec11902460732265c4cb09a6039a72dc7db1cb31fc43f74e578cba19da72ac1230325394e29c84e50a0d) (q (ReplayFast.packedGroup 6 0x194a852c2f906fe029c15d50a3858608bc14950a1895e169420e509f81ca034c13b801d0109103625d840c9e1f0764787813ea13b0dac758430581f602d217ec30501a20bf284dceb70ed542661cc831106dd425e29a80af03a542562c4858b09f61362849c9bb0bce255a848d09107b941161c39044a1233f942c647f589c21fd2847c53f211b3cdc845c56b21131edc3fb47f59e6e13bc3ca87f4a10f1aec34b5085822a0642841c7190f65420607e84daa0ff0d4c343440d87e210ba201c403003e103283ec0fd016941ee02b849107d6101283cc53b0ad5143e2a3850ea0ef0e2c1ae50758eae3adc3a9507385363a9a834d06909dd41c611083d6a0df0e1c1b850558a5a4152835c52f20d541b63d98568a0d70634291450b8a76142a834c7970fca19da833c08b011e4104763c4e31d8e1e92832c63b06bd418e32c8676a0c30b841da505f89de049c0e9905d83fe15ba82dc6490a4141661bd86969e7b197433b821f9e7a0ef2108c21f0422039a82bc12d0351415623f8520a0a70e1c1de50519e521c5a827c29b0c09413614d836ea0970c241af504981160224823c203034d410e7aa90430f4941160ff83d6a0871f7c33b504189c614323c0c0670f023c74777903f9e42002c134503d811e12ac3c3503b812203e407350398a5a149a81bc3e9088e3a7a81ac057016540ce02c825ea0630a2c817c3e7087a40b620e8f9d9f2e01f274ec1f1020a3e723e6c06509e61f3474e813ca05700fc03280ed205204ec37f86e4a053068c04e5027858e0ee41c85025807a03cc145843f00f9408e2cb86028ec30b1c1dc8760a04303bc021809ea03f03bc02186cca03b14cc0e9501b807a10ec20e90199f2e01ea80bcdf31bdb10ec6f6501598da16b462e5013809602ca808c1f302360642807c51b1ca9403616d82fea0170ee40ed8f5aa01307947965007832206540918520a00b041c17f5003807601f27bcc59f1ef14006281855c8b9712dc2b145c58b8a172c32943f587ea0fcc3294295811a0b341ab82949fff0b6c1e18ff49ffb0f441e586969ff712d42174ff9896e118c26e4ff7845a3e847b74f1b9e3609aa7fac10706051126224842e9fe701b40fc80e69fe30f1c34b4fef9eb2027277dc6ff1df53fb61da837d1fcd3fae16e82fe9fd3119c0b74fe786220dd21cec39d01cd3f9616d81fd1f3d3a560fe8e949fc7189c7f0c5970c113f7e1f0841a9e4f07e40368f269fbb08247edc09d0dce1c8a7eccf1708113f3e2628fce867b0cf419a86529faf130421a4e9585d23a527eac4c108653c6e78d84209fa73cbc1044fd189823a7a7e7c6a71f713f3618483589f9700c412f4fc9896a3a7a7e3ce9b0d913f1634185f89f870ad434b4fc18d063efe2d085f69f7b13cc09e4fbb8f0e3bea7dcc2e90c4d3ede01182589f431b6477f82669f23130c0734f89870207327c2c3e9089210227bfc3b71e913dee2b385009eef03f424a80b49ed70fa42044f43813a3d0c1494f318ede0ef278bc3ef07da194a784c0791e073bd47804e838d663a0a744c7b70ad11d0e07780410e850d2608284d686830d0432583488fe309b478d841c828307a40a047ed803e3a223a1c0890e851b3604486cc84c7019c13147eb80ce3c2230ac2d30c291fa60478f7a8fc30b147c246c380d21b0a3ebc1d91e050a4604682908fab023c7c847d180d23cc23e6c4a91e2d026e044809a8277076409d47c980e23e823e3c1d91efd1f0e0ec8f6a8f8302247c4407d80c601f203cc06300f101fe031807e80f7018c03d408180c602020bec08b02f9099e0338266813f022404f4293811a0a4a0bfc08b02fd06060458180883f01a420f441d80d21072239c08f08e5106e034841a884701a4211442180d21082135c06704d509be033826e84d3019c134426d80ce09b209ec065027904fe032813e88eb023c23a409d8112027223bc08f08ed1ee63f087d48f3b1f843ce47198fda1c623c3c7e91eed1b063f486c08ee31fa43c3476f8ee21dba3adc7710eb51d463b887508e3f1dc438f47b78f721eda3d3c7b90f4d1e5e3dc87968e3b1ee438e47bd8f9a1f0a3c2c7cd0f091ebe3f887bc8ecb1fc43e045958eca16523d6c7650f5d1b3e3d686ce8f7f1eb43e447ab8f8e1eaa393c7c70e4d1b163f586c48e571fac395463d8fae18f23dec7d10c7916563df85948d9f1ef42ca40158d9e0052365c6cb00291b2636480148d8b1b1400a46c18d8200527adc0f100c63d6a7dac35703c20b341c84eed80ce3bb2780c11100ca3c027d8c1d71f613e4e25a8f929d6302547584ead8caa3ab2745c6551d1539ae0388e6a9cd304047344e81820a3a02243c097090d02d604880b484ef01bc13b42a1812a0a8272fc0951cbd10be038842e8167024405940b1812202c205bc091016d021603580848d0b195434246898caa1a22343c6550d0d39560498e548327024c0c94191812606420cbc093032d10c60388430886701c42194e9987e23a6273ec04f1cf93a160808e849f671ad434b4f2785d23caa396c27f01ea0b14033872d1e4d3d6e7ad80789f63022c087819d02f93de62ce80329eaf125426c4e8f81e63c9a0e5c6410c1107260e586950391152616380f507720bd22a2c1e100ce3d5a1cbc5791d1d05062a28f0b028215243838763072d15162a385451ef110d603884349f5f) (ReplayFast.packedGroup 6 0x2e928b1c66d22c5463e31885ae9c6332bc41b8e3108760fec03891990ae6463a8ccc07102c24612718ccaf106e10dc01280171c6215cc0b084091c15447e88f8752a31f058470d4e31886e463a6f7ce311ffe37ba8c7d12702c2383a8bcce0b0ae6383a657d179195d463621b8500996f09ec6c24caf80d6463c6578437224e10ec21b80df019a137471c4caf886e037c066807122f24632655c4370bf1323e038806f1b7d20de41b8071191e32ca64ac437224d323e0388837196e2ccc2b98cb4966710dc8aa48379666176421b8cab22aa20dc8ad8c8e906f01bc64a827b106d32ae21b8b330876009400b8caf2332102465551998ae6449c6564cafa24e32ba11bc0df019a136211ac237046a1eba8cac5ad05a63c8478e842300223c2a599c06b16562ccc593816716612cce0358b3300da07fc0b691790ae62cba2ecc43701be033403585670bb2465426e8b2ea32f1dfc78e8e9b1e42002409e51958ace46525d9c439176546562ec843701be0334035919509ba2e928cac1610bb201ac8c7c0df019a10dc26e8bc0a317008400b8535026d45b68b68b869de30b140308ef0a30f104c13445d9a31617640b091868bb317642ee918f1d5e19e28c9c7890e5d4646168800ea31f462c21b8dc901be0334037802309ba370c8198d9104f6210a2ecd18b230e10dc06f80cd00e217640b0918d89ba39022ecc43d2316461c21b80df019a058426e8e4e8bab176432385d4a31710dc06f80cd00e2462c26e8cb2a31710dc21d9155224e32aa8c4c025002e102453d5187886e037c066917909ba388a8c2ce17230710ec7054cf5838a02c2601cc0319ea068460a4c038346067460151818cb21a728bfc47f0c0545f61688f0ea2f702bc2515179886e45de6e485009e67077c799516b8fba1d2c18e5123a24619e2592cb11164e2c2c0cf8b24962345ac58881a1169545ae0d1819d161d40b6009800520593ab63328eaca2bb07fc0b5515786fa45aa406c80d1165449e01280170811406e334834f224d366617883c09adf0f8480d4b8180e201bc0358b811ade0a146cc4dc986a23722728cff51bf139260358bc49b93455c71580df01b6372435985629b93037c06d86870cca158a6e3c26f0e0a04f26e0ce491b8e37042d28dc89c93394472385a71c9139462d485ad1ca1455e8bb868322ba037c06d84ff0ac6455a8bbc35122ba45da406c80d025a217a8bbc0dd01b601bc03683410cd20d1c8938311076945d674486a0a2e7183c34e4e899d121fda8b8c3bb22df1dbc3fc516d84f22e6a84bc383212d45ae297818d039945a606e80cd0605459e2978696a2cb1e643a9516380de01b41d7916186220d2a6bac27f04f635d28aec4ff06a2455c06f80db0aba1acc32a80cd004a005c8ae84dd22c210240358ba500e2385c705843b106145860358ba500e2385c0368cd701ba0334030827f04f6378c6c2830305fe0a8c158837f1ba6313c34b82cb006e03ac28885131c42347c25381df0d99457e038806b174209ec6c1515d81be033403784dd1b4d456e00b802304bd45662b4879b0f61455e712915581be033426e515380de01b41d28340a2a3037c012848b0a2e121a883c693220d453e2ff86010ba1409e0ed90268d871b0c134514d8a5e074a8a5c41d018e09a23bac7750f15452611f842ea28f130c21751458b86439a8a1c61b0b2e17428a0c66d0d55146e28d8ee29cc30df4730513f83be044409e43f987f2194a89ec0cd01960fac02d8032a2770b2c137513980b6102a89bc0f70109087e10f8678a10b06dc84251358706073c80e9133822a3b8a84cc379213144c6036806b044e05b2887c06f04ee00a407341a78f42069a750c66b0d5118d635e8ea08c6718cc31a910ea21719b41d2910aa25f11fc250512d870602bc15d4fe1812e02547f0512b96f6368421d8da2a253199c893c6bb0d0944967e3813a990b14d424f4c7d990a31f40cf8bd8a22f14ac88b51238fba1d2c3a95121863e447e3a887e70ced44760488095220a0ae2889c3810122024c889511b8bce20fa88cc7dd0e963cd288bc0970126154429251158bce19ca889c5330442073a888c4e309dd443e277831f0f331d443cc510d806e01e2885c6b70d5916ce2d98652a213024400c80950052441e12f82bca05f129c8175105803200a412f51038d9e1b2a880c53b0a1143fe01b807b1eb21f0287ec21907ad43ee04880930a66086c0e750f98daa13ba87bc0910126052c0a881c8a1eb068c0ce8c06a1e7035c06582fea1e31a541ee50ef85be090413b50ed9dee43ae77a8f2c8c6f0b6487346318c6218dc27a50e9848e092432950e7847209da872d07d070602ca871c56321c3033c26d50df80ce08b4360444987d2112286ec5ad0841436e04784a90f0d43661458daca1af0b440f48f20a1ab03bc07a8b10a1a707d41b58190a1a3197c34f50cf820643360f780e6a197040c864c1f101cd431e2618432a18b0b5c17f50c3896a1362860c2d7054608ec15050bf98a600fc65247ef8fde1f6a369c6d30fc5406680c841a9e773cec28440f9820a03e45f150bd8a0a11da85dc7110dd602720bec1df022205f285cc09505c2039a85bce6d17c142d60868111179942ce0908ee28e7f1cfc39c50b184661ce2857c05d04bd42b602e8032a15708bc39c50a98d6a1aa2853c5990cde))) (q (q (ReplayFast.packedGroup 6 0x30a40e28e5097171bbc03580610042022407680430df60b441658b9d171602740cd819f21a62d3a596c06b00e22e840368b3b09e612b406f80dd0f061eb4211854f0b4216b434c862717592c8e36982f300e201ac5918161165930a62c0869696470e14369806d00d60f1c59184f311d5306e0b08b28965f01b40358b42965301ac5974a7d879e3fd2414c6d305e601bc0358b7b02c22ca2369c2f300e201bc36988291b4605846494829983600f436982f3070a01c46218c770ace15f42c1858118f607744148ca115a21a5c72880f1002e008c0cd8383185209648af48298afa01c4036816118f220a453e83cf194d20a6038806d18f220a407880dd1fea326c654c27f001d329e3e18c9a98f701c464481611a9931de5998c438da60bcc0388e1702c232ca614cfd300f130762c19154983701c464a86d31c0e0bcc0b08ca88da710f421d8385192a0bcc21b80df019a01c460d8c1d230a13740378da109e6079c25680610b06352c27e80f1100215ec47791950cf21b4c3174c1d886e0bcc64a843b087a05847e28cb0983701b466a816118ed2fce2c18d4a978f01b403581dd03ce2cda5c2c78908e52cc68b483cf879e3fc241bc683195520a6037807119260b141688c9b194e0f0c8b443c782c20bce1798437004a008400b83c70a6214cc2028137106d0f1e1e382f3086e037c06684d7092620a441bc07100d62cc465a843b195920a61798437078e037c066918b09ad0f26101856e878f0e140388cb91c8201bc0368023106e370c673903309e6364413d883285e70e1403583c705e632e41e48bc0882708b413c826687934694037806d004612b46e18ce71bee40cc0f384f301e609fc6c88801045a3bc2179c3c7070a14dc21b80df019a01b4030802305e62e145998bc70876469c60d83c918f6334466e882901e609fc8198e7119921364662803b092a07742098bf287930e145e38437078e0bcc21d8c1b09e610dc89383c91bd9306e03791271b6d2f1e038806f1b7e01c40368ce3078e01c46f982c505e609fc079838503ce003a5dac6731db20c7a5ccc0f304fe0b143c38f0b0db2000c03c4b8585e601c41e3838500de01b470c8cd91b5237942bdc4f3079309fc41942f380d62e9c599857b078e0e1429b807100da01ac4148b9917762d1425681e709e62ed40358a5b0bba20040378b8500da2d140388bbb00c21a5c1e48e710cfe1ad44508b6911de23cc17983b9232a3ba25dac38500e201ac5dd806d168a13cc0378b85078e2e645e38281106520a634781590b110f2635e8697079216221e3c06b078e2cc41e38cb9086e03740668829087646248aa8ff50c6a0bfa414c071196915ee0358b30878f0e142bd88291c460f1c8b448298d261a3c29b843701be037406684dd0b123ff47fa457b80d615ec5d38e23086e037c066807109ba3864711843700da01ac21d91a71ce205ca2bdc3850af60f3c8b4457b8a6e05642c49169086e45541e1857b105220de0358bc0905312b4037806d00c2359c6e18ce71c6a03c4279880122f915ee21b9155234915de038806b177515c621e8e4e870b10dc06e8837195e38c45da85770af610ec2b883851052388c73c858c905310dc21d8571234e15dc036806b0d2e306c0b980dd23311f5e8d380dd1c1a3fc47fa4571a33e38f42b88e38870b2ed441b8caf1c6215dc8d08837195e38c45da857b087601bc0368c1b070a356c66e8db70f8637b22ecc23304c50e1641b8caf1c622ed42bd91a9183601bc0368023070a33146688ccd206609fc1628cc9105201b40378ccd045a03c406d806106f64214660808b03ae3dbc36c8eff230e1e1a1c2c837195e38c45da8c1b0bb210dc06d806f004a005c01187d71b36352481980f103b235f47b786d90dbe1cec393820904160edc1c2837b210a345c203819f092a310a1c2c19b00de366c67a838518860d540cf8d1706ce373416590aa8faf20dc6578e31176a306c2ec806f004603cc3eb8d3f206607646b8803b050a01e436f87270412082c1dc8db1183a0dec1b18cf51a0e067c6144c1d81b601bc8428f091a0d306e2bc81591c551f5e5da857b1c6220dc11b8489092a1f5c8d6808f18cd08de21b82368faf0b1413f8023091246b460d8c672066129c3eb8c1ca35b09fc0798037013e1ba436e8078a35708b413351a9886e10ec8d385770d2d469e8938ae6a3434684711457b9c6215ec8d2c0711c81363e1658f048af738c4036807119c632bc41b8bb50af615e46b181d901e201bc6df85d901ba008c8198d8f1ede1b7c393820b076e3fd43e18df2a34709ec7fb4e518042005c09b4e4d85da09fc5c0457b80e239122bbc57b0d7a0374647857722d237da647ce511c9915ee21b80df019a01bc0368061004603cc647843b234609fc2bd8e3d1c9a33ac819858509b2364c6b48495007607642098c708af701b42bd85771ace1f0c67351a39b8a15dc6e14c8f991e469403887c323454696038806d19c5468e722857b1ac546860ac858ca33f009400b853108092ed6718806b176a2e9a8cec37b03212ed67188c951769104e162822d082533d6066801719e9104e366809f08261ba43988268976b10dc038806b17762ed421c8bc706a217e28ccc3c71fe938c6657883700d638c48cc857302c22ea28ccce3100d6466441b519b831a0c441b8519982c2) (ReplayFast.packedGroup 6 0x1eb433c854b0a9e1f9c3b783bd07820e341c580f3028120a609882f3007203740378dc518e2392c647808907ce3a3c36c90df22b6364a408c4f30e7d1ff621b80df019a137409883d10876325471c473f86a223ba395c12d11a50f46179812700da01ac0b6806b178204c4179843701be03341e884dc8dfb0f042b787b70ed90f4608680db019a01ac01080170ace15e45e281e7095a13cc29e870904361eb440a854b0a06064c5a981a10a0a2c745df848d016506c603581b1174a10dc06f80cd09ba20440d8806b0b062e9a1e5c0df019a3d5a0d8c1b101e604c421d84370796449c6ee43cb836203c40758131087610dc06f80cd0796136426e83d1092a2fcc70643d19822160c62843cb80e246140d880eb189e03c46a88ad301ba033400b830304320f441e580b309321a5a0d8c06f03621bf46d38f6f22b6361237ec2f3036204c421d843701be0374066806f192a38345678da11d1e377417f8ff509ba15f431a41b1992a06c229ec1e71f7906c636c86ff026210ec179806d1c1a382c66a810d0362160c8bc8d4b09e61f1a0d8c13108762ccc70541318a7a01c40d88131086e307470b46ed870e0d0229ec071036238621c2c025002e122420241b1992a06c21b1c1e71e5906c61c2807105e604c40d881671c8106c61b18071086e01bc0368167202e2bb46718dbf021a3a3c36c86ff201238cc8aa8e7103623c0469443fd9c6e10fc72142af855e29f21b1c3cd22d107060e0869684a710fc5714131870a0bcc03883631a9a04c46a3825307fa033400b80b300e22a6c21b80df166214cc26b8d6087fb01c454d8b31092e3582129c07100723054075825307fa1ba404e43fd80e201b4661810d0e0640246aa8fff1ac1094e0388c1501d601b4661810d00de34f406e80db019a00840cd8c0303220d541fe8d5503ca0b44804800f0e0e09ec3b18d3907220edc17d82a304a50ff601080db03220d5403890d304a7350c03780711a7a08cc16580eb0e721d0437687c082630bcc038806d06c6330c086806f1a7a0e1406d80211d1e0b1436c873b0dfe40246aa81310336094c60190d30322350c1aa90b084a70bcc1c2836300e23534098819b024e01bc69e8e8f0db21b6c3958eff058a09fc01c8437019a005c05880b304a6359421f8d61092a355a129c06f00e234f4035806d04a634e41558d4302da3f047824253845a094a098c07100da330c086806f1a7a3a3c36c86db0dfa1b9c0798039086e01840988d610a7a355c1fe809d0da630546a18f631a72437c04787ff091a357a29ec071004a005c2028495013a30521b1c3630e7e20a41c282f3086e01c4037806d1b7a33846f88e8f04fe0b1472087fd0a7920a639f8363070a0bcc038806d19c204347bf91688a7b076408680f100c21b6436f86ff0f0e1c9c3e382090ace14f48bb473f86c60e1417980f101b60334038806f00da008400b819b034606746de8ce118be349c0ec80b103220d544148f25054e36346ed8f6f045a0b2c39f482980da01c4670806f1b7a37c44148ca8908714b424f482980e2008416282d1059637a48698dca90230bcc093878580da01ac0b5444181b60334010801703764674058436386c60764036807103ba3394179806b024e2ccc2b9816c86c710dc06f80cd09ba0e1417980f10072049c21b80cd00e2005c1b187250dba01e4220878521ca204441480b109fa0acc15a85e90bf239346fa482981ba033403880170046425c17f825915292046036806b02d91e1636e807100de1e1455987fb1b7d1e16078806b024e01b47b7878502da1fee2be8c288f0b01c400b802304be2a9a220c38505e603c401c87250dba01e439186e7024e01c4037806d00d60184414901d10861fec0b684fd1022205441084e10cba17ac33987e30fb61e143cd844109f20ff408685770d8a08d46124829870a0bcc07880390e4a1b7439186e7105202745274a959c9a2e047b78d7894fb005c7db4a4f8d2a1a4c03880dd00de312c6128e8f14fa30fa414c0dd01b60334038806f0042066c0d18c03184a0644747837906f6293a1b1c567070a0bcc07880dd01b6033403880210412082c0cd81a3076e20a4601819110860dec1b18c550772293e17d8c3e9087036c0cd802100e20bcc1c288291806064c29581a300e2299c34b858118c120a60ce819b01b603340108017016614c424a848d1052210c0c980cd002e02cc246853100e2293c3218aed0ae61482527c0cd002e02cc298812700da01ac614816c908701c454a8c291a5120a6066819b002e02c40ce80f10072036c038806f00da018401082ad056a0dec0c88d2519f634346918d03197e0f8c7b7810d0da61b6a2bbc1a30aed1b4e04682330d8915de076809c8363036c01081b106c606421c2c06b00e20e145dc444383463f721c2c385088615dc27e807100d62ef42f2807100d62ef42f48842888701ac0388bbb0bba01ac0388ba101ba1a0c22187850fc619e41a688431fea22b41788b94870b01ac0388ba106a201ac038918d17750bce21b80df019a0bcc26e86d300d62e943698384878f01c40358bb917662f0a1c2c3c716510bce36982f3070a20a40358c1b0b0605845934829870a1b4c179806b16be160c5d243859052159c3698c9505e60e14038806b03ba2c8c5278b2b17422e7c25683e1174a15f45968b8b1632)) (q (ReplayFast.packedGroup 6 0x2c560259136962707dc8074b118d663b0a587c2df1cbd2c362d686c295c706342924acf831a148c3288374958b022c046904a9567131417180e6954f130481b4a9b8c960dba36ac6d51cad2a56188834294fb0e948a04a57805a006c12f46f58dea00040069018949f03cc3614a478ca20d1a522cef500f502de07e80b68d8740b436148c9898a07f43538560906f08cc89d48298d6a1ab2410c059026d204627084f88bcb17842f28a3a8ae315c45e047ff81fe0c0a3fec9ab13d204b449b45718ae239023ebc7c713e6179c4b247c78bd217944bb47ad93e6177c4f8451b8246146a3c6c22d05a2099a369c0f7202515fe1518f608af7166c019454b8cb23b9c34e42a98b76451a12ec05d04ba17e4154867d0ff61a5c24984d489db048c28f8ee2888712f428e85608883167423e860287970a6c15b42f384320e0435b83d683630b6413b413180ae02c2012c1b1004a04c403682f30876325466e42f380da01ac5a241b185e601b401281b1026210dc1e5843d22aa3f1467443d18a6a074a1e5c06b004a01b41798b3316850bce01281b102620bcc1e88441087a15cc2c1843700da0f2c22181dd1f8a33b2221c06d08850f2e21e858300da10dc1e584439f8a331a1e5c43d087610dc036844307963f1466f43cb80da0f2c7e28bf4888703c401c8567088511061e885730b0601b4035802502620bcc21b8a45166e2d1c5e387fb088213b45864441895a01b403580cd002e0f2c8728441167a123459a83e11682043c0ce850508ee1e340bf44ed80da01ac01283d10b0615cc5a38bc7166e159c1798411807e03b422143d1886e04c4012912700da2cbc21d8cda879f138c27643c78f261ecc2b743678d3a396c33b42ab8da219e211bc5732001009664a8024828314740c94025804a05040d882f302620f3c1e382ab1666059c1b383d1021a159c2b98411008e08dc0ec806b091a152c05f84ad08862c7a2a5c06b0a9640ac58b454b83b20434037806b01ea110c589854b163d10460ec806f00d62dfc5c98bb7058a03d427984ad1e150f460868437019a01bc0358017148e2d645ae82c507a245542b98b6b03ce12b42798f0b21aa123487243d181be03342a742ab8262050401283c706ce0f3c0d8816705e60434037806b00c20aac1e884a707ce10445bf8b6317260b140ec80f51e191046086806f00d60184023841116b22d745b082c503ca4024786870121aa1b14369822d16b63d8c5ab4411808e0434037806b00c207642088b9116f2402416887011e1a1b1436980ed045a2e2458b8f6316e110460ec8439021a10dc037806b00c203d42bd8b8716fa1a0c1dc82c708223dec105457b81ea07640868061058a3c321e8c43700de01ac0308b6717062e5c5d781d901ea0b141dc84110416159c8aa42ab8262050401283c706ce0f3c0d8816705e6043406e806f00d60184011857b16ce2e0c5d88b9703b20f8402380f5058a0f4438686e70d8a1b4c1168b8d16ea0aac84e82a116a20d540ce817c85570aac8148b1a8af706c40988141004a059c179806b00c2129c1f3857b0afe11045c2870102763c045a5458583b203d4785457f8d2a15fa2bdc1310362050401283c706ce0f3c0b3857b05e515fe25088c88af7129c086806f00d62ccc2b987fb14ba291c5258a4d0a97079c27980f5058a3c2a1b3c54b06ce023c21b80df019a01ac3ff848d14ae153e3fd84dc8a970d9c045808f011210dc06f80cd00d629045878b1b22a230a426e43678116022404680dd01b601ac01080230a962c3c58a836705420e0c0c8454b8116023c066806b002e1104872848d16a10f4638083d10de50f1e0128141036220dc1e344118e4a1c84381878707a3104409e43cf804a05040d8813105e610dc1e78fc5078d0f3e21b806b1f8a0f4421b8fc502ce037c06684dd0afa15cc2c084fd079d0f4652f843914a50f3e06e80db019a01ac01083cf0d2e0c041c182b306f606445888821102a13cc2f28bc8804b0094098843d087605040d88167086e32547e28d5c804b00940a0843701be03341e8857d09b90f46012813108760bcc0a081b1086e037c06680610a960f4426e80f1021a03742b385730b0215ec89381d9021a153c38187250412082c0d183b71fea30f22bdc56703b203c406e80cd002e0f2c2a787031d361c9436f820904163dbc0cd83b701620c0c5628fc31aed153e29e90091bdd152e0ec80f1004a04c421e843b05e60504086843700de45542b984fd0a96153c29e83cb1b71153e2b380f1019a01bc00b87030e4a08240cd80b3092a17e46dd454b828215cc2b381d905e60434098806f192a308c6dc81a31df614f21e8c1d901e20434747827f058a1b6436e86ff1dfe1f1c20a8411207d009617981310362050421b843b07a20d348b48025002e10246f543d1887610dc1e8806f04fe449c6da43d182ce456c079803900f21b6477f86ff021a01bc64a843b1b6a35646c582c50f8e08b420a8268870b13ac329414185e6049c03783d10ffa05046e1913122d237dc079827f058a456c7fb8d9082830bcc093806d00d605040b6426d8db23bfc136414182821ff42bc857f0b0a0f44098843b086e01bc6db8e3d0fae15ec6f6414185e6049c3fe91310af207fc2b3843702620f4421e810d036201841c283cb1052079c25684f30a7a204440088a10e12) (ReplayFast.packedGroup 6 0x14143ea502d82860d1a814c6490c96049205ac0f70169407632786470689406638686da8b9b173432950178cde175a809d06103de07d40e7500f83d63b8a7fec08502d93f9e1848fe69fef024c04a83749fe31a3c0e94c9399260a827dbc0971f6d15862b0844303fa0dc27f3c38b06b53f762e585249cb7062c72d4fd385ae0b743024ef981c23be27e0c1f51dc53ede1f580329f2300243c34a27821a04f250cc3f7090d285650c8a150a7e289a3a6c74d06393dfe5d38de504fe36a27bdc3431eef055c1a54f6185ca09da0bac1af036a05d2799c4f31e653d7e1c583bc9c0b3814715869b1c5d3d5e0c385229063009437a88309aeb19bc7a186528deb1bd45b98d751ad93d2e06880cf0769380e7018e249e870c4c7a14e5f80de037472f4efd80ae3dda37acefd0de93d0e18a80329e7712dc26b4bbd969213cc5de4f3185ce09da6dec6591b790d9e32c83669733019c5cc4f0f9b52361c13d8ba69e0b0e2c3508f4b06b9380e714869b1c053bf6142827916f524260c3820d0399240648489010a7223ca77dcbab1bce09fc6d64ef18a6e152a773c15f03913b6e0578c849db319441a14b4787162d1c1ae4ed787160d6237acd971aea2e3a08cc0690de9045e08b81190ca531de10b8c769c9b39346cb8283171d3b2629a84a09d8b14bc2904ec386a20d0a75dc38b111f223c29f88889d1f446433a429584660a52738c38b16e9397e03680db076a0d025a1c21101ce028c5a14e5b89d2148a510c6730cea2882726c28105162dea1cec29b21310e6e1cd839c9c9714cc31a45878b0e16342aa82109c83198427b869c9c7b19842a384e51e761a7271bc6b909fa41fa71ac4cd1f45132626884c901cd15ee2cc857a9a4f0d341eb479f89c6151c69344f78f3e13da693c7dd0fb61e8c72c8d270a111fbe32c87ee9c67063466a4e318ee21b926dccdb90e911e76272879d0a1137de33084e50a8e3cec3504df58d662d5c6ed855c9be302ac1e84def82ee07326f6d08b0d4137ae1a886849bd3426c18f4ddb8d662c442628b568f3b1e7427b4dcd897a1572267c4c7099d372e0388f909b8714e42b54dbf87ea10d26a3c37d1a8d36f633b8e5b0d3d36ee32e90429b733af42844db78a7e197a3e7c7b70f9d253e178894e930f0d443444951930e0bc44a84db581a6158a3b9c6c10ee60ffa6d8c5370d59366e75786769b23138c8804d8d9eaa14e46534d8b897a12fc66d4d79812602541b94319862e0c640194d77812602440e84d71873e0f5a6b3c4a11ac303f426e4d5f8bfa194a6adc6b7073e1ab26acc539194e394a6aad1710d3d2a561cc8a949a9305dc2864d47831a350e18883af06e1339e18883af06dd1e763ce87a499b71acc66d46af86f21abc35b8ce69a7f014c0584a138a76284a50cc5470a762862510c65b0cba288269ec64f06dd101e02d84069a733a642ea4d2986220eac1b74d279db605dc8374d238caa0c4468bc6690ca52a561a68a948da31b443394d0d9d5e19d2683c31106ed33761768cdc8d2b1a542514d03837a0af267dc547142d33d631f86410ba133b65ef8ce989e62f9a673c39f1535339629f869c8f3313843cc4ce3870e3b5a670c53f0ad1337e28f865299bb07fc1e04cdb8cca1aa2567c52f06fa2b3a1fcc3f707f10bee08382fa99ab0de4188839906e1333609683be982b015405943bf8c66305204cc71f0ede080c1bd8ea706de05dc1c39047077e026417682ba999314046d44cc5875e19b43564cc38a7e3b22660cf310ff132fe0c98fe695372a6c3564cb586de07d40c94cb3815a0aea658c12d20cd284e29f8a12995f0dfc5c94cad8d662d5a45ec025117932ae1708ca983ea0ed2653c7a320d9326e0bb904a992b317c33c4c93805a3b8a267c4cf01cd323e32a86b90d2d31ee17683c098f33d7c33b4c77841a039a630c12702ee074261fc3af187d317e29a87dd0fca1e4c3db905e98871adc3544c3f8cda1ac261ecec51f9930a61c586751d763f32612c7531db219d2611c66b0bb530761a28c1b83e6046c0c94c158cee2d163ee874b0f262d123ccc79909dd2fd67298ebf1da92fce08284dc978f45ac33c46af873e1aba5e2c7df0cf12efe3418b5e8cbf197c8b94bbb875a0d125dbc6670ba12ece109835307ad2ec627f8468975f426c1e04b8389c22e0a5cbc01f04bd2e560f583d896ff13845bf46af8d6e1aba5c9c655210d1fbe3f7867697230e2c4e84b8d8a7e0e2c101908c971704b476a4b898bb6174c2f68e9e970f1e5c3f28674878f04b410183c71da92e0e0968b7e970317b42e94b7f8cba41a25bec05d0945100620084a296eb183c8684b6b80ca3c3a5b3c5a90a952d861a6834096bb0e2c77e485f804a217a5adc2d7060522ce01288b28d5f17fc3574b59889e176c2f84b578cca1ab25a9c115026d2d460f58228969712c43664b479e961a7a5a2c4ef0c760c7a5a1c53322692d062539030967b03b47ee4b3781de3d0a14ac1e105292cd603390d6966712dc87147cd83ce1f32408c65d10210106020809e965f10f45d94b2d8a5a44ba594c4af21b92c9e16d90ce8a1f13942874291859a0a42591c4a70fa91f4616787d0963f00dc04d4ae38a5e2b8a221c1f7088505060fb81408aef00fc2bb4b1d8a6a45ea58dc0fd21c904ee032813a962f03ac3e04a7d8d6e29f228dc1f70a35)))) (q (q (ReplayFast.packedGroup 6 0x1fde02e8fb68f331234840473f8a0a3402395c2c5149d070e0f58093020a3c420e0c1c303811a760da81928caf018c7c144498b86112231ec039021e0674078817f203201ea2d5c325065e36fa2d1c4a707ce106a2a1c10f03ae05fa124c2a10492180a2a0c463020215cc79d44f581fa12cc24680b3003e121a278c34d22a5106686b8768882f1e643a9438f870e36c212cc0f300f906b632e911e80c306b40308905122a037e06f8e56840b03c409d80391489037e29f8eae80c306b4089886701be049c03088f30cb201bc88f8a95111104be2cb904e81bf044c0d6886704b2018647988a120c61f9c3b780251002241406f80db0ac601c4037806d00d601844698ccd077e04ac097838f082e150c2a08419077a36f41dd820505923c2c7908f1d0dba01ec59c8b29167d1066450806f00da0e1c8b08eba882f01bc03687ef070e0e2c1a5865112350e3e479890520c61f943db88e50ad1096608981ad10ce23cc482825906573abc831425991ca234c1df872b102a096429782191f11096606d806f00da01ac010834d152a05ac10c8190835b06b41c788ee835b06b4482806f00da105c093816104b2372448e8341070e0caa12cc1ad120a09648934417835a044c4828417004a10646e484ff117d106648e9127069a19848ba88ad00de0e1c1c58f770622225220bc90500da01ac0b581ff071e449c48e806f00da15ac3d88e590dda3cda1c7c1ad120a372412cc4ff225d06b60d68259071b01b4035817084b30e3412c8905035a418c3f287b700da01ac82e816c871b09640d680df01b6158c39f890500e201bc036806b00c214fc6e48e491c8a37146758cbb100600e4086816d03fe237427886610a7e15ac3d987b10f26396411a8eab1e6e0f847e3900884b306b408980dd019a01c4036806b11e605b40ff8259123a372476688af060621141788cd109e637ca12cc8f3120a21ec72b41ad835a23cc093890500da01ac4708ed50f2e1e4c3f287b304b205cc0ff88750ad509664798e5706a224720d6c12701be036c2b1890500de01b40108017004604dc0cd81ad0a7e39246e48dc519d638ac0ac80251ad203c41c682d10f86468c6fc8d9304b20ac458f8c70871b14fc3f7832b8fea23720d6c021002e04dc482812701be036c2b1811310ce234c1c6832b077e449c1a8852f00de01b40358173035a291c291438d91ca0cae6e483bf11dd044e3368cd90c7a22646e489050cae044c46e830b89c2456427a411399b222646e4863d0b46209406f80db0ac6044c3378919083201bc0368ccf1b36247443b8803120a01ac46e830b070e0e341c7834102ce05846a08c97040a04ac786430ba11e1fd46d981ff024e0cac0b5411399b222646e4863d123a21dc48288dd09c2200c32b80610cde246420b85ad0b561a7472087f30fee1e4c3e987b71daa044c185856b025e44926cdc0df01b6158c6e4891d2262241266cc63d1132372447748998cd218f4482866d224d21d6038806d1c3213cc66c4825920a22b46e48665115e14fc450463d8b4618f44128905114214fc33688ae8c7b209431e866d11c918f643a8825120a18f42978899199a234c29f866d11c122666cd88148c7b241443a88250a6e192429181771132080c48285370cae19dc3ee87550c7a366e29f866d122918f6324863d111e246a31ec6490c7a0e2c48dc81520d6222244cc657120a19dc43dc7e50f6e15ba43ac825120a19b489a8866904b241432b8d9a8f231814147904a8c7b19b44794631831a0dc61be83708b4719b443d88751c76195c337834d1eaa0e1c1cc87ef11e6238448d889909c2209418487910f2e18f43cd87e50c62168c3395101804a22d286bc755111d3d56037806d16c12d9e0bc8f5490f719b443d411382260434277488f86120d6a43dc8751c7621ec4798b67111e0c2432b806d00d64484093872b21ae20525b3c06f00da0e645b0487b920a14fc48a482580da01ac4708ed5024e04b40b58219104921d6336890510ce037c06d856310f614fc43a8071069a386a43ac90510ce21ec29f80df01b6158c71d887500de01b46678867069a440243acb670cde21d25b3c5ad16cd44d629f887a9c7719b471d4f2f81e2081c797807aa26301c40378dc51c8a3a2432b869d0b5a19bc48c4e3b920a19a448e91271c75435e10c834d02d538ee744865700de01b486b86a0920310ec71d48e5920a240429f853b11c944be01288bf916a14fc45f5127923a14fc477510180e201bc6d190f989e636aa872c06f00da438e3278647068d1ebe18487aea1bf43e433950dd80e201bc036866f202e193c1a5504d86f6413286bc38716c14356827829b1a7943462e78f3097671aec5d94d718d6e35c2764c0af1d910f2e1bd83ca808303bc0204b578d662d5a72dc52f1cb5422e33486b906a2422a12ec45b04b91cd616a87349e1b0194786476183b61d82867c065232d432e0ec8a26a1631ccc36f90ab80f200141344baf975e1d4a17bc2f905ee039a834c6b50a5641a22ccc5991d3d2d5e33286a905d22d5a84ec66b0c4a1aaa846c12d0ea5422e27e8686a10f04147954eb99d721d4a842c3d520ff0b74865506f87520e9c07350698aa2162a6b8c3791ae137a66f48f5ea0cf080c2b5505f80ae016c0e450479fa60bfa821c091012e128281fc093012e149a818c4a90fab) (q (ReplayFast.packedGroup 6 0x3c45ed844517be10f408c808117ce1b640fb86ff23af3c045e651d5961603c45ed81d517ae0a2c78a91d18e8e1522088c11123893e4648e8bd082232c2c0788111179a07dc5f384b123a22f6c0ea80db01aa018c53091d505122f445ec8239023218dc197832517be17243298123215a2f7477b90ed1f221b628eacbdb17ce03c40ea8f150ec61cd27d6c0f107720a2c7d68394888b03842e790e6823303c40ea80cf01c210f427984ad02320b1c1668bd717aa0a8c17f4111a3a22c2c0888bdf095e474a088c11123a22c2c8e984ab17c62f841f881d501c62c2c8768bdd088a3a7a8e9c1110116075478351d1961602f416782d505922f545ed8bd703f207d45e58bcd21822f4401d82891e1143061d690c099d301c487480e705b6471239dc24117aa08e45e88029004647442e7873b19d22f7a8e8c0310052008c8aa8bdf09e62f9c5f284c51d2a1a9c0fe91b91f5e467c08451cf8b9e45528e6d0e9238e472e8bd8bdaa38f0b1c16a91c6a3930b0c16791c797ae2fac08384b91f1947163158bd6a38710dc21f842f07d22f726e3c0090016371a8e0c26f0e0a44fa8dfc3b90f0e1c8437c8763065a409c7da8bcb06aa2f34786915b021646928dec1d9237d428e8de8bca8e771cec585810117c51cee2e78bdf0b7a2fa4074803b087a0a2403e86d90e7646e48518bd6a37f2f2c0ed91bd86722f6a8ddcef300f946e60838be2a36f2f844508bdea36b0ca45ec51b3889a2f928d8c77f1d3604fa8d7c06b01fe039a8d6cbe3235315cc5f251a786aa46960cd8190a34302341668f208fb30b141658bd70fb22f528cfc4b90d4e15cc2b14e6b87e239aa8cec27b232f2f641968bd2a15b3c5c856519580de298448e807917a200d411c803d00663c5c5ee518da30a2f628c5c15117c933a674a8ce8a3132c2c8c3c16517c946161968bcaa2fb0cb45ec517b864e2f628bcce9917bd098e03386fb04c61e3c00984768bb302342ec51778c562fa28b9c28104f209fc5f48bd116163a145f1517197ca45b60b48bd88c4b01c42dd8be921d218948b5ce9d17c5189631281f10982158c2bc8be2829b02ec0f28bcb029a0204585516997b2055c5f2516182a62f622dcd075111d0d861b083831d6116ce2dc85b298fb0e0c05181d29823304463e4b919722278a8afc9d70716271a8adc0f1040d3d5e2978f56a24f023489341bf837e456a87fc0eb21fd456e02981369e5f015c797515980b604da797c3eb1e5d279e34d89e6a2ab130c21a5153a1de18dc15e4efb80ae3daa726c011083535ae13e8d891b5a09ec5d5427d9ad60a0c13e8b729ad735b41448b7a842b08542c44b799c9a3bea5bbc43b1ab92dc6090819096df2ddc5bc8d6b16de2ddc5bc8d6b16e12de65bb8287051209f45bc4b6f85022dba6f5c6691bd545461a88340a27703fc89bc051010944d627e855a84c310240188260a23700740188408a1d3446c87451318a663eca897c5372215449e1668f0ca24b13ac6914ff786f23fda890c64b0c9e17426f4c3091bd10ff62ee843d07f943a68748912a23b0c0c88e50e986a2177475690d781b2035c04b80951fc73f8c3034d6b85060a2c1448d6aa11f13942844ea786223fda640c09501260c447534c0398063202842c5630a56149a840c19f041141fe06c80d50ac541be04a809320d70de41b94e418cd6165c7204fb9897e3ee258bcf59162d41760a88344a07f1474746503981e62b1a135c22d04f609aa7e5c05d1f96102281ac6550bf140260d189269fcb013c12f823b04b61a4c58a8e7d05753f1e7cb85a2949f123407e8a4e9f1308842c44f83845a3dde16282689edb07742084f559f2e01fa797c49108153c4624a90349db326cc096893c9d9b03ec0e944d38d221a2c26982250b193aee348864301b240fc2ae4e498cde0d2a6edc5970c0935c61cf8ddb195a2c441bc86b7210a35c2722c5970c321812199c6530666176a720c6190ba138ee262907e9bf3186466d4d9d88fe2b8a6b9c4c5097a408a5bbcd7322da2dda6b9cd7304fe09ec6bf4d739ae60a146ce474387720b1c3a14df3847240ca594c91d050a2ca26e2ccdb1fca2c426c9c53b230113de33084f70d4133ae1f184730eeb1dd41ff40b5809602d266fccdf06e9050614d837306de193c09081410c1130466c98ceb182136fe3978db38dce01026d8c09505c6421a6cdc6930d2207326c9c1a3182135a63248ed88fe316a416887f0961b12bc5864d4181d601f2679c4b50865304e35b906f0d59300660081a1033a304a600cc01034633ca640cc8117bd33c67e4801f01093206644819f19013046608819d17f933ae0d08cf08bc733ac2f1897699d7179c2ef89748bc7178c51d491d8076247266cc28b0101334613b832f1dbd333e11e9032997704440bf4c97a1d20a82638c1f506d6401a5c3c1d91e5d2cfe2818192967343a47584b299eda0bd2527c4b309b12476142807892371114216491987ce129c20e48f3806e01ea472c0cf01c61362470c08d01162fe245fc04f04bd22be080846509ba2c5426a84b3094122b607f8f40914312ec1f8843491331e0420e8889801a004c131487b85ba3e1c73a45b18bbe16c230bc4b10c2d21d623f9038908b14ac2a8852284c3017413046858cd21a12412c4e1170e13ba40ac21307460f4a401c4850a4120061a6821907a5) (ReplayFast.packedGroup 6 0x1eac0bf854d040205445e7457f97d61a9408d8bcd0116171c0f0917d17a6019c39a86f90f7e00bc2bf8be70e7616b42d38bdf17d20ddc5f1473b8d36171c30b457f8e6a00bc7eb8bdf22fa2f4c2d6806702362f3404585c703c21be4777801b106e09bc3f58bd5045a45cc5e8857f17ad1cd625784ab236d1a96337811f023a29842cb86528b9b2f8c083810117ae2c2c21e8cd88b8f17345f5873b17be1cd408580270002298418a878d0b42186430d85c7023e13a45e5856517ce1f345f085ff17aa1a945f1478d8e6a0b0401682768b9b0b542e68bda8e771cd48e58735005e0b548e78bea8b9b45ec39a45c78b8e173239ac02117a62f8c1698beb000212e43ec46a5a3920b2c5e946158d4a357a2d5c6a90c8e180a2a2c1e703ba2f2c210d18b179d0f0e0f381e921450dde2278fc885530b4c27985ad2381090e25784ab17c62f7c5f080970f91042634c8bcf03b203a40658bd705ce0004039810917b20c9c5ed91c707723eb41ca8be90ebe16f436e90e71f2107e60ec810b000642d48d28f5a829f053c5e741f184fe09620f7c2dd1e5506ae726853c802718ac5f5400180022f8a006c4ad03e22f7a000c001000f45c4585400180022f4c03381d5001a2fa40038bdb03de07e40fa81fd179e2f2c5e690b517ce03c404581ab00262f7c0f88bd91ffe10b45eb8bdd058a09fc01e8eea83e312c42548beb05522f82009c00717b607d45e6808b03de2f3c07881fd17ce07e45e590b500022f4c0ea80e1095a13cc29e8b991e663a6c5eb82cb0dbe2f547b7801317a106ae21b845b089e2f745ef803d148a14f2003c00d17d200045e981d501c6033c07082d1000e2f2c0f981fb03da2f345f38bcf011603c40d58bd704860ddc39081f086ef00045e9806703aa436c3c38be1096212b45f58bdf089e0aa61f882a884870edc7fa41ab800e2f2c0f68bcf01e200345f4800117a6075407180cf04fe0ee40d581f18416159c26e846117c906ae0038bcb03da2f3c07881f3179a022c0fd8be700022f4c168806703aa1c843938787216212b42d081ab17bd04667c08bce800f00045e981d501c6033c0708a6102321514003813f179a2f3c0fb87c317ce2f5c2798bd923322f945ef844d0a9d04660008bd305a2075407180e10e0e3a6c3b18eef023209ec13f8bd117ae2f648028ff51cf20a8c1db8bcf17aa0e54078808d046620dc34c86150b4239d45f5411980022f4c0ea80e123221e3477680f317a22f545eb801385464012006c00117a60f0c00680f1179e07b45e581f117ce07bc5ed801317be038c0678f7517c9004e14185a9087a13cc3f880131e3500361e1800117a60a0c0ea800d17be16a421e889905a22f6c08c8ef5010100361bb8be100022f4c141824317ce0f0c0718be5001a3bdc81b8bdc801b023c0008bd30db21b7437f8b35001a2f6a20fc5970bfe174a1e1c00117a60a0c05f824317ce12b45ef84a917c20dde85b8be4848700045e981d503f607f45e5919117b506ae25488a117c1051e2268cf2827b03d40799189179d04660ea81f903ea07f45e590b51f7a2f9a088c0f31239001e0f681eb000d00360fc81f5000f475c5e54001a2fa45c45e58b0b000e00045f24007979e07bc5ed81f117ce07ac5e6800d0222001c5f58f0109620b5438391d30ec603cc39a4111979e07bc5ed81eb179a003407180e101b60354121823904822f541bb835718ee084c490895b03561c743b6894b18f60ae2000cb0b001a03c40008beb000e08e45e8803b00f21b6437086ff0e8e04645ed81110a923faa08cc1d503ea1cec85a813c80032c2c07881d5219e051c000800300763c345e882c9059e04645eb90c117a9051e00680f103aa051c03c800921d5051e031800d03aa03c47848eeb179a0b540fa8bda801b45c400640118e121e0c210400d81c22c2c00690e717a20a148ce8bd717960f0c7fa8be2801b107c5f48b0b0b4216f42e185c117d62f7c257800d179607b45e780f11ade2f7406d80d514c209cc8ce8337028e42b45e8400d883e2fa42de8beb0b862f7c2578b0b001a2f9c0fe81f100210f0e5858bd9050a2f5c1e683c3002316ac5e7400d97be13cc5f585a103aa04fc3848783215e108c03b800d00223c3416a91ca883f2c2c06780e105162f645eb832d064e2f2c0888e77179d001e07082770b7a43445ef8be517d205145e5800709e62f9c0fe81f1179e45b4088400781c205145e58be904ee16840ea813f0e123a6c3c186df22da2c2c21e807f000e107a7f5cbe91fd62f5a867c4af09562f7c5f18be1216f113474c47358e6a2f5a857c4f3084116ae0888be9161603c45ed80e314c204645e8828517ae2f647f58beb215e2f7c2e185aa9fd7033c07085bd1fd60c0c877837f057942be0ea82d5095e42bc2798be703ee2f3485a808b1e1942be8678b6b011a11160068bd508461684877411982222fa458580f101c208e48a290e717be16842de8beb095e35bc8578bdc82232c2c0788bdb03aa036c06a8a6102222fac8ea91d905122f445ec82390c6e111419783250b42171c5ef8653087a04645f381f7179a42d478090ed0e123a6c5ee87830dbe42b403d84e9000e10745f184a7216d47660888beb161603c40ea91d917a200ec7848079179a1b640fb86ff17ce04fc2798bdf17ca173c863844d17c547660888beb1616))) (q (q (ReplayFast.packedGroup 6 0x2f2c2e3810b1e1a0a045ef823717a616b430681b117ce04745e68021004e0004046808f121a2f545f084bd0a3a039c39e860118450a5611b8bd303622f9c08e8bcd05022f7c00080e5052a02340478bd517c20b8c28e8beb0aca18042d68c2312190a560038421179508de0d88be7046e0b7c5ea808d0b8e0b645eb813d000e2f2c03282e517b6079437d878f05521be43b180e500020a545e783b903ca159434c8394855304745e6828117be140c28e8b2317c10a5611b82df17aa02342e382d917ae04f40038bcb00ca0b945ed81e50df61e3c07281b117ce04745e6828117be2f942ba82631d1a2f842818b2283032fac0c08f0c84c712f481f423783622f9c0ef811d179a001c5e585c702160084013800117c63a7425b8bcf01ce07640808b0b17ca15cc2ae851d17c2023c78341df8042009c00080e901ce12dc5f141b183be2f4c11b82e5000e2f2c0f3828117be13cc08e8bcd024604842e3810b14c206c4785808d011e2f545f086010676194a0d8c02d036108de0ef8bd3005a08dc09e8bd705b206c60d885a104ed08de5ed823705022f7c08580071796079c279811d179a04842e38f0b03022fac1a2866d0d3623d211bc28117be042c0038bcb0a7a1c243c1870303be2f4c0f384f300ca171c11b8f0b2342111211bc11d179a048c530813d17ae0b6466885a10361077e0ef8bd705022f7c11b8beb0b5a098c0038bcb03ce13cc2e3810b0362371c785426385022f7c0038bcb02160b5c5ea82630a7908de0ef8bd7000e2f2c0f3828117be13cc2e3810b05ba15fc11b41df800e2f2c0f3828117be13cc2e3810b027a077c5f5823783023c2a0efc13d000e2f2c0f3828117be13cc2e381258b5a45cc0924181811a023c5ea85ff17c104963c088890845047608e823717d60084013800105ba04948dc80e6824b08dc2a68bea823b2f5c08e813d024a2f4c2d98007179600840138001094a039c5f1810101f22c2c3e18bce823b04f411b8beb024a2f4c0038bcb03be0a045ef810b0002039417482e317b62f541ab811d0b660604256850317ce18842b24237846e2f5c09e85c4846f0a54072828117be04945e980071796077c085800105ae0b6c5ea8bdb04660d5c15487d117ce2f94397870d17c608dc0c045c5850217145ef429585022f7c257812517a616b40038bcb03be022c2e3810b1e1a06c61408bdf000e2f2c0858021004e000407480e717c612dc2598be70f9a2f82092c02d052a049409e81b117ad04960bb81250b65173625b85730ab904961408bdf000e2f2c01080270002129425784ad17d62f9c5f182e7210e3e7c07383150202049458584e902121cf214ad17b000e05dc8148295027a2f8c5eb82d922e23fd418a834516160f340788bce852b0a545f485bd05022f7c5f585c5895e16ce0038bcb0116077c210c10b0b8e3c3214ac17705022f7c0038bcb0042009c00085dd052a0b9c2bf8421094a039c78185cc8843001c14081770bba0a54173857f1796077c0458bdf00ca171c0858021004e00043c380c90db23a6c29e8be7098a17340734295a05244842e8864d0249004e2e7801285030a04148c4b517c50a060178be323663a7a131c705106d0806000814f8f922f8a08ec7130e8208cc14840078402001c5f582e717a604741718bd505ba2f5c776827f22c22c2a08ec201000e2fac1738bd302362f341748bdb05c62f541ab82330b8e1cea003c2630402046c5e6808b023e04742e38a61000e2f5c16b82d917aa2f4c140872f029e16846c7916116160a0c5f482950b7e2f7a14acbd300ce12bc37980f10841053e1408201000e2f5c16c8bd300ce046c5e682630116171c39a86f322c22f6458580f1029d0a0608d8bcd0402001c5eb82db17b60b5c5ea835705b22f4c11985c70d49001e8cb9173005e001c2578be317be0ddc8bb4007827a001c131811b179a022c2e3820101ca00bc1408bdf0b5a1faa140c4351d3e168421b86f084c7080407280d102362f3408f811d0b8e00bc01080270176078c0eb81e117ce2f3c5ed8e95230e2c9c1728beb16162f5c5e9827f04c62f7c5868437235a13745f14263800229846748be90b7e10d2100c201236a2f6a100d17d17a6019c08d8bcd0116171c0f082010afe098c25284c3098a12fc37d8bdf17ce2f843c787d484c708042bf811b179a07848be8bd30116047c08e85c7004e000453082950b4217142d98bdf17d20a043c68bd50c2e17fc5f38be1095a1414131478d8b8e08cc1ab8d8f0e771cbc352cf190e710a06000828105062f5c8d78b0a8c2f17f42ff86190ca642143c64295840215fc08d8bcd22fa2f4c08f811d005e185c14a873b17c10a5601782010d4a45545ef857f02362f3404585c703c245f45e98067023a047c30b86fb0f1e0f9c033800114c211dc281878d0ca617f414a478d8d461592352c2010afe046c5e6808b0b8e07848be8bd300ce00bc08e811f0c2e1bec3c78be70f1a2f84282847707ce1a923c6cbcd0e77019c2ff8295852a2f5230bc61717ce12b4352d15517bd185e530915517be185c2538be08c2f189c2fd86a30ca515fe0108027000203a4073854d89722f8a100c11b179a07848be8bd30b8e042c010802700022fac2bf80e901ce2f8c25a84b717be2f9c2d6869b17ca08043e2861684032f8c25b8be709662f8428280bf0e22) (ReplayFast.packedGroup 6 0x456a062c27f001b46e45eb400397c604240628bdf00e2000c0068bd3058a45c4585827f027a018c00084b50216077c87480e705c62f5404681191e42176436e85a1204a157c5ee4119821603145ef8071096a00040ef90e901ce0ba45ed82e317aa45c45858003001a2f4c13f811d03b610dc5e78eed1de60532085c119018a2f7c0a7810b17c203145ef84b5000201c408c8125023a42e45ea800d17a608cc0848003058a45c4585827f000e363c3978f190f121ce41aa84750a0605ec0c0412582162f840478125018a2f7c08c814f8b4233ca092c109000600345e982c522e22c2c13f813d0fd504765ed81e903b62f9c7408bce82332fac0628bdf0006113c8bb410b818a2f7c450800d000203145ef80711e26000c1768beb02160bac08c844f0cde107a08cc0c522f1042e0628bdf07e212d40008ce906ee2fa2084cbe522d22f2c25280c517be01c40019171161600048678beb02122f9c2548be317c21134789810b023104268678beb22d22f2c0628bdf22e22f8c22680270c4a431a062c11d018a45a4084411d97c645c45858003027a00345e982c504fe047419d81de823b16a40ef410997c6000c0068bd3058a45c4585827f027a2f2c5ec81090b4204745f581df067612b45f3814f004d04768b88b0b000600345e98bcb17c60b1413f813d161a12bc092843709e62f945f385731cfd0426001800d17a60b148b88b0b04fe04f40848beb0b5a12bc48687ea82132f2c5f18003001a2f4c1629171161609fc0ef84b90b5210f4486872b0fd21f845f08be7004e15e42ff8bd51b1e3bfc36c902517ca2f7422c848909ad00368b88b0b023a0b7c5ea82e517b60034084414f82ce2f9208ec06f00022f8c7898be1029e04745ef414f97c601bc00084b501ce00ac8748be90b86113c7fd411d97c601bc000811d17ce12dc07390e903bd04765f1806f03be000c8b88b0b000243a407384b917d6169416485450fd1000e5f18bd703be45c458590e90006168414a814f17a6047431b82af17a200ec1488bdf0b4a10f45f5807d097e131436c8be117ce1de42d18bd909e646120a7c00321d200042d385a917d62f7c16e8dca800745c4585800300de2f4c141814f108106c6135803b2375053e5ec8003029e03747b2414f8bba4372001d0e922e22c2c003800114c20aa4001828305120a545e98bd117b23e3411c832f064e129419281b1215a2f7421f814f1ade2f7a0a7cbdb17d6130425d84b508522f9c358849d13cd000e1548beb21d217748b88b0b0002053c1008bd30baa0cfc3be80e717aa000c16d808d1b1e2f6c3988eff0db202048b88b0b087e2f745f28aa7219e2cd45f34201a1d200047c684a504022f7c5f184b3096e47345f08be722e22c2c047843d078606c4363420185b243a4100414fa1d200041ca8bd3023a0b6431b8bd1055e0e9c0a743e99dbe09da1d3d171161610f401d84a5205e01f45f086d9097a1de45f390af23190e561548beb21d245c4585800105a60cfc3be80e717aa000c6c78eff0db20e545ef84af06750e568b88b0b238645c4585807d007a2f745f283e9088e10ba19fc2d321d245c4585800101ca1294157833b029f053c5ef433b887a1b0a157d17103622c2a154d0e9000202fc5f14295a2e22c2c141828917a618dc5e8428185923c82121c239117d08de11b819083f3115c2e1909f0865047600091b91f1900365ec800d17ae0b64166808d237a03c40378001065a2f2c5f1811d16d6449c85a80931f4e1f24676411d820e0b6400084a504863e3408e8bea801b0b34147808d237a03c40378063000e000417681ef05160a145ec8be917a246fc11c84a503f20a5403d800d17ba01741404295894a01bc0038035007a2f74140cfb708922f842538bde83f30ee436c81f90eba08de1aa9026801b10dc21d800d17be2f9c2e18fd483f3001c00086d90dbe1d743938fb522b646945e641efa37a2f5c09e8007000245ec5ed83b9046e07bc5ec832d065e0c945e5919503f243aa11bcbdb17aa024c5e68d0706ae20b20f7d1bd027a001c1aa8311204e1d7c3b186dd1e2a465419f8bca83bf2fa45ec8be508c23f120d8c0f102132f3c5f2816717b1000e58580f1179e04f45eb8be301d2039416e82d905ae2fac5e98bd50b4e0a0c6c787370f06000c5ef810907ce0f845f08bdd09122f942c1845909ad000e58580f1179e462c5e5813d17ae0b645e9828305ba2fac2d382d717aa363c77f86d90e663a6c5f180bb1e5a000c03f8437087e10b45ee41819dc62f32084c43d2141031e0ee90da817f041c0f74027979e2c2c084802717ae01c45ef84a717c202fc063806f17a62f6406684a514c2468c5e882af166239bc24584da82130474000810905ba3e7a08ec00700520064015809721d22f845f484a717be16ec2279148804f01bc0134109979e2c2c5eb810b094a000407387c317a604248d484a50002158a085c2e7004f1f0c5e9400794c20a045ef811d179a04840918007095e12b42538beb17ce2f845f185fb0ca61a8c8d48442800f08dc5e981b117ce0a045ef800117ca001c09e81df17c62f5c072857305ba0b5c2ae8beb17aa16b441b91930551001e0038bcb17ca06c45f3811d179a0084013810b03b207945e78bdb22d615d406880e51f5e3a341d3818b16a1042e0038bcb0b8e042c0c08295000e)) (q (ReplayFast.packedGroup 6 0xe320b8c06d00d630ca010c83118be31ec21b806d00d600840b98171123a06fc0cd8ba7163e3142619cc3302e531ee1df88ef09f6018420b916311291bb63b786ed0779237641888dc98bf317c3c28127106222f442f83bf1165317e036806f06820e1c0ff88a9106222f40128f3d116930ce10d891c906301bc036873521ca348c72f8e8309fe01b4037873521ca348c72f80cd2116372429b8cdb1f3601bc03580170046097c418407180e201bc611c5970c32308a60cc29f06e9301618890728b670de41cf8d790b652f0e0bc8d8c92032f0c4808e4297d7180c30482e3192d2fa61c3836c97cf14d42514be597ca06840cf8c8a97cb00040ce8c1897c740ac6a84be18fae2b622e4c5c90b9e3a643014bdf98a6068c6a9413f9d32408a008c011027d1f860f384f323621f825eec089011e30125edc1791bed2f661f08069095e3c7a5ebc6b521392f5632984e789d2139c01943d587aa081a008c4af00212f4e7fa80e516612f4608e84bf209d2f3e02a825e979b08cc1658292859b0b341494bcb8a86406403c4bbd977a2f225ddc59f053218125ccc07d0f5a00e40004b8986f60a6c15d4ab3812a2aca5b8c1f506d22dc25b5c0cf01c613725aeccfb14692d6688c867296a307740f38cc6966f2cdc0e44b4d8392074c2978fc080f300e40788078961710ec5854b4185fa378a59bd14d03312cd602e8fa49663041c26e4b0b9fbe00f47aa4aa7811a02246194a6199822dd2098c49f0262126a23ac475148f1ec42b44a458cda15444144a3988fe408a517c4450bb510660bb84188eaf1d5c3ca911093cf3b0428548af88ba22ba4eccd871bca09e46d4441988320ef24b2c4bf090d256e17483b4923b005c010806b123920de0bc812d106d252e0bc8db90ea524264848724926b05ec1728734924301747c2491d826e05c2484c703227d23ce754915891c303ac8864899a2ca4442444c0ed013d171e32785c68f8734246778cff197a1f0c5a64841a2be283a41bceb9034920b63008652902b092c5ae47f1833a3d7a3f5ca15145d1ce60eb87388d470414351463d83ae18f23f4c1fd233d1f8625690ae8fb31984672414186f605023eac0f319b11f4613f90d88f9b041c34e46c38d7a1b0a134c35104d11f160488f8e8f7f03ac47940d581aa3aea3d6c0371a81134e27d84d28f3312cc3cc4543833a150a3d5c34d10291e3604488e0833307cc0cc478181fa3c423b2cb590bf1097611d825c8ac312f42b047638cce2e223b0c0f316811d761618b368e8714c471a473d8a5e2422216ce99085a127a0efc51d03bd1cee02c8eca8e7303b4840473783ea42e239ac649148d1cbe2708c5e8dfb080c37e472b8a7e45d2389c5930ee50f56392870302750db635b83d486330db4659831889bf137c72b47078bda44a2214c38108511c161a78d708df319841c58f4d22de1a82378c6bd0a660e04848814c8a13138c88885090d8f049c6f746c38a663e22352c62907751a8e25c8108834b04b40d2469d89721372312c9d9025a24d230bc6192045179630486030bc30b8c31343498b060d222ecc05b0811171e1a2834705ca0fa21abcd9506ae367a2e2cedd2106370a1eac3d50d5916ce1cf83d51ab515fe88c90628acb0e2c79b455388c213522a6c4e10cba437a2a2c1d91eb511d6331879b0eca463a1eac6b707ae0f5471d86aa889306440cb81f70a4111161fa8e9e80af015c7ec4429869a43f2210c4ad09e6108a1e1c28520150e9e2598486867f10ec19f4395895242f21bbc0e321c1014e0e7805303990cfe7ce85a28677018c13f82c51dd5064e08a8192865f014c0594325942a28e2175c9750bc22592157c5e50f590aa62a98f56852b00c415082e308810a462cf8118851b010c076819f217605fa141c36b0a350a0614d837b057909ae2f3911505e20a32134c4ff0cd21a22131c14506222eea120c68d094508de1c181cc8403025c25e90c883df0de41eb41df83ee37320c0c311216505ee32486510689053e7988604829b1af41c09070827b041c73f412583fa158a08ec29b0c11046623f86088217193c323834282130ba486640f9822a1a72062c0f50501009e0d1874280271a347f8400f8c4e12fc304400d81f60a9c862400388f2408a000c00d17ae00041638bdb058a45ec5e940018002003c5e991691796000c8b88b0b17c603e40838bcf0f862f5a007c00f17be000c8b88b0b00262f445f180f9020e2f3c5eb828503de09047c98be9004e43445f5402780062f8c08391c48027000c068800f17be45145f4823904ee00340098bd6801f45a45e5800322e212bc2568be301f22fac0138be6801b46e40014001801a2f4c8bd8000801b00348b48bcb0006003c06281d901f22f3a062c0c517ae00348b48bcb000603a406991711616018c3c38f211dd62e6436c8731000a02041348437082a16842198bde801f45a45e5800301d245c458580c1001d031600691691796000c07491711616040c5e781d9001d00360019171018a2c2a000c00117b5001e2ba82628003000c006810901162f3400491691796079400191711616001c00080f9179e0ee47968f490e0e066c3b18236821345a45e581e5000603a48b88b0b00c61e1c79087210e0645a45e581e5000603a48b88b0b00c6001c0008be301f2041c5e78bd71e020ee43b08bcd234e) (ReplayFast.packedGroup 6 0x25842f3896b0bce20e472b827d12be0e1c188837d00461e7c4b842158d6a14cc27d8587042a132a41cc38b04f901160228a2e8bbf09cc80b4371870e008a0d6c3a511dd01161b886712126179c4b785e712be0c2441e88390bbe395c0d687dd0e963cd44b580451cae1f743c9865d09c204ac75587d307ca08c488143718bce243c1b88399156633521b8c90f0bce25842f38acf06e225e2567c37d075e350c559c02302ee25c46dd896e86e30c442f3827d20c60e1c3ee802306e21e8c4b8817712de284c847427da0c61f9c3b7827d1b79292e0a18032922b0e8c073490f921e2452517c5e712e524762f38924922b179c4b5490f8ce2179c8498ccd124924161bd90d491fb121430146f187061b0e0578535039d088611091130de21b0a1ffc53507fd187630d861d01cd12ee30d91430976408a2e2c5c5204508562ab8214834f069c28648ef8cda0d341b648eb830a0bda030c06103a12376093859291a70ec45eb48bd88fe185a45dc863068d164e84b8cdd02250c3e1c1830e85273eac15b41a58c9a194451741718b2606940b882928b27164c4f445878a66161a00bc017156522e600b8bd489cf005c27345b3802e16ca39dc0170e7522de00b8d708d47005c3514737802e1cda378c0170de10db600b836c8633005c18c4201802e08022bdc0170af522d600b8f129167005c85647f7802e1fda05fc017017d042600b81089153005c6ba4895802e304a448c0171b89221600b8db085ef005c17b4881802e421a0e1c017038521de00b8c7690cf005c7db439b802e0e6a264c0170991218e00b8f4290bf005c5a144cf802e133a3bec0170ef920ee00b8b269067005c81d4211802e0842418c0171d39200e00b8e948e27005c7d340e7802e039a265c017099500ce00b8032834b27a44e9871310060a4c4f7893713561ff410188310e3606944c5817706f6350a418c7951daa27aa406c2031b31200e84585928eef0dec3bb47138e26164a3d5c2f3209d164e2c9829306fa262c3bbc29b19cd1d5e2a890548b0f005c35a85868e8304b420b45c59d32176a2c9c9f313d61ff45bf43c7a0b606fa149c9e9052617144f283c70a5a32bc4c543c793a6164c3a089ef126e26ac1e389ea8e831714389c6b30caa2794732898a8c73401c292461187760a3c176912c8b8b27944f989e9052626ac2c989ef199a24dc4c58383015e11fc30b89eb055e138464a45938526279435a85510a5a262c23f838d20aa149408c86491cce31c441443ff870602bc76481d108e23522149c29313d10d6e1c0853517250a4e1ff829306b6199471b83a51bea164607080cf05fe1eaa1adc3ff05261acc32a89e506fe39944e180170cca27b445d89ab0ffa24dc18481790eae0d6c1a98be887ff0a4c4f289c3131627b432a86b31cca274c3fe8937211627bc4f582030b890a4e00b82931176262c1bf866d074a0d341b64293852627a2187c0af05790a4e4f289ed138627cc4e9829313e2262c3eb861708e2138c18785370a0e2f143d2430f8c3219b4358838713560c244018678852727b44e1866d13e6138c45c88b70bbe196c18790df0ce6049c3ee898b0f261e8c14983cf0c22011c67585070a1a14dc0bb81790d5224dc346868f015e0742187c9f3138627b445c88b70c1a0a4e32d84e321be19cc3ee87e30eaa1e4c3de83cf008e0c3c31c85930b220ffc3898777021e1d041ad835f07120a4a187c7d30b5e0c3c18683e10ee5200e3ee87e70eaa1dbc1ad8359077605e414782ed225a24da3c2c3cf1d7e141a3b5c37f07b91d3630f8cda8c17165c30c860a8e0b0a6c69e811c8ddb3f4c7ae46d58daa0dac43a46d588fe046430385971f9d1b4682a8d9d0c9a148a2b5cae30bfe2b3a291c52d08fe0464638852489e3005c273880300650e3629585510c9a191c29085fb037d0bce00b8f7884fb18ac1dd421f8c3204ba0dfc551215105c600b839f20de1c120a6c5512215033630c8ea080e30e94179406f8aa21ad42c4406d815e2cb2030d00f03a500960818b5a802f009400b834f00c201bc012406b9c3236a42d68e2e804b033445e806b019a005c1138025116a395c3ee874b00e21e14728812710be05343a98399110101ae066801700da01ac0df8501004a395c45987dd09c21e4c277812702e205b20dfc0cd220105c610c880c81bb09e452540cd819a018600b84f100c103360df8071869a005a037c4fd02e1008e1be919a8043073458d81c8802f20ec01180170042097c038835101ba0334037806b060617c45b74071804201c41a888a9121e20ec2f382f10da21974475407180de01b41c38e49062222a4038889107162452089c383015e0afa05dc0bb00f5036e36a8eaa8043008445480db04fa234c32e806d00d6044c0b5812710c6018488f91631109044e0ff88630226087a06dc8dd004320c401080db10ed09f662f81bf89f605c206dc02100da01ac06d81ff02d6219c0938b7e81b701b40378341070e00844548f3d10cd008662f88a900da01ac0108127037e044c0b581ff01b6087e037806d00d60d041a38387060e0ef43a6821f0ed6092c13e87df1cae20ca06dc8a91062317c01081bf120a01b4035812702d607fc1c6853700c2036c066822900de23bc29c88fd0a5e0d0439a9163070e148c20c8894871b01bc036856b0dda1eea0dfc12709f6))))) (q (q (q (ReplayFast.packedGroup 6 0xe6482e81ee9aef0e0410c8d769b8b0c44826442d9d3210b42504dbba0aa45fc08c8875145e07dc00b4db9a0aa11fc3ab447988f20922180c3011cf63b32525c66f10c63dec1a28273149536d652b882091fb062c47e4db19bb6182430d8a189b3b006401584092085366602884089b2710242ec8df08d8f1d2c3aa86c696fb14d40558b7c880314d405584008eaf1d5c301447d88fa00ca5f4c0af070614d45f4830f0226425c0e7829705323fd408a8303190a44f425147ad9eb21eb26c8c15f02ca425a278cbab08be314a213c52f1cb613c2212c427084923ae4758b889b0f08ec8194d7994b62c7c5354d77826a37c21cdc479073535d629a847f030e14925cbc031172d23f65dd88fc8d8f1d4c363888e9ae305e46c846d188fe0474382864d0da1356e8bf90550c1a3bc204cc29b013133be49c8d5b13592d360968a048d530e1c155455586222d321d8c6b50aae19b415886a9228215541d84b4da09a338c1e548a98b2e22a23f5c59d0fd513de33084f6842314cc108483d9aee2d32050c0cb01411b561c1883c89e333bc27846d18daa1b42395c6610e550c660498318851b075c1464d5f9fc235cc17b4221844226341bf88cd0359354e14d8141153508860118a03044227f406f89f8844326346a98e4b0ce208826a9cd531359356e66689f69aa724e431989f69a9342344fb4d41869a07ba475c29b0e0a41ac48284bf11d534f61c3860d120908861a682211a1317e456c4d078bce254a67fd04520f133ee5568ab904f6297a677c093012e1492593c38122cd26a6752801684e309c459346258c4a26a2659c0e51dc106060cc81808b8f19342e34b45a13233548778c1b06810db61d2866d06d90f6e65983da8c6704b43198b450ce533b60ce835e99d7361c5d382851bc933a6808816a962f11fc8bf852d023a179426280e30c71117e58b88e0826311fc8bf85e5047e12e4098429388be1402138d0ef04e20a4a672c0a30152337630e88fc99b31a5c0e9821b0d7d325635e8ae299130bcc065911c990f0ecc1d84bcd9dda3c8c5e645c58b2e1712288c8a122aa181a158c6210c3e039a02ac055056112f633586190a22185a1d4c6b70cd6186430b80cd0d5612f41d4855c8a231444751458d8996163263ccf8b235d310e51989470406278a288c51118851f3e1788c788c5f15a43e7862e98ff2e4451f4bf38c0a181c2ce8486870b3c5c1c24bd7897e18e247ecc95012a0bcc47e80328eaf13142f245238aa20e343ab852317ad0946083825081af167c06b4257945e18e2128cfd3060108a61148bf281af0bcc06b809519290016128800504ad0a562ce82950fd508fe06880d30c4d035e17985fd01ae08fa212c3f1084a1792601c6b90d0d10be2179147081a03941244c018b7a1812511cf5314592856174800e847f167464a823f0c4d1fae23e860888d30e9c7398468864b285419287eb0a72288a5dcc091012e032c06c8bb897833e2c59845718ae23dc45e04b2598062c9421d8c010002321c0cf8c7e990f321c21d8c8899a300bc2044cc7896a13725e0ce39178210fc7274cc18a6a100a2d3ccc10b4e16a470f4cc19b4616946d74cbd801e1812240c4810c0532ce081904685430b8c1504c97992a39d4007859d047d32563028607012e0bca3a2c0f3058a0bd43a286dd0e6242aa645c4b516612406078820a87fb0ff44804c7b943a28ac2a38a3e98ef385c8c18ba498e33f548638cda977f041426d4b6996da2efc5b44c5f8cda06fa2bdd0a70af622a2628c28506c91fc67f387f10ea501be295806e98672c5415f43cfa2220f3c1ffc12707fd307604a80910579305658a8b7a98270bc47a64be9822600941874bdd88c217e25ebc64910512f5658e88671db52cbe3258b2e8e0b0dec3824bc987da3a4a4fac17113e9155e35a85569653022c5ee436580c63baa18cc36506310cee079833a867f00f419f43c380760f0a0d8c27b03612c360798b288cb70b4c58645b18cb616c20d2c64903492f1671f8e4708762f22597c651165e2112108c2110399017e055805e9773137424e43ff87f60ffa182c68f056d0ac615883048e8713ec35e8f3e844f1af41138742959f3e5c48c4a1394262b3a51bca37056d2dc63068d92965f15445b8882887fb0ff45978bb896ff196434f418183020d2a5aed1551fae1aa2593d0ef164d047e08f834496b7015402c81d2969b21dc0e94b438a661af4759410982120d2a593c27705b20ada58dc0d101ca136a0a7d0ef029d256e0fa895a946f305415d47f58a7228da114c0d301c608a2351c6a302d9155e33683b30aae1ab227bc4e10a7e13dc3fa8ded024e04e48ae4ae38a561a5a1f4c17b07d12b3e5ae8a24841f083c1eb42498492181a559c53f12dd28be0678db4923b0bb4469490f80ba0af2477c5210d22194a1d8c3b101cd210e1d583ad01cd17562b181f70a4d028629688430a42028427345998baa174c260859891a70adc5e782ba80af126c02b849e8bd717ac4bc483d803602a45a6483983fa039a3cfd10b098a29f22c3c3110732307466a4071869a01c213ec225021107be1cc81ee8047179c4b780230bce2474338896b1706424a10ac3152059011679a909b1e99008e33885e3008a19c487485e70fae008c4bc88d30429008e01180450ce21f5c110c34d09f60882011c5e712de) (q (ReplayFast.packedGroup 6 0xf7e36e87be813f027c6d3425d82aa332a04fc0e91562041c07e81050202365c6108d3b16f6022401b806307be36bc04f811100f623846b684370eae1f447bf875f1b4644ac3e0825d0dce36541ff82c31b4a129c379475f87be36bc0838d9702022dec07e8c21013e23843e8803701d201ec21b8e6e8eaf1c4c6d447318dce15da389c1dd03b636ac3f48d9e8d8706ac0a58cca87bf04045bd80fd184200dc07486c307be44ac04f807a87bf36a43898dab0d8636840838d9701fa308406980cf089a3a7c2e68e9907be140c6d284ab08ee1e3c37790208e27041469d81dd01fa30840808b7b0962041c6cb82c90d863684031901e813f1b6c373810116f603f4610803701d2027a382c36b1b291b0e6d4891b1b4612bc0838d97059218340808b7b00c603f4610808901d21b0c37986e70f811b0e0828d3b019e03440ee81db03ae07646d58d9f1a02332c2b985cd03be28bc289814b075e404463e82488b0f2a0434b44e9815e2cb4274847f22fe2eec303864d0c9e1904323829710ea161c45982be8d5f07441478c9a8a2f0c2433c9123178e145c3f3464b8ea61d24794830907060c3c089828f05da0d7c5d7817703fe1b0a274c18b09d221d2308c6691d85163e0fd85ca8b0f14d476d87130a4104860908d168acb0634602456191921584303451784961dbc46e44198832049c3a987490e963ca43b486111f99106629a80af0706425c0e881ff083111f61c182b686330e2c05783190ed21d2c3aa875318c2223a18ccf5f1e9a07fc17686c3022605dc40a414186fe413414d89050e0a05043f5864b06e6429425f88951cea0c6211fc37f0536241438281410d5e12fc11f8e75146d1006267840117a9104e4b98413124a25bc29f8e890fb236dc3068975204604bc4af89570b1e25c423f8966882725cc4b7847d0f661ed43d887a30fbe39643ec8db7082618344ba8961204611c472989710a5e32bc72b89768a2b14fc833447d92e633844b744138fb23cdc2b2860d070e24144af43ff8912100a1fbc0f11f750f6e7f0861c873b138c72b87dd0f261e8c76a83ff1d550e664be89a71cae1f9c3b78023073a18a4774838707160e621cec97d07763d341c383999b8a26821c9c53f1d121f621c2c03701d60e121c8c3e3070b0e54718809c866312dc41c422396760ce45bd42018a06156a085c7570a410286111802301420e740f785f104b6042c1a68d88821702841bc9099053e0c4471e839916c20de41ed8223073a096c11081ef014217c410086970d6e426414f83111fee33541cc811b070a192432383311b722d140858d7708f90e16050837921320a7c1888e3d15290806111822100460de484c829f0622028471e829d1fee0e7466a83990d1618fc5708ab9172a0d2c16882010ebe1cc48d5841319f631e4566420180460e6457086410c86426414e8cd506aa0edc1c8839303d2076c34c8d5b160e2a7c60d8757043a0802111c39d03de266a085c39906f2426414f8311014238f41a6810b1ad23fdc0d683db073a1d5c2f285211f1620045a240a187b642641888cd5073207bc337859701420d342c3842903122004345800d0ca613ac1c283f70942063e1108a008143165c3379099053a0c447fb8cd5031e0284241851f01ce194c345851481430e641a683111fee426414f851719aa063c7198b13073a408c30e822307a602fc050898c8a2f33540c7866f0622165c7fb86530d16408c30e8515844635021edccd50622390c28985150a2e0f6c337859711dd0f6e1ce83790d1a0e6484c829f062238f41a68d4102160f6a721c68d073210a41cc834d16892e567be8b949b7f414482b4c3d987a1d4a0f7c6690d760d3c0f78ece9aa70e1c6e247f19c8626223a8c76f0ea21d6c3f84b6586f60a6c65f4363821a0d8a3fbc653047a04843fb4b6380d2023c2538f2088270b142094267845a09e46df82c504cd2d3e1168dbf04f23dda511cba3175214145a74a139446284c50f4b1796c610e421f8b6491d70dec35b839f11d6354a098c52d162e04c273bc7f90ac933ce74c8cf31dca126a151c2a304b539be2dd90c69ccf040407b849c86d30da485941ab8dfe1de427984ad0355288e5098a2296bb0fd45ae4d57852e0af24a6c94d13070bc44c145c58c3217125b1cd57087a2d8a72fc0e51f0d334600d8cd09cb70fe42434e5185b62c42601c6691805393e03180691741224625884af1c351f363e688908c4f12e43134e4d8d1a43c2724cda3095a36aa723d0611e9e0aea721c2f112a52f6e51f8c7f17b627423c2c5310992029c2c58e911d0e14dc23883fb0f0933e64a08a2b199a26d2012c2bd004a0afa641c12718f92f965f28cf917ca43d46414e3f9ec23cc45884e3da1de3d841b74e3b80460c9271ccfe902d538de2968cae9c6b12e42f24df18caa37c26facbc3140d047e08f86529be31acc73244319faa228421883f30a4137be28c855c9bdb04b47638d708cbf14fc2b490890cbd30062cb8b0f180122ee0278155117525264a489bd025a283a64bc10b1fa51ee67e98c968f4b12143ab84268f230bf43eb85f91afd163e184866102f2139471e8b670c1a1e943d487b90eb6163c3c84dcb87f62cb25a2cb450cde161a4b6c12d12d90db61bf836c9b93183451c4dc78b6e438a1f4c6690caa0fa41a0420f87020e8c10741ef8622) (ReplayFast.packedGroup 6 0x1fe0218c910336068c3c08c20804336a40108daa80cb03b40788c151841008604f8da7096e008426e85731b4d008601084591b4d008621b80071b4a00846d184a700d2023c0218c91013e36846d384b708c611845bd8dad01e235bc77b90e90b4e1b6438987870582039c0fb81fb1a02332c0ce80648043027c0108da6807f17542ad4021898215cc7b940079b52369c85b807f1842001c69d80431922068c6d3819f1b42011c6d48021007e2dec895809a80ff01fc2468da680ff369c0038d3b1b5242dc01040079b52027c0038c211b4e12cc246817e800f067c6d48165000e10dc74c912a800f010c6d4819f1922001c68081a102ca2dec6d080470135001e0448da9008632440a88ccb021a001c6d581e71b4e070c16081ed1b4639242798f0b01d601fa0f6d0b71b51071629e84f30e121e0c7ef419f9b4e36a40e284b308b2067a0f1c043192207b40f987571a75075e7e3807a838b111c74c419f891200841a48d3a82ff160c26d40c58086324466581d9016615dc20886e50ace1dc46c68b231cd2368a05bcccb0086246c0b78da30a8243e2059c0431922432c3988700807f11c4244848d038a368461086e90dd61b9c04480ed0e061c9c0598d011cd600fa059c0431922043c39c828d1ab244fc12e403f807e07dc28e85cc8097432c665403f9b4601a40218c91013e36ac72481dd02fa1bcc51382c1199607cc45a40218966027c0108b7b08c61362010c0211b46010c648809f00e603c401f86d90dbe1c9c025819b0346308427a8781016e14748958dab0356332c0f99011116a0a6c1bd8d28809712cc04f84db0ace15cc10481dd1b5500fe0788043192200e4259809f00f610dc26c402183fe010c6488d01021e06740eb802116f600e4078803f0e4a1c8c36e870d00f605fc0cf912a807f07fc6d1802116f603c40218c91007234040eb819d096611c404f82090ace135c21b845900f618f46d086d90dba35643bc86ff018a44fc7ef8ccb03f63922010cd010966010c04f84630a82135c6d5857d007e30840258021016507160218c91091a15dc61040c5813e22d4259804319221c3c7d880c51b2e1df416d8356818b075c04f88b5038a36bc0c98d9f05c236a40628da307e2113430285971ff503160eb808b00d212bc06241c585ba0ba46cb81931b3d067e2818e6c832703d47cc403f8086324401f856703c606846d48583167a34ea0bec4f302b709746d4407f82ca2dea02dc9090e71010e6d4815b00fe010c40a8da080870714021815f16f605f4610803701d6159c6d385830ae634ec6d581dd055a369425483e3033e3404159890100b61e3c377888880b70edc6d2805b08ee140c0c981f51b3e0ee477c8d96856700dc39186e71111067e0cf8390855b056c03f8e98838b369c021805b02be2dec0be8c21006e056c2b38ab10b0615f42b98581089a34ec6d581dd167a41640cf8d011d323f2408a83f3089105f604f804300b6057c5bd8ab11a7e0cbc0be8d6d0076369c2c18573091a1fec69d8dab1b4a0acc15680f103ba12a40478d971b2a0b0c628417d8086027c02d8d3f15620ad43fd8da682b7369c03f8da30086016c0af85830ae634ec6d5815b1b42052c27e8ccb09e61dec479415b8086160c69d85731b56057c5bd80f11b4610ec01e807b0d861b6203fc4fb0085016e02d8c21038a010c03f8da680b7369c02d8d01036e010c03fcab10ff636a202dc05b1a761d7c5bd803701d6010c0cd85671fb61ce202dc0430f62369a021c05b086e369c3ef8da100fe056c0cd8385091a3084021809b02f90e166d3880100fd056e03f8da7013e056c246832e82b7056c0bec75f16f5056e02d843721fe308203fc3ff1b4e016c03f84611b5101fe6658da51b521f7c6d08da700b610dc0af844d16f6368c253807f0fb2168c5858c210efe2de46b58e9b070a3c9203fcda700b611346d184a702be2dec6d6808f0fbe368421b84f31b5601fc0cd815b00cb12dc01e8da321d2019404f80f103b22e1c77b8d6f0db2169c38587870fd20b046cf80e7071207dc0be8d0080ff369c02d844d1b46129c3ef8da102be2dec01e83e3086e01fc36c877108e501fe5bd807f0f7e2de46b58f2518411f7e6d3805b08b236a21c2c1b50fbd016e6d4805b02b7056c69d405b870a027c6d4815f16f603c402d8da1007a33243f6814b199607646d38fc91b4644ac03d89eb0db213cc38587711b563cec0b885cb226a07dc2818d0119762c8c0cf8da5091a30821c2cda71b52027c0af8b7b01e221d46808839070a1b643b88e7f09ba1e646d584b51b4a40c46d1438580b636846d4815f16f600f41c2807a9073016c6d08da902be2dec01e819b107121d602d8da11b52057c5bd803d033606d441ccc21013a1ba436e87bf070b016c04f912b198e369a02dcda9102a368c2018da7091236941f384951842124c0a58ccb02be2dec2808cd100b62ac441c8dab09e627ac21e8dad0cfa1a5c09b819b036e0e1468048399b4e027c73f477b96f6125461084891b4a1f6421e8dad094e0f9c3bd8fbf08451dee5bd80eb006e016c3bd86e7013a066c0cf8b531a01205602d8f6a9003027c25984da8fd712dc26d47dfa27e34023eccfc70f7d1f4648d8da28f8305946d447b588c636a23d8c5831b51184e3098dae8ebf057c6d447578c7a34021ffc14b1b51))) (q (q (ReplayFast.packedGroup 6 0x8c41f280150d921dcc2ca8e9b082a3b4c0adc36309f104ee011865d0ce61f743c98eab07f614d41c180af073a1cbc28b90971d92074410d81df144a273c2b58c3e823701c408d89d7141e01e41c38dc522bd046e0118071023604ec4a486750fba1e4c76c8399171624cc03c838707163714062413b804602f208dc02300e2046c09380bd877e02f208dc0af070614d4338909719b2086c32186411b76156c5098b0102ce2b5a087c9b3136a372c75540ed825a250a06dc93d0176250a062c9c7025a24ba05ec54d136502ee29f8d0c80e325f44c7867100ca01c4666892680e302844c0834d0b22341c0388535070208644ce8675184a1f7409386c703a60e1c05283d31f161f1464b82fe816f138c1e740b38afe418c12587dd0eaa027a058c0230cf1027e29a8383015e1abc1874079804601e204dc531191d024e1c58dbc80f336f433a87e70ede1a92032c7f1133601ec12d82fd0cf21f9c3b7809313120aac1e080650be2379c6fd816102ae05a464e8cd3173604ec3808e9b1e321b7c03c8b6f12fa43bc12682cd1b9d01962d0809300f6266c33c87dd131e254c127897d10aa215c4c88065077e093432e84e1063604ac3e983e52205024e3f8807b04b60bf43c88d7f1afa11846bd407f8a6214cc677407b8046266a032c99b01b62642021c551037e0ba4414402b991a32641428b2a8043329485f8c531bb2379c5ef875c800f36a40108007089a369a010cda70056008469d809f1f0236a2015c007096a369a003c0211a76001c0a88da8800f008469d87c11996368c0038da5008632445bd803900ca01ec01585a280f7010c6488ccb021a001c6d28da307ce129c21b8da700f636ac29e8b850e0101ee0108e811a75019603d8b7b1996368c0108d3b09e636ac6d48065086e3a046d340659b4e368c0108d3b000e36941cb80650a0612545918c2107be1e2a03dc04319222dec01c8ccb021a001c6d28da307ce129c0108d3b1b4244ac0e28dab1b4e0e5c2818775164501960108d3b0aea027c3f5404b804625da015c77f0f063a6c37180bb144d00866d3802103ba001c6d28043192201fc6d08047005636a4025843708c611345bd8da301e201ec36e8b62809736a4015802103ba001c6d28043192202cc0258c2101da15dc20886e90dca14e438180c72196018c0878cca809736a4015807f004207740038da5008632440498da300ca2d8c04d87030095024e05880931b51026e0158043192201fc6d08047004207740038da500ca2d8c78e86dd013502ce0588da9000e369403f8da107c6010c6488021095202dc61080931b4602cc3c48476813701ec2d1809b16f5024e003809f1562024a05bc3e30aee38c423b40939f920fcc00f802f096a430c24b854f0d1e06ec04940b38056001c6d2802109520774047806900ca1bca058c0071b4a01fc6d083e30042010c6488d010a0a150c38a878f0729024e22490590161012e895815502fa012a015c09f012600ac5bd87b5013633c46d1409b82fa0082015c0bd0086324403f8da1008e001c6d28021095200ac21b807b0db202dc6d18d6f035636a46658461013602cc6d68d9721d202fc2d3402b80e601fc6d08007005610fc8958dad096a10cc2dd9022805701fc03982c10086368401081ff013e03146d184b51f9200ac07380b302d5031605e82c1000e36942548d6f0b42184c0b886268167001c6d281f30e7e078a049c0bd0086324403f8da1008e001c6d28093199602cc5bd80c50236368c89581d682370b0404f84b51f9210cc4f5802b087e3fcc6d68d9f0b760b546d740c58086324403f8da1008e001c6d28021095210dc03d86d90ef23f7c6d180b7889a36a2059c09302b5026e04f82c705860b246cf8d951b5e0254793409380fe36840218c910042432c0498b7b0166308458a8043192204340038da5095210dc22881c51b45024e74d86df0e061c9405e82c10086324403f8da1008e00840ee809f00e601ec03c912b086e12d426e8567018a082a03fc02103ba010c648807f0126332c08d90cb0e063a6c39286df01360b0405e8207076e11745bd80b700f1026e01080931996046c0218c91021a026c21b80071b4a12a40ee808f1e1616140788d9722762dea08dc4f30fa1024e04d843700fe001c6d28021095207740478ab108ba2dec03180f102fe34040f9819d1b5a36a448d811b1b46140c1f38c1b0332024c1fb8b630ace14e478e84230b4217dc33e8e6109a9024e049809f0582039c25c8daf05aa0b3c3828d9e8237246c6d1845d02fe34040ff811b000e369422e8b7b01e2018c01084a903ba023c37987891645046e08d81f30126010c04f82c101ce12e46d782c905aa0b3c6cb8d9f1b2a3fd41b590d30702003459b419d887a1f420bfcb7b01e2010c648806300fe001c6d280210952077404785051796150c388870b01921c841608207018b0edc05bc2ef1fea365a04dc07f1b52026c6808093016e07cc062810f82aa2dea062c0071b4a008425481dd0086324404f8063007203c403d86d90dbe1de43b880c70e4e0b0410480e7096a368c1f385a30a7211da05bc0210086324466580b716f600e4078807b0db206ac3e840b7813636a422c81ff000e36940628c21092a02dc4f5409b9b5200840038da50086324408785050c7a150c5bd870f0e060554665853d0fa1) (ReplayFast.packedGroup 6 0x23a4272808b011e14344db87a90eb62b140f789ce835306a448881ef04aa212c71b888284ab1aec32a8257164e095413489b684ab022c0448ac50eb21c7482b825484d321f44348b2700ae201a097c12f1219098644b86d1119d06a64888087035204a4423425d8b7a3cc212ac80f1c6e20120d4c6550d6e021c59381a9025220120d4c08b011209740d482550e3509760968257909e38dc46042558f2a3adc043831f0c7613bc094884e849f3b54445424d8ce2019211fc0e508f108d61d08914846314b4751422f9ece0afa113c031044b167c14c860512ca182210dc2b10d61082e1028a92841329dc34b420784722f3a0f9ce991f9212720f6c0d11ed1078e209897883af28745ed8a2a838b19b41bd8d43075e339c66281f713521aaa0e1c5bb1fa2336a0dfc2851b0504c616e8e5081bf3d1c05f40c5996e2e9202bc65f01be015c0628b8d019a2782062c0df0386015e06f8057018a199c0df80030b2e1a642b3855b06aa14fc39583930ad20e2c30687b30882181430187630f463a7c8a78c0116ce277c1a78caf09163892062c65f14520314505405781be19540df819b06aa1a642b3852d08fe0714098864d0c9e191c82a8a2f1cfe015a0e2c47f0a5a19542cb80030cce36ec328805709ba2dac12b40df837e197c06f8a3b038a28e43068392838b14fc83680df0f462d9c51541c38bda09a20dfc53f0ad21ecc3a58d49135906de1c18d02807f11fc01f905481b7354c1de4025962e036a009c0250025069632181a48327076c0c941ab87da10220bec64702f906862cd85de833f0e0c60e419d83ea0da2001c61b000505fe21b857082fb19042e341798b3a109206bc59701ad05c613f8744829b01741304141825a138c0bc894b071e16e203cc07913a626ac0a089f303de270c4f4814d1132262c0b889e4829b01e44e9814113e63b3c1a786bb13d227d43fe908b085227ac4f7838709ee262c6c889e4828305340a089c2829b27d432c80230ce61f743aa89ab1d1e30941258127029a1ff20b8ce3713d905364c5809f13c901e603c89ab13ea27bc4c589e5029a270c1c58419126e080c3fe8de8829b27d418886d11b8a41cc4f6838702ee37dc4f540799316279403c89c302820dec04d89f280f327d41c58079211627ca0a0c311028227d401186590ce61f6c72c83871dd22dd430689f1025e262a0a0d04d131504ae0a0823e82530d3c1b6411b8f261e8c05b410f8eee273a066c4ff1d9d01be347868d0601016e72f8f47020e3fd43be8d288087328c3418cb8804300842a886b501990086010812909fa01ba010c12920d201bc2a884fb004223946ba8522804319b40949069222e05fc02180e701fa040426485510d6a1ab41c6814d165e317c05f852b00de13ec218812b0ace331431c85ff02fa0aec15c86930ca6147c0b882af0bde100c3e5805b02ae00846ec82331b59016e5e28b2516a2043c5aa8b21177a2d2402d8b6c821f043c08d8b3d000230e4616872d188d05365228c5f222e04ac09490690a5605fc0a682e901ce31f4032417f8aa214ac25984b9078d04ae094806f09fa04ac2918cef140105f60a68064825704ac324863f108a06dc35a8ae2825704a4037906902be14ac2a89117008604ac2908845055206dc26584c9081a12148988c8f055e17bc203817102b7297c09dcaf108762ba2095c643029a44c41c1908b00c904a65228c5f0aa21ad46628557222e14ac10d8bd704f903ae0758fef1731046e5bb8d64821f00dc01e8c5a81b735946ae843b16d903166b8853b194d02f6298905881773f4c7d440a7924e2664101898880e31a5c322836e80db187409740158a3e3952002c67100e2001405d8023069a029c050801500da28d44db8a17139e209431981270166036a05dc37f221206b2036c67100e20014011834d002a028433c87dd0eaa01b450f89cb065614dc50990550a5a11fc32686090a4a0a3c0bb904b136501b63388071000a008c1a680150cf21f743c980a70a9a3aac1fd80bb0a7e284c0368948817701c4093802309be34340ff90971291029e038800506fe19c446d8a05004606b41a68a0f002a02ec50440158a62089c6848634800b00144d780710046281432e811b0eee271c1848bb5024e19cc3ee87550e963cd4125809f12761f943db89d711b600541e48a08802b049c3bb85570a460ec40ca80a709a208945f2400580e2008c08d80bd0cf2049c00287dd134e27743aa812d0eee197449989c116b2092c04f400580e2008c08d800513663b643bb85171395001603880230236197433987dd0f26005400280af073a043a002c777134221cc011865d0ce61f943db84e10ce224ac0029067136e0ec42ab86b50a460344112878519f10016495812910de21c4011865d0ce61f743c98eab008e1f6c3cd87a309c219b43388537000a0314095813b1372033445e86b519f22d9c4db413b82760f8420a87728277197401186730fba1f4c18387db0f361f8c3de84f90b6216bc09c82650c521aa41a5412b808e0f9436286cb0ee61b3c380841502b5031611a826b12ad001609487931d56011c3aa84e10cba001439486ff06c620441f086c104620c343e94005800a09543e7822f061a33b200ac0710046197433987dd0f263aac02387db0f361384093811b170604ac09d881f103a1ddc0628b590f5e)) (q (ReplayFast.packedGroup 6 0x17f4682823b03821bb467e8cf71a2609e41dc882e803f0024005801d8d66195400bc1bb037a1a5a005c6650caa023c044808d186a2ca40058cad1622146c2fe8bea80171acc3328089011e023461a8b290caa3ac459c8247050631a46fc8c4d16ba0ca462e82fd17e213cc62089831069002632a808f0112023400b801d030e053c0198c35165200246568cdb1f8206740918614801301b400b803316520224047808d186a061c0048c571e961cda004c08f0066022400b800918da00740c3814f031631a2004c0170112023c01981871652256c62b806d003a06645f8814f18d2007c2798c5d00120224047808d0bc230d2004c089011e002c00480c1018616842e78c2704de1ccc74d8f2c80db00740c380170066053c3a68089011e0394594819917e231a46548c5700da130c0e78c5c80db023c0448c69031631b2019c187003a195401980e501c6362c25f83b5021601b485984ed0c02345a019c14f030e007400b865500661e3408581150cca37c4656819d1cb504561c1878d03060224046895b186207448968f470229074604680890f1a06645f68c371ce62a9c0e7c4f3003d0456771802f022a3d1484b848683070b7415d410b802e1e340a781870706336c0858f510575042e0448017011a30ec0a78cdb186e061c00e818b186100ce334814f030e00742ff8cdb0caa00cc830806d216613b4416406d829e336c0c3801d002e022c0448c0b181e062c5ff4033829e061c2ff8cdb002e0e0c045808900da14d480980331816303c0e88bff0d36049c0854033870611045dd8017010e07ac0c183d1006601645f4406d829e336c0c3801d002e195473984871cb600bc0e781991f82089c13b828d00da229a146c179148d09de00f8089031631942798bf6844f022462c8c5517de13cc47488f50a76239a0e7c14f19b6061c00e8017011602246058c0f03162ffc1918bfc83171a6c00f890b0a72240a0a7c01d002e022c044808d029e07dc0fe8b2917f217fc588855a829f00740c380171b9a3a5c32a8b291dc642cc28d802d0ca61574044808f01ca13142608597029e24320c3c29b002e02240468351185d053e80a8277184d00762b2801c8217226c135887c803b007400b810b030e062c1c18087011e0224046847f165a13a46428c3505c6221405f829908020afc5cb8d92821711fc594401d8706195400e86b322cd00762978017070600740e78b29011602242418bbf180d01b6485838b139d007600e8a2f01a603440c58017010e042c76284850a5e0e0c32a883d026a109c1178299177639d403682bc82170e0c00b852f010e023c044808d0a3e30d414c84e7026a20f200fc8a311ea0e2c445401d8706005c0c38e47010e089c00e801f0c9a194428f860307b6053c308401f810e005c2978227003e061c1c1813502160a343028603052e120c41e428d870602240468597121a0a3415e82bb0a222a9c61d86370b5a307a146c597121a19542978e630706023c04482970c0220f42908c6d098231742d28c6b0cfe3132085c08f011202341ed828d186a17f4085428d890617fc73a82ba844f062c0c3838301ae089c019822f05322eec7e983db1979089e0c580d7030e00c466e87a480db199c39d40178706195403686b322ce005c045808f112623e44388ac50eb21e9c82088d8844b2b1443e412190fe2b1442e406d815e01b44688017118e022c047808d044a227200bc017180901b600b80af0a5e01b41c186550116023c0468d2b1a220a9c2ff91671a2a34d43158d1f0cfe34ca036c79906ee3f7200bc28d0d6601b409081870316028c05480d70c06182414c8017084d048614686b3015e022c047808d0242231c44e88d1044b220c46289e720ed05e6045808d1e5205e4452890320ee22320bccf291d7a022c047808d0a161434832889a824301b414686b30152062406b811c80db048414686b3088602a432a806d0a3e109c334823c80db0a3435980af00da234404588ab112623e4476838b1bed01b605180a9010e06140c4806d0f563ee46e24121851a1acc0438121014602a40578565030a062414d83cb00da089c06b87b88243021c14686b3088606bc0da80a9015e089409086b30f3205e424283eb03322ec433f8e38844b0a343cc81af036a028c054907b044a00bc2ce848507e23b8c0cc82ad0bfe0acc58a85f307fa01e2159cbb70cfa3ff2156cf4706090896043828d0d66110c05480af024304841828225084e397c2434225814602bc1128bbb030e120c1ed8e74824306bc0de80a90706195414c860100663974090428d837a19547314269985631d42d68c62817302e4488825589fa3b3a0d6d05710f106a682088de8173021c0d4825504d20ab444b8379035a06a412a8269123e23c412a81a904d20a34047808b11fe237c82087a30f661ea438f83b701720304044866117ea370c3ce887920ae0f52156c08f011606a412a826911fe237c82087a90eb609f2146c1a904aa09a447f853911e109f6562887884d741d4562426991f21aec32a808b0112095c3d4871f0eb621c4562889304d2235482b88c31cc2205a134c08706a61aec12b87a90eb62b1444988b706f21e8c3d9808b04d2238c67f8df684d31aec12b87a90eb62b14449871f0116022482b8655103e398446542578116023c8208e5311a909560d4890711ee) (ReplayFast.packedGroup 6 0x1e8c3aa8887158a002a00fd0411119002e045808f0015007682b8808802f005c3ee875510e22b140508892802f213400b80090eee371445883871b7a1834307812e802f005c3ee87550241005e00480230ce6197445140098012007c05c800901821c6c3ca885d113e2e2c4514009801220ac06080090066214c824871d0eda2032005c86d20822192004c033002e002405c808b011e0224005886d10ba201c4db886509c6080c0d3400b80da00cc005801d002e02e4029806f025a32c4135888c80df235c504889f04ae1e84824406d803a00cc00580170012022c0478819102641043d4875b158a2024029c6b30389007e00480b901160224405805310b9007600b80090116023c044801d1206209c47190410f521c7c07c401d803e00cc00e8017141223dc045808f011241043d4871f20ae26da00ec009003e206c00b8009103201b43d3801c80db022c047850f102d0076004800b0eb200741bd809b101d007e00b800b0012022c047808d0ace007c4138819010e142c29d87a90eb60074188829b209a1584036401f8172005c045808f0112007c48188b10406069c27288f4803f005c05c801f20921c5c38e876d02f2080c06d401f802e02e4045808f01122174452850b0f521c7c0294017803e005c43e80170016002405c8021100e21744db904904061c743b690530169005e00f80c3017222c408580171216412438d88e30f2a04b476a88f4802f01bc00f889b06f6005c00540c380de0084087810b00de02e4061887f110e4124096871b0f2a093a061c00b0d661954061410b80de007c00586550012209c40486b301870dec82c8d430a263312037c06f0183002440f406f80de022c04480c3004226dc0608a088187007c045808911c6030c3ac871d01f3415c43e40c3803e0892037c01f00de002c045808d20921c5c7948ac506ba0e1c43e80b5a0921c7c3dd8cad0a6e419a037c0090172022c044806f1015007e00480b9003e02d440580c30da221fc02b88a2818702d405c889c818336fc56240b58116023400f80b520921c5c794907711961b4444940b5801202d4368880e816b0024060801e810f00241bd8087016a0306404801d102e1d6c73b40b58116023482487170e3e3ca43dd90770a2a222a043c0090172022c04480871015007e0058655001202e40458089003e202c45386b90a564164043c87f00df217456287590e3a014e82b889e803f002c00f837b0da2005c463401f8016007c84589ce803f00240458089011a41dc3ac871d003e00cc40d9057141100ce845800a803f022c04690770eb61fe4738890d10d219845a38dc910c1007600480b90116023440490771015005e2958c8e8017216400b800b0e2e3ca413e826080170024411808b0112002a00bc8ff11be0024411808b011206b4045808f0e2e3af40d4400b835a237a004c9110172422c00b800b0caa19a41888053006600241fc80b48013014c005801f06d60074004837d0caa023c044806f189a315c0438c1703661a5c3408c66810f023c04480c080df014c005801f06d6021c14e801d00120df432a808f037a06bc34b806f06a238046a783b91bc1007e045808f003e00cc32a800b062219a41fc801700a602d630091248067002c004808b011e022400d818906a234745fe80331a3d021e0058017010e0d4405a40c187720bf462040b58116023c0448d1d189a061407c40878016014c1888669002e19541fc86011a46045c27540538016002400b8351062219a432a808f011202346e88c2f07f2014c05583a71ba5014e046808f1ba2022461780331ba5005e00586550cd20d44188837d010e022c04780890a5e18c40c683ad075634745fe8375090620cc14f860100a622e2005c01d002e002c00480b506a2022c047808d1a3a37446558e010716216a05ac0091095007e1a88d1c802f002c00b85370012007a00ec0091099005e0468017003a01b61a88dd6803f022c046884d1096216c782866110a1005e00b80090bfe2c3c300801d003e01b406080b5121a22846e040c19a7224342068dc080db06ec32a81bd0d2e17fc300867d0cfe01b200fc01d003e0224637401f803a18042ff801709661e640448c7500122c3c0608251188a18ac63980c309aa007c26e40c3811202d42278269121903060058b6b016a24343078916816b199c5c0406d835e06d40ba816f016a45fc0cc401f81a245fc649401d8012002c429885b0a7e214200bc0170bfe005c004801d003e0b5c17d4033891a41f200fc01f0f32022c0448c0f181a18ac5fd401f811602243cc8c09011602243418bfc803b005c3008009011602246038d350dda34543158d33011634c43418d1e802f022c046878d0f323442005c00b1b16005c00e8cad19b62d5c2ff83b3010e039c045808d0f1a342c41980f701f60ca419387c2803b005c00580090116023400e83511a1500766c586650caa17fc58881fd1bde2ce200bc00b0cca002432a80170bfe336c58882831671005e005801d03be199432a8089011a32b466d81f509da30bc19185fb0ca5002e35980090caa002c00b801f0012022c047808d1a1e0b84124808f011602346878009003e3ac41238b0f1a0a186468e8d2d121a1acc33286550116023c5ae86831a4a16a4697401f8012002c35986550116023c0468b11003e343c6908b0f0542)))) (q (q (ReplayFast.packedGroup 6 0x172467a400d812200440998107096a136404880111d321a44216800d039504ce02280110caa1f5c57e409181222bac048801100f2195421e810f8bf22bf2048c073002201e434886930d16195481a809508061254048802915b22c0c28085730b06159c0b08b07153e3db42c3409580e6025409d4103807a00ec55240ff81223bf4078c15b012b02541298a54812b10e421e8a52812329b4533843d1481011600890348053004432a87d68023004400cc019012a00a4048910721e50046078834d01fe1a4c34583d70746043c0088221099e2b4a008c0ff01e20d3454b81030d261a2c1eb83391516076402283a3086e060404785a10b7a170c56d8ad1002213cc6af8ad682070114099810302e604cc569417381fe1a4c078868b02660f5c02286410c7e195408384610eca3c9c0b94133869a03c2087c0f101fe1a4c34582db1a4d03c607f86910d163d1c07882d9021e13ec2c6410f808a03c407f84370caa019416c8fa91cbe1ffc7fa810f02662b4c193832d02c229e454c8a51040a2a32099cadf064e2b52087c1330caa0e1c0878185140104ce348865502650616348865519de04ce251829314d643fc52d410f85b21a443498133107903c621b8045030a03c408786550ffe17c418185a101d2064c0c48aaa832703c402286550be2114c611410f8caa0a8c72285f081e301140c28ff5086e19543ff85f11f52168407882a314b22ad455e8a6904660b2c08787be81e3061417e83031f521ffc07f8437050203c20c4ca5b03622ada078c63f0c8a3d2c7bd80f114b506163208fd281ff03fc7a282db05b218fc3228f950685040e2338ad481ff0f141e6863f0c8a417456a4045886e01140c2818901fe040c08380fb08de11ac0c086550c7e1a4c0cc818b0bc606848a7890f220d062e34886930d16297c54f8a6d15b22c7c0b081a30b0d06260c481870312061402286910caa190c2f18cf5031612e431184bf098a1d0c290832515f5062e0c4818b030b10dc34886930d16008c56c813502d2059c0c241898c823f4c18140458c823f4c0c48f470f9201140118afc808b19047e981891e8e397c07384d3235e1f2421b80fb020606640c988a10496295c1518e4515fa1954849899b02063d1c32082ed0d221a4c345864313c601144e88071070e0eec50087691b761d2c5b28c830641011632a8045147d064e32a899b0c7e1a4c14082bd051e0a6457e85e32126274420f819315a506663488655093e28020c9c63f0d164344193832d0d56064c5288a99151a081461e41938caa31fa0c4c1890c7e19540c385e30976062e349868b069a060417c82f7046a084c1eb41898046061e1a68ad8830b05840ab8a9f14be082c2c341838caa251a09ac023160503c654e8ab715be2aac07882d10269060632a899a82ff19542f14135845a09ec7d0900281c7038c1084133826a04cc16c88ad03361a4c7fa8fa922a609cc5ea818102c235e421b903502fd060631f8645068a052c56a4179852e3f4c15d400b8a76002a037c12700dd028e05180a91b8a0c44421907317a20624179417581de0bd20b7c121141a422c5048121141a05bc4eb898f12d60bc437e89f71be224ea0b7c6bb0caa05bc4fb898f1cca24ea0b7c66506a616cc50489c7140a263c4fb8e371be904860908122829f025404b8608825f0c5c60c412b815e20f2090c11b0ce204843bb80648243001405887dd0e9604ac1258120825727dc095866d138a02c43f287b70fba1d544c689fd135a23341c183bf024e04bc15b828f052e3f34825838702ee15a429b86ad0d621a3430f8877046d04be08d89d501621f9c3b787dd0f461e4c01182ed05560f041c381ff025e27ec7a38383029e1a348a08619056209c405181810391053e1c1850918fa14dc10d412f870614bc39e8c7d03a608dc15880a911f904ae0918125070643ec3bb85570042021c1d8412582360932091c00519dd02961c0821d1d6a029489983d0824326b479a89c48237001411041158cd61712089c169117503060ed82c703261c9c060410f9de609ba004c00917b1042e004833a81f300241b240db8012195a068c0090b09032600486c08187002437d40c18012032205cc0090de502d60048786813f131435381248137376c51d408f8be203342f9408d86d62cda045c2f112a902265038ccd1281021e06880d310bd00761cf801d043e04aa037c09f0dae164a036c94f1309014e11788be806725b44ac401f8cd2261a00ec39f07021adc475829b15362414051837303ee0ac200bc127013d002e08d906c8013002400587dd0161002e42b800b001200cc3bb90630cee197447a400b8eaa215c00588c100a6221c368800b10ae1f9c3b788d710ca1e8c3a5808b011e005c125831d0c761432005c8570fce1dbc3d1874b0e32022c0478089011a410400e824b00da01bc005801f20ae0c8414d837b1032049c69480af225a425c73c8c2e80df1b44019c755006501b6047808b0f4641043aa8719011223144308ac520ae220c2b2880e803b023c04587a320821d54004801d19de23142b28883158a218200ec01d002f005c2aa801e803b005c1db847f0da221c400e80af02260e0c76d8d571fe9005e00480170161014e5628864803b1d5438c808b01122b1400e403390e22b14449401f8f461d54045808f001600cc562801e8067) (q (ReplayFast.packedGroup 6 0x1e42358b350516003481c86930caa2aa401d902f15e63cbc15f807a804f296400cc01914b600640068ac9004e0a2c32a804a8033009c32a87d7004e177400c800d0c8218fc32286930c86113422c8039007e012401485a100e20adc72085ff11de01f427d86551c7501f60068a5d15de2b2c3b08af480e3009c01181808093113401385dd008b190431f86550ba2178a01fc573089a009c2ee80291c8212dc3488643166600fc2ad402982fe009e0148437008a118452f801908b200e40068acd155a00cc36c8779050a03cc2268af1004e01242b987e901aa2c2432d8ab905ca20c419880fd03150126226846115e2116457483e1086e2c1c256841b09e62a4c0ab8ad8808b00a400c865516062aac22780490be100ce1428258805319540198079004e006400686910caa00a403185f9159a2ab414280f3008a02544b381471b3a04442d084b5001a2b3436c86db1dfe1b9c7c18041157229b417285cf01fa293c58480e715ee0b240ea903c808b003456682850806125422f8a6c805319542fc8a5e804f00a40138a5f08c240d2013c029004e168400686410c7e01140388437089a116423085d715e233d45748acd05ce0f8414280f320061b6437087790e8e107448c84ad15ee2c1c04b883101d62a7a038c045005240d456c800d159a2b841638167153e0ee458640458052006432a8bdd155900a600c8aab008a00a40138049886e16840068b0314b62b24576845b00760a140798ae700fa0f8436c87791dfe10742578b050b7a2adc116914a808b1954019c5f9160500a65818655089e17e2013c029008a2b840198b03099a1a442c18cf3153e297c00c8aad0076009a019c68b00520114570800d159a1a4c019858307b22a7c1dc89d4804f2bc401380de8067011458140298d1618fc01486ad003200cc26a8b1b086e189c02280da80671a2c31f80290d5a0064006869300920afc3cc803280931a2c31f80290d5a006434886930caa012407780710bc203e421b85f101b7003452f8acd155a2b845838b0901e60a1401d82c703d212c406d40f980520064006865509ba17bc07480fd14be2b345568ae1160e29b4584806300760b1c0f48b4a81df0124345863f00521ab432086550bca0a5424480ef00f217bc217815a81df1904345863f00521ab402485e50f3200640068437008a297c5668aad14da0a143d68040809300a40068655094a12d426380790bde03fc52f8acd15c22c1c01b80ef00c60b1c0f486cc805319040a78537003200340148039008a2ba452f8acd155a2b840798285058e01247408579086e01f436c86db0dba1de43b886e7008229b43cc8af7160611345788b63067e246459181e503c2198c3ce4049801a01145668a5f00322ab414280f315c200a401c8a9f01be012403e84371fa903ae0068acd0a922b8206fc00d159a0a14079809500fa01268e886e0808b19542f840398206294c0248a48805319542af802908b617ba014c019001a297c5668aad15c22bc407982850076009c74088310af210dc58d807d092a1b6c6d98a6c804f297c01d800d159a0a1416386910d261a2c54f81db0052129c57b8f2f07d612245369139004e161a014ca5f001a2b3407980f8803300a400c40338c8238d4301401981d600cc1c3801901be177402284370022190431f86550bc6175c22686550bc6168431f8645069600e452d40eb8032049c06f85dd008a004400686910d26195411c8fa504b6081c84988d305be008c506812d03062d6c41e8167096a11b2019c019024e037c02284370022003432a8107064e3e941038ac314a200d4532828b01d6008c01941078032037c02280110caa041c08485e302ae10dc2d0803882130ca452841078c7e19141a58019024e037c87485dd008a190431f81070bae174c22686a28033037c32a85e301be0114008800d021211345648011008a037c084844d14b60044022843701be042422681330032168414587d50db23bfc09c8d87157d04e66c78ab6803316840068a4314ea29ec539803d003104ce00685cf1be62a0c3158a748213177400686410c7e195423685d702c2059c1938023069a29d45388a790772278a083c17f01bd03c62d48a3a81bf011406f844f089a2c0a06fc045086e004434886930d16037c078846d02c2161c08381571525041e1028167153d03c602284370caa11842f880f10272168412d910500220034349810702da042411c88d305be20c457687e11601042609c816d020a190431f86450bb612e4084410794ae096c882800d0d22190431f86450d261a2c6f99033104205642ed822f047644b425c80fd09b64254401834a81e3195400885f10b42096c52b9105001a1a44320863f0d261a2c0788df3206620840a481590bb62a1c117823b225a2a2454284b902e203f426d90950772200c54640f18caa00442f885a1008a10dc0788a7b14de00f40068a75065a006453940f18caa00442f885a1008a118421b8a91007300e4006832d156e006456440df808a297c2308a5a808b01e481a80f1096a2e5c74f402980ba0034349825b172e097c2058495045d004632a801115b217e42308ad4803309fc162826d03e10046006862d1581003601480110caa17e40068019030e037c57e400d801a004432a80450bea0abc52f8091960605a456c4045808a0044320863f0ba6) (ReplayFast.packedGroup 6 0x136296801a80930024725403f98ee01e200dc01b0092086400d803f00920d3c35d820f03de0e041eb83dd13f614d465780a5201901264ef80491369012e0518280809300fc00d8995009237c44fd40498012006c4ca838311f600fc33483b7145a27ec29a80af063227345f48b890536371452b805b1cbe3d1c16d83031fda3f8c58e8b7d1076322463e8bc90fed00fe00d803f009228ac05887e70ede1f743a589df12e226d417883bb070e37144e68f35049600bc4fd4049807e0192022c6e7017100fe08d8a2a80731834307809a805f01bc325401b805e28ac845801a805f02244da40278fb61f9c72c876f0d4a2dfa00dc01b004e00bc4d28931137e275c096841713b500be512802f1252022c37e402f803628944a082030dfa15bc17887b30e96257484689688037250401389df144a00e44ca800919020dec1018a2d06223714839829b070e0eb465f8a611caa006c01788a9145100e601c8777132500e601c803f075e250410180451b8a265a022c3af004e32b429b856d0f761dbc1e0877700d900fe1d780271b8a261201cc995016225043f38311004e277c04c8a248053002405e4027936a009c0448a2a804f0d3c80d81ef0bba422c0138929133e26dc4d8802900ae28b2013d08b03de281c013893f139e1d045084027a116406c2ee834f0052009c51640298f3e442c53e83a51d1a14dc30683d305da18ba013c1ef140e009c3d989410f261d2c096908d1daa2722013d08b0d32284c2b440198cda16ca008c59f005a0a7c18b812f023232d2006c1d7128d002632a800d0bf2003400c80110012190431f865508ce115c2f885db065a2b52006c011001a00a401c8027160900e6004846315fa00440048455008900a600c800902aa195401f40198caa00640148039007f1f5c5814039a06a00a600c800900e200640088b05001a009e564862b1605006600c801100121954013803919ea00a401dc1010ae63fe201cc00908ce40d2013c019001218fc32284551faa05a40af802703f20d1a013c0190022002431f859904862c5401d4019804e0044006868b00320024348816902c600fc5828ac915222c0454e8589021a0b242588e6901a213cc5764027802200e400c80090caa009c231845100922c0a013c0270073002400c810108ca3a14004800d0d221a4c58a8085057e013401d816902c600fc5358039153900ee0068693057e0024348868b15aa08245318165152e00e60e990088033002432a803915f2006401d80110012195422a8af1009333d42f140398022103c01c8cf500922c145488b01160613cc2d28a1a809300240b48ad280770024348868b0caa14040b2858a8073002432a8af90033119c2fc40118012004401d816900e20064048800880330024008804b007605a412180390bba006422880488033177400480110096096c0ae8163007600e432a80190bc62834849807d00f6425c0c1812d007d01f60258009009e097c11d81ca80f70044004804b02c61a4c12d804f04be0574348800d045e1b4c0e6803b048618fc32085d70896190c0b480f7172e077c2348f5707b5012e008800902d2012c01d8009160601c62328af8809700e40088009001a19542ee807115922aac0248287064e058c1a6804b12c501c601d800908a22be2024cab71606190431f865515da175c078403f8092002201dc009001a1a4c01f8c33007500fe7f280088077060401cc0110012058c320814f007200ec093803f00220d34004808302a605a430685370046152c26281210c7e1914401834b05ce039c0fb8d9b0c4a012e0068adf15920ee454e403f807214dc090860d00f200fc1b385ea807f0044004800d0caa05a45648b030bea2c547f285a10b7a29ac5558b4f156d00ee01f803b002100fe01f8010809305a401d4039801200e4024846508c604d2024c049002100ee53f815d001100e601c80110076012657c803f82d2002201dc033001100e600880090d221a2c0b485888067040434e401180222b4a013c65517c10066348868b1f4500260048019001a195401985a1007e00e40138a4d15762abc81c8d8f1dfe1b6404084370f8e17e456640278caa00e401f80330b42002400c800d0d2600ec12d88d30456009c81c8ab51eee3bfc36c8081086e1f1c0874039801200640248038807f00640068ac7007e002400c8049804e09fc55a403f807e3d8c00c823b04be017434884a312cd00fe00c800d158e00ee00c8a590012006455a80330caa002401f804b007616847c18eff0db207c43e3804880970064554403f807e012c524827f1541012e14280dc807f00345268aa304f62aba019c0190caa00ca004c0190caa0024019c5f10053178c57e400980322964014804b009200fc01c801900660022024c0190caa10dc08740338092195403283b704b6168457f8aeb15520b24142803b00661b6437087790e8e24640ba8af31e5e29a2004c655009600e401485a100322bf42de85f9086e0024575404b805200642e18afc807f006452c801915d600a400c803f009316f457e403f8072168400c86410c7e19542e885f9086e00fc004c00d20722bfc57282c900122b4c193832d15ba0794547403f801a1a4c59a82bf1e5e2aa4579803b159e00ca01cc019001a2b1a014c00d0052006456340298bba168400c80270c562bfc2e78aeb087a))) (q (q (ReplayFast.packedGroup 6 0x189a05fca1b0a8e1fd2034c4d509122e8c5d486690b2e16841f384ad00d2103c5b585d70ba2099413a84b9017e220426e8b8f16be03a423981dd0f161e2405c8f1d058e10841118b9c81c7389c05b8ba48193032464f40a5814a078a06bcdfd00f237fa05dc0bb1c41033e70980791c3d032659580791941030612a8004817b032437240bb9c4a141468f4065896e4002029c61f00ca014c2d54079887601e203ac07500f101de03b8078816f10f403c40b3887201e2058c43f00f102be20a8078814b17a403c40a38a0613aa049c5030329022e2818ee2810f140c0cb401b8a4a006a03fc527003501be294801a80db11fc00d40658906006a030c5190035017623d801a80a7156400d404b8bda070a019c465006500e613c8f82805f0c5407f402981e60ea2013c12d198500966a686831ac500260128078800b001400440238486044a00bc31100dd0016090802302460494002811b004e048400280170bce28843ed8e590046271450189ff1ce22752013c3830a6a02bc5f4802714ae097c02e805900520182013c59f17760a640bc800e80470484091837d000a028475380230aca0a6c02580a31a52295c5c48cbd10f6397c7fa80d716fa2fca011c0a10499008607a80c0803b2c5473e805280272d3449e400582420014011801d00420c447f08005062a0c1c05887dd0eaa1d2c2cb8013138a26b418e831f0496049c1108cef00fe0e0c01c8061051e0a5c054835f10c605dc0718fe1005e165c42f861d0901004e00e802106223f84002831506260c1c32880b10fce1dbc3ee874b002e14ac045802719de040c1548ce50025009e4de89a718262682009c383063a0c7c12581270025007600280230442008418880b10fba04846778383060e1d543a585970ce2271435f80ef135a006c79a824b00720a3c1ac884109c60072011c67104420192010c125000a165c337802100de2f4408e80871431008601085970cde01bc013806d1b620a3c4e280230ce226b4614818f13a901b605887dd0eaa165c295808b00da181430689c501262752036c52b01160a3c4d689c506123b5c4ea4021800a008403689fc810f0dec08e829b014901b6013853f13f1009e0908a02804300140588eaf13f900763f287b70fb639643ee87a30036284c2838471204618348c085691469005e0108cef004e005c559806d003600741b887ee80db418c3f287b7002e14ec2b440218042009e09089788043418c0108961003a009c4a940218fb6396441f801d002e254c368802116e2006a00ec95712be04844b58979199a0efc492812712ce02cc4a94017802e255c492801d00da02844af406d81621f743a5806c803b005c492895701621f743a5801d12be01b6846896a803b25cc4b0801d0a6219c4032837b017a25e4013c0b11aa6009a00eccef002f19c44ab801d12c201944b380b10fce1dbc3ee87550e96005c057895f1712338c6e2401d92e61af400e822080730adc05d82bc805f033c043402980522cb4056825e80530a64148400d81f2006a005c521003500260058009001a039a004c9bb128e00a44e88009141a04b4017801b09c631ec4a5402f801600344f180f706fe266a005c99b005e006c5198a0d005227444dd8009147e37b44a3800b140100be50e8a33005227440048a3f00da015c4a34029801a02844f14021920a0a6c30390a5073500364dd83b700ca002451f8021128e046400d800d1401008601083b700c900860108d53001228fc50e8661023231ec35087f90ede0eec17680211226028c5c44021801204641db8a3f13a231fc1848a1d18f6198437c86a105da1fcc3fc874b0eaa1d4479a8ed7128e092c147847d13350026500802f0d6a002404a899a801300bc010801b0d6a00244a3803913a200a4032402f805e01b44a389bb141a04b44cd86d1143a105c4e8402f822e006c00489bb13a200bc4a38c43106e2832017c9d1003600244dd89e3133600bc1258f350e921d3c75e8797016e283200ec535070201c2004c99b0012244c00e4039823e26ea004c0390012280201cc9bb13a21adc00d8039128e047e506866d028100e635b8038823304bc51f406d937614bc4898a1d023e28fc09989d100da1a3c4cd8a0109d2187c3108119025501ee03d825e80db01b407741339a8e28fa08fc11f025e278a08fc99b1402047c10c90971376274408c8a1c823f063410c86f081cf039c4f14039812a2802008d157003500361db8503033600344e8837b0536004401c8d53123a047c6aa412f92ee04bc1db80650da22802097c3b713a22e4409783b717223ce2097c7671cb239c451d8597025e11fc500412f943a198434f860d0c05047e3308a1c801b1a641aa800c8233049c20b8a0c822f1ddc4cd410f8a62022a084c5b70b8201ba083ce0f1c12141468c40179e6a1d4c12580168013002411841038012398a07fc009023d03e60048b2681ef002464a40f3801212f2078c0090b7d03be004916681d700242bd40e780122d0a06fc0091d450376004833c81b7002473040d580124162068c009088902f60048fb2814b002466f409b80120cca04cc009199d025e0048b38812b002473240918012045a045c0090c6902260048ede810700241fa408180123f0a03ec0091e2d01ee004823c80e3002434b406f8012194a036c3831335016e21684b51ac1) (ReplayFast.packedGroup 6 0x15e2f6800480ab1a2400240538d0e0012028c67d0009006600c892280930d440024043801a277201ec00d04e100e63348004804b001401284ff1c45009601280431c2d009600680050072001c012805101a6129426086f71c4a2e9400f89211c1600f4024810b1cbe378a024ce2303ce07740244043804a014406986f7081e010a028c039000e019c0128e231f962e5c7058e9f1c2e00fc1f0815502be2c540b2804f19ae328c6278d5104be04340238577045602f2024ccd702a2354201cc02500720014121801f0b86010e7e5803e8073001412185f3003d00960128953001a36140128039174a0a145a04039800a003471184fd162a05946a880a7131a2f9c0288cd12236219c64240259b0a388c0218de30072313c024802517490126142845e80732c545d28111050a1b6477f80490b42014c02a8039000d01562de85c3007e41ec8114053800a388c27e8ead014a389a024c5f305d6389a021c00d0086313c58a80fb009203147a08006809300340028e2309fa3ea409880e105b60b747018978808700146c28e2300862e9422f8289018a389c003867d0be6170c2de803f010e01c41528dda8087388c012c15502be059466b8be31945007660180048013001400485dd0d0600945b480791a950066006800513ae422c504896b05e21bf2009d08b00090036002834f001a023c074400d800a0034009825512e5004e00680190ace078c4a9400d800a1c1c00c800d0142012402980431292004c02a8d85000a14fc712870704b63f2c5cb837f003a3f4401f4055818203c40768a08808700140298707014201240029129001a36146da804280a7001438380a10092092c029800522521c1c0068ecf00861fb40af85d9018a00fc2e1800680a703c40508019001a03044a4801300a604b45048057138d014e002800d0182004c00c894901421c1c0248943124e14fc1bf872b1c4a0e1c6b98bb30ac5004e00980f080930014767804902ca014c2c1810509ba135425c823e80a7001476780490b0604140068e8109ba13545b584b5096632bc249804d012602c2024c00504aa001426a8049092612545b58caf001a33440c8800d19a24564608892680930014024901b0202137426a80030be5012600280531782322c1bf80491725014e00280190d761dac1e98387133a2664395899080932dac26a800d091601347268093027a02c200dc0b1003500a66c18d8100f22dca00cc0050052006475680ef0be6300408a402980520014756908b1d9e11842a98caf09262ee40944029800a03c40148ead001a3b3c0b7812d19461fb40af80cd011e012c2ec803e80530014029816f0092422c00680ef1272249c05f8029015e2512029c00d12790126002800d0092422c4a14049800a03c48458019139e2824096908d0e9e1e5c27784e1000a422c50b403780a60392006c21901f203bc06084d5018200141c086bb07ba03e4006805501de39f40cd8ecf076e01d45d28d51189e00dc2a2804919ad01d600280ef07021aec1ee800d1cfa2e9403a807700c603e402a8c4f1aa20f5c16d819b010a00fc7058e9901d238848a28e6f013a0f8c0038e290dca0b4c2558771016a031c23b81d51c4a1304800408581f203bc2014049829607bc59b400d800a021407780f901fe012426a83810d760f7417c819f07ae0b6c04680a900e200340de81c702d603cc0a18005066a406c01f808301ed03ce20283ef07da0372046c005010a03bc07c80ff07021aec1eb808d195e06e4201800507021aec1ee80ff001a021407780f90092135417c819f07ae0b6c01f901b01ee39bc09f408d83a607240b5808d036d021600283810d760f7407f82f901de0f5c767815f162a021407981d30daa0dac0db40ff81f2263207bc03f01ee103405d40f986b6001207bcfd5066200fa006c0050d760032079cb151dcd03c64d6800506b603bc00280f301e2422c014897c81e325f44d989bd021e26dc078872b1a7a0e4a079c0f701e626cc4dc89bd0cbe043c4db40f7800a422c1a98019136e03cc05f89af01ee24b450d8bc3134503de002908b136e02fc057886b025102be29c8663015e0c2a079c00501e6422c63889b706a63ab42ee884912fe25ec0578e1701ce377c897862908e903ce002897b04aa26dc4bf865f137903c64d9892b00ae2682077c0cd000903a680d800481cf1f3400240e59ace1352058c0b1020d020e00286670106028c07840b1944601e405840e3974e383403c8e1881c3038476840dfa00e006a05fc04d01bd02de4698239060902ce74c805b0935021e201835121163f2c6688535009a124c24784990502185c0438201017502c670d8d1b0a0a3852034c06908ba007a034c4030912422c2498351115e05345e089530dea16f4811401f86a2422c80d801f175601a470e807901c6384426a849517a6379c0588fcb1b1102c65d5828509e101a66f5868d06a2422c02d8e26803f0d4400f80e3174a37ac34683510162382c70b8e9908063bec24f401f9bd61a3484583512036007c02d8ba100d2039425c8e1f1fea18ac6ef406989aa02c4703849518962cc46ef828b08bd016e02d84d4803f422c26a83511d5a2dac2e590e9003e02cc05b8b9f175212542448b19174601a40738a1b017e13cc5918b3b0f1e052c0a886ef165615dc5af40e78b4a16a45d6800705ce)) (q (ReplayFast.packedGroup 6 0x2e5c2e18007002600040738024800300c400082b9057e0d843f64015802a0064008801b0c2e001200dc005076600fc25980130182400401b4019800a00441d7800d0152004c0198155162a01bc00a802300321a546118e45057e2c3a00cc013001d005602980048023003400280a9007202947378011002a00fc0aa80cd02f602240774015800a02bc0098b6b00ca00da008c005001718640524009800a02a46e3817c800b0014049800c800b002c00289790032255c4b78925010a009c4b94005801a0274005800501e60092002c015001a0274039801f000a2d7c00885c300123f2c0128d3701da0a146a24005801a0274039801f00a2002c01c80050036001c10a8067004a03b426a8b6b0b961bd45c78ba9172e096c7e5882101ea0b140ee8fc9173e2cac5d08047095a1b3458c84970101006e0128073001a027400f80150b7a2eb42e18ba1095e393c2db8273001603b426a8b6b0b962e3c5d480f50592077405c86e700362dcc103825f163200d4366401b801a027400f80510072029c0208b19092a1e640568497003a006c06a8ce8800b0054006809d00e6007c0058039002216dc2e180050fda176400e803f00b203b4014804d00750016006809d00e6007c00a80110b8605ac00280c9004a3f2c076802a8023003404e80250022001c13f80ed09aa137437a80fd172e3f2c0f980548023001c13f80f10dea3f2c6ee8079004a12d46ef4005801a027403b8011094a03c40128015001a0274039801f066e04242e185bd0672050c0a2807700c6014400584d50b1e0014067804f03b60b5406180b90f1e1b9c2bb806d00d6081c01e4011802a003404e8073003e0cdc08485c30b7a0ce40a2806300a2002c2b1802509aa137407e8005019e013c036889103b60b540228576800b050c0a280390926001403e848901aa028c06f400b80e6003404e801f00a2002c01284d503da2dac06d80748017003400580110296005404e8073003e066c01c80cd02f6170c04c8e4f005a002401f804f00522dac07685cb008600841e18dde805b0034005801102960274039801f002a03342de85d90882100a005c015001a0274039801f00a200e40a8820d042e00b4066817b203a00bc2e182750162002c201809500f5002e01f8e8109aa22d429a800b0116006a016c069041a003404e8073003e014406d805b00e90046006809d00e6007c00a803902d6050c016833500ae017426a803f0106034400880f880bb015c039816b005a0ce4006833521ee050c0a28015013a007c028909701b6096c03a80f900be0ba40d280ea80af003400a809d010d00b6039816b02860514006809d003e014402e81c900ae417c6608403092206ac03f80db092a00b202bc00d013a01cc01284d50f32163c29a80ab00ae006a02ec073001a027400f805100ba06f40dd807080bb01cc00a800d013a0174043c403212e01ee002802480bb01a4006816b21ee050c0a2809d003e014429a909701b6096c045805f094201745254073801a027400a80250202135400184dc80df031c06982db0199008e01c800d172e008a000cc990002099c646403b807600a2036cc4900f2312a035c07300f2312452784971c12006c0388b2303762cfa016c2010059005e01c90e30e6a0d0400b8096809b01e41428dde80772e7c1428ddc805b00ec808808b0a6a002a00ac00d013a005400f800d013a17ca00ac00d013a00e40aa8165162a057c0be804d0622098c0588347068a24d484f90ef1ec2443c0168031014600440348d990202399c34a801506e901a6006809d001d01360068155013a0134074805b83da0092026c00d013a02f407c804d09ba003404e8b15226e09042f980fa809b003404e80bd01f2135c012403b817601ba019c03b006602d201bc4d5009a023c036803680af3dac05940559bbe01e46ee40538be602a2013c203004d013e06b8b9c804301e46ee8e0f095a0082021cb3b17522e3c5d083b909e6010a00ec091026d003600e800c807b06fc6ef400f89aa0092006c0bf001e021c050805300ae1a34347803d1bca00945b584d5115e016c2e580e31c5612540278979001a3f2c15f404f9efe2cd4675403d801e028402b80ed0049003e0078e2b1c4602fc51780e120fe172c19881fb01d1003e0078a1b017e28c429f8a3c801f0154716803d001e02dc046804f00d1003607b853f001901a600380bf179a37542f084b90049013e05f90d7001e03147bf89d9009e085412f807b04b60bcc14c8a151ad1003e05f90ef04ba0b9c122800e807b38bc034806b0c1e02fc01e80b78072014a01ec68f21de267401e8637016d01a671780551c5a14dc05f803900a61a3c07f843500d200c45cb8f61007a38144ce40ff896a388a034c0bf086610d422b8b971e1e183c4bc40558bba00e402a400d801a2542002c0690009007e00f8004814f003405340fb8d0a001207cc00d196503de006894c8097012c00240f3801a08a2078c00d1cbd03be71f800481db00345e940e987d20012072cc710009034e00687fe819b454400240c7801a22b2062c00d10f503066fc8004817f3a0c00240bd801a3d2a05accdb000902c66918004815f32b400240a99d5a0012052cb11000902867458004813b13fc002409389fa0012047c6b30009023633d8004810f199c0024085801a258203ac00d0769) (ReplayFast.packedGroup 3 0x24800d013a0014029800b000a000402980030072446c0038009066a01f474f8c2280130014054825d06720292003c001223600140548007014a09741a04007800a014c06080010006003481b800500260ecc00480530072027c800809b00c2408a001c0010806001400180528003004c00080cb01b2137401240018022001400a80e50152012c2158c871d32004c0008e67001d0006002801101520054072804b08560fcc2da80dd190e001c00081271cde02d474c801302d63a0424e800e800f03f40124001800a005407280a9009600442e183f30b6a037474c8001002e182a000c005002a0394054804b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27267 : (runProg 6 (evenMask 217) (s27267,get4 s27267 0) p27267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h56 h64 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3939 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,(R (R (R Z5741 u38 38) u50 50) u114 114),Z773,Z773⟩,⟨Z1751,Z6924,Z1751,Z1751⟩,⟨(R u117 Z2764 117),(R Z7735 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z166 u12 12),Z4374,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z977,Z6162,Z977,Z977⟩,⟨(R u117 Z1909 117),Z7061,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3116⟩,⟨⟨(R u71 Z367 71),Z4646,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),(R Z6690 u44 44),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7322 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3424⟩,⟨⟨Z625,(R (R (R Z5229 u22 22) u50 50) u114 114),Z625,Z625⟩,⟨(R u126 Z1542 126),Z6811,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2497,(R Z7523 u28 28),Z2497,Z2497⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,(R Z5810 u107 107),Z800,Z800⟩,⟨Z1790,(R Z6961 u28 28),Z1790,Z1790⟩,⟨(R u117 Z2866 117),(R (R Z7754 u28 28) u40 40),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z286,(R Z4434 u107 107),Z286,Z286⟩,⟨Z1070,Z6350,Z1070,Z1070⟩,⟨(R Z1975 u118 118),(R Z7130 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4907 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6729,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z7364,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3469⟩,⟨⟨Z657,(R (R (R Z5334 u50 50) u90 90) u114 114),Z657,Z657⟩,⟨(R u91 Z1584 91),(R Z6841 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,(R Z7589 u28 28),Z2613,Z2613⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4170 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z5954,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6986,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z2951 121),(R (R Z7823 u40 40) u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4515 u38 38) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z6494 u28 28),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z7184 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3317⟩,⟨⟨(R Z519 u27 27),(R (R Z5030 u50 50) u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1388 91),Z6758,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2409,Z7420,Z2409,Z2409⟩,Z3524⟩,⟨⟨Z692,(R (R Z5515 u50 50) u114 114),Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6874 u40 40) u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2648,Z7615,Z2648,Z2648⟩,Z3784⟩⟩,⟨⟨⟨Z88,(R (R Z4271 u38 38) u90 90),Z88,Z88⟩,⟨(R (R Z915 u90 90) u114 114),Z6030,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1861,(R Z7018 u44 44),Z1861,Z1861⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z330 71),(R Z4586 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6594,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z7273 u40 40),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5121 u50 50) u84 84) u114 114),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1475,Z6784,Z1475,Z1475⟩,⟨Z2451,(R Z7469 u40 40),Z2451,Z2451⟩,Z3610⟩,⟨⟨(R u7 Z719 7),(R (R Z5638 u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6895,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2672 56),(R Z7691 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4067,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z780 u12 12),(R (R (R Z5768 u50 50) u106 106) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6928 u44 44),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7742 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,Z6190,Z986,Z986⟩,⟨Z1951,Z7075,Z1951,Z1951⟩,Z3121⟩,⟨⟨Z386,Z4670,Z386,Z386⟩,⟨(R u57 Z1242 57),Z6710,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7332,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3430⟩,⟨⟨Z631,(R (R (R Z5241 u22 22) u50 50) u114 114),Z631,Z631⟩,⟨Z1555,Z6818,Z1555,Z1555⟩,⟨Z2503,(R Z7529 u28 28),Z2503,Z2503⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4122 u22 22) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z808,(R (R Z5823 u50 50) u114 114),Z808,Z808⟩,⟨Z1797,(R Z6967 u44 44),Z1797,Z1797⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z7762 u28 28) u40 40),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z290,(R (R Z4446 u50 50) u114 114),Z290,Z290⟩,⟨Z1107,(R Z6382 u40 40),Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z7145,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3258 u125 125)⟩,⟨⟨Z447,(R Z4944 u90 90),Z447,Z447⟩,⟨(R u91 Z1373 91),Z6735,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2347 u125 125),(R Z7379 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3488⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5351 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1589,(R Z6845 u28 28),Z1589,Z1589⟩,⟨Z2623,(R (R Z7593 u28 28) u44 44),Z2623,Z2623⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4192 u22 22) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z5974,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R Z6993 u28 28),Z1847,Z1847⟩,⟨(R u121 Z2956 121),Z7831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4530 u38 38) u50 50) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z6518 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z7211 u44 44),Z2058,Z2058⟩,Z3323⟩,⟨⟨(R u76 Z575 76),(R (R Z5046 u50 50) u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1392 91),Z6762,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,(R Z7440 u44 44),Z2415,Z2415⟩,Z3563⟩,⟨⟨Z699,(R Z5551 u107 107),Z699,Z699⟩,⟨Z1644,Z6881,Z1644,Z1644⟩,⟨Z2655,Z7631,Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z6082 u40 40),Z940,Z940⟩,⟨Z1865,Z7024,Z1865,Z1865⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z334,(R Z4595 u107 107),Z334,Z334⟩,⟨(R u71 Z1175 71),Z6622,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z7285 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u76 Z592 76),(R (R Z5149 u84 84) u106 106),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1485,(R Z6789 u44 44),Z1485,Z1485⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z7483 u44 44),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3615⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5666 u50 50) u106 106) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z6899,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2685 56),Z7698,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4082 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,(R Z5789 u107 107),Z788,Z788⟩,⟨Z1770,(R Z6936 u28 28),Z1770,Z1770⟩,⟨(R u56 Z2831 56),(R Z7746 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4398 u50 50) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u22 22),(R Z6218 u44 44),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1957,(R Z7097 u28 28),Z1957,Z1957⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4687 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6716,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2323,(R Z7338 u40 40),Z2323,Z2323⟩,Z3446⟩,⟨⟨Z646,(R (R (R (R Z5279 u22 22) u50 50) u107 107) u114 114),Z646,Z646⟩,⟨(R Z1574 u27 27),Z6830,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2521 57),(R (R Z7557 u40 40) u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4142 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),(R (R Z5838 u50 50) u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1815 u107 107),Z6973,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2939 57),Z7773,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,Z4467,Z294,Z294⟩,⟨Z1114,(R Z6410 u28 28),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z7150,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z462 u12 12),Z4983,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1377 91),(R Z6744 u44 44),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2388 126),(R (R Z7388 u40 40) u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3501⟩,⟨⟨Z681,(R (R Z5382 u90 90) u107 107),Z681,Z681⟩,⟨(R u91 Z1597 91),Z6857,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2637,(R Z7601 u44 44),Z2637,Z2637⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4219 u22 22) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z886 u22 22) u50 50),Z5994,(R (R Z886 u22 22) u50 50),(R (R Z886 u22 22) u50 50)⟩,⟨Z1851,(R (R Z6997 u28 28) u44 44),Z1851,Z1851⟩,⟨(R u121 Z2963 121),Z7852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4551 u38 38),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z6542 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z7244 u44 44),Z2071,Z2071⟩,Z3333⟩,⟨⟨(R u76 Z579 76),(R (R Z5066 u22 22) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6773,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2430,(R (R Z7448 u28 28) u40 40),Z2430,Z2430⟩,Z3570⟩,⟨⟨Z703,(R (R Z5575 u50 50) u114 114),Z703,Z703⟩,⟨Z1652,Z6887,Z1652,Z1652⟩,⟨Z2660,(R Z7646 u28 28),Z2660,Z2660⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z954 91),Z6110,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,(R Z7031 u44 44),Z1871,Z1871⟩,Z3071⟩,⟨⟨(R u7 Z339 7),(R Z4615 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1200 56),Z6646,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2204,(R Z7297 u28 28),Z2204,Z2204⟩,Z3382⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5166 u50 50) u84 84) u114 114),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1496 u125 125),Z6795,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2482,(R Z7497 u44 44),Z2482,Z2482⟩,Z3620⟩,⟨⟨(R u71 Z740 71),(R (R Z5693 u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6911,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7713 u40 40),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),(R Z5800 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1782,(R Z6941 u40 40),Z1782,Z1782⟩,⟨(R u117 Z2862 117),(R (R Z7750 u28 28) u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z247,Z4418,Z247,Z247⟩,⟨(R u117 Z1056 117),Z6314,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R Z7118 u28 28),Z1968,Z1968⟩,Z3211⟩,⟨⟨(R u65 Z422 65),Z4702,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z6721 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R Z7354 u28 28),Z2332,Z2332⟩,Z3452⟩,⟨⟨Z651,(R (R (R Z5292 u22 22) u50 50) u114 114),Z651,Z651⟩,⟨(R u91 Z1580 91),(R Z6835 u44 44),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2547 121),Z7581,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4165 u50 50) u84 84) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z5852,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z6980,Z1821,Z1821⟩,⟨(R u57 Z2946 57),(R (R Z7808 u40 40) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4491 u50 50) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),Z6442,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),(R (R Z7163 u40 40) u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3302 126)⟩,⟨⟨Z493,(R (R (R Z5006 u38 38) u50 50) u114 114),Z493,Z493⟩,⟨(R u91 Z1384 91),Z6751,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2402,Z7404,Z2402,Z2402⟩,Z3512⟩,⟨⟨Z685,(R (R (R Z5403 u50 50) u90 90) u114 114),Z685,Z685⟩,⟨Z1614,(R Z6864 u40 40),Z1614,Z1614⟩,⟨Z2644,Z7609,Z2644,Z2644⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4247 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6010 u40 40),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1855,Z7006,Z1855,Z1855⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4567 u50 50) u106 106) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z6562 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R (R Z7253 u28 28) u44 44),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3351⟩,⟨⟨(R u76 Z584 76),(R (R Z5086 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6780,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2441,(R Z7463 u40 40),Z2441,Z2441⟩,Z3595⟩,⟨⟨(R u7 Z710 7),(R Z5616 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z6891 u28 28),Z1656,Z1656⟩,⟨Z2664,(R Z7650 u28 28),Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4307 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z971,Z6134,Z971,Z971⟩,⟨(R u117 Z1900 117),Z7046,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4627 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,(R (R Z6674 u40 40) u44 44),Z1222,Z1222⟩,⟨(R Z2213 u44 44),(R Z7302 u40 40),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3388⟩,⟨⟨Z609,(R (R (R Z5182 u50 50) u84 84) u114 114),Z609,Z609⟩,⟨(R u126 Z1530 126),Z6807,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2489,Z7515,Z2489,Z2489⟩,Z3642⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5719 u38 38) u50 50) u107 107) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6920,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7727 u44 44),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3967,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,(R (R (R Z5742 u38 38) u50 50) u114 114),Z774,Z774⟩,⟨(R (R Z1759 u106 106) u114 114),Z6925,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7736 u28 28) u40 40),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4379 u38 38),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z980,Z6166,Z980,Z980⟩,⟨(R u117 Z1911 117),(R Z7063 u40 40),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3117⟩,⟨⟨(R u71 Z368 71),Z4647,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6694 u44 44),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2295,Z7325,Z2295,Z2295⟩,Z3425⟩,⟨⟨Z626,(R (R Z5238 u22 22) u107 107),Z626,Z626⟩,⟨(R u126 Z1546 126),Z6812,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2498,(R Z7524 u28 28),Z2498,Z2498⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R Z5816 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,Z6963,Z1791,Z1791⟩,⟨Z2868,(R (R (R Z7759 u28 28) u40 40) u44 44),Z2868,Z2868⟩⟩,⟨⟨Z287,(R Z4435 u107 107),Z287,Z287⟩,⟨Z1103,Z6358,Z1103,Z1103⟩,⟨(R Z1976 u118 118),(R (R Z7132 u28 28) u40 40),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3254⟩,⟨⟨(R u65 Z431 65),(R (R Z4911 u84 84) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),Z6731,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2344 u125 125),Z7370,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3470⟩,⟨⟨Z663,(R Z5335 u90 90),Z663,Z663⟩,⟨(R u91 Z1585 91),(R Z6842 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,(R Z7590 u28 28),Z2616,Z2616⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4182 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5958,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6988 u44 44),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u121 Z2952 121),(R Z7825 u40 40),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4519 u38 38) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z6498,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z7195,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5036 u50 50) u114 114),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1389 91),(R Z6759 u40 40),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,Z7427,Z2411,Z2411⟩,Z3546⟩,⟨⟨Z693,(R (R Z5526 u50 50) u114 114),Z693,Z693⟩,⟨Z1637,(R Z6876 u40 40),Z1637,Z1637⟩,⟨Z2649,(R (R Z7623 u40 40) u44 44),Z2649,Z2649⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4274 u90 90) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z6062 u28 28),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1862,Z7019,Z1862,Z1862⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z331 71),(R Z4587 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6602,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z7274 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨(R u76 Z589 76),(R Z5125 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1476,Z6785,Z1476,Z1476⟩,⟨(R Z2452 u107 107),(R Z7470 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3611⟩,⟨⟨(R u7 Z720 7),(R (R Z5641 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z6896 u40 40),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2673 56),(R (R Z7692 u28 28) u40 40),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4071,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R (R (R Z5774 u50 50) u106 106) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6929,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7743 u28 28) u40 40),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z6194 u28 28),Z989,Z989⟩,⟨Z1952,(R Z7077 u40 40),Z1952,Z1952⟩,(R u126 Z3200 126)⟩,⟨⟨Z387,Z4671,Z387,Z387⟩,⟨(R u57 Z1244 57),Z6713,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7333 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3441⟩,⟨⟨Z632,(R (R (R Z5252 u22 22) u50 50) u114 114),Z632,Z632⟩,⟨Z1557,(R Z6819 u28 28),Z1557,Z1557⟩,⟨Z2504,(R Z7541 u40 40),Z2504,Z2504⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4123 u22 22) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5826 u50 50) u114 114),Z811,Z811⟩,⟨Z1803,Z6968,Z1803,Z1803⟩,⟨(R u56 Z2885 56),(R (R Z7763 u28 28) u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z291,(R (R Z4447 u50 50) u114 114),Z291,Z291⟩,⟨Z1108,(R Z6386 u44 44),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z7147 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3259 u125 125)⟩,⟨⟨Z450,(R (R (R Z4946 u50 50) u90 90) u114 114),Z450,Z450⟩,⟨(R u91 Z1374 91),(R Z6738 u28 28),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2377 126),(R Z7383 u40 40),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5357 u50 50) u90 90) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R Z6846 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2629,(R Z7594 u28 28),Z2629,Z2629⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4199 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z5978,Z864,Z864⟩,⟨Z1848,(R Z6994 u28 28),Z1848,Z1848⟩,⟨(R u121 Z2957 121),(R Z7837 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4531 u38 38) u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z6522,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R Z7217 u28 28),Z2061,Z2061⟩,Z3325⟩,⟨⟨(R u76 Z576 76),(R (R Z5059 u22 22) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1393 91),Z6764,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2423,(R Z7445 u28 28),Z2423,Z2423⟩,Z3564⟩,⟨⟨Z700,(R (R (R Z5553 u50 50) u107 107) u114 114),Z700,Z700⟩,⟨Z1646,Z6884,Z1646,Z1646⟩,⟨Z2656,Z7636,Z2656,Z2656⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4280 u90 90) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u27 27),(R Z6086 u44 44),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1867,Z7025,Z1867,Z1867⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R Z6634 u40 40),Z1177,Z1177⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7287 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3376⟩,⟨⟨(R u76 Z593 76),(R (R (R (R Z5151 u50 50) u84 84) u106 106) u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1487,Z6790,Z1487,Z1487⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7490,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3616⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5674 u50 50) u107 107) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z6900,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2686,(R Z7707 u40 40),Z2686,Z2686⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4083 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1771,Z6938,Z1771,Z1771⟩,⟨(R u56 Z2832 56),(R Z7747 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4399 u50 50) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6226,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1961,Z7100,Z1961,Z1961⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z402 1),(R (R Z4688 u50 50) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6718,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2325,Z7347,Z2325,Z2325⟩,Z3447⟩,⟨⟨Z647,(R Z5285 u22 22),Z647,Z647⟩,⟨(R Z1575 u27 27),Z6831,(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u57 Z2522 57),(R Z7561 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4154 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z5841 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),Z6975,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2940 57),(R Z7778 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,(R Z4474 u106 106),Z295,Z295⟩,⟨Z1116,Z6422,Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R Z7153 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z467 76),(R (R Z4985 u50 50) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1378 91),Z6745,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2390 126),(R Z7390 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3503⟩,⟨⟨Z682,(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),Z682,Z682⟩,⟨(R u91 Z1598 91),(R Z6858 u40 40),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2640,Z7602,Z2640,Z2640⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4227 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z887 u22 22) u50 50),Z5998,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1852,(R Z6999 u28 28),Z1852,Z1852⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z322 71),(R (R Z4554 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z6550 u28 28) u40 40),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z7246,Z2074,Z2074⟩,Z3335⟩,⟨⟨(R u76 Z580 76),(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),(R Z6775 u44 44),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2431,(R Z7451 u28 28),Z2431,Z2431⟩,Z3589⟩,⟨⟨Z704,(R (R Z5592 u50 50) u114 114),Z704,Z704⟩,⟨Z1653,Z6888,Z1653,Z1653⟩,⟨Z2661,(R (R Z7647 u28 28) u40 40),Z2661,Z2661⟩,Z3835⟩⟩,⟨⟨⟨Z141,(R (R (R Z4292 u50 50) u90 90) u114 114),Z141,Z141⟩,⟨(R u91 Z958 91),Z6118,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7034,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4618 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1202 56),(R Z6654 u40 40),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2207,Z7299,Z2207,Z2207⟩,Z3384⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5172 u50 50) u84 84) u114 114),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1497 u125 125),(R Z6796 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2485,Z7499,Z2485,Z2485⟩,Z3632⟩,⟨⟨(R u71 Z742 71),(R (R Z5696 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z6913 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7714 u44 44),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R Z6942 u44 44),Z1787,Z1787⟩,⟨(R u117 Z2863 117),(R Z7751 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z268 u22 22),Z4419,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u117 Z1058 117),Z6322,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1971 u118 118),Z7121,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3231⟩,⟨⟨(R u65 Z424 65),Z4706,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z6725,Z1296,Z1296⟩,⟨Z2334,(R Z7355 u28 28),Z2334,Z2334⟩,Z3454⟩,⟨⟨Z652,(R (R (R Z5301 u22 22) u50 50) u114 114),Z652,Z652⟩,⟨Z1581,Z6837,Z1581,Z1581⟩,⟨(R u121 Z2548 121),(R Z7584 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4166 u50 50) u84 84) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z5855 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6981,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z7810 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4492 u50 50) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),Z6450,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),(R Z7167 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z5015 u50 50) u106 106) u114 114),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1385 91),(R Z6754 u28 28),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,(R Z7413 u28 28),Z2404,Z2404⟩,Z3517⟩,⟨⟨Z686,(R (R (R Z5406 u50 50) u90 90) u114 114),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6865 u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z7610,Z2645,Z2645⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4251 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6014 u44 44),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1856,Z7014,Z1856,Z1856⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4568 u50 50) u106 106) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z6566 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R Z7267 u40 40),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3352⟩,⟨⟨(R u76 Z585 76),(R Z5102 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6781,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2448 u107 107),(R Z7464 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R Z5617 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1657,Z6892,Z1657,Z1657⟩,⟨Z2665,(R Z7668 u40 40),Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4310 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z973,Z6138,Z973,Z973⟩,⟨Z1902,(R Z7049 u44 44),Z1902,Z1902⟩,Z3102⟩,⟨⟨(R u71 Z363 71),(R (R Z4628 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z6678 u40 40),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2286 76),Z7313,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3390⟩,⟨⟨Z615,(R (R (R Z5199 u22 22) u90 90) u107 107),Z615,Z615⟩,⟨(R u126 Z1535 126),(R Z6808 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2490,(R Z7517 u40 40),Z2490,Z2490⟩,Z3644⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5726 u38 38) u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6921,Z1712,Z1712⟩,⟨(R u117 Z2757 117),(R Z7728 u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4055 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),Z778,Z778⟩,⟨(R Z1760 u106 106),Z6926,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7737 u28 28) u44 44),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4382 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z982,Z6174,Z982,Z982⟩,⟨(R u117 Z1914 117),(R Z7072 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3119⟩,⟨⟨(R u71 Z369 71),(R (R Z4650 u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6698 u44 44),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2310,Z7326,Z2310,Z2310⟩,Z3427⟩,⟨⟨Z628,(R Z5239 u22 22),Z628,Z628⟩,⟨(R Z1547 u90 90),(R Z6814 u44 44),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2500,(R (R Z7526 u28 28) u40 40),Z2500,Z2500⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R (R Z5817 u50 50) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1792,Z6964,Z1792,Z1792⟩,⟨Z2869,(R (R Z7760 u28 28) u40 40),Z2869,Z2869⟩⟩,⟨⟨Z288,Z4439,Z288,Z288⟩,⟨Z1104,Z6370,Z1104,Z1104⟩,⟨Z1977,(R Z7135 u28 28),Z1977,Z1977⟩,Z3255⟩,⟨⟨Z436,(R (R (R Z4915 u50 50) u84 84) u114 114),Z436,Z436⟩,⟨(R u91 Z1369 91),Z6732,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2345 u125 125),Z7377,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3471⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5344 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1586 91),(R (R Z6843 u28 28) u40 40),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2619,(R Z7591 u28 28),Z2619,Z2619⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4186 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z5962,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,Z6989,Z1845,Z1845⟩,⟨(R u121 Z2953 121),(R Z7827 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4523 u38 38),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6502,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z7198 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5042 u50 50) u114 114),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1390 91),(R Z6760 u44 44),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,(R Z7434 u28 28),Z2412,Z2412⟩,Z3547⟩,⟨⟨Z695,(R (R (R Z5536 u38 38) u50 50) u114 114),Z695,Z695⟩,⟨Z1640,(R Z6878 u44 44),Z1640,Z1640⟩,⟨Z2651,(R Z7627 u44 44),Z2651,Z2651⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4275 u90 90) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z6066,Z917,Z917⟩,⟨Z1863,Z7021,Z1863,Z1863⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z332 71),(R Z4590 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z6610 u40 40),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z7275,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1479,Z6786,Z1479,Z1479⟩,⟨(R Z2453 u107 107),Z7472,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),(R Z6897 u44 44),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 Z2683 56),(R (R Z7693 u28 28) u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4074,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5777 u50 50) u106 106) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6930,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2825,(R (R Z7744 u28 28) u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4391,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),Z6198,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1954,(R Z7085 u28 28),Z1954,Z1954⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4675 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z6714,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7336,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3443⟩,⟨⟨Z635,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),Z635,Z635⟩,⟨Z1562,Z6823,Z1562,Z1562⟩,⟨Z2506,(R Z7547 u40 40),Z2506,Z2506⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4136 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z5827 u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z6969,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z7764 u28 28) u44 44),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z292,Z4462,Z292,Z292⟩,⟨Z1110,Z6394,Z1110,Z1110⟩,⟨(R u7 Z1995 7),(R Z7148 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3260 u125 125)⟩,⟨⟨Z459,(R Z4947 u90 90),Z459,Z459⟩,⟨(R u91 Z1375 91),Z6741,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2382 126),(R Z7384 u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩,⟨⟨Z679,(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114),Z679,Z679⟩,⟨(R u91 Z1591 91),(R Z6847 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,(R Z7595 u28 28),Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4203 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z866,Z5986,Z866,Z866⟩,⟨Z1849,(R Z6995 u28 28),Z1849,Z1849⟩,⟨(R u121 Z2961 121),(R (R Z7843 u40 40) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4532 u38 38) u50 50) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6526,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z7223 u44 44),Z2067,Z2067⟩,Z3326⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6767,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2425,(R Z7446 u28 28),Z2425,Z2425⟩,Z3566⟩,⟨⟨Z701,(R (R Z5560 u50 50) u114 114),Z701,Z701⟩,⟨Z1649,Z6885,Z1649,Z1649⟩,⟨Z2657,(R Z7639 u44 44),Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u27 27),Z6094,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1868,Z7026,Z1868,Z1868⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4599 u50 50) u107 107) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z6638 u44 44),Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7290,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u76 Z594 76),(R (R Z5155 u84 84) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1490,Z6791,Z1490,Z1490⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7491 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3618⟩,⟨⟨(R u71 Z736 71),(R (R Z5681 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6905,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2700,(R Z7708 u44 44),Z2700,Z2700⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4086 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z5794 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1773,Z6939,Z1773,Z1773⟩,⟨Z2842,(R Z7748 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4414,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),Z6266,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1963,(R Z7102 u40 40),Z1963,Z1963⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4690 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6719,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2328,(R Z7348 u40 40),Z2328,Z2328⟩,Z3449⟩,⟨⟨Z649,(R (R (R Z5286 u22 22) u50 50) u114 114),Z649,Z649⟩,⟨(R Z1578 u27 27),Z6832,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z7568 u28 28),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R (R Z4155 u84 84) u107 107),Z35,Z35⟩,⟨(R u1 Z825 1),(R (R Z5842 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),Z6976,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),(R (R Z7787 u40 40) u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z296,(R Z4478 u107 107),Z296,Z296⟩,⟨Z1119,(R Z6430 u40 40),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R Z7154 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z477 76),Z4990,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1379 91),Z6748,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2394 126),(R Z7391 u40 40),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3505⟩,⟨⟨Z683,(R (R (R Z5391 u50 50) u90 90) u114 114),Z683,Z683⟩,⟨Z1603,(R Z6859 u44 44),Z1603,Z1603⟩,⟨Z2642,(R Z7607 u40 40),Z2642,Z2642⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4229 u22 22) u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z889 u22 22) u50 50),Z6002,(R (R Z889 u22 22) u50 50),(R (R Z889 u22 22) u50 50)⟩,⟨Z1853,Z7002,Z1853,Z1853⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4555 u106 106) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z6554 u28 28) u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R Z7249 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3337⟩,⟨⟨(R u76 Z581 76),(R (R Z5080 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1447,Z6777,Z1447,Z1447⟩,⟨Z2435,Z7454,Z2435,Z2435⟩,Z3591⟩,⟨⟨Z705,(R (R (R Z5602 u38 38) u50 50) u114 114),Z705,Z705⟩,⟨Z1654,Z6889,Z1654,Z1654⟩,⟨Z2662,(R (R Z7648 u28 28) u44 44),Z2662,Z2662⟩,Z3837⟩⟩,⟨⟨⟨Z157,(R Z4294 u90 90),Z157,Z157⟩,⟨(R u91 Z961 91),Z6126,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1895 u38 38) u53 53),Z7035,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4619 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u22 22),Z6662,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2210 u44 44),Z7300,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3385⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5178 u50 50) u84 84) u114 114),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1498 u125 125),Z6800,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2487,(R Z7512 u28 28),Z2487,Z2487⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R (R Z5697 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6915,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7716,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4097 u50 50) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R (R (R Z5805 u50 50) u107 107) u114 114),Z798,Z798⟩,⟨Z1788,(R Z6955 u44 44),Z1788,Z1788⟩,⟨(R u117 Z2864 117),(R Z7752 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4427 u38 38),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u117 Z1064 117),(R Z6334 u44 44),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1973 u118 118),Z7126,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4730,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6727 u44 44),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z7356 u28 28),Z2336,Z2336⟩,Z3456⟩,⟨⟨Z653,(R (R (R Z5302 u22 22) u50 50) u114 114),Z653,Z653⟩,⟨Z1582,(R Z6839 u28 28),Z1582,Z1582⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7586,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R Z5856 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,Z6984,Z1828,Z1828⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7812 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4506,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),(R Z6474 u40 40),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),Z7176,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5023 u50 50) u107 107) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1386 91),Z6756,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2406,Z7416,Z2406,Z2406⟩,Z3519⟩,⟨⟨Z687,(R (R (R Z5407 u50 50) u90 90) u114 114),Z687,Z687⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6867,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z7613 u40 40),Z2646,Z2646⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4263 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z6018,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1857,Z7016,Z1857,Z1857⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z328 71),(R Z4582 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z6582 u40 40),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),(R Z7268 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3353⟩,⟨⟨(R u76 Z586 76),(R Z5107 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6782,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z7466,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3606⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,Z6893,Z1658,Z1658⟩,⟨Z2666,(R Z7689 u28 28),Z2666,Z2666⟩,Z3859⟩⟩,⟨⟨⟨Z164,(R Z4311 u90 90),Z164,Z164⟩,⟨Z974,Z6142,Z974,Z974⟩,⟨(R u117 Z1903 117),(R Z7058 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3114⟩,⟨⟨(R u71 Z364 71),Z4642,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6682 u40 40),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),Z7314,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3413⟩,⟨⟨Z620,(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114),Z620,Z620⟩,⟨(R u126 Z1536 126),Z6809,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2491,(R Z7518 u44 44),Z2491,Z2491⟩,Z3645⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,(R Z6922 u28 28),Z1714,Z1714⟩,⟨(R u117 Z2758 117),(R Z7733 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4059 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z779 u12 12),(R (R (R Z5762 u50 50) u106 106) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1761 u114 114),(R Z6927 u40 40),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7741 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z194,(R Z4383 u106 106),Z194,Z194⟩,⟨Z983,Z6182,Z983,Z983⟩,⟨Z1919,Z7074,Z1919,Z1919⟩,Z3120⟩,⟨⟨(R u71 Z370 71),Z4667,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z6702,Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7328 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z629,(R Z5240 u22 22),Z629,Z629⟩,⟨Z1553,Z6816,Z1553,Z1553⟩,⟨Z2501,(R (R Z7527 u28 28) u44 44),Z2501,Z2501⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),Z5821,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,Z6965,Z1794,Z1794⟩,⟨(R Z2876 u120 120),(R (R Z7761 u28 28) u40 40),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z289,Z4443,Z289,Z289⟩,⟨Z1105,Z6374,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z7138,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3257⟩,⟨⟨Z440,(R (R (R Z4931 u22 22) u50 50) u114 114),Z440,Z440⟩,⟨(R u91 Z1372 91),Z6733,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2346 u125 125),(R Z7378 u40 40),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3472⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5346 u50 50) u90 90) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1588,(R (R Z6844 u28 28) u44 44),Z1588,Z1588⟩,⟨Z2620,(R (R Z7592 u28 28) u40 40),Z2620,Z2620⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4191 u22 22) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5970,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z6990,Z1846,Z1846⟩,⟨(R u121 Z2955 121),Z7830,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4527 u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z6514 u40 40),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,Z7200,Z2057,Z2057⟩,Z3322⟩,⟨⟨(R u91 Z531 91),(R (R Z5045 u50 50) u114 114),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1391 91),Z6761,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,Z7437,Z2413,Z2413⟩,Z3550⟩,⟨⟨Z696,(R (R (R Z5545 u50 50) u106 106) u114 114),Z696,Z696⟩,⟨Z1643,(R Z6879 u44 44),Z1643,Z1643⟩,⟨Z2652,Z7630,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u27 27),Z6074,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1864,(R Z7023 u44 44),Z1864,Z1864⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z333 71),(R Z4591 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z6614 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R (R Z7283 u40 40) u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u76 Z591 76),(R (R (R (R Z5142 u38 38) u50 50) u84 84) u114 114),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1481,Z6787,Z1481,Z1481⟩,⟨Z2454,(R (R Z7479 u40 40) u44 44),Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u7 Z723 7),(R Z5662 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6898,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2684 56),(R Z7695 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4079 u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,(R (R (R Z5778 u50 50) u106 106) u114 114),Z787,Z787⟩,⟨Z1765,Z6931,Z1765,Z1765⟩,⟨(R u56 Z2830 56),(R Z7745 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4394,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z6214 u40 40),Z1023,Z1023⟩,⟨Z1955,(R Z7090 u40 40),Z1955,Z1955⟩,(R u126 Z3203 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4686 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z6715,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2321 u61 61),Z7337,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3445⟩,⟨⟨Z641,(R (R (R (R Z5271 u22 22) u50 50) u106 106) u114 114),Z641,Z641⟩,⟨Z1563,(R Z6829 u28 28),Z1563,Z1563⟩,⟨Z2507,(R Z7548 u44 44),Z2507,Z2507⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4139 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z5837,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z6972 u28 28),Z1814,Z1814⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z7765 u28 28) u44 44),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨Z293,Z4466,Z293,Z293⟩,⟨Z1113,Z6406,Z1113,Z1113⟩,⟨(R u7 Z1996 7),Z7149,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3261 u125 125)⟩,⟨⟨Z460,(R (R Z4973 u50 50) u114 114),Z460,Z460⟩,⟨(R u91 Z1376 91),(R Z6743 u40 40),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2384 126),Z7386,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩,⟨⟨Z680,(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114),Z680,Z680⟩,⟨(R u91 Z1592 91),Z6850,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2634,(R Z7596 u28 28),Z2634,Z2634⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4215 u22 22) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z878,(R Z5990 u28 28),Z878,Z878⟩,⟨Z1850,(R (R Z6996 u28 28) u40 40),Z1850,Z1850⟩,⟨(R u121 Z2962 121),(R (R Z7844 u40 40) u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4547 u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z6538 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,Z7224,Z2069,Z2069⟩,Z3327⟩,⟨⟨(R u76 Z578 76),(R (R Z5065 u22 22) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1427 91),(R Z6769 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2426,(R Z7447 u28 28),Z2426,Z2426⟩,Z3569⟩,⟨⟨Z702,(R (R Z5566 u50 50) u114 114),Z702,Z702⟩,⟨Z1650,Z6886,Z1650,Z1650⟩,⟨Z2658,Z7641,Z2658,Z2658⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4289 u50 50) u90 90) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),Z6102,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1869,(R Z7028 u40 40),Z1869,Z1869⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 Z337 7),(R Z4614 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,Z6642,Z1187,Z1187⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7295,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3380⟩,⟨⟨(R u76 Z595 76),(R (R (R (R Z5159 u50 50) u84 84) u107 107) u114 114),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1495 u125 125),Z6793,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7494,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3619⟩,⟨⟨(R u71 Z739 71),(R (R Z5687 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z6908,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7709,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4087 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1779,Z6940,Z1779,Z1779⟩,⟨(R Z2851 u53 53),(R (R Z7749 u28 28) u40 40),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4415,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),(R Z6310 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,Z7104,Z1965,Z1965⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4691 u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z6720,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,(R Z7349 u44 44),Z2330,Z2330⟩,Z3451⟩,⟨⟨Z650,(R Z5290 u22 22),Z650,Z650⟩,⟨(R Z1579 u27 27),Z6833,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7578 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),Z5846,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z6979,Z1818,Z1818⟩,⟨(R u57 Z2945 57),(R Z7798 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z297,(R (R Z4489 u50 50) u114 114),Z297,Z297⟩,⟨(R Z1124 u118 118),(R Z6434 u44 44),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),Z7155,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3294 126)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4996 u50 50) u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1381 91),Z6749,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R Z7401 u28 28),Z2401,Z2401⟩,Z3506⟩,⟨⟨Z684,(R (R (R Z5397 u50 50) u90 90) u114 114),Z684,Z684⟩,⟨Z1606,Z6860,Z1606,Z1606⟩,⟨Z2643,(R Z7608 u44 44),Z2643,Z2643⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4231 u22 22) u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z890 u22 22) u50 50),Z6006,(R (R Z890 u22 22) u50 50),(R (R Z890 u22 22) u50 50)⟩,⟨Z1854,Z7003,Z1854,Z1854⟩,Z3018⟩,⟨⟨(R u71 Z325 71),(R Z4559 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z6558 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R (R Z7252 u28 28) u40 40),Z2078,Z2078⟩,Z3341⟩,⟨⟨(R u76 Z582 76),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1461,Z6779,Z1461,Z1461⟩,⟨Z2437,Z7461,Z2437,Z2437⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5611 u50 50) u106 106) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,Z6890,Z1655,Z1655⟩,⟨Z2663,(R Z7649 u28 28),Z2663,Z2663⟩,Z3840⟩⟩,⟨⟨⟨Z160,(R Z4306 u90 90),Z160,Z160⟩,⟨(R Z966 u84 84),(R Z6130 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),Z7045,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4623,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z6666,Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z7301,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3386⟩,⟨⟨Z599,(R (R (R Z5181 u50 50) u84 84) u114 114),Z599,Z599⟩,⟨(R Z1499 u125 125),Z6804,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2488,Z7514,Z2488,Z2488⟩,Z3639⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5711 u38 38) u50 50) u106 106) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6916,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7723 u40 40) u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4099 u50 50) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,(R (R (R Z5806 u50 50) u107 107) u114 114),Z799,Z799⟩,⟨Z1789,Z6959,Z1789,Z1789⟩,⟨(R u117 Z2865 117),(R Z7753 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4431 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u117 Z1067 117),Z6342,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u118 118),(R Z7129 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4731,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6728,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R (R Z7357 u28 28) u40 40),Z2339,Z2339⟩,Z3458⟩,⟨⟨Z654,(R Z5332 u90 90),Z654,Z654⟩,⟨Z1583,(R Z6840 u28 28),Z1583,Z1583⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7588 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z5862 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z6985,Z1834,Z1834⟩,⟨(R u121 Z2949 121),Z7815,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4510,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R Z6478 u44 44),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),Z7181,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5029,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1387 91),Z6757,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,(R Z7419 u44 44),Z2407,Z2407⟩,Z3521⟩,⟨⟨Z689,Z5513,Z689,Z689⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6870 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2647,(R Z7614 u44 44),Z2647,Z2647⟩,Z3774⟩⟩,⟨⟨⟨Z87,(R Z4266 u90 90),Z87,Z87⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6022,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1858,(R Z7017 u40 40),Z1858,Z1858⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z329 71),(R Z4583 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z6586 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),Z7270,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3355⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5109 u50 50) u84 84) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6783 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2450 u107 107),Z7468,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R (R Z5626 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6894,Z1659,Z1659⟩,⟨(R u56 Z2671 56),(R Z7690 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3860⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4371,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z976,(R Z6154 u44 44),Z976,Z976⟩,⟨(R u117 Z1905 117),Z7060,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3115⟩,⟨⟨(R u71 Z366 71),Z4643,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6686 u40 40),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2288 76),Z7320,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3422⟩,⟨⟨Z621,(R (R Z5203 u22 22) u90 90),Z621,Z621⟩,⟨(R u126 Z1541 126),Z6810,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2495,Z7520,Z2495,Z2495⟩,Z3647⟩,⟨⟨Z758,(R (R (R Z5738 u38 38) u50 50) u114 114),Z758,Z758⟩,⟨(R (R Z1735 u38 38) u50 50),Z6923,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u117 Z2761 117),(R Z7734 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3931 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27267 ok27267)
