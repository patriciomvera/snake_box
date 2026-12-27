import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s39782 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 100067101294636) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1103490770289606676) (lf 58829979639883) (lf 58829979639883)) (node (lf 199018786078762) (lf 7674539165976971395084) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 9740061028098951421958) (lf 15301640203) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11611185293) (lf 123159530176596) (lf 11611185293) (lf 11611185293)) (node (lf 15101206735) (lf 1103486373316771876) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 7231871355800711905300) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 1116978477548142616) (lf 1543675923) (lf 1543675923)) (node (lf 16644513974) (lf 8486367067296275890234) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061472918) (lf 138004682752062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 936849887898239002) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 105563585773596) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235375299) (lf 134699301470216) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 891787497707929608) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260753) (lf 999906881764573252) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597573) (lf 112159246352408) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8265105209906579554348) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 138001058545686) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 828753600296828940) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 868442) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1130507971215212582) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 1071975468502810644) (lf 2056413) (lf 2056413))) (node (node (lf 10182728842672787832836) (lf 15301640216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532539) (lf 8486466149786613104704) (lf 532539) (lf 532539)) (node (lf 12691900407449987498008) (lf 138004682850378) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3195173) (lf 107764488110112) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 8264979100320919928860) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931077) (lf 1130517864806744072) (lf 13758931077) (lf 13758931077)) (node (lf 6778806307) (lf 7969741112153366380552) (lf 6778806307) (lf 6778806307)) (node (lf 3359067) (lf 8191327255104513048646) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 918820094950866972) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 105565599039546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 1130507970409906202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 7969669061156398088212) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 1008918473160097803) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 16643981418) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 138001058709546) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293443) (lf 7969759134248457289750) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279781031942) (lf 963886874261880856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309039) (lf 9150548947436481200212) (lf 4228309039) (lf 4228309039)) (node (lf 1558297154224275482) (lf 7969624018563054534664) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 130856782643232) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 1116978477548781596) (lf 6375596059) (lf 6375596059)) (node (lf 14430036163) (lf 1130494775330652172) (lf 14430036163) (lf 14430036163)) (node (lf 15906676933) (lf 7969903241739952013320) (lf 15906676933) (lf 15906676933)) (lf 3457381))) (node (node (node (lf 13221798021) (lf 12482723851) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 134703328296992) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 891794094777696276) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 136347495645195) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 8412580088802280210486) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 138002669437008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 1071975468637028374) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 136347495645208) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362592289) (lf 9150593984532266614870) (lf 4362592289) (lf 4362592289)) (node (lf 6376087583) (lf 828744803935240200) (lf 6376087583) (lf 6376087583)) (node (lf 3162439) (lf 936849888703545382) (lf 3162439) (lf 3162439))) (node (node (lf 87045020344130017658339344) (lf 864791188308672552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14564335813) (lf 138004682342412) (lf 14564335813) (lf 14564335813)) (node (lf 135805726941383) (lf 7674512144379207122956) (lf 135805726941383) (lf 135805726941383)) (lf 3457393)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 1130517865612050452) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177933) (lf 101164465258508) (lf 16175177933) (lf 16175177933))) (node (node (lf 221195) (lf 868359) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 131955623329876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 1130512369127571492) (lf 14027432081) (lf 14027432081)) (node (lf 1117028512710705334) (lf 8191102047635353419796) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 954857684640038936) (lf 10403094675) (lf 10403094675)) (node (lf 4228341803) (lf 7896161328929044070458) (lf 4228341803) (lf 4228341803)) (node (lf 66526426882133) (lf 1130517868833275972) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 855774093314916384) (lf 3490073) (lf 3490073))) (node (node (lf 837755303000948874) (lf 10469720092) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042021443) (lf 1103473177297993736) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 999873890375434248) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424597) (lf 130855172767814) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 125353386082328) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849541) (lf 1130517865746268182) (lf 121509793849541) (lf 121509793849541)) (node (lf 24696987728) (lf 909828289194442764) (lf 24696987728) (lf 24696987728))) (node (node (lf 112711552835717) (lf 1080963973643681803) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174669997) (lf 126458870415456) (lf 16174669997) (lf 16174669997)) (node (lf 14430134467) (lf 1130512369261789222) (lf 14430134467) (lf 14430134467)) (node (lf 137455329968348) (lf 101165136347158) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117108525670533) (lf 16643981336) (lf 117108525670533) (lf 117108525670533)) (node (lf 532509) (lf 1035933474257322048) (lf 532509) (lf 532509)) (node (lf 136903762043093) (lf 138004682965080) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 118759604551712) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 8486421093999130017820) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 1130525561388253192) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 891813890416492552) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 1071978771601145944) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 1105960) (lf 2483200005) (lf 2483200005)) (node (lf 162730472685604) (lf 12482986042) (lf 162730472685604) (lf 162730472685604)) (node (lf 5436465227) (lf 1130522264061280282) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 6125012668180596998164) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 1026937272333533268) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 837769592289312822) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1130514568553513002) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 936849887629803542) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 1035944469373550616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405471) (lf 8855446078252865290324) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045)) (node (lf 3162431) (lf 8191210142822503530532) (lf 3162431) (lf 3162431))) (node (node (lf 10671579287) (lf 12885426216) (lf 10671579287) (lf 10671579287)) (node (lf 15503909063) (lf 1103486371706159116) (lf 15503909063) (lf 15503909063)) (node (lf 9003074083391570215076) (lf 1071978766232436744) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408231))) (node (node (node (lf 319495) (lf 13690830859) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 136352327729216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8781650092566125297862) (lf 134704133701664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991351) (lf 6125057704176870785044) (lf 991351) (lf 991351))) (node (node (lf 2214731789) (lf 1117015860944044043) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 9150449851752004452406) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881943) (lf 138003608961118) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 855768595756744730) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1117019159478976536) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1026943867054456922) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 7969669054559328321544) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293511) (lf 8191210143922015158310) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 1035927976698888232) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 134700106776596) (lf 14564237449) (lf 14564237449)) (node (lf 16711999717) (lf 828744804203675660) (lf 16711999717) (lf 16711999717)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 1130488178931875862) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906480301) (lf 909804095509102604) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (node (lf 16175079633) (lf 1103503965503078436) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161176) (lf 7453367392674450538516) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 12214255640) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 1008908577555562554) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882073) (lf 1130514570432561222) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 972867685371379744) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 10469851164) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868503918561476612) (lf 134702523547656) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709958095064) (lf 7305649318299359805448) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408215) (lf 999913478834339920) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 9329000472) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 134706147541014) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974509) (lf 7969903243938975268876) (lf 1974509) (lf 1974509))) (node (node (lf 7527046280383705464964) (lf 102263910383674) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174653585) (lf 126459138850916) (lf 16174653585) (lf 16174653585)) (node (lf 48933972369429) (lf 1130517866820010022) (lf 48933972369429) (lf 48933972369429)) (node (lf 25636356158) (lf 999881586956828694) (lf 25636356158) (lf 25636356158))) (node (node (lf 116558232961156) (lf 102260621656088) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 9150539935839179931724) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 5682227753418909384712) (lf 15101272277) (lf 15101272277)) (node (lf 3408169) (lf 999903577189629984) (lf 3408169) (lf 3408169))) (node (node (lf 120956816359564) (lf 963856088204754972) (lf 120956816359564) (lf 120956816359564)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 130854232850440) (lf 15504007331) (lf 15504007331)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 123154362794024) (lf 10000343173) (lf 10000343173)) (node (lf 58827026571307) (lf 12483117114) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 137999715434528) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7305604288900155785236) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 117656804606038) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 837769593363054646) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 134702926594110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551422750854) (lf 117653784674328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911309471) (lf 9150666041026793046100) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832803997) (lf 7010429355525432049672) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7969930278730879074340) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 737320) (lf 14966579351) (lf 14966579351)) (node (lf 1630405) (lf 1130512367516958732) (lf 1630405) (lf 1630405)) (node (lf 16040911075) (lf 6051198665889813790732) (lf 16040911075) (lf 16040911075)) (lf 3391851))) (node (node (node (lf 1368199) (lf 14362001419) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 123158993305676) (lf 3020251173) (lf 3020251173)) (node (lf 12396644407632502292496) (lf 134705073340448) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 7305649324896429572116) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 136347495776267) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 8486466144289054965814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 1130511271360757822) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 972862187813208090) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1008892084880736284) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 136347495776346) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 6051225685288554807304) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244363) (lf 7969930279830390702118) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 1026932871938015272) (lf 11208532131) (lf 11208532131)) (node (lf 1712265) (lf 1103473178103300116) (lf 1712265) (lf 1712265)) (node (lf 2040039) (lf 7969669056758351577100) (lf 2040039) (lf 2040039)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 196619) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1130493676490096662) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 7453223273088327909388) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 24740152582149) (lf 918834388870463542) (lf 24740152582149) (lf 24740152582149)) (node (lf 1958063) (lf 136353804124246) (lf 1958063) (lf 1958063)) (node (lf 5839167571) (lf 1130496976098770982) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 7969903248337021779988) (lf 16711884985) (lf 16711884985))) (node (node (lf 1220629) (lf 14227767320) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 7896161332227578953792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769369) (lf 1130517869235929162) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 909818389160312864) (lf 3211553) (lf 3211553))) (node (node (lf 1946378253) (lf 7896026204447548293148) (lf 1946378253) (lf 1946378253)) (node (lf 117111747289283) (lf 1103490769484300296) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 828753600028393480) (lf 1859683) (lf 1859683)) (node (lf 3211609) (lf 7969930296323065118788) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 126456051843126) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886822541) (lf 1130494776270176282) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 675621310113693716) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 954875280248963148) (lf 647185) (lf 647185)) (node (lf 131953073684624) (lf 15435907174) (lf 131953073684624) (lf 131953073684624)) (node (lf 1531270608053633044) (lf 1130525563401519142) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3219847) (lf 8191093041535610290198) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 963875879145439256) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592311) (lf 8265105231896812109908) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454570708) (lf 828739306377019400) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162411) (lf 972888576092618784) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 1116978477548650524) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106338197510) (lf 137998104789004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 195719848542244) (lf 7674728314962298044424) (lf 195719848542244) (lf 195719848542244)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 116561118134336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 16443179040) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 747678904554356756) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1080981565829988363) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 7822284278442500816950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 138001998348358) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7674755344256643710998) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 117654858416152) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144299262110) (lf 1080981565830021206) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034775) (lf 675614713043927048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195205) (lf 855785095410728998) (lf 3195205) (lf 3195205))) (node (node (lf 53328528777241) (lf 868392) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382921) (lf 1130517865075179532) (lf 14027382921) (lf 14027382921)) (node (lf 16040911047) (lf 7010429357724455305228) (lf 16040911047) (lf 16040911047)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 15033491552) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234469) (lf 131955086458956) (lf 11611234469) (lf 11611234469)) (node (lf 12396716473473078755344) (lf 1103473179177041956) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986798647) (lf 8191093040436098662420) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187977) (lf 837755296490422296) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 1026920777712959542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1103496270666399806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 7969732114849716273178) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 774704903854850076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 1103464381204840456) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 747672307484590088) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490125) (lf 999903583229689918) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 1035944469373550632) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 138001058529300) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040049) (lf 7010456379322219577356) (lf 2040049) (lf 2040049)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1130512368053829652) (lf 58829979607107) (lf 58829979607107)) (node (lf 199018785882154) (lf 7969687071156861091852) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 79174032212100) (lf 15436144742) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (node (lf 132506252353743) (lf 1130507971080994852) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781975) (lf 7305658332095684329492) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 327704) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 9150449853951027707962) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798001593970114710) (lf 1103490773510832196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 8191210137324945391642) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 112160655638556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 137997836353544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315872) (lf 909801896485847048) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342673) (lf 936857586492899398) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138823) (lf 116557292929048) (lf 1138823) (lf 1138823)) (node (lf 30239321546787) (lf 9150548925446248644652) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510062301387) (lf 1130507970141470742) (lf 121510062301387) (lf 121510062301387)) (node (lf 24696987728) (lf 7969741114352389636108) (lf 24696987728) (lf 24696987728))) (node (node (lf 112710479126669) (lf 1008906378532012043) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 16107044954) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1103489671985922086) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 7969687076654419230742) (lf 2007277) (lf 2007277))) (node (node (lf 83418980732527781374738436) (lf 15435874328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483373) (lf 9150548936441364922432) (lf 483373) (lf 483373)) (node (lf 12691900407449987481624) (lf 1130525566220091472) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3227941) (lf 108863999754272) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230805) (lf 864776896402423836) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 1103500665089097736) (lf 15369674949) (lf 15369674949)) (node (lf 7181492323) (lf 1071947979906400264) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 1071978770393186374) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 85771235835932) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 112162668904506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 1130512368456482842) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 8191029990041315360788) (lf 2056437) (lf 2056437))) (node (node (lf 647215) (lf 1026932871938015243) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 136355548954736) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1130507971483648042) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 882806692101259286) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 116554273030168) (lf 100615985488019) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 1117009263874228308) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224209946) (lf 5534689829625983565832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424567) (lf 828753601907441700) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 11543085096) (lf 4228112407) (lf 4228112407)) (node (lf 15503777987) (lf 1130496974353940492) (lf 15503777987) (lf 15503777987)) (node (lf 15906676901) (lf 7969930263337716285448) (lf 15906676901) (lf 15906676901)) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 12483387450) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082649251) (lf 126456722931776) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 134703462531104) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 936830091722489876) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 8486367065097252634678) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 134704671424600) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 738675003700281370) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 1026943867054456856) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028256) (lf 9150621006130030886998) (lf 175926223028256) (lf 175926223028256)) (node (lf 6376054863) (lf 7010438362724686807048) (lf 6376054863) (lf 6376054863)) (node (lf 3211591) (lf 972878685722574886) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 918834384642424872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1712325) (lf 1103464382010146836) (lf 1712325) (lf 1712325)) (node (lf 131407143297191) (lf 7969660049559096819724) (lf 131407143297191) (lf 131407143297191)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 55528088969221) (lf 117659287601196) (lf 55528088969221) (lf 55528088969221)) (node (lf 927853687049044106) (lf 1103500665894404116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 855760899175350284) (lf 16175177901) (lf 16175177901))) (node (node (lf 352267) (lf 868363) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1130514568150859812) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 1071947980711706644) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 963864884028997656) (lf 12013707411) (lf 12013707411)) (node (lf 4228341787) (lf 8265096210403906191418) (lf 4228341787) (lf 4228341787)) (node (lf 48934106603545) (lf 1130525565414785092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 882795691481792544) (lf 3162395) (lf 3162395))) (node (node (lf 837756402512576650) (lf 123155772080156) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 1130494775062216712) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 130851010773000) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473749) (lf 936859785516154954) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 125353654517784) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 105565330604086) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 1103500666028621846) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194321) (lf 936849886958714892) (lf 16175194321) (lf 16175194321))) (node (node (lf 112711552966797) (lf 918836587893719098) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174817455) (lf 15033253984) (lf 16174817455) (lf 16174817455)) (node (lf 14430134419) (lf 1103492970520854566) (lf 14430134419) (lf 14430134419)) (node (lf 25636552798) (lf 855766396733489174) (lf 25636552798) (lf 25636552798))) (node (node (lf 85771907383428) (lf 918836583665713176) (lf 85771907383428) (lf 85771907383428)) (node (lf 368669) (lf 105560230543424) (lf 368669) (lf 368669)) (node (lf 15101272279) (lf 134706148130910) (lf 15101272279) (lf 15101272279)) (node (lf 3260711) (lf 122058139484192) (lf 3260711) (lf 3260711))) (node (node (lf 120956816408724) (lf 9150503880653881835548) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289221) (lf 134706147426312) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 936849886690279432) (lf 15369789635) (lf 15369789635)) (lf 3277151))) (node (node (node (lf 4630683653) (lf 116557292929064) (lf 4630683653) (lf 4630683653)) (node (lf 1333088032240467976) (lf 123157785346106) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465223) (lf 1130525562596212762) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 828747003763834900) (lf 2056439) (lf 2056439))) (node (node (lf 1302673) (lf 1035944471588290644) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 1130517867088445482) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 972878684648833046) (lf 3514795) (lf 3514795))) (node (node (lf 963857191810515078) (lf 116555346771992) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691372719) (lf 9150593983432754987092) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 6124985639985762959368) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 7969876235535350530084) (lf 3244351) (lf 3244351))) (node (node (lf 12819095707) (lf 13690830888) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 1130507969470382092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (lf 3424615))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 116561923440716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712209) (lf 138002668584992) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 6272631656766815633428) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 9150503894947532996662) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 16443621560) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 882790193923620890) (lf 3211535) (lf 3211535))) (node (node (lf 50029859676187) (lf 136347495776280) (lf 50029859676187) (lf 50029859676187)) (node (lf 4765294659) (lf 123152416637018) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 8191029983444245594120) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342663) (lf 7969876236634862157862) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 100062672109608) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 137998641659924) (lf 1613961) (lf 1613961)) (node (lf 1892581) (lf 7231799293808627335180) (lf 1892581) (lf 1892581)) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 9060024344) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 126455380754476) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 134700240994326) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 936825693675978764) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 1433771) (lf 126458199326806) (lf 1433771) (lf 1433771)) (node (lf 15101206673) (lf 1130525563267301412) (lf 15101206673) (lf 15101206673)) (node (lf 25233924184) (lf 7674728321559367811092) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161207443) (lf 12482723864) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 102261695660090) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 1130517868967493702) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 999889283538255904) (lf 3293467) (lf 3293467))) (node (node (lf 2214830107) (lf 131951865233436) (lf 2214830107) (lf 2214830107)) (node (lf 11953940561512599404548) (lf 138001058430984) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709958095056) (lf 7453223270889304653832) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424599) (lf 999917876880851032) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 131950455947288) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 12214550582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301325) (lf 138004682424342) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177937) (lf 8191264172823892541452) (lf 16175177937) (lf 16175177937))) (node (node (lf 7527046286980976582794) (lf 1080966172666970123) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174817425) (lf 15301689444) (lf 16174817425) (lf 16174817425)) (node (lf 48933972254741) (lf 1103500667102363686) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 130851950297110) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 1008908577555300376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244527) (lf 963882476483821644) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930389) (lf 630578716770140168) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424553) (lf 936856480001851424) (lf 3424553) (lf 3424553))) (node (node (lf 1302559) (lf 8265105201110486532124) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1130485979237498892) (lf 1630279) (lf 1630279)) (node (lf 1035953273856082082) (lf 7969849198544423469064) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 11543085063) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 131953878499386) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 134701314785312) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7674539170375017906196) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 1008923970718318603) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 8855274924974350483510) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 138001461477438) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 7453367393773962166294) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 1008923970718318616) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084410014100092207262) (lf 1008923970718351446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 7969660047360073564168) (lf 14832738461) (lf 14832738461)) (node (lf 3522881) (lf 8191327236412815376420) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 15033172008) (lf 14966841503) (lf 14966841503)) (node (lf 13356277897) (lf 1103492968776024076) (lf 13356277897) (lf 13356277897)) (node (lf 15504007367) (lf 6124985642184786214924) (lf 15504007367) (lf 15504007367)) (lf 3441003))) (node (node (node (lf 1630343) (lf 1106010) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 125358016593996) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 138003608223776) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974935) (lf 7453223277486374420500) (lf 974935) (lf 974935))) (node (node (lf 9731940489) (lf 136348770959466) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 9150548930943806783542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1103490773108179006) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 7231862351899992031258) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 94568469331996) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 1130480481410842632) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 7231817306008113594376) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342667) (lf 1071971071664193574) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 1117004865827602472) (lf 11476967587) (lf 11476967587)) (node (lf 1777801) (lf 1130494775867523092) (lf 1777801) (lf 1777801)) (node (lf 16712081637) (lf 6051225687487578062860) (lf 16712081637) (lf 16712081637)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 1138712) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 7896161321232462676012) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436039342) (lf 7674584201973245181964) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 42334217805837) (lf 954863185621057590) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 15033172058) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 134702523793446) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 7969930269934786052116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46731190509587) (lf 14362001432) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372998078618) (lf 9150539929242110165056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12691900407449987498068) (lf 1103500669518282826) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3244321) (lf 972868784883023904) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 8264961085922410414108) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 1130512367248523272) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7305658325498614562824) (lf 6913040483) (lf 6913040483)) (node (lf 3227993) (lf 8191291225207982391364) (lf 3227993) (lf 3227993)))) (node (node (node (lf 872488965) (lf 10469212171) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 12214681654) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 1130496975293464602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 6051207677487115059220) (lf 811091) (lf 811091))) (node (node (lf 385035) (lf 963882479503720524) (lf 385035) (lf 385035)) (node (lf 1080969475363537040) (lf 131956831289446) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1531272257522401300) (lf 134706147672102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 1116998268757737496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592303) (lf 8486466160781729382484) (lf 4362592303) (lf 4362592303)) (node (lf 52232909905995) (lf 7231754255613330292744) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195179) (lf 972891874627551264) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 8486511165991677591580) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504384708614) (lf 1103472078054785036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603336999258325028) (lf 7969885227341442498568) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 837764098019508268) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 117660629778496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 16845832224) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 101165002129428) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 123151745499147) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 7896071254737473241142) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 134703731900490) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 7969903249436533407766) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 1080981565829988376) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144030826654) (lf 1117010363385856086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338139) (lf 6051207670890045292552) (lf 6510338139) (lf 6510338139)) (node (lf 3227973) (lf 882806693175001126) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293661) (lf 16107044904) (lf 53330676293661) (lf 53330676293661)) (node (lf 1777863) (lf 1103503963892465676) (lf 1777863) (lf 1777863)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015)) (lf 3375473))) (node (node (node (lf 79790579942186610048679940) (lf 15033171979) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234445) (lf 136353133035596) (lf 11611234445) (lf 11611234445)) (node (lf 14027448525) (lf 1130494776941264932) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 1071946881200062484) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 954848888546885656) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 9150620988537844842550) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191327264458147414166) (lf 1130517868430622782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277077) (lf 828753601236353050) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1130485978969063432) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 101164196823048) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178833) (lf 130854635896894) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 117653784674344) (lf 12013854883) (lf 12013854883)) (node (lf 58829174317131) (lf 1130507970007253012) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355549855972) (lf 7231817308207136849932) (lf 136355549855972) (lf 136355549855972)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1130514567077117972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 738667307118886924) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1138699) (lf 15435874315) (lf 1138699) (lf 1138699)) (node (lf 15906218125) (lf 126458065109076) (lf 15906218125) (lf 15906218125)) (node (lf 15101206733) (lf 1103489671851704356) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 7674593213570546450452) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 11543085080) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 918836584605384762) (lf 16644571321) (lf 16644571321)) (node (lf 1777753) (lf 1130512371275055172) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 747687700647411744) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 116558702215196) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 1585320401457250336) (lf 936823494652723208) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375445) (lf 972886383511928902) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204359) (lf 117656804573208) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 1080958476085837868) (lf 56627600613411) (lf 56627600613411)) (node (lf 130306155323595) (lf 1130512368188047382) (lf 130306155323595) (lf 130306155323595)) (node (lf 3014769) (lf 7453250294686092181516) (lf 3014769) (lf 3014769))) (node (node (lf 95118293049477) (lf 100064887128118) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 16643981402) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1130511269750145062) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 738672804677025814) (lf 2007261) (lf 2007261))) (node (node (lf 10182981044251920580612) (lf 868376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 483357) (lf 1008911876090445888) (lf 483357) (lf 483357)) (node (lf 123709622509781) (lf 138004682899536) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 111063023042592) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230797) (lf 9150449837458353291292) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 1130522262853320712) (lf 14295801989) (lf 14295801989)) (node (lf 6913024067) (lf 7969759126551875895304) (lf 6913024067) (lf 6913024067)) (node (lf 3440987) (lf 1071978770661621834) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 1026906486007955484) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 116560715481146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898083468) (lf 1130514567479771162) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 693635708623208468) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 7527109351664846848054) (lf 3691405347) (lf 3691405347)) (node (lf 121510599237781) (lf 1130511270018580522) (lf 121510599237781) (lf 121510599237781)) (node (lf 3350935) (lf 891813891356016662) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 1008922871206674456) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405495) (lf 8412724220483030745172) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558295504352788506) (lf 5682263782215928414216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 972878685588357156) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 12214255656) (lf 6375596055) (lf 6375596055)) (node (lf 14430101703) (lf 134702523580428) (lf 14430101703) (lf 14430101703)) (node (lf 15369543845) (lf 8191327221019652587528) (lf 15369543845) (lf 15369543845)) (lf 3539301))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 12885770304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 138001997414432) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 972858889278324756) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 123152416636939) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 864791191127326774) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 138003206307928) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 747682203089240090) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 1080987063388209176) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575609) (lf 1117010363385987158) (lf 12953575609) (lf 12953575609)) (node (lf 105784551419033653416149022) (lf 7231799291609604079624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 999900283486847014) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 100061598367784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027366537) (lf 1130485979774369812) (lf 14027366537) (lf 14027366537)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 10773096719422698307588) (lf 11543461932) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113263389532298) (lf 1130525562193559572) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676941) (lf 882782497342226444) (lf 15906676941) (lf 15906676941))) (node (node (lf 614411) (lf 16107233392) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 14362034262) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1103496268921569316) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 936849887495585812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 1008900880973791256) (lf 14161191059) (lf 14161191059)) (node (lf 3959840795) (lf 963872580879171642) (lf 3959840795) (lf 3959840795)) (node (lf 66526963769431) (lf 134706147917892) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 909817289648668704) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 125354795368476) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 1103475376321282056) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179345) (lf 828752500516749320) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490133) (lf 130855441203274) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 126452897726488) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 112162400469046) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 1130522263792844822) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974511) (lf 7453340366678639755276) (lf 1974511) (lf 1974511))) (node (node (lf 6346382602072256233604) (lf 102263910252602) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953428113) (lf 131956428636256) (lf 12953428113) (lf 12953428113)) (node (lf 963886882651390098) (lf 1130514568285077542) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 25636552766) (lf 882787994900365334) (lf 25636552766) (lf 25636552766))) (node (node (lf 954848892909928580) (lf 954865381221548056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423172670513840156) (lf 1080969471202115648) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 136904298930391) (lf 138004683014238) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309863) (lf 15973416992) (lf 3309863) (lf 3309863))) (node (node (lf 120956816408716) (lf 7896161312436369653788) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311429) (lf 138004682309640) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 972878683709308936) (lf 15369789603) (lf 15369789603)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 116553870016523) (lf 4630814725) (lf 4630814725)) (node (lf 162730472685576) (lf 125356808634426) (lf 162730472685576) (lf 162730472685576)) (node (lf 6376005711) (lf 138004682457114) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 116555346771979) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1130525563669954602) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 999900282413105174) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 1080980466318344216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691372703) (lf 9150621005030519259220) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 6272559592575707807752) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 8191237164420267802660) (lf 3277119) (lf 3277119))) (node (node (lf 14966579355) (lf 14227767336) (lf 14966579355) (lf 14966579355)) (node (lf 14027382981) (lf 1103489670241091596) (lf 14027382981) (lf 14027382981)) (node (lf 1612353544697692230) (lf 5682263784414951669772) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3457383))) (node (node (node (lf 1122439) (lf 14227767307) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 117661435084876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 134704670638112) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 7010501419716539875348) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 131948912394251) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 963870381855916086) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 16846274744) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 891797393312579610) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 1117024657037197336) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 1080987063388209242) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 1071939183813246984) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162443) (lf 7969885243834116915238) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 864793387331960872) (lf 2886000675) (lf 2886000675)) (node (lf 1777873) (lf 1103472078591655956) (lf 1777873) (lf 1777873)) (node (lf 16712081639) (lf 7453160222693544607756) (lf 16712081639) (lf 16712081639)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 196615) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 11543593004) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 137998775877654) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436235982) (lf 972854491231813644) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1663115) (lf 837769590141796359) (lf 1663115) (lf 1663115)) (node (lf 1433767) (lf 14362165334) (lf 1433767) (lf 1433767)) (node (lf 8855446076609906966672) (lf 134706147655716) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130777) (lf 7969876226739257507860) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161240211) (lf 12885426200) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 918839883140268096) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332377) (lf 1130525565549002822) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 101166210138144) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 1103486371437723656) (lf 14295802051) (lf 14295802051)) (node (lf 123709958062288) (lf 7969732104954111623176) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490135) (lf 130856380727384) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 136348502523928) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 123157516910646) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323533) (lf 137999044313114) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974481) (lf 1071967771384430604) (lf 1974481) (lf 1974481))) (node (node (lf 7527046286980775231620) (lf 1008911876090232843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564794618000) (lf 131956697071716) (lf 105564794618000) (lf 105564794618000)) (node (lf 1531272257522516036) (lf 1130522264866586662) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 828752501456273430) (lf 3187075) (lf 3187075))) (node (node (lf 116558702747780) (lf 1080966172666970136) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362592315) (lf 8486466156383682871372) (lf 4362592315) (lf 4362592315)) (node (lf 16711885013) (lf 6051162634893771505672) (lf 16711885013) (lf 16711885013)) (node (lf 3457321) (lf 972885277557686304) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 8486466129995403804700) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 1130488178260787212) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876069) (lf 8191210127429340741640) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 13221568645) (lf 13221568645)) (node (lf 32438747488291) (lf 136351925076026) (lf 32438747488291) (lf 32438747488291)) (node (lf 14027448523) (lf 137999849668640) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 7969687075554907602964) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 1035945571099918422) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 9150422830154240180278) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 134703329247300) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1026938369496236056) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144299327662) (lf 1026938369496268886) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008927826794610844) (lf 8191020976244990836744) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3547567) (lf 1071975469576552484) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 15301640232) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564335815) (lf 1130514566540247052) (lf 14564335815) (lf 14564335815)) (node (lf 15504007335) (lf 6272559594774731063308) (lf 15504007335) (lf 15504007335)) (lf 3457387))) (node (node (node (lf 1122313) (lf 737291) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 126457528238156) (lf 3020251149) (lf 3020251149)) (node (lf 101553901350691461298487312) (lf 16443621408) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974903) (lf 7674584206371291693076) (lf 974903) (lf 974903))) (node (node (lf 1187981) (lf 10469212184) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 8412724203990356328502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1130512370872401982) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 7453223280784909303834) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 7527046286976412385308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1103463281693196296) (lf 14161584323) (lf 14161584323)) (node (lf 122609909481630) (lf 7969687068957837836296) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375437) (lf 8191327237512327004198) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 116554273030184) (lf 12013838499) (lf 12013838499)) (node (lf 972891882010476680) (lf 1130496974890811412) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1974501) (lf 6125012663782550487052) (lf 1974501) (lf 1974501)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 100064618266648) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 1130496975025029142) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317645164718) (lf 7969732107153134878732) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 80999653353768227677749252) (lf 963870384875814966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 15301640282) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 138001058676774) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 8191291198819703324692) (lf 2056379) (lf 2056379))) (node (node (lf 46731190542357) (lf 737304) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998013082) (lf 963875879414054976) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12691792317210438565912) (lf 1130525565817438282) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277089) (lf 999890383049900064) (lf 3277089) (lf 3277089))) (node (node (lf 2214830101) (lf 8412535038512355262492) (lf 2214830101) (lf 2214830101)) (node (lf 14295867589) (lf 1130514566271811592) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 7453232278088559411208) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 8191327254005001420868) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 10470121500) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 131953610063926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8117504253868195217548) (lf 134702523695130) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 6124994653782087483412) (lf 811059) (lf 811059))) (node (node (lf 385031) (lf 112156226453515) (lf 385031) (lf 385031)) (node (lf 131954281660560) (lf 136354877866086) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311307530389) (lf 138004682555430) (lf 119311307530389) (lf 119311307530389)) (node (lf 3252619) (lf 7305658333195195957270) (lf 3252619) (lf 3252619))) (node (node (lf 84023517438318590189256710) (lf 1080976068271767576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341815) (lf 963886875604074580) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 999917870841004064) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511622) (lf 1130493675819008012) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 195719848296484) (lf 8191246156226359771144) (lf 195719848296484) (lf 195719848296484)) (lf 3391845))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 12885639232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 134702925594656) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 855765297221861396) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 7114276875) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 864791190053584950) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 138002266783818) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 7969930271034297679894) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 1117010363385823256) (lf 48929945346057) (lf 48929945346057)) (node (lf 860289795624386718) (lf 8412724221582542372950) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338135) (lf 6124994647185017716744) (lf 6510338135) (lf 6510338135)) (node (lf 3260741) (lf 891813892429758502) (lf 3260741) (lf 3260741))) (node (node (lf 53328528744465) (lf 16643981352) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564253833) (lf 1130525561656688652) (lf 14564253833) (lf 14564253833)) (node (lf 15503777959) (lf 7305577262904345001996) (lf 15503777959) (lf 15503777959)) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 15033524320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906218155) (lf 117661971955796) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573325) (lf 1130496975964553252) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712273) (lf 1008892084880637976) (lf 1712273) (lf 1712273)) (node (lf 12886417590) (lf 7896071256936496496698) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571222) (lf 1103500668712976446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 7231871359099246788634) (lf 3162391) (lf 3162391))) (node (node (lf 102815008792731) (lf 100066027552796) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 1103466580228128776) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 855758700152094728) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211601) (lf 909834889216999492) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 1117010363385823272) (lf 15235080355) (lf 15235080355)) (node (lf 58829040083011) (lf 1103489670777962516) (lf 58829040083011) (lf 58829040083011)) (node (lf 58830516477995) (lf 7305604284502109274124) (lf 58830516477995) (lf 58830516477995)) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 112161729380396) (lf 55528088969251) (lf 55528088969251)) (node (lf 113813212455107) (lf 1103496267847827476) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177957) (lf 747674506507845644) (lf 16175177957) (lf 16175177957))) (node (node (lf 106507) (lf 15436177510) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 14227947604) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948557) (lf 1103490771363348516) (lf 16174948557) (lf 16174948557)) (node (lf 16577650871) (lf 7969741118750436147220) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 837764092583575576) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 918836585679126586) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1103496271069052996) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 101166075904032) (lf 3326231) (lf 3326231))) (node (node (lf 837756402579759242) (lf 117658213859356) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55530505150531) (lf 1130493675550572552) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401054597152) (lf 972852292208558088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391829) (lf 999907981276201030) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335431) (lf 9060433944) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 9150593961442522431532) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 1130514567211335702) (lf 114912724082829) (lf 114912724082829)) (node (lf 24696987728) (lf 882806691430170636) (lf 24696987728) (lf 24696987728))) (node (node (lf 112710479093893) (lf 1080963975187660854) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444525) (lf 125359358771296) (lf 12953444525) (lf 12953444525)) (node (lf 14295916691) (lf 1103490771497566246) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 747680004065984534) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670547) (lf 16107044888) (lf 117108525670547) (lf 117108525670547)) (node (lf 532525) (lf 1026926274868363328) (lf 532525) (lf 532525)) (node (lf 14564384981) (lf 1130525566756962392) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 114361557975072) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 8265060165114212745244) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 1103503963624030216) (lf 15369543813) (lf 15369543813)) (node (lf 6913024035) (lf 882806691161735176) (lf 6913024035) (lf 6913024035)) (node (lf 3473755) (lf 1071978771064275024) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 85771235967004) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 117660227125306) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1130517866014703642) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 6051225691885624573972) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 963886877550231636) (lf 1187979) (lf 1187979)) (node (lf 3691405331) (lf 7896044233139708969014) (lf 3691405331) (lf 3691405331)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 909828289865531414) (lf 3449251) (lf 3449251))) (node (node (lf 118209782210711) (lf 1026937269984591896) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691405487) (lf 8486511196778003169364) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765570287405265141786) (lf 666607513789169672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309885) (lf 999900283352629284) (lf 3309885) (lf 3309885))) (node (node (lf 6375858207) (lf 12482723880) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 138001058463756) (lf 15503843527) (lf 15503843527)) (node (lf 130307497435301) (lf 1071975467697504264) (lf 130307497435301) (lf 130307497435301)) (lf 3359079))) (node (node (node (lf 188423) (lf 12885426187) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 131954281152576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 138002265882656) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 999880487445200916) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 1080987063388209163) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 8855301946572114755638) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881991) (lf 134705074077790) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326221) (lf 101165404782618) (lf 3326221) (lf 3326221))) (node (node (lf 10330573015638421454868) (lf 1117015860944044056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953567416) (lf 9150666042126304673878) (lf 12953567416) (lf 12953567416)) (node (lf 123710025162959) (lf 7305586267904576503816) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 130854233096230) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 1008906378532012072) (lf 1335331) (lf 1335331)) (node (lf 1777861) (lf 1130488178797658132) (lf 1777861) (lf 1777861)) (node (lf 16175128805) (lf 1071938084570038284) (lf 16175128805) (lf 16175128805)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 123156845821996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112163810721930) (lf 138004682407956) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676909) (lf 891789696731185164) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 16107044875) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 123159664394326) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 1103500666968145956) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924214) (lf 972878684514615316) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 1116987273641295896) (lf 10403111059) (lf 10403111059)) (node (lf 3959775259) (lf 8265105217603160948794) (lf 3959775259) (lf 3959775259)) (node (lf 53332287348761) (lf 138004682801220) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244315) (lf 936838887815544864) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 126454307012636) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940565911115702338) (lf 1130496974085505032) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1013431976714764496) (lf 7231862342004387381256) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359063) (lf 972891881070067792) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 9060565016) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871693) (lf 1130525562327777302) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194321) (lf 7674755338759085572108) (lf 16175194321) (lf 16175194321))) (node (node (lf 7526974222789667537028) (lf 102263641948218) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817453) (lf 136354475212896) (lf 16174817453) (lf 16174817453)) (node (lf 1744981) (lf 1103496269055787046) (lf 1744981) (lf 1744981)) (node (lf 210014640521278) (lf 972859988789952534) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 116558702747794) (lf 963872580610506776) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 5460866824533992112136) (lf 16711885015) (lf 16711885015)) (node (lf 3375401) (lf 972881979022753824) (lf 3375401) (lf 3375401))) (node (node (lf 990878240020267148) (lf 954848888949997596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1103463281961631756) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 117656804573224) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 134701180551200) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 138004682588202) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 130854232965142) (lf 3383707) (lf 3383707))) (node (node (lf 963870386419851398) (lf 1117009263874179096) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911309487) (lf 1117009263874359380) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 828743704423596040) (lf 14832804045) (lf 14832804045)) (node (lf 3309887) (lf 8191264186018032074788) (lf 3309887) (lf 3309887))) (node (node (lf 12819095703) (lf 14362001448) (lf 12819095703) (lf 12819095703)) (node (lf 14564253893) (lf 1130511268005314572) (lf 14564253893) (lf 14564253893)) (node (lf 1612353544697692198) (lf 666609712812425228) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3359083))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 13690945612) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 138003205521440) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7231862348601457147924) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 136348502524010) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 8265105215404137693238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1103489673596534846) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 936833390257373210) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 10469310492) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1117015860944044122) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340830) (lf 693629111553441800) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195211) (lf 7969903258232626429990) (lf 3195211) (lf 3195211))) (node (node (lf 3422904355) (lf 102260621656104) (lf 3422904355) (lf 3422904355)) (node (lf 14564335753) (lf 1130493676355878932) (lf 14564335753) (lf 14564335753)) (node (lf 1974503) (lf 7674521151578461880332) (lf 1974503) (lf 1974503)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 131952938975276) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 1103472078725873686) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235950) (lf 7231862344203410636812) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155085) (lf 837769595577647158) (lf 1155085) (lf 1155085)) (node (lf 1564847) (lf 131955757547606) (lf 1564847) (lf 1564847)) (node (lf 1728595) (lf 138004682539044) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 7674755343157132083220) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 13690830872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 918839884214009920) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 138004682817606) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178785) (lf 882796790993436704) (lf 3178785) (lf 3178785))) (node (node (lf 1946378261) (lf 7822239228152575868956) (lf 1946378261) (lf 1946378261)) (node (lf 15369543875) (lf 1130507969201946632) (lf 15369543875) (lf 15369543875)) (node (lf 123709823844560) (lf 8191093033839028895752) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178841) (lf 130856783380574) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 774704907143184412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 125356540198966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 1130493676758532122) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 1071978766500872204) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 1080969471201902603) (lf 385041) (lf 385041)) (node (lf 131954281660588) (lf 136354743648356) (lf 131954281660588) (lf 131954281660588)) (node (lf 1531272257522515988) (lf 1103503965637296166) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 7969732112650693017622) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 954868679756480536) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 1117004865827848268) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711950553) (lf 6124949611188743929864) (lf 16711950553) (lf 16711950553)) (node (lf 3522857) (lf 999906875724562464) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 1008892084881145884) (lf 2214846487) (lf 2214846487)) (node (lf 12027664488512300269574) (lf 134699569905676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 195719848542276) (lf 7453367386077380771848) (lf 195719848542276) (lf 195719848542276)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 112163071557696) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 138000118136864) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 738671705165398036) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 117654858416139) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 7527136373262611120182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 134703463465030) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7969876227838769135638) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 1035945568885194776) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299327646) (lf 117654858448982) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 5682272789415183171592) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 828755801064947750) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732825) (lf 15435874344) (lf 35736342732825) (lf 35736342732825)) (node (lf 1712327) (lf 1103496267310956556) (lf 1712327) (lf 1712327)) (node (lf 16577847527) (lf 828743704692031500) (lf 16577847527) (lf 16577847527)) (lf 3506539))) (node (node (node (lf 22541666164741) (lf 1138778) (lf 22541666164741) (lf 22541666164741)) (node (lf 3020201997) (lf 13691076684) (lf 3020201997) (lf 3020201997)) (node (lf 12396716473473078771728) (lf 16846274592) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798679) (lf 7969732111551181389844) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 819740897712504856) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 8486511180285328752694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1130514569895690302) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 7674584209669826576410) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 7822194192156302082076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 1130484879457419272) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 738665108095631368) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 1071975469710770214) (lf 3457357) (lf 3457357))) (node (node (lf 15235063971) (lf 1008922871206674472) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 134702523645972) (lf 1663051) (lf 1663051)) (node (lf 2040037) (lf 828747003226963980) (lf 2040037) (lf 2040037)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 105557411430411) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 963864884297777196) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495237412451287052) (lf 134702523662358) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407076245678) (lf 8191093036038052151308) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 100064886997046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 15435874394) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1103486373450989606) (lf 5839151123) (lf 5839151123)) (node (lf 2056429) (lf 8191327227616722354196) (lf 2056429) (lf 2056429))) (node (node (lf 46731190509573) (lf 15033171992) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126002723126591642) (lf 8412679173491640680512) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12691900403601495457816) (lf 134706147967050) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3326241) (lf 130853024088096) (lf 3326241) (lf 3326241))) (node (node (lf 2214830093) (lf 837755298638151708) (lf 2214830093) (lf 2214830093)) (node (lf 15369609413) (lf 1103496267042521096) (lf 15369609413) (lf 15369609413)) (node (lf 6778806339) (lf 7674593206973476683784) (lf 6778806339) (lf 6778806339)) (node (lf 3342681) (lf 1071967775276744774) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 837755301926486044) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 136351656640566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 138001058578458) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1666396739890462770) (lf 828744804740546580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 112159514902604) (lf 385055) (lf 385055)) (node (lf 131954281644176) (lf 16107044970) (lf 131954281644176) (lf 131954281644176)) (node (lf 121510330785989) (lf 134702523826218) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260675) (lf 7969741119849947774998) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 1117004865827602456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341807) (lf 8855401042256591503444) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224275530) (lf 7674476113383164837896) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 130856379940896) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 9150611967044938924060) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1103473177566429196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789605) (lf 7674755336560062316552) (lf 15369789605) (lf 15369789605)) (lf 3424613))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 138001460477984) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 882786895388737556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 131948912263179) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 134704134553680) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 8191327228716233981974) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 123151745499160) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 8855446079352376918102) (lf 1581121) (lf 1581121)) (node (lf 6376087639) (lf 6272568599774962565128) (lf 6376087639) (lf 6376087639)) (node (lf 3342661) (lf 909828290939273254) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293657) (lf 837769590141796392) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630345) (lf 134706147459084) (lf 1630345) (lf 1630345)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599)) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 15301927012) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 14227816532) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 134702523777060) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130775) (lf 7010510426915794632724) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1035913683047514136) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8412580091001303466042) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076770979996205891734) (lf 1130525565012131902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 7969741122048971030554) (lf 3211543) (lf 3211543))) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 1130488177992351752) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 882780298318970888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244369) (lf 936856486981271620) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 1035951066443415592) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1130511268542185492) (lf 58829979623499) (lf 58829979623499)) (node (lf 199018786078794) (lf 7453178237092054122508) (lf 199018786078794) (lf 199018786078794)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p39782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b72877c05b016143b6047804f015943ae350804f00a206ba84cc45521311b163b580c50d8a1bca874c6ed0189439e06283b90dda43963f78764a1c71cb43d68768a1c301a40358ca8a1bf079c1365099811e426286ec36f09be0efa86dc03104d9436627b8574a0fb024483e50d79ffa345286ac7010275434e08290c2a1a301ec001813aa19f014404150cd812a115407150cba18a0312861d0c3018943263f78700a18b1c043f786eca1871bbc7f9813aa17b02240458c3aa15f1ffc37e50a1809e01c4041509780ce00fc0768159210b01ec841c0c520f741ec36847118fb21c42676c6b50d7a33b2837c1eb011610c42138d0f1a4201341b68016a0db0d7c0f046bd8d3a0d9416f83548d6b41b464b86b5218632f435e824721051af6842906d192e32f40f480690d6a023c86190af0d3a0a5c13d8ccf01160a3484b86bd06ba0d641698365045e1ca43f790710dda038c22380c48d7b42bc35a827b199e0a3404580690d3a074c6969075018a1bb435e872920fe0b4c83750978d6a31dc86180ed21072eb40278fe4a0db1ad414090ae8e4f42843934847837a04ea35cc7ff0e4d1ad635a80d1212d1ad65f090af18ee03a414b80870d3e4314667828920da425c06b81d3039e072c6968c33189a064435a815902a642f235ac10500ce41d48418847018a0a3465e823d05a604ec37e86ff0d6a1ae438b870d03c6156c0bb50bd981e2eb402e9002a0db0a5c34e90bd20da0d6285ecbe1215e31dc01890ab189a06448628ccf0d3e0a240f88cbd051a01a401a80e92106021c06f81d3039e10446968c331a4241d4082853d2179431e400870ca18b2f848578c7701d2420c14b808704de1a7413c826d192e00c401a8045215631340c8809d0dba1ad4385906d06b2037c0e981cf082234b46198d21020a14f40bb50c3a15e1a7406580cd055a0d627eec4131ffa10ac2138d171a1e3494035844b06d642fc696845f0ae215d42bb84d51fb943063ff8760a17f112c03581c1018a1ba437686b50d7a1dec3b284710ab20eda85ec177018a42ce38688010dd542be8598cec908f041403390ae907f1a8434e808f012206b44238253107d42ee34e835901c60d7c22381e1018a41ec38b50b98d3a061e0488186a0f341e40c8808f17c142de34e90b5852e0d72838c6570c9601bc03882f520e142ce34e829706ca0d64858c0cb056942be37486eb0dda1ad435c86bd0e2e1c3438081e302ee156409e50ad81e6020a855c1cb20ad42a60838148a14f1c0c3ec872aa14b04ec03d90a38dfa42863ff86d0a13f1c6484ec8010ded421e34e8093210d426e0788d24a133109c2064feb812a3faa361c6c30e59425e34e906d212b0a5c1ac5093809e020a848c5ff211f2024846c8030fa1422e1708148a1131cb406286c30de141f634e907ca10f0a741345085a10631da10bc217003e087a841c1b30d3a06d40db8c4d18664206048907ca0ff07b4117507d821e062a83dc7ff0dd141e60c6818f0322303c5f0907780ae02b283ac45308a241ce68b8ffd1a4141c634e80d701b20d72837c35520db0d94676506b992e41a60f8823ca0cf01c415081f1047d419633886ad20c720343f0c6250d931b243f050618cd2417e82086aca0bb008401a8214a0b71a8432a86430746132a82cc46b0875415e34e90558122062a829c32f1f711b3e40286cf0fe20d5e334868e86ab0d5c06e8354a0a31fc4347504f8cca0e742a784ca8d9b1b343a2504d8cca14a434d504b83f607f432f5049896e1b2e3c686910d961fea820d0411009411e0ec8582a08b028c22250438cd21aba820c6cf0fe21a4281fc0e10ae540f6340866105f61a6a81dc6690d2140e67f78036a06f160c24c87b3206b1e2425b50338cea1aba3a0c8070e8140c63c388030f6140be24d84b6a05b04e416c47e98fd218fa3c4c7f70f111c263658708a0571e143d0c8070f4140a63d088070fe11b1e363874305b1409e31f87a50fee1fa2812c7850f1f201c3c750238d3a0c6c18e82cf04cd408680e865ea03f0acc15580e2a03b00c401985b2a03719ec28790198272138280bc29b04cd40562a7860d075210ea809c391002e1d5c3ff86b2a0231aac3118805100e1f6a807c68d201b1604805c7f50fee1eca804c4990969401e0fa81f3063d401618d831f012607cc14e8266a00701b4800c0f901053ffe085812a88130de42044ffd812a11741bc84109ff7041c0954ff9825600c410d431f8d3a0c7a7fbc4f70ad91d263ff87489feb1d9c7f9c7d90e053fc606a80db006d3fbe0fa81f70cbd3fb604a8ba91fd7117c2084fe988ce038a7f3c54b088111d622484748b0b156c2c24fe580da020a7f1c10702593f862a584449fbf18443544fdd876e3f6e2388fd98ec23f5e3ff877a8a030a6430e4409812a117420444fb8a02193c27d4fd58b161aa27e8cb9d0a7a2ea22b7c09506e63f422b5c56f01be15aa7e9c4590ae13f46210845508113f3e33785190d213f363088fcb8caa191c7e4c5530d513f1e1ff86029f8b1a3c2dc8fc38fe61ef640187bc9f83195432386111f7f152c3544fbd87fe15127ddc4810926038a7dcc6690d1e1ab47dbc7f11f6b201c4024fb3822a06127d8cfb1169214245af4fb18a1a144c59f4faf8cde1a427d6c4a5094e00da122c1f9053609127d5c559093a14fa124c22b0491) (ReplayFast.packedGroup 6 0x44f4111907d0396195c325822105f227928d7c223039607340d980d100ca1a748948c5f19fe03b40ac807b0da21b543ff87ef0dfa1c6c09d813f01fe15748e0513d8396470c89e91af01ba032c8e182bd048e46e4111907d0396195c325822105f207340d980df00ca46fc8d587d9238e07348e491c50c5a34b28e4c62d18ed471e34e83351591471638e870303660344032869d02b204ec09f80ff0ab247060c4818d03c546fe8e2826b238146be06e80cb23860af412391b9235e46fc8e2c62d192d470e12391b901be03741af91af237e31f489582af0c36325a8dfc26b237e47063168ccea37f09ac06f80dd0c36333a8dec7d90e9946ee62b826b18a146e606580dd01da039c0778c51177231ac14091b78c6a0ae28d7c223039a06cc06f80dd00ca46ac3ec87030e3a45a41fec1b301a2019434e81590276078407f91ae8447072c06f80dd04460b541fe861b1a0144f606580dd057a0ff63168d00844741f40e68c2f2362072c6118291182a03b40d980df01ba0344032869d2366031437487ff0dba44f45d9803b044630dc5f281090312063404f8413081a309c20b8c290c5630ca111d07d227a2ecc01d81cd185e46c40e58c230522305407681b300ca03748d980c50dd6200435b86e90ffe1c5c36886dd02d2454406580d10d3a01ec11183fd031206340f0809d236b0d7c13782b487fb41f460a80df01a200cc07f81090822005c5f28c2707fa066c04f513da0fa073461791b10396308c1488c1501da06cc03280dd2366031437487ff0e2e1b448938be5007a057c03d8247183244f487a51b38116021c60e9191176546c62288453184e3ff461251af831a062289ec18d20fa06cc60c8c1520da44f28d6c1b30196037434f828918a241b415a51ab851a07b404586ef0e56031411b85cb0c3e46a683a8d2ca25b1a7414b912ca34f04140de808b06260b540ba917921921c3a39fc7ad0e7d46963168616a27f0b8489f51a38532187a8cdd19b189909ae0f9826aa3431a4c8cfc7e10ff1467603781d109d2052a8cdc313199d1c4e0df80890e251d6e3f7875aa333041c84551978ea21daa8cac28b01ea464464c828f194232f41b291938c5a0af28c8c08f0d3a09ec134518f888e32f43a7c29922251c4e1a181750e9e1eb438950f1a1e203128c6c6eb018942ce18980c5216605d27ebc0c508ee3f5c374518b81da31528c4c103020230e483e8c1aa30f024c8ab426b8d3a024c13c826a986f055461b518586ca0be2637d14118dd460e083806f039e05228c0c31302e945f603280e722f945fe01d803d17de43d45d8517d813a01f48bdd1070dc145e6082813aa2ef0c4c12c5175893a15642a051738d3a45ca834c07120d145ce0e59094a2e3126c25a516f811609628b6d057021206c28b5c0910d421a7400e805d00b2452a8b3c29304d9455e34e9156a2a3087c8b3892501be03748a89169a22631da8a8d07d01ba05648a8862d1865459e10f8c491249459603280ed036e078409d9125a1921c6a624d057021241f48928be5186f057c60a4be78bce086a10fcc4917ce087c3a2c06d00a2400210fcb7f043e304461a81591249087e10f82991899087e6248be7020e276435087451872091c61b805d025606b407a8281057217d410f51638d320c123a2c74505c630fa8b0c78322bf1d4437346e58e7e1eb4372515d857a456e3168c4ca2b330dc8aac0f505020ad287ac08f01ea0a0487a4c49a2aa2dfc4928c3502c20fcc624515783f20a6c1365155924a057c61a5153924a2a1c08e8990a2a341f406f861b1865453e14a823c8e6b1f8c39a507b818a41ec03e514d803a013c8a5c1b1031145068a08c1502ca2dea8a0c15d02b62e0a637cc2d18de05645d247459476450419e8744a293032c06b90cea28f0dbc1db514585324482824c49b0a2e4122834c29520d1450e8058582a2831a7452847458d3a1d14528513d8d420374065913d056944fe34e836506a91d163a28a3aa27b0a040d8481190121e8e40187a28e8b3ee4560913d154219d435087450eaa204435785570abe156c54a8aab0a5a164289ec2c30cea276416b822b227717c455c51398b06402c34847f58fee1fd2378c6f1018944de620907d184544d683e8c3ea2671e543dc880e8f0f200c3c3513184da330a572c35f0d3a44c419e833515c944c619c8ad0a25f19cc2ae86aea257024434e912aa25b072c1ae512b84d609a401880dd20ad41f60e4907ca24f024434e9126a253024434e803b007a2f2c5fd9127821206840c4512582b205545f55123854a448622d862b8c56186a402c807100a410a37bc6f710021b4a7e8cfd116fd447e23783ff1a31447622d80e2a2370dbc00b510388a6114488151198d3a073c170835ca1db03cc8765117821242aa83bc0cb01a241da88ad115222e2ec40c78bb4a22f066c0c88be6a22b2fac61a81951771444e30f85ef0c35422e03781cf211543ee87d8c11036a305239cc7ff0e7144466648ffd198d43f620690fd082600ec04f510f8fde1ca2886cc1d17ea2e3c885c1550275442638d91078fde1b52882cb9d1ffa2e6a881ccad1ffa32a2880c067018a43140a050ff81be0d7287ec0951ffa10345e884271a2543ee0db81bd186943e640086dea1ef3ed43dd50f580b202b286cc46321b143ce0da8191018a027c878c6e90ffe)) (q (ReplayFast.packedGroup 6 0x30da63dc70f0e1a1fbc40087010e3204f40f18c0d89aa15dc2b5472b86be1a7419982d306aa0ce4650433386be056407682230366032c06e806506660ff461c808922f21bf438187ff0fb21b74377918f018a1cac63d803f193a0ad48ca826f181a2f02395c223187202241af80ed0196037487a82b5178209bc01d8c0c87fb088c06580dd22ba01940ac81b322f21c0c3ec872b0dfa1ffc36880ed01be03741fe8ca500f6001401f8bf3046634262e5861e994b032c06e8247237e0af2606c19101392fce667826b192d0ff60328159036645e438187d90e7a1cac04480ed01be032c06e81ed051a08dc2e582b50c3e09bc12c91ab0626074c680433386be088c35081ad06662fcc04486a1044606b4032815903662fcc8bc86fd0ffe1b4438187d90e56303412387010fde1c3c082818d07fa05dc29e8c3781ba46448aa8c9318fa074c8d38c82981b056407681b301be037403290a500f60a3400282332322172c30f8cce97e705640768223036603745f990a5051a464461d4bf384460374123915887fb06340ac80ed044606cc03283fd0fb21c0c38e9179027e078c62284d50aee3ff42b58c4309be312a1fec15901da1b5c19b86ef0d42088c0d680ed0366037c06e80d100ca1a7402083fd1ffa103484c842b0156341468482690896331414680c487fb00fc06e915519150cde032807c86671a8411181ad031a056407681370366037c06880651872022408291790dfa1c0c38087ff0fb21fbc36886ef0e1e05d40bb8333195a103421591cb19490cce04481b30cae192c29e8cb903a60be46508ae50666100406242238366037c06e80d10cae192c34e907d039607341119169066e0ff417c918b194232e462a91cf23a23264895826d04de00c401a818908220634656808d17e6471c8e291910fb22f04371809c97e705648e7918b03c2459438e91890fb22fcc3719127013a2f021fed169039a41f406f80dd01a2461c60688d307fa1144226845320ea187c30d85e31a263444243840c91a71a8432586550116021c0468c57178633248888ffd2132137c2818593199615f446943fd981a461c19b9169039a072c83e81b300ca30dc6618c5701da05648d680c50dda0ff43f7800321a946b68c38c5701be0374350864b0d3a1954667861f0c3618bc2f185931996140c663857d09be0cfc58743fda2d2461c62b815901da303419b81b30196037406880650d3a1ba437687ff0fde1b7438b870102760ff407f835f0312063415a91d704de027261bd169039641f40d980d100ca1a748e091ad186e056462f91d517d60a3c01d8109018a0624374818d0ffe1b7404e826f04e6474c62851ada3820cdc8b481cb036601948d68003225204ec14790caa35b4704606833722d2072c0d980df01ba035c06880650d3a46b40c48031006603fc208813b0e061f643778767018a0a3c11f8cf71a02172c2f190dd19e946b60c68c0d22d205a48a881cd039641f40d980df01ba0194350864b0d3a19548d691c123ae0314147825718be340430f861b0c5e178c2c98cfb0a0633d48ecc57d09be2c3a8ebc33722d206cc03286e90dda1ffc3f787170e0204ec09f810123aa15740f151d59772449c5f551c181be03748e051ad831a461c0b491510366019404b80e722fa09bc1288273018a1ba43ff8717235a474e0f8916b042930368c3833722d207340e581b30196037406880650d3a33fc6398ccd01da0564045828f23a6031437486ed0ffe1fbc36e87170e020ff409d835f01fe000c0808189181a0ad40c6912704de02745ee51d3839a037c06e91b91a3a3ff468a844b1a4618ac69651b981be03742278d151a5a440e2f1861e866f0cdc0e68223197244f46964337a2d2088c0e581b301be037406880650d3a46e48c58ca118aa056488191cf23a23264895826d04de00c401a818908220634656808d066e200436f809d23222f0219bc6eb0e32031419b81e0a3a3088c8e7910322d231540ac81cb1942462c0d9806501160a3c83d51cf807600f45e0912717e5473603291cb808201f28dcc0df01ba46e4226845320ea470e30f861b0bc618bc68951b9839646e489e8d00a373461c8dc913d199d46e68dc87650fde1bb40d980df01ba0194045828f018a470607680ef18d618ac63b51b9a372461c1699169039606cc06f80dd01ae0344032869d047a00c401a8189082206346338cf7199203b40ac808b051e031437487ff0e2e0ce40f051b985a646e48b4506b85a6037406b906aa373037406b80650486172c86e913d0bba345a8d9c5cb047d46c62be8476a35f0d7c15e5169a0fa088c60d8c33227b037c06e90df8bb6187a111c1cd039641f40d980df01ba0194111913d182a308c61780ed052246c48d980c50dda1fbc39490df048e30641358c1d03da08dc2e5861f1865437e06e80d10d3a41fc11790df1839434606e80d10d3a41fc11790df18ad429603290d10f5a1cb41178011000a429289ec223039a06cc06e80d100ca1a7489e91af052246e48b48c7302b243443d6872d20fe08bc86f8ccca1a3019436c870521a146e689e91af0522088c0d980dd00ca03b40738bb9224e46445f58c5702aa040483f90a7027545a689e91af0522088c0d980df01ba01948b487d90dde1cac1178235001a172c062861f20e945a611191b9238a037c06e9168a373) (q (ReplayFast.packedGroup 6 0x1d3437588010e7605bc5f391e3179e001401f917f18fa2ef423a8258979f477c1118333230e42f48e781b300ca463c8e980c50dd21ffc36886a117ca164c0e88bcf032630545f5815500f92f3e8ef8be50aee0ccc8c38223217a463c8e991cf0366019406286eb10021cec0b786ef0fb21d345f391e3031a1ba43ff877b019603445e7819318d62ee4057841308e12f961999187044642f48c791d3239e06cc03280c50dd6200439d816f0dda1fbc37787d90e9a2f9c8f1816d031a1c048f081d10ad6135460c8be5182a2fac628c15502792f960c791e517c930661118333230e42f40d98c1923ca2ee462b907718a1306660e8bb3183241de83b81eb22b1479603281590279478e0c88c5718a207ac1398258a3c3463c111816f031a0cbc0ea91e1031e0644607810702562f3e1999187231e474c8e78223217a06cc06580dd01ae017c02b8bc3236a2f3a8f0d18f18ed2f9e0c68333230e474c11181b30196037406b81f121ea08fc11e911505a601741a1835f17ce0af28efc333230e463c667918f23aa088c1999187217a473c0d9806523a6031437588010e760c4c8f0825904de477a8f0d18f23aa0c4c1118333230e42f48e781b300ca474c06286ef0fb21d3406580dd01ae079c8c391d3047a0b4c31a91af0685477e06580dd236d47761118333230e42f48e781b300ca463c8e980c50dde1f643a686ed0fde1d9406580dd01ae0ee42e591db84860ad4169835f068546d603280c50dde1f643a686ed0fde1d9437588010e760dac1dc85cb047e090c0f382d304b246d41a151d7803e08fa8eac2231899474e1478ccea3a30b4c11e51cfa31e0ecc1999187044606cc0328453089646ac6268ccf19da34b469290991a0207445f0831318ee30cc0c886d582b21b528e5c41119913f5e2be8fd6a38f441c3bf51c5851e0c4c009801502f6100c12e51bf9ffa34728ddc4df220143563f790d4a2cb05648b251ad82b245e28d5cd17089e34828d3c6e90189465684c8cf6a31f44f4199472d86262c42199d18b0666073c3969189997a0a44680472da1a20ccc0e7872d044606cc06e80d100ca1a7465e8c4d18ee340469690750112031437487ff0da24624667826d03e6325c12391a6a313088c62680890366019483a80c50dd6200439d870d01be032c068831303da0964137907902ea05e400980030a7a34847fe840d1a2e104c8798be1213242fc69250d7a1ae34728b4c6e90ffe1b4403f50d181da31da652d08904611d2e06e80d10d3a079c0f6826d18391cb60e883338666037c06e911318650cce0d980dd00ca0ccc652918922d20a4416a918f232a1cb407390d117721ca48c887ef18ae1d2c3c0472d83660b54148918f232a0194868872d0e521eb43f786d90e960d0c18991bb234f00fc03f5195844630d28c7c223186a091c16a82910366037c06e8065237607b418983430e961fbc39482371a1231da8b4c33322d2317a8c5c0df01ba444a8b4c33322d1316e1b28c5aa2d3032c06e8c5b06ca45a28c4c35f0666032c06e9169a3920af23f3c8030fce18fa4efc33513bd456e0f6831322b309bc12c51318c6a0af2652c33318a9320e19c8ac6986f0ce48e343338666037c06e872ba22633b2040c065010111d6137907687fb0194123803f00f50cce199815901da088c0d9806508ea0ff4620810522f2459437e818d03221ffc5e586d100fa43d401f8c8287fb06cc23a872b0666056407680dd01a2019434e8291214a091c1fe8269186e04148bc91650e0206340c887ef0e960d0c1898bc321ea31f261bc22301ba032c8ad82b887fb1cac23a83330446037c06e8c3707fa0abc30d8c4c986f06cc0ac80ed0522429412380df01ba01948bc87010fde0ff43a582af0686186c1898bf28e5711d409b822303aa0ccc0ac81b301ba019461c8ca122f21cac3808bc10fde1d2c8c88c99051e1e06189834288eb04dc11181d5066611d461c8ca103261cac5e082231872056407681b301ba019436a831323223262395c22318720224199815901da06cc06e80d100ca1a740c881e10daa1c7418987d919321b8c134826f0076027236ac105011231ec0ba4475826e088c0ea815901da06cc03286a105aa3104082872b031a06ac0d681e100ae1c6c38e87ef0fb21b543808781027a13542b5857700fa032c06e80d1007e01046418cf1050202c415c8413086210ac3108cfb08ea33da395c2d519490cce34e835f06660b4c1aa872b05aa30dc652d131194a456401d803f179643d4641515da10602028acc22318820414044813703aa056407681b301be034403286a100fa1b443ff86b30dfa005c09e836909aa10442b58cf70b2e0db41b78cf1079e33d2652c22318820414044813703aa056407681b301be03440328ca500fa1b443ff86b30dfa005c09e836909aa10442b58cf70aee4562652c0cb01a200e401d80411796329467851598446310404480ed0366019403e86d10daa1ffc3f786b30e36005c0f1836d22b233c2898c0dd01a21a740f381ed2261456606580d1031e06445fd8bcb00ae329621880ae986f056407681b3031a32940f1871b0fde1b5461b4ca584461a74169835505aa3104082813703aa05640d980650aee15ac26a813d0dfa1ffc3688c378d42088c0d6818d0d3a0b4c1aa82d5188204dc0ea855702b203b4032807d007e) (ReplayFast.packedGroup 6 0x1a8434f80b3012a11842068411005241aa059c173051e2f9c29e81c102e202240328c7b1a320414077844d018a1ba437586ed0ffe20043f7877b0e1a1cec3b2872902ea02cc30d861f0c42172c6528d11220632b416a81ed046d02ce68c844d01de035406d80cf08ca344423a80b304b105ce29e81c1011205cc12a809508c200a42084be7a2422f9a837c09522d210325f3c06f02e2088c350869f04aa0a3c5f3809508c21034208906b81c60dcc07a844497cf14f40e0808900ca3464077844d018a1ba437687ff0fde1dec3b28be70c36187c31085cb194a17646884ca5889a03bc03284770ab20ef25f3c0890a7a346407781c100ca113406286ed0fde1d9437588010e761c3437487ff0ef601bc11180d5019e1194688847504b202cc0ba80ff00260edc36fc4d5029511d603281e7002a07b41dc91b3195902ce0c686a10d3e09bc23a80ad0166016c21d44759a3211345ea809b0ab611c212ac53d038202240b9919520de44420b9cd19089a2f9a0b8c17102de05cc12a86df194a0a9423a8cfe994b30bc111869d08ea33fc1ae835905a60d7c8b28c728dbf0a6436f4bbd8052038a36fd1b90dbe14f412a817302de088c34e8c7b19ee0a941ae835905a60d7c8b28c668dbf14f434e8313177a009c011802901b2036c13691ca84ab05cc0b8825508ea33fc152911919d111d6044869d062633340499157053e46541368cb91a3a079c0f982911926091c01f84752242348a23ac06501de112465280c50b961bac30f880108ca1adc88d8d1484ab1a740378bbd04aa2f3c152822306b214f4645809508c2038c159861a84ab01bc5de853d02e605bc0b8808900ca114c83590bf08d6116c891847519ee039c01d8095081a10442098369013e1b8436f87ef10021aec375801704aa031285fc53d00de2ef4350869f19160254230840d0822104c1b48373088a025c8df828b054a42fc23a51bf8a7a322c8dcc4612225322e67b82a5191541ae037822320d6116c8ac8cc91986025420682a50c3645a624780e2a0d701bc11186a10d3e45a404a8461081a46542088cc306e60a948358444a2d3332467b829d1917446466e4bbd8a7a05c4044869d062645a45de809322ae0a7c13681e703e646546888c8b08ae18aa8cac69d231f024c14f826d006a11842084c8b80ca344468c8cad19161194077844d0522091c30f85cb194945a6189817120dd2f9e032869d199234640499157053e03bc5f3506f88a614f4044806520de11ac22d91591992315c1fd8095081a03b401d841321e60a2c199861aa2b3116c14f862aa0df114c29e808904461a8434f869d17d60254230840d0822104c01a836906e6111404b906f217e0fec14f826ca17f022407790bea0df0a2c835c0f501c52fae032869d18ce3324076809322ae0a7c5f3c26d195a07cc1488c8b16270314123803f22d12c1669684df18651b565f090991a4911d667f8cfb179614f48ca43fb999a2f0c665853d21323322199c62f1995088e8e083330446037c06e847507f6310c88191d487f706cc5f381d303a2463c1fd86d522b10fee8c78be703a2074c5f5847504460ccc8c390bd0366019434e91b9237e30cc680810506262c4c0bd870f18ee41cc3f7819102b211241fd86bb0e022f848bc8d25160a41bc83551bfa372463c06e80df066611d45f381d322fe2fac1119187217a06cc0658065018a1bac400870d0e7630628dcd18f22b30ccc5ffd187199d2f9e1998bff17ce037406f847519da45fa5ffcbe7066611d45ff8beb0446461c85e81b300ca03146769158a36b0194003807ca2b31bac400873b0e1a42f40d9915902f2333c1898d00a2b306cc0658ccf183331dc6809079062609bc0bd801104b12f9e199847517fe088c8c390bd0366037c06e806517ce30643c181cf0ea245fc63ec6f3018931ee617853d184d2fae23a83330366037c06e8beb03a6074463e918118f6440c36acd01062630cc63b80650da931ee0e881d308ea088c1999187217a06cc0328c65184a4564082815918f546068c38cc72206333a8bfd17f051e33d48818d00a2ff461c6618cc72206474a8accc25198e33d40829180a0ef474c6804c7da31e064c63b4beb84462fac0ea8ced18330ccc11181d50d7a11d406f80dd220633625f5c33308ea2ffc8c38bea97ff037c06e8bff20ea34548dc91be97ff186c881862f1a2a11346894beb977a073c5e7828f044642f40d98065018a1ba43ff877b17ce34b429e907297cf11d419980df01ba186c88186210c5e345463291b11a252f3e67a8cff1ffa14f467b4bbda22214f46664475a31e33b423a918f1a0111d623a918f23a911d61999187231e333c23a82230666461c85e91cf036601948c791d3018a1bac400873b0e1a0c4c5e7817488eb088c1999187217a473c0d98065231e474c06286eb10021cec38680cb01ba035c068818d08ea2ef488a8be5062646d40bd8011020609645ff826f00b602b25f2cc57031e2fd25dec47504460ccc8c390bd239e06cc032918f23a6031437588010e761c345de831302f62f3e009801104b209bc8ee4bbd831a477c1118333230e42f48e781b300ca463c8e980c50dd21ffc3bd86d1019603446658c5703222f0c87a8057015e31f4209803f08e2076403e4475831a088c1999187217a473c0d98065231e474c06286ef0fb2)))) (q (q (ReplayFast.packedGroup 6 0xc4c5f251cf837e02cc044801306de05ec1898beaa1bf0a8486f8ceca3971c5c0f251c1818a431409e51bf818a1ba437687ff0fde1b443b2807d000e0eda8dcc485081946ce1b4836f224634628c8c1690d3a06d487d8c5f05da0d7212dc52b0b2d02ce059825b22d31d3c23a5123812a1042059c25b01661d86233847484b7096c0768761224545660389190a2471d3c63b4cb598ae05c45dc4be797b205c466548af999e05c45f0476184b603bc60680b284b7096c3b080b308be1d3c1fb90728ec31d84059825b089622bc22f874e915f0254059845f044615c420684851a491d86059822304b6117c2b8857509aa025420883690ec20a3c0df808900ca031437687ef0eca1c045f388af196a43f604a841106e600a4206869f052a2ef407180f51fc122be12d80950166117c20883731ffa088c2b8840d08260da42ba84d50ec20a3c04481bf00ca031437487ff0ef61bb43f7876517ce341402086eb10021adc36e857703da005c0b6847121f9096e12d88af2245440e1519102a247111c3a78d20915f02cc3b0825b22b2088c223857106261a7422483f908022c1c45788b1224645a4692848d23230a540715169854645a2891c69d0446111c19786570c961d3c8d59123197a436416a82f915a145a630d861f0916176468951598766113c22591ab228a3462890d10903c9096e12d8761051e02240df8065018a1bb43f787010166446c8ab88032241455e111911b0aea13540328d172246139c082813d02ba34a2890c0b30446446c2ba84d50ec20a3c04481bf00ca031437687ef0e020c4c65a8ca522460a6489051239a2e43646194ca5837e02246525121a2360cbc11186570c961a748898d1700e6436485f82f918660b5444b511b88c6119c68b50ef86560962401c2a321bd1f463e8880310121aaa12dc761051e02240df8065018a1ba43ff877b0166088c88d829504b63484233861b224215c43108d1915cb15dc23b425b80e21d841478089037e019406286ed0fde1d9437588010e761c3437487ff0ef60c4c05982230d3a47148778d0b15ca0edc2e5841307fe105c26a91d71162096c2ba826f019e119c0588be0a23702cc88d8d011a41446e3b0828f011206fc03280c50dda1fbc3b286eb10021cec38686e90ffe1dec18980b3238a43bc111806515ca0edc1ff84d504ba15d40f68467197943be111806521de303622c84671a492b9603283b7181a11c23b0c1bf0166022434e8ae5012a117c20880350ec2459c04a845f044615c420683f72222112c2428cca8ec3117c04a8411006a1a748b3876097cf01941db47618446117c2b88577012a10441b4840d08260fdc032911122361d843b287ff0fde1dec3768471018a332c1458be723a5446e111806521dd32d61118065195243642318c1b0aea041426a84e7027a057465a511989ce165a877c57509aa0eda85fc6a108c615d42b880e309ce03f42cb506f88b215d2572c0b31a020cbc11186570c961a746678d210126455c65e906f2356100486c82f918662b9408282d518ee2b440b79164a0df333c0499157065e4624835c1bf011201940628fdd8dda1fbc3948ccf0126455c65e832f2312088c032869d17e60a4c12381e904da08bc013803105a60b540a48c329fb30b548524d159a2a3444663844922b2344a68ac44f089633248ac8d189a03119c3a74ca5820a0b54880417185264642059c0b302e234b236ac48901c50fee06782bc82e302cc0b883fb012a0384208836905163ff483a81c10112019465286d50189329637687ef0eca41d40328d170abe0eda1fdc0b307f611d25dec09517790fee059817107f607040448ca50dab039c07786d4994b0a3c83a8065018a1ba437687ff0fde1dec3b28ffd1a2e025483a8223194a34945dec45501fa2ef42084ca580ca02542af855b076e11c41b48413081d0fee05983fb08eb33b468043fb87f60a4c0598cce87f705c405983fb17fe11d21fdc09504461a7407280e701de0fec136802701c611548c88bd888eb02cc197918902e241d40e0808900ca031437487ff0dba11d264bc03b014111d604a808904461a74667826904da09bc01a81f3081e325c2098fdd007e02845f041718a7a3484059c223016605c404a8ffd08c210342088d1508260da423a8d2305322f9e04a8461082200a4837861a88eb0a6422580ef0c36187c31085cb08e63f6464541718532448414c80b31a4605c45f38ccd08ea324e0da8c7288eb187c2e580b31a3a088c34e8ca519fe0d7423a8c931a171124032836f0771329630f85cb089203bc0448065051e031437586ed10021fbc386873b0eca47146458c938bb23452645c06507712f9e30d82230d3a024c134826d004e2c4e15880e282e302cc68e8d2302e233fc34e822306b202cc1b28ce888eb0b4c68e844901de022403287650ece1fbc3ec86ed0e0603141468cb905da31cc8d68c7a82e302cc2328d1506de033c06a844901de05c40448065037e11d4666828f018a1ba437586ed0ffe20043f7877b0e761d941dc85cb0c2e1884239841307fe105420b825b1a162f7413790ee88eb019434e915704da32e40f982911626324a059c299016509563bd847281674484059911282e7407c1b29070816705c4059853d0d42192c34e865508ca11846888c8b0a0631ec26f855b0b262c3a059d1210446) (q (ReplayFast.packedGroup 6 0x11d437687ef0eca1bac400870d0166022411180651a5a15d426a8bea96a7200c36f472d8dbe461c044806516a641dc06284750aae1cb245fc417117d2d4e36f829522261cae36f872b0d7a2d4c676846519b12dae89281e496a71cac676872b0dbe1af42338ce90caa1cac36f8223052a1a741ae82ed0c960ecc233850308d61a842c9832f2322461c059808900ca2d4c5e080c520fe095c5b5855d16ad41fe34e8b110aba2c325e0c4610e561b7c11182950d3a0d74176832f2322019437687ef0e022f046338c2702b2041426f813c97831bb43f787650dd620043b7872b0dbe088c14a869d06ba0bb41ac80cf01aa01c4059808900ca0dbc68583b7080a172c26f8413082e185c8eb8bb3055e02c25a9c6550c960ecc281846b0d42164c62b8c1d0afa137c5a9472ba0fe1cac0df8bc708c633d2395c72b08ea1b7c8c3872b20ee022403280c5178241fe395907f21df06fc23a507f8e5611d436f91870e5641dc0448065018a1bbc3ec874d0dda1fbc3b286eb10021cec38680cf052a01c40598fdd062605ec0098011191609642e5826f23b51cae36f918701660224032846708ca2f1c3958cf5198e3386189828f018a1bac400870d0e76334e0bc817b002243ba5e3c1bf038233fa395c08900ca1cac0628bc719c20a3c6694ce18dbe461c5e38cc099bb11ac350857d0b263372395cbc708c2119c36f82950dd21cac3ff85cb0ef6185c310847719d21184669855d23c52f1e23084670dbe461c0448065178e33840628c5f051e315a670cbc70dbe0a54038872b0b96090c1718c5f18e6305426f91e2978f11ac36f91870166022403286a10b262f1c0628cdd0afa33fc1478ccc99bb1a745888b6b04ae0cfc6614bc78dbe0a5403880650dd21bb43ff87ef0ef61c0439585cb0c2e090c31082d305c646c48d68c2e8e571bb43f787650dd620043868d0b1916473c67b46df8dbe2f1c223872a996318ac6704bc7978e1b7c395c2970e55316e11182970d3a316c1ac4bc7978e33b436f4bc784461b7c14b869d06b20d9422d8ce10dbe119c64984650d3a0a5c111835906ca2f1c66c4c938382324a5e3c6df0d3a0a5c111835906ca327423386df0d3a0a5c111835906ca2f1c6744c37851a41fa5e3c6df08c21a7414b822306b20d940448c37051a477c66e836f1a161a7414b822306b20d9405980890ec620043b78405082e33040b88bc6986f088c14b869d06ba0b4c03280c50dd21bb43ff87ef0ef61d943948c371916005411b4c37852e1d862e58617239218848d846df8dbe1d8467d8c3708ea18ae14c862a986f1b7c3b08cfb08b611d23b0c6df0166088c32b864b037e1d842238cb10aea15c43a7857722d2446486c84e705f230dc03a91571a521bf48a08c770ffe472a88cc447044615c48d591191a2545a622382230ae20ecc8d58d25223302548dc4cb1a352111c3a747618ec21d3c658506b81fa32223b0c761196346246584d059a2e115c6924cb1997a06fc0448065018a1bac400873b0e1a02cc7ee831303da1dae87781788ec303840df86df01120194230845b08ca34646588d1306de0a4406286ed0fde1d948ef83b88dbf1b7c3b5876122d12f46400876e8dbf1b7c223844b08921d3c83946df8ed611ac11186a10dbe15d42b8874f231244645e84c8981260a4c0714bd1844615d426a874f011206fc03280c50dda1fbc3b28bd11a2d103604a840c97a301948ea46df8ed6119c8c48cbd011206fc03280c50dd620043b7873b0e1a1ba43ff86d108ce118c22f80db01661b7c6888d051912101236fc089037e019406286ed0fde1d9437588010e1a02cc111906b062605ec07f8013020a0edc36f8c328ed71dac5e890d7238a45a286bc44d0892435a8e2cbd10e9e462404481bf00ca1cb4062515b8d3a024c589826897a31dac5e88cf508ca11d25e8c4470ed602cc0448065037e2f448c480c517832f0437588010ede1c340df8447019e0354059808920e63f7420283130826105420b81791a1e2f840c6805b015d2f0637588010e1a06fc059808917812f460df844701c20354044869d08c211946888ca90522031437486eb0ffe200436e870d0e761dbc6828405000e4714663817104d22f4413780a09a0b0a4406780d50112104c20a84171a0a2f440b8805b198e456c0584c89837e02240328007238a01fc663824704d632223b5c76b0e9e11d43b5874f2312112c0448065037e03143a7872d88d61a842c980b30d3a34b463b8fdd0afa1cb28eac3b706d20dbc8918d208ed71dac67f8ca1038211d4070844b01660224032846119ee0dbc8af91df1a15457e3b1876510021fbc3b786ed080a031420b828d179605c4661476b8896022403281bf0ed6462406286eb10021c348af84d5160a036c059822323a9457e37687ef0eca1bac400870d037e112c059808900ca2fae1db8bc1802605ec1898fdc8ed706fc07080db01aa112c044822300ca1a743b584d523c2031414782911972326426f826d183600c40a5476b88c206fc07080d508960224032869d23c60314147829117d632641b7817104d20edc5e0826f0ed6105c8af8c96a3c7019437586ed10021fbc3868765239e0eda8f0c46101c2112c37586ed10021fbc3868765239e322c8efc5cb2349477606d91d582962f960df80e101aa022434e803101fe041c136817b02ee) (ReplayFast.packedGroup 6 0x88c032869d01de27bc88d872d17ea461c8e9825520fa062c01880ff021208fc1e383f71ffa44446128c0301160554062914f0dda0b4c86a43c788d60f1c2344bf580f227bc88d872d00fa4624077844701c2035411180650d3a095483e818b006203fc084826d16ae0fdc7fe911119523094601808b05aa05548614b57888e01945fa844701c20354032807516ae326460e808d05aa0314862910c93df038406d80d500fa088c34e825520fa062c018810904da474c5fd823f0b9627bc22f8c5101de111c07080d500ca0ccc5ab8c27180a022c01e815520f527be03e89ef04a92fee34e80e101aa088c0c5803104da042407f907d17f631460e18c3297f7474c077844700ca333c5fac08b018a1bb43f7870117d732f40328c33181e0b5488549ef87661a7407080d50446062c018826d23a600cc077846b088e01e4032872d08d2103c2098d2d199e022c06286e90ffe1dec23887658afa31da12ac079189901f603c82230d421a7414c91450e56095462080912172062c01281090eca01e489b8c410d3a0244111818b02122fec0aa912900ca111c230846708ca33dc67f8cf506de01f212ac29904aa444a19fc6a10d3e02440478095176a110445f8c4484ab09548a2872b00f2088c325869d0caa0354223846108ce119439689ef17d6311c6698d1920fa062c0468c290a0603fc26f8b0d067e2fd24f7c07908ce1cb4232844701b603548a2872b0532088c032869d13de310c045828f20fa062c0628c2501fe04243768c030fde0554380813b196a0b546544beb80f2119c396846508c2111c06a8255228a1cac14c82230c961a7432a8beb16ae311468e808b051e41f40c58c270a0603fc26f8b0d17eb0cf48804beb97d6461c03c84670e5a111c06d80d5228a1cac14c822300ca1a74658907d031600c407f8109047e172c68583330ece0a3c3ec8ccd183a2fd438184df18a132c65f5918700f2119c3968447228a1cac14c8c3b051e32c25f5c07908ce1cb4230844701aa4514395829904461a7466c8cad16ae311468e829101162faa66cc07908ce1cb422380d50532088c34e8cd9031600c41368ce1051e34161488c9899c3451439582991961336603c84670e5a111c8a2872b053230e41488cb1a3be0cca12ad1450e560a6403c82230d421a7412a8c41012242e40c5802502121d9403c913718821a740488223031604245fd815522524544032844708c2119c2328cf719fe32c467a4c09812242e40c5802502121d9666c80e284ab451439582550e9d1cae07680ef18d5095603c84670e5a1194230844701b60354395828f0116451414c822300ca1a7406286ed0fde1c043b28cb504aa311c669907d031630a407f810909be31446044cb580f2088c032869d188641f40c58c25006203fc0848c0302aa04ec169914e84ab01e411180650d3a09546228d1d20fa062c61380ff0212137c6288c048ecb1cac045828f00f2119c396844700ca031437588010d6e119423080d5228a0a646708cb50eca3462670c08b00f2454411180650d3a310c6548d11031607b420180ff0212005c01e8c02996b01e4233872d08c2111c06a82230d3a09546228d1d195a2fae83e818b184e03fc5f3c2d523751cae8a2829900f2088c350869d17ce2fac8c38ccb18761cac04890b90316042465a915919b303d40d84cb580f230ec83e8c1d0d3a0244111818b02122fd40aa803d22a20194230846708ca2d5c66689ef1963100c03ec4df00fa0edc62dd0c10da12fae3a78be7053201e406a846108ce11945f589ef16ae1cb4148876497cf039c0778be68ecb0234223829900f2019406286ed0fde1d9412a8c4719a6477c83e90dd185127be03c82230d3a310c4f78cc697d701e4111869d187227bc64c4b5780f2088c34e8c45199227be86d818a84ab01e48a883ff04a91cb60e181c7185e41f46254255811a019419980c50b961ba430b87ff0c420952199c065011a1b14685407980f20ccc059c0ed18b501e639684750d3a02cc03c833301ce03b465a472da28a0ccc07780e701661a7467d8be700f30c4c4f7833301661a7403c89308dbf0c4c16a8ac88c571f9c3e4433384461b7c03882950666111c395862b2302470c23a90750166088c34e8d2d0626446445690be8c571cac22382950766113c229872d177a18ac8d5472d9a46346487e85708e57111c225844921ae41cc2b8910321fa3442199c6df052a088c39683330e561b7c14a918700e202cc11186bd238611d4667869d19b11af6682845b08ca344a199c72b0dbe0ccc35e8b57196233b25abc3330dbe088c14a869d06ba0bb4169872b230e02cc67683b301121a84325865508ce116c66985930a06332c614907f020a137c5ab825722010cce39586df052a461c0448beb066611d404480650dbe461c14a872b17d60ccc83b80c500e202cc111869d1fba336618988ad01c603f4692433380ca186c30f862b0666172c67d91b3051e439a669c46708b6348a5f5c72b0dbe461c059806517d641dc23a808900ca031437588010e761c340598fdd0626334a5f5c08908b633ec6708cca8e571b7c14a82230e561cb60df91908e571cac36f90df0e592f062ba857116a714ac27f472d8e561b7c14a808900ca2d4c8bf80c50dda1fbc380872d1006455c6964b538e561b7c8c3808900ca1cb45a99077018a))) (q (ReplayFast.packedGroup 6 0x100429e8c330806041465e8d2d223607b42ba84d5194a050438187010fb21fbc35f873d0e1e005c12c817500720264137818d015a2f8212ec22308ea088c69082550446313432b864b00fa0be412e870d08b21b7a386c64b0caa2f0236fc3130d3a1b7c37e8ac88dbf0c4c0ee86df0dfb32f416a8c328dbf1a8434f869d15a20cfe1ff8ac507d610ea12ec6bd0dbd095666782238cae192c03e82f900f21a8434f8299228a088c10f8c41188a2dfc61c8c3b1822311c03680f905aa095423280e3011e097419f42559872304416a864b0d3a19546808c430a06312c26f8309158d088e14c807d04aa088c03983b308ca187c37e83c90ae91bf68a282990cae192c17c86a10d3e1b7c07c80e3011e110437e8cf7179e33ec45f8bca8dfb1a741898897115a22c44558c7b07fe0b546564223a28a195c32582f902e642f432a90e10e9e34042238503044633dc6508cf519fe308c67d836f09be14f457689fb04560efc374915e844734043a79145062619543258503088e438435085930e1a31ec37e8105195a344468e822317cd1c3634e8ac920fe32e416a8c2e8dfb111c34e853d18f632e46398cd3020a0b540788acb018a1bac37688010fde1c34380817503b204ea36fc6570c960be403c869d17162dec5cb8fd10dbd09568a282990cae192c17c80790d421a7c5c78cc31992326460e806d01f20b5412a846501c6023c452889f04bb11041ff889884ab307432586551a02331c2818ccd09be14f4576407d84aa01f4626825d0df911a669686a108d11bf60ee84751a421a8435e85710aea13a437dc3f10b2d1af63508d2d0a7a0fc4234c5930df6349212ec07d1a4201f485e825503ba11a486c845902e611d48708447019e0c4c692825d18ee03c406286eb10021c3439d8c1902f1097618990e1088e033c0378cbd18ee07b407880c50dd62004386873b04b2097413783ff20f205d4001810321e6303c5f08057215911a623483b308ae348435085931a5a14f435e84750df71a741898765162111a61f8846883bb01e45d6407da28a05cc0ee8c47186a03c403e874e83bb1d3c8a2825502e642f4223846708ca01f4374822303ba31cc0788cd2844734640788c6683bb0c4c87086a10b261a7429e8223162220042ae8763126207748a38c648dd333ec0788c5e84471cec386853d0626088c3b5456580f22e0c0788ba084ab333c037874f199245146658449193201a403c8b8f02e642f4233846504aa03140758bc304af013c85642559992331c1b78c3b199a14f42248079171e42f437588010ede101420a8417198a2f0c02a90ac82e705cc147828d194105ce6828cc280fb11948708467088e451485e80c50dd21bac37686ef0ffe20043f787d90ef61c34394874d00fa05cc06782518532464a111c01103da05ec656853d197105ce23380cf00de01e40b982d3044609445bf4223819e01bc03c8223172e0946041801d0291088e067806f00f2052400e8be501063f420b9c35f08ca43842338447228a088c3c08c39188e05cc625422388ca43842338447228a328467d8cff02e70a640f68761046d01f637787d90f561bac400870d088e330c6648c3b1996333462b853d0afa159426a91dc80f32d4c03e89ef04461a74150835d05a60d641af872b00f2119c67640b38fb21bea03cc69d0122088c0c580ff2172063483e8079016645940e28c72816730540dd8c2e80f301f403c89ef0dfa33b203cc07d016601f44f782230d3a0a841ae82ed230e200c34e81730122088c0c580ff2172063403e911706ba0b4c1ac835f00f24544350872b18922d5c0d8825704a233b44988907228a119c05582af0b2624ac49a911f126505ce34e807d04460d6403c915104aa30ec12b8251228a2ef430d8173055e216a5decc47186a3044350864b0d3a195423384651896140c2c991d91885200e4f78b530d3a0244111818b01fe00c485c818d00fa0a841ae82ed05a60d641af918700e201943958c4916ae033c223808b217603144018c1496a701f44f782230d3a0a841ae82df00f230fa582d07d22e644b41b282f493df01f403c82230cae192c34e829706b20d741b2913505e9200e03286ed0fde1c048e8813a8dfb118440144118922165a1e3c5db047d01f603e847500fa088c1e38411052a1cac12a4411882201f48c483c704461a7412a809120fa42e40c5872b031a03fc08489ef044615d46198c0f1a2e070c01e815509ce2fac69486fd0ffe1bd409184b307a2343a4f7c29300f21cb434e80910446062c08480ff20fa01946678d2d17d6022c83a87030fb21bbc86880c488230f1c11184110aea15c41d9807d0c96195412a907d16a5104603e83c700f2088c4f78095082200cc82b8c4c93df01f41d99189078e088c8d582550e560a4c667808b0d3a0244111818b01fe41f403c872d18662c1465e82d521a24402395c6a10d3a30221e3c07d00f20f1c606872d13de461c8e986bd01c2036c03e918704aa41f434e80d50446062c01880ff2172063460684470766453c1698bf5177a1cac6918c291996137c045910097eb033c07084690c6a0af41af8c3322ca31da5abcc1d22ca315a4f7c3c7181a01f41e380e1044627bc5de8d2493df01e4396807d2312038406a82230d3a095483e818b006203fc084826d21a22d5a1e3c44701c2036c06a807d00f2) (q (ReplayFast.packedGroup 6 0xc6a266c665099905260378148829f01bc0a7415180de0542057c08f015d02b604780ac829b01bc0a6414b80de052a2e4c6630b91134e33284d2899f199426744cb8cca132a268c66509a11a6e330869a863b1a7418e43198d3a0c623b9c0911f6506160488184830702440c1418981220622041c3f701051d36049874c8edf01e4882424580e209123b5c07917511d9603c8ba48ec301e45d0474f80f22e723a5c07917351cee03c8b868e1b01e45c146fd80f22dea379c07916ed1bb638d81e08dd305940f146b580de42a2200c04f00de42b21e5c6110875095e0df806905aa45e2111c057025505c603983ca810701f432b864b160a01f40418ced00fa0a5c34e918b06b903162ae8a1e810701f40b890710dda03e4041809304461d32041c6ed00fa05c483880c501061a840d680f9219e44544c840c580fa41c412b408380fa020c6808cec81071a8403e81ad0dda03e40b890710d3e020c61a8c4b189a2ed48a28441188e164c2be84170dfa269a041c6a100fa06b437680f90d3a0a5c325865702e20bd40e7835920e2020c062840118e5031635081ad01f20314200c53d0dfa210a062c0d5199a34b42008bdc810701f464986ed01f2192c32b817105ea073c8388297011a038c223808318aa31cc62b8bb900d20a3429e86b5228a11943748c6b18ca031420b836f0de61014377c7510ee5020e03e86ed0c96195c0b882f5039e41c4041807d02e241c437680f90d4206b434f869d1982433c88a899f04a61bbc4bc4083852e03e40718447011a14f41ff8cb9199a2f74034828d01d243cc01c80828ddb05c439444018c360644157883f106d09ae243843a82e30b4c376807d0d3a0a5c1b2835903a6032c06b80d1227e43ec046840104d605c4843874d04de007c041807916fe2e0c7e88b8716e60414022819101d202740bb86dd0e171ffc38544018d3a01f414b836506b2032c89f90fb01a2100415a80d721261a7c377c6bd0511100603c8b8b171e0a3420046ed80fa1a7414b836506b2074c06f913f21f61bbc60d8c150e9630bc22886ed00fa44fc34e829706ca0d640e98c1118f630543508171035a2ecc0c889a30642267a376c08d183a30cc14691450c3e30a42e580f1211208da0c5c10102a604ea03ec6ed00fa062c03c8b970e7601c4800418b8dda01c403e818b01f21c32396c0330761062e376807d00f22e740c58bac88d302440e68098831701e45c181b9011a0a548c3807101221a74396914508d2172c30f823f01be00c40c5474d8d3a459a394c07917251bb603e86ed00f21ca45cb473b80a20244350869d22991bb603e86ed0e5303e4036870d81221a8434e808321260074028914a8ddf019c0348c1a8ddb41f4048807917162e745c18b7b052206e416a8401975a023403480790d3a0a648a28ba10aca112406286ed0fde1ca4200823703ce07b41368b8e88030a648ef407d880201f43758c4c878f01c41e346eb852a176c8d244018dd6100423a46eb880201f40ee86eb0dde426c63b46ef8c6a1c32375c07d230e42f420081dd037e41dc5ff870d0dd60f7c8d580c500d6345a375c0f9052a01c437586ef10021f6439d874d0e9e0ad4137917703ce17bc11f474f862603e40df829500e20abc2f791da8e570f2427f440180fa0a54200846722251ba63748c6b01d62ee2374c0f101d22f62234c079171e15945d08b9b051e1124035836f21cd100603e9187217a2f1c2008cf719fe14f423a8cff08a201e45cb80f918be461c03891450e5a33ec3748cf519ba01ac1b780c50dd620043b78405082a33c402a8082880301f48c3840119920c4c6908079173a03e468e8c6700e21a8434e91450b2634642be808300a2013c87591151341100603e840103ba03e414a91870d3e1af4234872b051246da395c0f9214111a66968469199d100603e9187228a1cac200472d88ca440a395c62d0e1b1af407c8295230e01c434f82b921260a22200c079171e0c4c2004703866a2b4a380c4630bc91bf686791148dbf1bbc0624255809e01b4856407d80fa09548c58c4c8d7b014c80142558d7a09541ef81dc88d314f423446bda31601f2200c6a10b2601e434e8fd117522e845c1857d1621095603e80df0e9e11d412a807d01be1d3c19fc07907e22eb212ac07d01be1d3c690807d01be1d3c8c4864b0cae095417c840102e201e4350869f0d3a2eb465e8c3323360b54568833f159110068d590e10d421a7c220869d197a30cc6928be108020b5420b83131589095603e80df0e9e0374068869d03a2077435e8255199d10060448d25115e2fcc63b841701d60114879425d81fa115c071425582e609b204cc0fd08b2038a03ec0990d3a01f4049829304da07740b9c0f904a9026634e807d01260a4c136807902e6033c04c825516fd026603e817308ca033c34e8093052609b403c809904aa2e5a12cc4df166505ce34e8093052609b4013915b0c3502660448099228a01f404982930d3a09a4137817104d6093c8708d1502e61d3c067869d01260a4c12a826c82e701e40b98b9c84ab009c111c01f010505ce03c8b8b17422e1c5b98291008a105c07590f1014101f603e809921de313204cc0991882340439640999a022f1a03ed0bd00fa088c626825504ba11d469083b30cae192c17c817303ba03e437e83130d3a225444b8ac915a2) (ReplayFast.packedGroup 6 0x126c2a050ad9f861a3a83fc06f20fd16ee2ce85baa153105c20a8ddaa1433104300509b8d921fe284bc7890fa52be62cd85a315f1303e60783b6a127378c0ae8dcaa11320442a0508785fa1a6a83fc07309f5308e2258c23077941ee01d8417013d41e629e8404a0eb01740985073837a04140ba5071852e0ad24bcc04b12f141b6049829d01c54136259851c8def12cc37b8336a06f04040828dcc8def1bdc091503580ce470280bc0610b8a086a802c061006d40062d786850cbd02d62e4860d0c1e02d27ffc1c9021e05427fcc1b7219604fa1a9c1cb062a0a741a94fe98c023f76197824f06313f463d4880f0f4e1f342ff8fb38c6e1aaa696c285057f03d405842b7857e033415b4d29868a349616483189a47154c65a4d219a0a15743c28d1d9f6a1aaa68cc46f2021345e5a985969a2b08ac7ac4d138a0e40da688c32f06cd343e2cd85b89a0b126428384b69a03173c67fc79f0f7533de24c8cf699f7141c2ae912f0b061edc4074cf78a0e44bc25b8789101533d62a486a899e3152426541358cd24122097c135003a04ba670c64b0d513376233861c99b316dc669c7b90fa5333e07b80b099971ddc20f4cc78ab6160a662c7f32075330e3c387bd0b6e18ec25a4cc18abe151a65ec4990f0e12d265cc6630d5132d605581b099631a1c2814c7398e6180a656c3a31953128c2674ca58aba14342c14c998746134a64bc7cd0c09324e25184cc99170ea42e44c7b8a0a163a63bc513207531ce3d6877498d7156c2a14c67a06a1e92632c7590ef9317e3f9869098af0e142db4c558b5a16ac01b4c5188d61602625c513096e04640d84b1385522c4a624c08d010e1072623c08d011630da621c68d18831fd43e9441d88de107261fd17518731e943fa8690986f16743024c3589361512619c01d042918ae31585ce95a70784569809c985f016c0574c29881a448c1b98fe0984f017410d4c25a1f21d8a611cc5b00fd1fde03384df0fee3fd40a04c1b8336027260cc663043530562a681b0982301041dc8c0f98b60cda606c29706ca2ea2604c04f015d301614c862f1807116c30c4bff8392043c0c14bfb8c22110a5fac0cf019a186a5f9c1c902912fae0e182d502752f9e0758047083602825f2c6d100fd2f8601f807e8bc300cc085810d02e2177e2ef85e10cbd2f762d9865e97b3153c5e7c6650d512f2e04781ae978f15443544bc184aa06a25dec55301610dee1be837b0cbd2ee6045828f21652ed62a5843a97670b5412b90a7045d22fe14288be87fb07a41fe8bad8e4e08ba565cacb04652ea607e9130974b11343b64ba180de073c0714b9d8076106c19b8b9ba2f6027a5cbc05d1ff52e4e0e88148971f00747f24b8b853218b415c46338c661aa25c3c2830d512e0e30486a896ff0d645bdc35b16ef0b2418f4b738c160a225abc34901c52d4e14b81d301312b460e98ad09667149c251904e962315fc2384b0586d60eda569d0f90e31005600a83b8933f119c4cf4ad1854a3fa2565d0e307792b268e38470958f44240f14ac58836027a50fc54f099927ee2bf81e293df03dc0d38433015d269e3b68c7d0da2465c03f8007076d268e33086a8934315ec26c81e3224a04f24cfc2a50c3925e62598122926b0dc40b8493389aa172c0b84931850e1aa2495cfef0439241e0298fe491a70dac1dc48bf886a02c2458c2a506b522be01e81b5066e1b5c38e906d05f922b62e2821686ef03dc21880b086eb0ddc1ba865e915701641438439016120fe03d90a3107d22960288fe4913f1edc2c04899826215440d6489785ee052a44ac159107d0bde34382f085df0bbc32882f68e7b1cf48de83428667113c199485b836e425a423c08b22ed201e0778470900311348d847ff8aae234a3fbc45121b91fbe043917c8fdb01747fc47eb8d3a40120c5c1b703150976039825c8fd306dc8f247e58896322a3f1c087192d1f6603c8fd08fab017410a407f80ca01fa03dc06500f505d60448174845f01a411740a1810e02820bbc08902ed05ee044817a877701ac1dd43b980d60ee204ec08701390ede03583b6877f01ac1df43bd80d60ef20bcc08902f108ce0348232846f01a411b423180d208c211ac069046905060338140827b019c09e413f80ce04fa09dc067027510160468404813f021c04f47cf80de433a3e5c7f70fd11efe3fb87ca8f271fdc3c947438fee1d0a399c7f70e651ee63fb87be8d771fbc35d479b8fde1e6a391c7ef0e451be63f786f88edb1ffc8d346b38ffe1aca3aac7ff0ed91d4e3aa87528e6f1d5439b47b78f721eda3d4c7b90f511e563dc87948f1b1ee43c647798f721de23e6c7e30fa91f1e3f187cc8eef1f8c3bb47c18fc61f02360c8070d811eb640387ce8f3f201c3e347518ea21e7a3c1c7510f051d7e3a8875e865b1eb419647258f5a1c923cec7d90f391c763ec871c8d6f200435b475990021d62390c8010e4118fe3f6863e8e8f1fac31f46c18fca18fa196c7470659005e36080168d7f1afc00b46bb8d76005a35bc6b7002d1ace3598016908701a461b483f820a019c423483780e2453a401c67f20991eae04990168f0301747ff40b5811e02d2058c08f016108f6038823c88170254205440f812a103a120c071048108fe038823e848701c4121426d812609b2132c09304c9099e049826684d3024c134431b8d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x18f42e74d018b36340468752218c9a191432986592096487e14a823e98cb106c02380eb08960dac6328b050ec643943ac877f072214542384c658836011c075850b0a1e0e4463284709697142c287851116951b16044806b09ae07043628b04a43b43941db51798cd6166c8bc868e977b032400c8bbd0159486e2a981b0a433153c26852178c8e19042815041a0821aaa90ac58d0ad9484e10a85c895a703a45694e038336063c7015211838a483e26f813ca41b1aa431882b8a413066c904520b811607b435b520981d2027a5c1c54b1705481e32c84d0a40b153c25184d0a4070ce485f52018ca2140a8ffc66d0d213bfe77f81911c450ff612383fca3fb20141ab51fb8c161aa28fcc15b036e07926dfc02500321994098474f81b601c403680292246020e041874e9a7f36fc20c8d3ea3ef1a3436087f0a3eb196432684fe9ddb0a447ec4e0f9d8605647904dfd9bfa3bb40ca8e0e9bfb066c0c78dfca3e742bc09d4437886e1aa28f8c6690d5547a630880ab0889450e8a18692a19f06f48674d319a62351c69791df83223512698cd311a6606546b74d318336063c69848518f6e160a409c8510d32204a8edc4130761232e2cd85b69027476c42880db01b201c429785f90bee17c440986191ecd204e465881301b6035c00c8027048e15cc10d8f46a3b7214429780db01ae01b48ef48cb90a214bc46551d580de01b48ed48cb9196214434c80db01ae15cc0128019026201bc71f91d4919714d4428484b9196212a8f1c6d121820eda8f0cc25013d38f630786a890a317dc40b88491c7a214400c80270436479412391e89c7b214406c80c900da37148f08e3d0bf20af271ed03d00e201b46d0806f1ad20d946d982d510b9238e038806f11ab05740b28ea690a347c4428867f11c5214681e8e3d10a217c446a91eb23c547c62fc91ef8192036415e4c1186d630428f6c6d70f3a147a8f5c67f114147a6037806d23cf3adc6ca81591e214796038806f00da36848e9cebf02b23c6a71ec0250032238c4508131102e36f6038806f00da36f46ae81631c7936f6038806d02ba055c6a548e390de205c2878878914301cc03784a309fd21462f8881d10a2228428a88cb919608ac44d48a1914208ac471485190a214544254d6b8eb20e4246ac81d0a1e2284471822b10a1207640991d310392276039806f00da37146b584db1b79213e427889d045617c446a51e391aa2274115884ea3c3036c06b90eb0ae5477e2b98dae9ac336b40ad8d60a3b738fc8ed8d4f00de01b48eec1531ac1476e0378e3f00da35ea71fd1db02b2057c71f51db9cb647660aa8ea8a14f08dc8538140a3af056479551d580da36ba6c4c06f00da35ac6c481531aa9347668e87ae913f227c40751cfa39e406a8e9c22b105947464648816a303460442a51cf8f1e1eba8dac6d70ece46d41db51cb8cb2197410151c984da4716164831a8ee30724276814a8143039c228853d06da106420287710dde441c3ad86e700fe0e4c10480a0a38704c409591c18aa2132a8dec021005200bc01a8fad099d46ee2248415080a0e443ad8770a373033c066861ea36710ac8d8c373081546b6825823c82f714f40bd51ab895246a61c0865ea34f007c09551a5851a08da8cdc11309e605428c9c52b0b1e41fc7dd51918702102a8c5c7cd0f4d46260a582f8a30f24844c6811d1505232641c811d10d52116464811d1089460643f8209109145fe7388e7709b638ea8bec06f029600ac071517b80e208fc01680e2a2f31fcc3de85b6a2ef1a7435451738cd61a328b4c4a30d0e197a8b3c535209d45962ce85b6a2bf15342c951578ab6455c31d86390fa31f442ff515b99da0a9430b51578ab63f448a051518d4e453e0d681ab00ae02c28a6c7790f85452e34384f8a28f167466c85fea283156c29f513f8b4617fa89bc397074e00da396c01d0e59218e3dc87de90b3216443151358f1e1382898c11d21cd3b5610485bc8c5708ac3154def8a5e43aa6f5ced51bde10546f54ed5882e106476a512d8a5a43aa42cc32310b144a62428596a24b3ed4356511f8c7e446e3c684b4a233023c015801b012204c40d751158aa61102725ce5b1c9606446eb5113811e006c049802d04360a22888c531099543ee047809121f51cae341872aa21b15242928c92a217395c0c88dd0a20b0cf47dc5103841243f62ce85b8a1f715340d6483d913220f2879c3ff0bfd20f641e832510c540b633d902ca1cf126428584b6a04b19ec09c850b023a138481284b69dd30ffc3024899811e00ac00d8091113206a272ec5570a8117462e8865e9c1730641444df9803600b410d46cd9bf21b3216cc66f05b137e68738e5d032a382a363c6c710151b366fc8ee885b30b6434886cd0ff943c62ad85408fc700ec19b917b0fc543be35381aca1d719fc34d4e018336063c7004e4d8f96202a6fcce4d033637e2873c18f0322376270ac1951c29438e36283b6a1c30a6c0fc823ea1bf0a5486b50dd83fe080432f50db8cbe080418f50d99f5614342ac87a30f62160a86bc1f1047d435607e8494a1a301a40f486b2a19f041481a50cb811a11443b650c58522071c8744f9d80ae431279bcf9d0af215fc79b4f9d9f3a15f479a50c581ea09ec05850bf8ce21ab285ec29304cd42ee149827903e60992402c8050fe142e62ce8fc4a167) (q (ReplayFast.packedGroup 6 0xca452e52ad9fca0fd21d0c37f0066198434e867f0a0646ac164814885b3093c1fb82af05b20e842a585f925594a86346849b25414ab695285f5255249cc94e92ad153a4a3c55b52ad8b3a181419487d713121ea4955c49b22814aa652e8a5914be4a3c53452a5950e4a465508aab15824a3e24d91410cd24a4286cc03705a211fe255865e8743101c23f80df01b6164c1578ffd07ee43641d0525789364a9461a50d984f6111434e89a304be093c65c927321b20cbc1ad92a324f2498492b832913124a6c4ca50d9870a49cc95382d1063605a408790d9251d4a5694a8c34a1b30f9c27d90d8a54f2a845558ac10936144c8a092a5a05612d21d0c27b088a098404a83a099a7167466985b6a54712ac0a28cb0a53f330c3f950d9a1b249e4194926ca52b19a461c431780c2086a16cc2af012a448c014838106e60c5c13d827916264a542e492a3084617e48918033004204cc1b9824f07ee0b641a8929e85b3448c019802102660dcc130825f049e0fdc18d91c90582075409b82d88c57275454e8ab1146e126c2d186710c554a8e891837304f6121c222529fa4e24a7c94e8329131226544be89851d3b3a7424d8faf254340a48a0529f94ba260452f928f0ab6064c0cb8e669e632a844c88a6515563cc451d50d9a4f249cc9309257065226244ca90d9130d4a6e2ad91fc85b349cc94d82d91d3a4a76194898a85b30ca44ca82d912f94a6e52f8e9d24ad0b6619c82d8862f448c1b98381055e1a741278169062e09ec13c92950b9217e4019802102660dcc1c0837f07ee121c22286a50cbe199c94e928f065226244c2898b2536265294eca8715422aac560929b986a3a7461c4f318ab6076c19c8f30a533047482452978042086a947d28f14b14a562458c28a52730d4948d0290d1d4a3e52e8a61186a325e2ce8c970f4d12ee36584baa51b29141908a58a517121c622500ba0161a4a669ccd30c0920164028690a5131e343fd903aa50f1214942c5370b1d4a0e7da90bea5030e7c2e4527f93260ca45334cfb901a1ab267bca5f1302296c67b819d19f50eb61d6927d8426172293dc8710fa549e64c5832914bd0e861d080369ff3019c7fc527794c249d6194898ca4e726141948a58a4e32644937c32914c949b60ef88f4a4d70c041b3526987ae17942fd526794a60c944c949418a1a2502932ca4b064a262a7cdc985064a291279bce651d3615f474f4f33853e186a74ec5051d3a15e42bf8f370966399a74ece9d1f3615ec7995263949a0c944c65255a4be4952930c5130a0e2a6292fc329064225fa92ec2ff19c5496e5288325132149664ca832514a9495e5348a6514c2310681d859d1882181292ac981064a290274ec4b31d3a15ec731523f8a26145449452298e9e1aa2050c03f014126860dd89a0977306fc5dc412580960492911c46122451b1622986c49c171a8c70545cd8ce217328dac0ef236946ee1b691baa18b01a486246e981da1ba2690c6731a41308e0778c228fef07143fb4bb385222eca2f0c4650bc10cce0778332a3b3057c8ec520b80d2482a0bdc1c102f545a63329168958b03ac5625025893240928dbc0fd236d306e0218c1a998312746604b9d81d62e72423c28f108d200607888008fff04dc3ff47ef80761fba888c549222148260fd923ea3d301849144405889210128cac1cd24453fb60e68184989b010c9044c458aa647a23b8c10f0ee130ee19c90329163074c4584bf3821e2fca45fc0f7117d062e033818a80f301e47f6418981120234622808b1876465462641878d3a0624019818701be448c0e5807ca443175491051eb8a5247aa3b9c1cd0ee527be02b89eea49f182c3049255019e493a92ac6090819494e1b984d0a4a3168c302524f81620084207524d88ce0a7c071524b88de16027e3c08d11ae3eac46e4c498112023463588dc911f194418c487b8a62165a438c7f50d1d21a616482f08a8f022c43a854710d221c43d387cd111d21c643a887110f6312443685310d4e022404685430aae16422a3c87110f621d4624886d0a621a9c044808d0c1a413c24288811116125c2c78c470aae1f5c3d48546989302240468c350f4e1f349258089011a30d43d387cd0116223e7e3888a90e321d4044808d10e21e9c635487190e2223c3bb87cd1892492e434860d1102311c445524798723eaa438c6a70112023404386090c0e222c4348881188e1f5c3bc87a9083e0e141c5886d248e21ec43a85451f56125c43892498a4e132a923c089011a0e141c5886d0a62132c24b854510e94916046808b2487180c3e987f506ad49061048d0e8e630a54121424b8496343c3de8730824b12cc09251bf8062007410d400fa37e00040078c0ea47f0b6c120523d8eda003c1db523b8c5248e684d8692a46f197417a50a3a1460cda1ddc36b077548d6230829f0c3146960f691a4a46701740994ef1871616ea70ac32b1431380e7018e151de148c62a484cca45f03f42ca522d81f20af23f5c31f04f21faa915c8630c4930260f48291045d25ee0798c0892ef01447f1497592ea25ec1c58976a45309e42e281f30431489e32f8375244b16c401b50418cd24102202c36d082a10123d5c1f90f55488e22f8570a3f7043c845474392de25cc104898c8c7b0ad430582bc8c2f15348fd46158c2a038430b42d78d5a202c3a187bf05ae) (ReplayFast.packedGroup 6 0x2aa2990c20913994c7e34282f4a63b0c9c532531b864e284298cc683079213e298bc973064e260298ac7c122c94c36335868ea29b260c4c6838b0b3a334c2db8275229946a61bf91a8a50b12449424e9d806a008474e5091a61a16741958a010cea4242989c5ed14254c4607e82b4a61f4c342ce930b07160cac50785132601424684886aca61b0cac508530b8656281a909c32924251de61958a0884ef1f4c3eb87b90ef23bc413b841e98ef1fd463b530985920d1418d530786562852909c32b14093a761c083732425223e8a58e9d09f20d6c447530581ee02ba981c38b260316dc97fcfc3207545368a6841ea5df260c1948a56a52b17bc542520188aa102a814c38b2011334e4c1898d0716334a813c69d0592400267bc5f5026a0abc67b842d05120aa48df902716f6037c0e59123200e4a5a5bdc18516f5409e18c831d059e4bbc10d4cf799ee3fc624585929e6340a461a4cf7855e33dc9394e9d9d3a072c0e79201063d3a7618c831d0ca207242814cf7a52a037c8918033004204cc1b9837f0d3a268c09a82af1ffa0fdc798832f0396073c1a8831f0c9219447f8850324f233dc95292af06523a744be4f3181be448c1b9869d13460abc1fb8319058219241648ff11e6249e497f859d254a4abc334849b204e4aaa97fca9d156e3a7451b5295826a4a5418f864922ed4a5634e89a3026a0abc7fe8169030a00cc1689123063203841ad92a324e60fdc93c9261254a4a5495752fd8632072c0c24ff18d3a18ca08ac37f022a3fc489144218a9e108422a84cb094a448a97dc6830bc94be62a792f78cca45da97ac0951f5a132c2668373024e00da979d12308aa1112929c095006e04ac92952f18066448a5aac55d16a94bbe00e8021030a037c89142d98a9e0e7409584d0826b0b642a980ab026a31049759055035e04c400f92ed852609b2975c031006609b407091229883037406f8c40a5d3072c1ac52e58642293a970c02925c904d609a82d8a59b05a40d652c98916163a949c30518fd0c369648aae826b4b8412783f7061a04d49748603211a4b343ee8a8325262a22974ca9d1546180c94987ad0fb54b3624d80ab0aa60fdc3e987d70f121ea461a8169035e046425c8385188a11549745293a28e188c1c2846b1889472633a8f9b86721ab209ac69d0156154c1fb8aa1150e268c5608669026a05a49494135835e046409a8924861b098412f869d0aa6093c1fb89a3061a3e6c5418a7f15161674157860514b21f4c3eb87cd0f721ea440691c91502122c622838522c947262ad8c6b208630ec0b4832f239228ba7cdc5531f36154c34e89a301560fdc9668c9718962a9c2ce86050fae1ea461a8169035e046409a891e992f2adc64b8aaea59b154c34e89a307ee2a745528a9b0b3a144c966430d95420c3454352e9a24606bc973c033004204c2972c0db22454b8e1c09122a5c3154c96ec69d1971312e24d855325561e943c48c4aa5b71ea440786aaa5a70e14622430d8d3a154c1fb89a3061a3e6e2458cb5988a319e1f3858e861b2b042a98aab18ce046465a42d985b2496c8c7824f07ee4b6c96e9267061a198c7cd898512fe180c8ab87d713161ea47df8c35061611d27cdc24f07ee0c94522860322ae42349658a4b0fba14142a5858f0e8f11ac311430da5b6496c8c7824f07ee3e6c931849b0b3a18143eb87cd0f5230d4969897f06160c343a391570cd211d4932925925bf152c4d152d387ee4b6c127925b24c6167430292cb0a0a455c932854b25a54b7696d925f24b6093c1fb85f51f36498c2ce86050fae1ea461a92dd02de0abc4c052dd855e290296dca4925b30c944c452d78d0613e295fc67f09f14aee25c8cfb8f1a1f0a620c26d006a448a16cc24f07ee1a7416c8c410cc633ec7df92b594fe4aec5434c438cd6310c89f4cfb8d3a198c95a92bf1f7e33ea96ac98f0652298a957d2af131133ee2f586030fa61fd496a915719f62aa296aca9b153e144c8b952bf8cc63efc95f52b595824b247df8aae8d9f1b3c95b4cfb8ce2494495a87cd065e33ea95ac49b0b4619c492887d30fae1f2c3d482c1256a30d2968c1c9021e0612967c33914754afe2f592bea0573eac8158d04a597126c3e987d70f121ea49654c4185b23ff41fb8c40a54b26541948a68a4870d6c18d4c41849e4a942a5869d0d5219243208c409f83118430d4c41a54a3f049678c4124862a2a620cc4124862652620cfc125a2310430186690fae1f343d4880d186a4b1c35652d3890a163a620ca9d1882141428484f915194b46552849b0c061f4c3eb87890f5230d429f81970abe12dc54c850509f14b3e5608aa113222a1c334849b259e1a343f987870f464b2a967c5050a1213e454a4c67a556126c2898c66a54b4a9496792bb14fd4b3e9679243155d4b3e96485131882455c54e52cd8c0a1f4c3fa903aa59730d40cb84b6a593455c5524c97992e4aaa84bd097096d46ae8d59122a58f0cbc95ac16906350b6616c92b4a58b05a419787cb05820c6a961d08d25831f7431152bf95562a1c5508ab90ab64aac95ec811256f19c435552b58d3a1984354854b049e0fdc95b92b4a577455c54052b78c0642343ee92b72573189455652b7a2ae189455152b587ee1a7433086a90a962aac55f8a871542126c8a087e10f4d4ace33f852f09f14ac607e82bca55f))) (q (ReplayFast.packedGroup 6 0x154497a8505188617bc3348a6315522a7c491855b1e9b077c89c4c77881e0e041bf8033006a103423080df01c23ff41fb81851e9a4b548138c7704e94a9e3d5831899b3167466c913ea48719643279242a5434a5432885e504ea1eac150831ca52b0c7c18d829d04cd494e2a4915f24a54a4613a865120194a162a48592a4f7182c8bb524f826a491e30492f8a48708ec2f24b5d8abe2d7270ace1513294246305932914260e148488c42a4273f0c346514d8d06197a88dc20913a542b6164834f0631424628284caa0931f4c3df85cea08b018402e84d0a01b156c3d2880b18d61de69639042826b04d43bc8a869d3b181c74e47798bf21de27f8d13f211e42fa7c1c6610d3a0b24340865e99a729fc5408f83150931ee303840f055e3a723bcc779026a0fdc53f81991502156c669477998f604d47fe83f7081a103c070845508c200d41c082af04ce34a41578a7f151619a43bc898522be2a042ad8cb5150a09d43418cf714f93e0e2ad8cb49e9b19a493d913e9e63403481d4da9a15a459267bc50d248d31ee09a8cf708ee2a2c1fb9295227e1f4c93987f50a9a31ec8b94cf7826a2a0453f855b07ee334e94a8cb5a27e423c95b4c97a63a28523e1d11b0f852dee90993168ac3154c8224197834a0a2209ac135032e4a1409a8609081a11540cb860b0ac24c1c5bd456187ee04d43058609081a103c070803504ce115435381970b1e14143038c970ac216748af933307164c0470a914c8ac317bc2b04c97956e2a74334915f230e412449041978bf2065a2b0ca0d0ac2284a447ca63064e284a0cbc1350c12181c1fb819715664a9c13bc38b14ed065e1fb81350c16493c3038609081e0dcc0108035043a065a13ac23d0bc9065e0cb8275155e29ec50c8aa5192e156c1c582711e9909d62ce888f255e4c54538838b04ee30dc13882751c2d223e50793151419065e9548ab6826b17e40cb8135111e11dc5bdd15f1321223e09a83f725211f5e34e8fc88ac3126c2d18671227e1f5c3e988090f96223c35641358bf204d21dfc7a10f5a4cfa09ac135077e198c2b08e9d081e152c8bb45618cc645dc2a6854b081a103c07080df00660e041b982af16f609e42e4447788aa42421dfc13503320efc09a819707ee103420780cf08aa00cc01080b108ee15848af89948ac315842a6858f026214140d7903b02d23cc22b0d14d12e511de8af8988877f04d40cb8cb51ffa0fdc206840f01c2033c06f844708aa00cc0108369055e11dc2a6858f0a0a0efc55b8aa514f6126c95043bf8aee18841df8cf688ef2dec1278cd2877f126c334830720761fcc3c387a30fae12dc29f8c350206157c2b081750e1e1c548728783077e3f941828da91f0603bc23b4cf7953a26242ce854d18f6490a65ac54b091632d467b47d78b46126c3d1908d0fce30d43eb92508f730cbc69241358bea065c09a87b91fe13f2e1c58cc28f730fdc7e58ab7154a2abc64b859d09364aac2ad824f0f4a1ea4694880f147e40cc33a832f0f721f2a7e5cffd07ee4b2c9819313262a262c5078fcb0aa645dc320930f0a0a142427c8a8ea62b126c2ce86692556156c3d287a70f521f2c3e6880f058230dc7ee9042a6272a6c5068513261f167481d87f30f7a42342dc8271186d4c0e1fb92a8a59719a41fb92a90b3a4abc9478a0f13a64b261048fc4a55f2a6c537851326054aa654e928f154d4a861c593150f1612d27f8c13507ee3bc49548ff1251e4a2e1938a189fe30c9c5074ef194ba312e1938a0c826b0abc09a488f865e1ee61608318826b0fdc4478cf7026a312c0558ab7154a2abc14492ab040a1e943dc85bb070a4a2a625c66907ee33dc09a80ab051208147788c4b21722a9a778d0b91539223e7fe83f7081a103c070837f1fe22adc53d8aa5155e126c64b8ef1049e141444792609fe33fc45538a711536126c7788517123d3fc633485131fe216749509243a60629ba7f8c5130cd24a8454e4ef1871612d43c587c10eee1f34778841f186e081404b824f0511065e7f88197260d4246245840c9fe3065c0c682af24e131de32892428faf093c987462b82d20c720ccc54b1fe1065e0c683f70332065c67b832b1c2a1f5c89f9312832f063404a83f7081a103c07080df006600840c28133032e0abc98490231d3a0cbc8484197831a1034067840f004202bc1b9803301be03841fb819724ee17cc9524199831a0fdc0cc862b19ee31dc2ce85ff0faf0cac50687d725961ea428292af0a964b22987c16905820c7a63bc18d033218ac67b83f70656284433191770a964abc5078c770f4918ae0c68ffd081a103c07080df08aa118401a803307020abc13381851d3a34a418f823d058219442f2930f0b2a18ac282859d26064c2a0ccc18d267a4d040cc52af941a4aac5074199831a0fdc206840f01c2033c06f803300420dcc0578133032f065c1278b7a832f063461b87d7255e0ca43d48c3514ae065c0cc838b1bb52dee0c28b7aa68333dc909533fa27e2a7c9558aa8a67b06342fa927696f72dec18e533b9bba137c6f2533994120cac4c25337849e30da99ac2c91a520d1434082fb0f560bc213bc38b04ed4cce304832b13054cc61938a56a65f1574355532d8656263a995c68105f60bc24c6c32b13194a163539284a653182c303914714214c9e3cf87f0a64b08244ec53238a26) (q (ReplayFast.packedGroup 6 0x1a742a99253064e285a051d087142a421c86d8fe90aa6028c33f8661254216742ad9097120a28040ef85150592160c06287b102d212b2950cb33141118ae2ad859d0d6218ac35550db941a421e1938fe994ca154c0518a5d0ab6421c2ce909714560b247f48624a12f126c257855b0cea4b8440487a30fce43c4160816925e9421e5998a58895b1e8c85940c583560c7c86d8119049e125c84b93468147028c0b484ad064e0314506908714152bb69d08aed25420cbc35853a18ce61aaa256c4ad14ba4afc843c67325b645d27a0c6731a3b34742c14b1d8ab615745ac40c58ab6031221cc6730cea28c2051c0a30ca20b2416884388d2b156c2ae8950895b156c58e4439a10e14d49d040a38aa64a5405181ad0cc200c40d5801f095a470c21c87d6895b028c330869521b5028e2a981ab252a00d401884ad097a17e4051847b0be23d029a3c59d0c013d0630a856b20c23e9c7a0857f1f51028e2a981ab252a00d401884ad097a193c261831b065e0c7c12780270cc20efc34e80a30be24e549d3846b266e325c2fc859d0c0242343ee87cd101a188c9a353a7a2920fd286dc69d21b64a529d2c20912054e8e2d185cf8cf208ac2e753a18aa64e4297ad2f525291b5623d86d4a73f30d4836d18b0bfd028e2a9912320da028c244843ca73b12e467d9164a7370efc99bd31b14c1495e1ff838b22e2495c3c581690f9a4cdc18f539985fa37ba9cbc7a10f754e561bd8170a72713f427f84630ae1332e66587a6a72306ac0d6938f80ae04c29c6d01b12094e2e80d8914987f19b461f5389822605328e7d1cf0b014e1e06f84949d3b3a747d5505987ee41629c2c4a907820e0a9c1c6250fba4dd43ed538188be10329bfc4a90cbd4df622a840ca6f70fdc9bcc38508754dde84e8762a6eb42347da9306a56b29ac53f8a8707fe4ad29b9c01f006204c23c4c7a50f1245c29b8c55d256d4dbe2ad92e0a6db12742ac901aa6b70b7c18c52f5803e00c49ad43bf8bee0efa7f4c7dd0fb642347da86ab0d6218dc7f452e18cea1aaa84dc66925c1387e22f840a877f4a4470f83bf14de29fc54d8aa50a2617d4551846f213617ac54f509b8c46426c8b943bf877e4a441864cd3864e28aa1dfd291077e4bd4669851326d7156c820536982d206aa669ce1f14d60ffc2f58cd2a5eb29dc9a885f525ea2afa828d30126610efe70f8a81155629c41ff86690bd60efc828536783e642f2359c6b30eae0e4a365c66f0d9645c20bac1750e221afa9b2c49b1f794d8e1ff928ea1e3126c87850a1a1421a3a9b0cffd09f14d7e1678318a6bb19d416b535b826206aa9acca0926af0c9c52c40238122008c5115355a62a0c629a9c0270406098c0715329812200b494a426b826a09aa70fc3a31c3d21f643e887926514d462ad8aa0a69f0c9c500534d893a406a998d331140d4d2e2d18600a66719bc3368a30a57f282c1938a5aa55319d48084e1f8bee387a830c55d0ab62a3270fc55126064a449a592a905920c349a48e1f20c14aa695f929125520c349a4906120760cbc3f9831b0f4605a48d09332a5532a6c5478a7115560ffc954534ba57e0ada9a4d343123e14445475061a0c20c329a3d12f152d4d1650b832714cd4d0e28c850d12354d062378628a67f0c6499ec29301ea0ae2999ca9722ea2a8a186cac1154a29ec1ff830c94470c6c18e80932629243e487850f14454cb6048809306394ca698a8037263b05fc94a5317819e15b298ac2cf05a200da5e5c09117954c4e07080cf05714bce9798442a61f048c84f81e2a493128c2a89248a1a7019c86952278d06489a983c5a31fd242fa315c639065e18042a0824f0c554c0e2519248a6030ffc8ab52f588de19a480852e18d1e1fc47da91f0963b157458e5189868a0b248c4487190e21f7a96ec55f23e14b2e8cf8356a58f128c29484caa57f154430392dca55f15742869040a55312742af8fd10a7d15160b48544a5431a04164831906361eac0be817f23114a46331869d0c1a3f22913c69d006e0b3c913524f8aba411a7a6c373081d31de2518c769d3b1e4c3d244778d221fec3db855b0b01026e09a847704ea087413a924f01360abc5558aa1081e008401a92e1026a2994334855b24e2154497a85051e9a249204dc275013608762fc8ac0813709d4927840f1d3a2acc01a840d01c2099c010821d019e02c450a8aab154229dc1b9837f026a1a2c64b8d290cd2156c04d86a709961414945d03b0fe23ed43578e1f865e49aa04dc66522ee15444c889d90136082470f52538c12268a813d30713212d562ad8b5484eb17e413a4cb5867244ba63bc529257d09d609a827508ef152423b85928bcf406c4944275a49e103c1c0837f006a103423080e118ee3ff409a866507ee2a94557855b196a2af42f3902704ea2adc51f86510d062a647d587a70f521f344078c371fba40ca848d28b14d13f3e34285b10cbd31ee2af855b16c131de927840f07020dfc0108033006a1034230845501c24b847fe81350cca0fdc63b8c7b055e494c1338d292542154497a91770a0a3f3c2f7930f21213f3e5538a9d146e24842ad8fcf196a1fd49488ab0a5431034070840f006a118415782671a520e0401980df1ffa02541fb818520464a841978ff1265a284a63bd24f081a115409a9285249e103c010803525c204d433283f718ee) (ReplayFast.packedGroup 6 0xd8e19c8aec861b05d49cd42c5877e05d40518ab682eb05d455582c5071219742a8830d0a0a133409484cb02ea0b3c1ca887c861b0c340ba911b141d0c360518175155d0b161b1817507120b245078a350cde4af20bac38905a20b3c32e80a3058a05d42a8830d0a0a13342658129071a14641ca882f10624c521c6c8f311de334a186c2c507120b240518ac1142a4d4419390b314c905d6162836302ea144c543417587120d8c162866905820634183888b11122a1c5509351093640ec3f987f10f0e1e8c3f38cc31f6a12dc878859f0b420e348218103037e05d2162c5e7061a0e2416882cf0ca2197480682c50a32206c84742c58bce4034162830d07120b2416882cf0cba028c85985510ab621cc43b85272065403618692250a2640345045225861a0e24160922526d62832912c59d0cd246244e88c3f13991c4e0818712a01b19a491342c58bce0c341c482c511320b2416882cf0ca219748478ef1201a19a48c483271391423e2a88505114240ce26684cb0252334e1ca8036858b0e2418682c9031a334c1628a0899a70c34953903326d5179e1c485e720c20b24186933301464d0c9454c3f893647da2f3c30d07120b242f38a0d1416143466945e7861a0e2416492a7211e30fa186c0a30bce0d8c599830c8bcf028c1c482c10592167451f8a990cf62a942ac849d0fce1e442f34f4f8d06197c2d7c5af24490e261c48f4f1555446e334911a9e9f0e245078f4f0cd24af68b089d2a56b157c3bc5133873213427a7c38901462aba66cd13309c1242e28c850d1215286e3bc869087130e247a78519124a286c1c48f4f0a32144c28284a1265233649a15227a2c2273266cc919102e19942a884a319262ccc2658129122e0e141ca83ff19b2489c49152a189361de63f987f10f463ed43bc8540a357093c8469346a313082492951618b3a4b2289ac55b216719a4945508f8a1a4afa819c51326ad4036502890503be28047d787fb0f6e331a7a7ca1b26d60e2261cc805065e0c6c0b48c38900b19a4402426b94b2126c3c387a304d612d2669ca0b1402156424e8faf0fe21e3c9c64c3f99a64ccc1938a5b0ab2127434687f10f1e4e2a162ca05058a0ce450045b9a5fe16e250dc389141a2a8448e851910a727441048fc2902314342898a1a8d6344d43f8438981460efc34e83630cca214c80684a310220e2469493090d0e085c0be90dd04ce03842b891ab0ab62b0450c89dd0412425c61f8f4e8713156c5608a3f0cea1ac40b48389049e0c6419786af10121e8c63583ff166629ea1c4c55b07111ac63588ac0a01b214c05184a11022403469493090f5605a40be91890d0a156c54c8abd257a45d2806c853014640cc0b4855b15322bb4197900d063140ce2ad831f201b093c1c4cac1147e16741c44c3f87fe2b0c9238a7a90a7028c55247cb8a1a30fa3d2c527192518ae1ff900c84d70e14304848704d610ec2ab83f70a7d0d8e1b180a3155e4a8442982c90582028c5608a3f0b3a19d4552849b0f961e943e9880b0c55214e40892a101462b04051859d10a64c240b48d29049e2a9487887a70f9a1802429c0a3147e2a9433a855b10a605a496d90f090a7156c358c31b063e0cbc12786b09023028c8598a188ffb182422247538ab643c4408903287134b84847860086c7028c1df8ab6858f458423842c58a26283450a885710a62814500849b0b3a19bc7d787f30ffa1e1c3f3875322e212dc16282c707120e3435f80b30242077c1b152a7864e2972859c327014629a23aac7550db930e661c90b284e318943ee87bd211a43f413893469f873f0c349511ba236494a950c0a31515494e3468fc39f8643f286dc5170a12254a3e2c6090fad16ee9cb85ba8e6f093c30242498f8a1cdc12440a3877e028c86d8aa6a24b44943ed50db81462aac0518a0f0bf22ab484b89d29eab0b24953886895db19cc24e855f21121aba250c03126390cb62fc86128147028c99a83bf065a2a742ad8a37269a17e455a432d8bf2028c57683bf1eaa4cd4330818d060e184c8bb8551256a085c1968a15124a4c94250432da1b60d7c92988570659494e86d92a124a6249c4ed82090941494e980934d1459436e2fc90da9eab0efc0518aed1eaa249450a869d0aa6494c10b89d9041212847d9cb33150d3d5634e855324a6436c33087d70a8e4cd41af818d060e085c1968f55269a425c4e24f558d3a154c929892713b608242508b331511128628a852f0be218547aa432d8b3a2834429832d1402270c33a915725c23ecc2018809040e082c00b84a1058e1f9a9a6d06325c14a8651989d10cea08247d950db8ab64d445068aa313a2425e1049087a45643f2828c52919253fa6481851513992bb605183bf15da2d5454e9335152228dc490849d20361e5440792e095db028c1df856b15da3fa499a90510ab62a5450a8a3b124a04e410b89d904123ae2828cfff029a00c416892949fd34cd47f484390ab61aac404880b211a1e4c9a38271141628049a689049fd3156c99a84391f671aac87b90fc95db2bb45504c4b8a0e40a2576d06115da20243de908d268e283413885f11a1e2a7a576d2e115d91ac69a3908f0d61059e7d98600818b04640b340a381460314625832720a22852625c0a318960312256c551258d031652e905114c9028e1df93370aa61a7492980a314ce)))) (q (q (ReplayFast.packedGroup 6 0x27441ff89ca944f0c84501490f921e289a6a7ce3f1af647746a7511f8d3a24e288dc3a90889445e0488093063d44560e9831a856b031c06982b48c6718cc22050ff852609a2867c6a922da06b2855c0e1215542ce0e4814aa163037485850ab819e0ad2562c0471589423e0e59054986700c461950898f4231aa819c74f035a06c40488d1b0212445c02f807d06e600da80cc40f0b560dcc2e44c3f987e0a9487f500d9f7a39946a981591c813f9e09e800b0ed93f76080813c9f7b39746b4815f1d5d39760a981551b0d0a7614e826c9a3700d401890552156037c669d12300f932c617a82f1039e052a641c6550d510cb6065832c8e270a3c1898712987f0a9430f4ae989be433a44bc89705dd2b563428b5b0cbd27b656a8ae893c300f419b49df93da277c4f04c3985ea30a6089865e86b30334065835888ff1a1c23f4b5b85962d6a1bbc05b06ed2fee16e865e97a3139432f4b5b859a00da4f6c339067a27b2581c2a3047d2ba6581833d15d1222e2ae8b5a90ef222c43b4b718aa23eb401b812709992d9e4e48321138d2d96055911496af0cd4641495f923a157c48d46958d2a257c2af8952801f01ac0074b5180be04c25a7ca690642295256ac339066a2b525a1c14719612cf62a689a2966f042c086865e8b3f19a42cf4b318aa62fea591c30505e12c6e08481ac96331a647bf4a25866a42fa50dc335138d25b619a8fb892b308ac514494b86721d4a1a3c34716ad24e62a686a890ef21dc58d488b911614244458517127124de00c802900da01cc1d883f48f2b1e54356485390a6142428b895891df14444a6488b9632144449b4407880e3f9a444cb5112da142c5b348779646142c49d44079852101c7f5482f840214144174853967a14444a54425884a1aa22fec4ff172613e2100c5fd0146214c1004275a70209d2429c54d0821080610086650146153434e88770bfa20be0518605890a12d22fec2010a62028a250c24f094116ee2dd8fbc89430fdc302447d819a032c1ad4435860a0bd2186c54d0b210aae2ce85fe84030804051830d0922457c13bc5572081080610080a3061a153434e8a870cd21a343f987870f4609dc32486a90c262a8424d84b702320aaa13bc6690d1a1fcc5438aa1086a09dc6614435893619a40518b370d190aae2a681ab036205a472e843484d7157c23e42018b3a0c3410082c1055609ac3348c3f141909ae1358852855723bc504426b8936167433491f6840309ac186882f04020aac5048a0d1402495c051854d140e122c4448fae855723bc42986692312495c4e5866901461534245888a8403128405190fb0a9a34a498487ab02fa0aac1598267042e007c10093530262120c0d8915f0162117c30485fc91df19a48c489cc905f09ac051830d11de286c4179257140e2cc48204a1b943623bc0518a25168609c451e4b43a4ae19bc1388a790d22126c59bc7791663155c576c48522bd28968d08aa291df23bc5044a1b8942028c69483450526099c99f8955803e04c460a48ef84e22a22417d1a1144909ae64b935904d60b24160830d11de16741938a0d1402126c41748f382723b2a477d35904d60b24160830d14ba126c2ce8a2b105f19bc8fb426b992e20bc186935904d6283492b8a07014628342a6848b0cd2222e34888898c12126c3f987790f0e155c8b8827526f109ae193830d105e4d6452e925714ae028c2a686690d2209ac3f9487d852e0d6a417d34523420c323cacfdd268d11f624e9018871b0e148bc430d88fa0b0432482c9061a0e343e28a8b14f62b0451f8aa50716167424d8675223d0e3623e830d0c92028c2a6869d10ee028c2a6838d0c7f14ac89444358a9a1aa421a915e871b0b2416080a315162b0454c8a3f0b3a126433d863f0f2a12148af89290aae4062186c38d061911f6417830d08fa2b02418c52b082111f6417830d106211f243bc6130d5111f623e882f061a028c2a6869d169e2cc45a183ff04b614ac24884810c26103468d86a8905f11f405184850146096e2a6825a8d571ef496044b58a9a165a23ec47d061a20bc4188b65166e2dc424c838b0abe12d43c287a10a8205a4355483194f6495c552482f88fa0c34545482ba642282240dc53708210c3618680a28d57028c2a692f488fb0e3423e45fd8876028c245854d07ce165a23ecac1154a2a64339847c8bcf04e42d0c67319b21aaa2cfc6730cea2bca246cbd10ef911f62af83bf0d5605a440491ab063d0efe339855f093a4224355438d814615341c4c53722510cb60678574861b153434e832d13450b1624d849d168105d6246847d01c5059e2a884cc814705d405183bf154d028e1df81751566167c328865d058a05d41df81670712154405185050a32324c26588a1105604a41ca931481470efc186859f05920b140ba80a287130efc2cf82c1058a05d41c68a9d1506156c24d85a082cf0efc2cf82c1058a05d41c48a9d152219a45aa8691093a1fcc3f887a3211a1f9c7da81671f5516863348691251e1fcc3f8908d0fce3ed40b3c5fd02cd167e2d0830d0d3a167c69485e722d2080485e459f877e0b140ba859f077e05d4162830d01472a7405191348bcf0efc162817507122a74548866d0ab2127450d43898a1a0e222d0c2c502ea0efc1c68a9d0ab619a461c8a828b3f1464490438d8a262a0a1c4c51912a9) (q (ReplayFast.packedGroup 6 0xebc93e54038512500607a80aea7ff198c9fec60f22ed4fc633193f0a7f70e2c8b253f995160e2c53d48598c9200b4049801b011e445c7058858a4c31984332926114f94fde31a8c8c846707a41238232a7eb0ca44c35261a4c22a3a9f9c9d3154e082450753f18502085a258d0c10f2d0c2e28286a5061605840b184b10a2e14645c086fb247d4fb61048a08a47f199454044b182c6058408c923f0d4a12c40d853eb8cc24f861828c58a47f4fac9f044b184aa2e02185c30b0cc224a2185c5050cc2199448c923f1236247c25893ed123a155c324835723fa1fcc3bc87a312260c2c2a053ef8aae426a9f6c6a50c82191c27c83d70b1d316e62d8e42a3271a948c980e2a7d7198428b811d13294fa68608756886310c461753e781d6390c20b91e0a7cb03bc8e653e383a616428c9c56723252d1e5a3851912914f86330866515152596289851712c92f960258be4a7bf1a1417c53dd87924bea850c5a321414d5e9ab913ea7b704247f64bc78cca2f1a7ccc66505e20bd40e78c3922d2052a58ccb191f314f666618c5e85cf197c2f2904b05cd4f5e130831e85cf0a84173823ca7ab153c1d484ca88ff11fc01b5115839a44529e9c55718ed47c62ad91f0a7a319b42ac900e99b319cc66c86aea61f04040db930ea79f15340c2534d8aa24d32913c04f244d4f36669837300f91b2e28986caa79719a46d44ee780be132a6fbc66f0d1d2d365a68ee71bed48d63169234a793154426853c78ce240425dac48b17693c0e0da81bb03723c0a6fac6a503552d360cd8df69603066c0c78df492d32d8c4b4850b169908d6148823495c72c0419e8ae2a78b136c60753c3837203c463e429f853e09b2775c54f09a537ee6fd8195031e38326fdcdfb03363baa728ce511bb939867248dd29cbf378c72a81911cc9393e72781911cbd394673081911ca1392672481911cb137de704818f1bed3b9e0ca8ee6a783082455b487190e218a29dfca3704122802366c33d0d99358601f83369ab735840b281591d9522766ad81651139356e6ca815b1ab50b96121823f05ca412a9dec03102554eee082813ca7732cdc09553b78a922f3a9dac10502ed3a8e0b281b5264935d60db81592649355e6ab8d7502b23a8a9d9c2910ed94ec626d851ca75f00ec19b4d5782ca056c6ab53ad991234a418053ab83a2053a5b5c1b716d604ea9d4c1531bad08c60f482309fa71d7c37349fb83a23f4a4ddc0f113f525c64cd8971045626ea14dc1f9053608f29d3d3290486044c06e8148a74319f433f824301ba053a859c10f21653fee0288ffaa7370144098539788ba0de40b85395a442437c2e4538d86e6387a9c5c10702994dfe1518242a6f3073c0a7536b8ab2160a9b0c44908e54a2624c8509251212da726ce4d0d5d24269b0890d0a2624229b0c5190a2e2872431c62310c616da9abc4150c454d4e2a78444a69b3eb426545638ac61b7a39ec7c7101912ae25584fe86230c440f7873d22dd4b0e96185fea6873fac9b0533f8a1232f2811c31b0c920c7404987d70c22408a99ac25f01451afe1b6804d0d7d4cce0d08184a31f026c8c75329a09609028fbc03d0206063c076817723ee0cda7eed20902e24e5401a82e504813e860e284d91fb93ac62298b049ccf112c26d8b049c87113c1b783b68dd315ec0dd86e89b13043c7f646f7807a1bda5f2c36b11a312cc1c8489d82b23ada413c24717c9062e076818b007a428a3e5c6d7066d137699484dd0a0a234482046c780de36243638e6702b2390a363c15502be3ac2358c6730d8e44ba26ec86f11a2036c06b857309ba036c06b8573113a204c43c806f106a143c76f81591e79137633988790a1a01c47ba806f1dbe01cc7d084dd0d622274999815901da06dc413850d0ce6201414887caa6674ccc43c434385220d0a999c50d23ab19cc89c50d3826247523e5c6910ff61edc3f8878f0fe61e8c24e87cb1f56160427080890892434a24fc101093e13828ebcecd23ae36ba68acd15266a41049994d159a2a4ccc43c850d0a32209299acd1511a11ac640282d50d6247fa999cd15265321e4448886f0aba204a992c0ed03c24426884833691a321e42ae855b11a14c7616983009a2b345406d80d70a4e4c72990c5132271345606d80d71a2a4c762b8907e9a2b19fc44885050d061a1c33f86670ca221e406c80d700e2217443588830d224c741ae885f067a21241808d14a63b21cc950c55b2541228629388a0a5ff01cc0388f5d09be3d92868c07100de196c32682f497cb00fc8688be4a5eb14bc83f4cbda07632f43f952db8c1e481c2e452878d0a1792581c5e3160546d62a592869a0319c468050c3889646d2607c153181d2cc60558b308713152c1c443ad8c220eb2645c60d1915306e0748c1a9a371a7468d48af831e22ba21fc067218510f621f86a70879303e0db8fdc8fd305648da8ff30fd2004c0018c0e80a7014c81c52c9a23e028a960c2ad054e038a95ec5310b213cee20a8f3aa54f0a24153826ca51f09e4694528b81ba037c30d4443811e0254221447f96b611fa92bc091011e06a2011c091012603440698b7f0045489e07980b0a44b196c32682f2a3ef431c36951dd894e415263dc1b1035a042483a4b6f859a4152445cc7b11162dba8d5c0df081a01f28b6c03702fe288a89ac68726fd1e263c492aa9c7f) (ReplayFast.packedGroup 6 0x5c427184d51bc635842bf86d10dae441c857871d1fb204fc8fc8dd905a60d7c23e44f197622ebc224844b089a377c6ee8de509e24e5a42dc08b02b206dc146824707fa216c77682d3089a375c6ec8de51bce4a4e1b288b0a4c305640a48dcaa3b713dc6f24fd7889a3f5a8cdc3d71bc1455635384109fcf1dfc3bd90c91fcd42a604a8ddf07e237841ef8d1f1bb941ae03680f901c540160c681829fb3022c14790e89d2f0a348358dd49d27091c725cdd705c6374a71cc3752009383e6eb82e31b95347e68f8de507d642a46ed80f901e211241f98fe51bc60074588877f21ca390c73384d51b96382e0e8814a9a3f0fac85480f1089215f4238877f21ca347c7214df583f207c414486a703f60c7c01881b10309369e1b28dd69a570dac6ed4d1f89ae34361f98de29a0f03bc03f4d0388c2103265fc2e31bad32ae16f8dd6987b0b4c1a9cdd506a63732603c3f11bc12ff6209840897bf05448cd81110bbd2f6e6e590931fb12f5e5d88baf0d512f4e8708dd4969b03b46e74b4597e637340da8dce8baf0a041bb45d18bae174257fc60922a123f647d88fd0a262402571c5170a322d12567c323064e2902566cb4d1c9513d627a8ae1067a2bfa27ac339066a2b32275cae306720cd456744e389d6138c32f44f189e213d48254bcd9e5235ec0ae8ea8977705740b181651c712ede4828973023a28225d9c49d20d92c0e7078da6900342a474947e38fc63a5c20c8de08fc7106c20a8dde82ef056409f411782ee0abca1683f3022e0abc3f1866527362002426c4651606178c01a817090031a9433083052866338c208923e8fdf06dc26d813e8fc705dc157942c82ef1984157830502ed0ac6045940e82ef200435284110cca045c3f1938f055e3164a198177100215dc35282b10c6a337c2c9919d183e06dc0af80ed0c42358436b86db0e3a1e0c0f18479031a104c3f748018fc605dc08b8665055e188462c80ed271e50cc0af923f19c618d466f8d61109a1b6c8578783176620046734bb38cc2199429c919d09aa303c60f484d81da00fc368884d19c605946b0484d8ef61b4407686610cca14e419b880102b2339c2748c1e8fdf188461780af19aa008431a8cdf081e1afc66d47e3855e110442682af04de1fbc0c686610cca0c143f1484d909a03bc3058177007e1984157826f060a11045d9809d0dc2441c03f8247193617bca174bb38cc20634a1447e3825e1f8ca19484d8cc20abc182863519bd1f8e0cd8c58888319841828bc4870f015c099417785520abc0bb80ed01ce313c8aa8bb682ef0e1c31a81170cc6199415482af04de11046468d0718d2455413c806102ee2f5c70591db0fc511061c38635022e1994157826f109a1c842208c61179a05dc3f7818d033648cc5fe444184f2382c35286630cc21994157860b00c20ec422093e10cc6018433282791c160ec42098117055e09bc3108177176648cc3f18baf007a0cdc36d878310023fac5ed4bb384de06343f7862d17bd0e1e1c3884d855e0a04390c66125250e1e157863527d601041c281170d4a182c3108445070e2f5c5dd827902ee382c19b86db0f0620045ed8bdf08ce1afc2058bd28d7f10549b04387822e0abc1378661252601043328177066e1fbc369818d033643e49198be7180d05de332815f20ea50ca08bc661055e0c140bb8117020e307c0848c3d2862198c8df8c7f00621a9433282a9055e31640ac8387025e06b413d8b7e82ef50c408b8107183e05dc239c15918b105de06f8117020e307c0848c3d037a198c8df8c7f2862019407f8033003a00c433282a9070e074c673812f187a022435286630cca06340d6827b015632fc1d8840b03d6335466d86bf0a7a1c440bb4387983e190432482f319a208f464d824703d22eca08bc025005600c432086490cc2191c15882a9055e0c142398721022e307c1c380e303960bcc668823d12220b5464d43878e4211cca1882af0cc20c1433191bf18fe4984671863519be03bc1c3472188e6198415783052866043c61e8c591bea063c47a4473a8620abc3309426870f50c401f844701fe00cc00e80310cc61994154826f0c420f6c19b86d10da61b6c857878308e6104c1d8862d0bde08fc6188387194e328c9088415196e117c65543878e4200fc0328665048e07a41078d0d1a060e2c1c3884d0d6d34369088d0d1a56105422f8d1ea4bb198492e5261855e498426a830b286719841828bf6a4c318d428286a50b2e4982413c36f104d48fe91f830aa4c348fc9305431803a0ac41579432a47f1984332923f0a0e1434545523f8cc250c491f54339fca50b2a18c509155d50be87090df051150b63308305172150ae21384089c1700d40108e0aa85319940979427860a31640af8bf6a84b004c1db5423863e072c18c442988524e32a10c05f283f041c09851138c16444aa0ec0d3018e0af2a0dc46f0b0d506624c8509096d504e3069412a82f126c08e84b69cbf380c72f54158a621042a09c54f0752110aa08c3a3260532662a4853119312dce047809316e541b61ff906d0a7d503e147843ea81b18447e4510ba216391aa05ce051dc6065472b51df832a381a728d1df1a8d37f66fe8e5096ef024c0488b76a81306440f154078c16268a903c54f0752481c6455213a4264592a02c44508820e141fb91469973183c65c527d8c1e))) (q (ReplayFast.packedGroup 6 0xc41368de708c2377c2328ddd06de119c6f280251d2637841468dd50522376405e80bb01fe00cc00e802b060e4c5418a8dcd0a7a05ec38787150dde10146ed87eb1ba207a435d803f07d634ba749cde7001a116c74b435d851600348fd82e1211637340a780ff09aa13b46ee8e931bbe390c3b190c702f60c1c1ae4e93a11600cc9118de697fb34bc2bc844d1a1a0f446ed91cd0db61e0c5fe880697d700340a54bd383763f5a426c1c3220e019c6868fd91baa1b44005876d0522374c2ed90e082ef070c0338d0d02b2178c5ed86d1220e43048578177027613540098de7109a377422587e51fb2172c5e94bdb9a1a0cda2f1c1c3000e000c01f813b1ba21c1c86f91970b961f946ee85e31bcd2dae6ec81c31b9606fc6e6810f001a2d1416e88958632415239cc6d3181a0f5c1f183ed1bb237746ed8de305220dac44a8dd503da482c07f873915930a646f34739912a37546068dd90dae1c743688739001a2ea48db835f04de373c8b7884702ca06e41838dcd200a078244ac29328511c16686846b1bbe1f8c22484708d8b0a942b9c00d06ca0d6a1dcc2992239095e6e7801181da059419b400d84ae378468683b91bba429c6e9800d089a37940e881d3039a372c6ec8dcd1b9e0b540088d2f02b2225423ccff30dae2f6a0f2d1cd1bb500461dc8ddd0ae6429c6e982571bc200342268de503a637640e88dcb05aa373c0e69037077237742248ddf1a1a15fc0ad8beb16d61c1c74987830c422ff423c400d84ae37846868dcf159234bc0068dd9039e072c0e98dcb1b9a40dc6f2801103ca378c0c989a083cb2b2469783b907ba3772008c3b91bba056c2b9400d84ae37846868705159234bc0068dcf077237748538dd300d206cc14886df0e3a00446e581d11bca15f47eb86211d2607941ee86c49d27032c06e91ae8d8b07443628de48023429c6e9806904ae3784686800d03660a44874910f0772377416a823700220f7421f8d2b82b6378a006c2571bc234341dc8ddd214e374c04480bb1b9a07240e581cd1b9637646f2800d09b215ca564cdcf04ae378468690a71ba62b240448001001637340e481cb1b9637640ac90a317d52b266e782571bc234341dc8ddd214e374c6f385d907a2376c6958291051a37646ea81d3284e48d46f291cd0fc615f45644d2b877237741e88ddb04ae378468690a71ba601a40d990e9220e47341ed8d2a97b747345ed4d0d81e2373a382c3b91bba1c14604c3df1a5d1fbe0f9827904cd1c1638290a71ba60a4411682291bb2509c9f58e928e0b0ee46ee87050fde2f6e1e88dda8fdf34ac8538dd300d206cc02091cd17b61b4411590af0eda02240058dcd027607246e54705a3f20ee612b8de1214e374c03481b301be037422587051b96073c0e481d11bb237346f28dcf0522022407890e921ca3f5c31087ef09ae378c6f383b90b9618723f7d0a71ba61c146e581cf1bb20a440d981c91b9a022412b8de11b9e03c40e88de500d23f5c310844b21d2439406f80dd077a172c30e8de68e0b095c6f0844b214e374c0d987051bc6373c07887ef09be37940e981cd1bb2373481b829105aa022421f815910870fcc69747ef84ae37846e7844b01e21fa46978d0d0e0b373c12b8de1036603c42bf815b0e0a432438d89bb06520792382c15b214e374c3f7920f281d095e12b83f11a5d095e12b8dd9039e072c0e994271b9e372c81b8de501da0f8c1eb8ddb1bba0104851921084af429c6e981b301ba0a4412b8dcb039207446e68de51b9e02240768705181250c438b8842a863429c6e9806903661db4229913d87ae3772604c35f1751210e0f2857b07da378a12bc2570e0b0fb46954257a14e374c16a81b30e0a095c09f8dcd039a379426c84df227a378a382d0a71ba60b5406f80dd0e0a1b0c42182471ba246dc31a82791baa46942e585011bcd210e8538dd305aa037460488431ba23754a14c279236d509e0e790859b9e05646e54bdb9a56429c6e98069036642140448dcd0392072c5ed8dd8a81f0b546ec520f8366073c0e581d31b9640dc9078de49d27073c0e58dcf1d26372a9f5cff30dae02029f0c1591b9d4d860ad8d0c8d8b378c06580dd1a5634bc6e78fe502b6007c6e58dd70d8a374c171823c8d8b378c6e7815b1b9607246e6829102ca34bc1f58ddb07be0fc46ee8de101e21b12695cde302ca373a1dcc3e71a560ee28fcc3db1bb944f61ea8ddca14f44f46f34eed8bb6379a749c8951b9930a613c82b897bf0b4c11e4ae59b9607e46ea81f11ba2135401a802d004e379c0fd8ad11bca137c6ee85e3133f11940b841fb9bce176c0fd485b9bce03f422d91588e4f0a6c6ea457387ba378a006c1c300ce0b5400690e92202443c0088236801b002c00690a68463091c11844f1836e06e46e582ed1bb1138e0888c2888fb03e4697803f01fa378407280cb17622ebc0618449089611346ef8ddd1bca379c27b939717be178c1698e931ba608bc0fec72700fd07ee07c8d2f1b9e03f46f080e5019a216c6e981fb09e208fa0fdc0e501f234bc07e8de11b9e216c6e980cd03fa37740fd823e83fb373c07c8d2f02b206dc03280fd1bc2039406780cb0fd2137c6b084d51bca1b6c88387831fb237646f3899f0c422b942b941fb81ca03e469780fd1bc2373c42d8dd303f607f401a8159036e01940678bb1175e) (q (ReplayFast.packedGroup 6 0x118411b8de087730ee43538eed285d119614d906905110a961178dce80ef03845d88baf08ca483422380e105be34bc0328005001a09bc5eb863d04fa0a0c6ea8dd1011607ac1238dd31bae0d946e781b11bb203b40dc8077051e1bc441b873f1bea211c15244658466377416f8d2f17622ebc1da8de11bce2e2c2308ddf1a16465c36d8d07007e2e1c6e8445784a2379a1e3c62d1bcd0ee65c58de6841f091c0f4803f1a0e083c39286d8876b05046f342338b96379c316861483fb08cc01f81fc861f412c11f405580aa3f9216fcdcf2152379c1f88de11b9e00341ef82df1bba347c6ef42df88c20a6483542b1800a2faa152c1831b9905de22588d280ef375c14a828f01160a8c27880ed05a601c400682e302ee372c6f080771ff20ac481b809108d2097499d407781fa0034223807722b10a8e0ac8e0e846308c4398425797263792118cdcf01fa3784117cdd702ef0b4c17182df1b9605dc6ec4225807e095a0f6c14b029213942778bfa83cb0a8c2ed917a828330142ed8dd307e234bc2e583ed07c6378c6ed80411bae30346e78dd901da004414886d10e721ae41188dd0817b0a540a040bb8376432a04cc0fd077101fe6e78d2f02b201fc3178099091e376204cc0731bba113c6ef80b9018601c46e980d90192111c5d88baf05aa0ff46e882b9050648a47ea8423092901fe03b800d0532026203bc0951bbe113c89e40158e36441c0084005806601fc6ee8005088e07b2002c30f1b9a00941178de5159200142348de0800b373c5648de7078e08bc6f28457000a01fc6ee80bd1b9602ec07f81b70fd240d49b08d2e800b08bc6f2807f1bba02f46e5800d09aa136c6f180051a1a115c6f080e12429001605e8dcb0dbe00146ec8015054a379a00ac0151bae0b4c00285731bb100561178de51592379c1e384671a120052002c07f1bba02f46e584db1bc607946e98067017603fc16a8de7078e43a48c6843f220e443c00a83b500ee0014421407783ca374c05e8dcb00ce03fc11286b700ee210a00ac0bd1b9602ec03390e9221e43940f28dd300fe00546ee4457804a00ac00680e51a1a038c22c8de0845f115c6e9803108ca11e414a822f0b9608fa23cc07f1bba03fc05e8dcb08ca071426f80bb22020f1c6f3446588ae11946e944579bce0f1c22b8dce878f00cc1e3445785321c5405e8dcb038a01fc6ee84df017603fc81a910127520b4c16a86c51bb10f1e0468618861f379c0f28dd3017a372c0de808900fe377405d80ff004a00ac00682990e2a0c3c071906b01fa34bc6e78de102b2112c6eb8ae9087e379416982d525263762187cde7017a372c0de808900fe377403380bb088e11842338c7d1bbe37948cb836f09be0eda11bcd0b1bbd005600a8236845f01fc6ee80bd1b9603fc012802b001a039468680e31bc2116422a8de50fee377a0f2c2951dda0f1a0a0ccab047901fe03f85d91bcd01fe8cd80bd1b961b7c019807f02e205046f284e7017a0f7c69790931a1a13546e580ff08f204f20a0cd0d017a372c0e2844d181200cc03f817109aa02f46e580bb01fe050409e861f2069050605e908480ff02f46e580bb01fe111c231845d08ae37946ef8de1038a0234686807f206a0c3c6e5407f88ae378468680bd1b96019c22384631bca071405d845d1bbe02343b686d100fe04e426c8de3079e0f746ed91cd1a5d01fe05e8dcb017603fc03f844708c6117422b8de51bbe37840e2808d1a1a440426c83db1bc501fe1ef8d2f0d763fcc36b807f0172050203fc0bd07b60f4484981e4800b01fc002822e8d7702f46e586bb0dbf06dc6e746bb817a372c07f813b061f0c3c69783db21250c3e1ee8d2b1b9d050605e8dcb00ce02ec07f80330d760a5414b82931ba637646ea81c30116050418790e88d7702f46e580bb01fe0094015800d01c641ac0728d2f1b9e05640db813b087e187e7f980010f95119614a803117bd0506864910f028224cc8d240bd959202f2187cd0d233502f66f380bd022604445d88baf0ba2187a0dfc2e11bad05ee2328de6817b02f46e986bb037e37542238069021e373404480bb01fe379c23384611bca377c0e086df0e220c3c0bd46bb8d762d3469746bb9a1a301a247cc0d1bad06fe0df8dd9091e375c2efc2e11689123e22380bd1ba601a40878dcd011202ec36f87111bce03fc018846708c2379435d8dde837f043c6e6811101fe00c41978de70bbe1c440df846708c21c3c6f241bf9bce044c0888bb1175e17440df41ed889e448c6ef41bf8066379c38a810f1b9a022405d81bf017a374c03481110056009400680e3091e1bc439f832f01fe00c43778dd503da2ee419588468e1f377c0bd83130e1d123e2478de508a218669118dde891f1fac6ee844b1bc2123c2278dde891f18642478e1e8fd713dc4cf45df9bce1c540878dcd037e02f46e980690112044c08880bb17622ebc36f87eb1bca3a4c22584491bba377c27b85df272d3a4e6f3810f1b9a06fc04480bb017a374c03487150dbe00ac012800d0fd6379404c8de08fd71134229919b1bb91c56012802b001a039468680e308b63782387cdd50ddf0c6c13640bd997e02f235dc17b060e09b21e3c031047d02f6018823c8177379c05d828b00620f1a05dc28b004a00ac018800d1ba60a346f38dd50176099c589861a8177374c1468dd50516) (ReplayFast.packedGroup 6 0x54c42843338702103a183c38b0b6d0bae1d5921885bf1eac9ef42bb8066008409542b1823a262a152ca89023a264a151ca7f023a262212bcb4b04ae145c28c8b38851b4c8c5a342579696095c5b04259890a3f8212bcb4b0a2a2d0211bcb1d16d908c61188967129e141c4ae4235839a4152119c2c916dd08c611890db128908c62898940845f193c32e82f2845b44fc2d1904884531984340903d26560bcc9108bd12165089e1ff8fd10a8508962cd886283f7356c5e641f9873a3baa0f6c60f0b91079e24e92b483cb0e141fb8b308387190467041bf8646292a0bdc611014504ee07b80ac81871a745e340bf8c222d9205ec65b0c9a0bc2040cd731dfa091c779407f825e353a03dc0f500b202c47e490f480ef10ac7a6400f82124cca006c53d04b1001614c862f0575000e0788ba48003000c169807f1ba600046e5807720d237440fd8726800701fc6e980011b9601dc0018dd9000a37540fd8dd103e202f2002c0031bb201fc6e9800f0002372c16f8d2f1b9e056403b80e5000a00340fc80811b9a20fc01c803f1ba209e410a400380ee03f46f0807f1ba6003c0008dcb05be34bc6e781590006030c05f80e50bc6379c03d86d1109a47ca03fcdd70002372c16f8d2f1b9e056403b80e500fe374401f8003052237641b2828d1baa003c002800d05fa0b4c41f8dcd01030c5482a407f80060a346ea8077019a1fba007c00305be34bc0078dd305220a341238de71bb237546e88dd706ca18b413c82b6801f373c00180c300ee031c16f8d2f001a003c6ec885b1bc208bc0bd400f8006030c04040038006003c6ee8077019e379c2ec91a2801f00046e582df0896114c6f08de700fe3792001c00f0006374c040ccab0002372c03b80e5019a0b7c697823d048603f42ee8de11b9e377457287e8800700046e582df1a5e4f84001800f0002372c03b80e505be34bc6e781b7214a375c16983650102022c0448352810300046e580771b9e06dc07282df1a5e01948ae4003801e00046e5807701ca0b7c6978065048e37446eb80fd06ca37846e78159036e02043b690e90da243948e6813b1bb6001c001843f04561f940f240818002372c6e781b705be34bc0ac808b011230f4040413b80ee039416f83371a5d003e0008dcb00ee039416f8d2f00ca37640e18dcf02b2003c6e982d50275003e0078dd902f70b7c69790691ba200fc03b80011b96373c0ac80fd1bc2070c0728065053637547ec910717b5003e0078dd302f60b7c1528d2e801f0b4c0008dcb1bb2070c03b80e505be34bc032800f02770ff46e880810eda10fc3688003066d020603b80011b96039416f8d2f0116002c6ea813b23d23fcc6ed86d72399003e0008dcb05be4f84697400180ee039416f8d2f00ca001400682b109aa373c00090c1044a003c93081650546375c6f18dd305c213b46ec8ddd03720a4491e400f8102374c0078225000201dc6e780e505be34bc03281bf048e37446eb82e11bb206e4148876d0116375485d81ed06be079a112c07701fa3784158844b089a476c6ee41ed8102374c16f8d2f037e091c6e88279078e0ada0dfc0811ba6003c16980010d7201dc0df8dd9046a172c8dc8de683cf02046e9800f05a600043a48dcf060e0d146ec81b90685020665f800f856201dc16f8d2f001e374c11886830101003e03b8dcf0562003c6ee84f71bca06ec07e8de1089a13b46f1857f05be34bc917800101ca01940f383c913fe2bdc44282270ed9079e03b8dcf01fa3784158800f1bba13b46f1857f09ee48bc6f2800101ca0b7c697806517fa377c05d8229045a279a007c001218201dc6e780fd1bc20ac426a80e505be34bc002844b1c860ef46f38ddf0b9648d46ea828d001e06ec12b40818002430403b82b109aa033416f8d2f17622ebc11890690b9637448d6883709e6079c6ee847d0779000603b82b105be34bc5d88baf0002374c11886830102378c272904b106e00047254081856201dc16f8d2f0002374c11886830da2373c07280c9018e00145d88baf02ca08948e68dd11bb641a40f882eb1c7100063bd86d100ee373c07e8de10562135407282df1a5e00041238dd11bae02046f18165239a376c8f48dd507a20a346ee844b001e177c5b5408180ee373c07e8de1056203940678005001a2ec45d784ed09ca13bc27481ed1bba3fbc6f2844b202e15f42388ddb08264644382400180ee373c07e8de10562135407282df1a5e02046f184ed09d237746f2844b037600041488dd706ba3762040c1650101000603b80e505be34bc03283b51bc2269c0008d0683cb0f446ee417b876a378203bc17b1bae01dc039800d1bce0a6412880e3107a0d94996417b82f601de1da80771bba08cc0068de108d2377c0f28dd5012632248ac8dd3046e0f1c23c423780de372c16f8d2f0dbe0ccc148823683cb377411982df1a5e37842348ddf1a161da4361845703ca374c14691a507720ccc1698b451b95079603b800d03ca379a234cde1078e11a422b4479801a47bc644446980ee003404a91591ba637741198de70532038c0378dcb07723ccc6ea43b988960b7c6978d0d00ca093c6eb83651bb22dac16a8fd9221e46920a0c293185101de6ee807708ae111c11982df1a5e0ee46e98dcf01da379c2338461028237946ef90e5011a431411bcda71bb1050616f8d2f0282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a7c3494627924a189c54a8193158204d4555817b14ca077c28c86930ff61edca0d8b3314ed189e0c98ac1026a2aac286866d0d1a1fe4364894503262b04336813515561434348899103262b0434687fb0f6e04d4555817b14ca189c09a846b129d1a460bd926e843b166c6258cfb060d064e2f88193026a2aac3488a950bf214bc30a9351043a3ea2348c5f11572064c0bd8a65026a2aac2ae821d0bf218549b88fa9101e14d43db8a870fde2492313c5870b4f077c49245858c162f1a198c33110c50b5e13b80a2832717e40c9892484ef18443eb4193957e04d455589a7152a14545438b3314ee11bc0bd8a6503be2a842c287b50d92189a0bdc13515560b5c54a899f02f6064c560417b85ae2a543768abf026a2aac2ae817b14ee11bc13b417b924a0b5c54a8673154212742d382fb147605ec13585530a9e1e444c88a870f0e505a2d3c5f105ae2a5409a8aab0aba087437683b58c2a3e5a0bdc2d7152a04e433081351556157466c901b067a1e4c52887b322ee411c0bd899083270b5c54a866d026a2aac2868aa1076a29dc34693d10fe61fec23587a30f6e3eac8ba936b07ee04d43f581930c222d944c843b5826a2aac3768abf08de0ed22c0c59b0b4e1aca1dac13515560b5c54a850d27a22a8216bc13515560ed416b893315810b5e09a8aab0dda2afc1da8581150e2ccc53b846f09461994282867f207a17c451d89d9157208ac16b932915722afc30a88af1ee6155c1eb92b28b0323cc1dac69115820ed44c8858120761fcc3c387a31542154c09a8aab0ab620dc7d94691876a26442c085530cc237bc2f882fb1572276451d822b0d220b5e33c869d14a20cf416b458194ee279c560813515561bb455f846f1542156c2c087af1f6a4adc89d49e7826a2aac3768abf08de1a4c3fd87b726a216021dac92513ce402c56083b50ce244ea1dac135155607641da8aa093cf04d4555892503b24d442c142c382720b0a376c135055e1faa348c1351fbe1faa24fc4990cda144c34893210fe61fc43fd87870f1e1edca0c900909c2127c2c0804b036e054c09080f10df21bb24d3c1351556267e2878924843b04d410e86b189aa15aa161c33d05861ac24a7c39d188a1faa13bc5810f5e3ed49b8913a843b09dc54a85ef129e08724aec77309fd253e2fa8ab3129e276455c8135155624cc8b987f30f7a49041578a14929f1a2c53291fd065e4b3c19a868714a20b2418c90e1060a21a24a2d34114ed24ce28c89248fdf077c28a858284ef2a5455f88af157224cc543813515562ccc53b846f0fde04d455589250a3209da4a0c23b040524ce47985f120822b02479c1351556145449247ef826a2aac79882778be22b0209ac135157e09dc2ab87ef158217c44578ab891a70fcc6a748afa0c64ada431c2c32059216e29984cc90a3153468b8366909b0bcc421d2d1063520fe8cf868e906f126c8178541106304649b447efa7de09da3c6c54910f509de09a8abf0fde2b0413b878d0a0a48ea3f7c5370f1b1e3453287ef158209dc2fb8ab3207a28ec09a8abf0be22ae44ec881b8b361c3c31147ef924a0c344c886690fde16423fbc3c90d06128c27c47ef8d1e15243f98a8715421e1c28b94168f1b0d7c186927084ef11ac13b9285150d12e6308917684ef24942358135095e09dc2c7854d0a9626440978a77154204741928a5109721e2c3c687c70ff649c43f78e9f0abe2a543fb85f107922b0427d8faf25a24c2451d47f78c2a3a823f7c517158217c481e85f7157228ec4ec8ab30f83166c2e744b9893640bc25c851707162b042fb8ab284ef14dc2958ac1152a2494235915f13220474944421f8a2223ca0b7c38b205233ec2db41358bf22b0409a87c10ff240ec282816e826b17bc55c85f51566166c4ec85f9158212449208a1502de1414298852b07ce2a1c54a830714ee311409a416f8bf2124413b858f154215344c88549150e2b043349299124904d613b86090a96122c0b78a8724b604d421d8385197905be0b78665170505be4c8869d030e087c528816f154109de2fc8ac104ee1fbc543851712491fbe13b85050fde1fdc54a42778bf209dc56047ef8fde152433285f91582159c25184cb06ae2b042ab87f11f6a410c19793cd0d511fde2fc8ac10a2224923f7c6a70fde1fdc40d8ac08fef2a543048a770c0e2acc8aa8531150e0e2c99f47ef8d4e20c23f5ca1506460cac52880a313211fa60fb85bf184d1f9634184fe8f97166c95b873d0b991aae35591648f374494311477b8a9e132a3a4c5a922991ce627f81070bf90c3e17982f505420c3a393cf151d7605646cc4725a5061eea38ac59b060d1c3e3ef87bf0b9d1c1602383911fa6027a37bc50d24a51bc629881308dbf112c3f446d9836e078a362c16112f11b0e0af91f68d770aec2d9901d234d1ae60af88ae8c7b176c9bf462f9b72105c6db461f9bd63b4a30cc03b008a011c6c745e3931e2a1408e89228bbf4b8487b9164818314743cb879b21821c6c1db80c10172078a2b9c4530af6135c1db84b10a3913ce204920107e9005600a86e889e305844dd909f12f1123e08186f688fb114483c44799a0e112c8f14469835a015c0d5445787164e7221fc10903090ff602b9304878f015c05743b996ae2b6a1dac55b1a390d763058afe86a748ac92043438ce64cbc2d08d21101e) (ReplayFast.packedGroup 6 0x3d4c6e282471ee9009e3068792801b055c06482af019217d40128071019212442a58549197e14ac2c4854d177a035c9e7801900520ec40138219004a04b406d840b00e601bc8e891811c7639c47378e751ce6391c0008e7908360032038c0c90e9e00640138071060208542fa8631230231fc354407180e20064012812b004e08543a785f50c62460406c91d117da1aa206cc74f179d01c60ab807100de009400c8c09026220a43248641230a189a064c18305aa036406442d58a9a20e206cc2d502ae03643a7807100de207435486490c824612410c15902a62dd240ec15705aa060c06b8025003209f41428d29107230540d6813123ba14c43a3ccf1096f0f8c2cb40d985aa1d3c31380c901b21aa430784b681b3153440e40c981b2032415c462780e201bc324864105e912de86880db01b201cc038861b250e17ea16ac2d510b9060e16a885d102e1d1c41084b7003200940c6812b00de01b431381831c7635240ac8e568c4f063446485310a92324c5f58891111a21fc43783850cda36a43134183803200940c6812b0e9e0324038806d104a060c05786110d522dd41238bf08307055c012818d01ae01c4037882303060b241a293df0bf5208e00c8025031a04ac000807100da208a412c18d01ae0324038806d004a00649e7854b015e208c00044b7803200940c6812b0e9e035c064807100da198c3078c990d5247449e7854b015e12dc00048239cc2091c72848218032055c01287470e9e035c0138c190436183c35493cf26120c9442f481d80da01bc01280190256353c40b47478656215225bce511c92091c5fe42d5a63a0b5429884b7004a006486946af8232353a25bc2d50a560b4c038806f106620d44128df70fe61fe436486af096e207465644b78f0e14c42958505104a208c24c87470b26457c2f5854b104212da357c83502ae155c68891fc85ab226c4228cd9106637dc3f88fb50ff21b24337807300e201bc41288c711723b2c7b18f8505aa137c35748c78a921d1c2cb489b906a2116037806d03f5210629b903c90531d3c0648019182a185c44d4821917220a48148841104120a64228828917330f441285091045226e5c180b09097212c46388b9113522ee0388dbd1d0d22e6038806f02723afc038806f00da04e44718d5c90cb04740ec822b1cb1055e435916302ad210645c88bb180a21020abc15701b247bc5d485f5082230242a5893682af205c43280d900e601b443c81df184e146428a81571b7e47bc3188ba90bf20fd446784c92451309e432881710f2077c424806f00da361c80691e5184e091c7884c2790d6009483a8c270609338622583b699b34fbc83f4cc382723aba0abc06f00da2eec6ac81571a8d32fe2fa893690d721ac40b4cbd8a723ca2656d2ff1d7532ae0dd81e290d701bc0368025003221ac25781311a9d21ae037806d10d607ec293853109b930f628b8511118d30e62638b50985319f434d4c27a3d613722d2c52f0a6e13722c0c5a50b0130962849008981b036c06b857498131524a0a498d931a2842603c55109a52dae5b58622980b0474a0c4a1d8cca2cdc26189248b5716ac82e839b0b9120464088a210a1228725fecbfd221526de4db81950322398a4dbc001031e384a4d9c9b70abe26ca5fed40b0336063c6f94b6da0c22db454d43938836011c1b5817727d20e4a5fdc087011a37fa23fc68709fe47d432a865d08fd2fae2988bdf8a92134a5edcfad09a111fe89a847e8463095c1184bd7896615ca5e8c4d71d891bde33686f68c3f37ac30f8ded08363b6247ec25711f92f36083914902952ed62d1906c976319ac8504baf82ba3cfa5d2c15d1e3523be28488ee971728ec6128be6970f024c9264b6f89b206f25b6c55f151d2dae20a85fe96cb3ebc7db91c896c30a944934b4d9fea06f25a5c1cd08be4bc482b4b47815618449794b4588c246c25a0c4a702552ce69ea865919152bfe338855b0d5d2ba6289902e95cb149c0974ac982b6350a560c033004204ca3ebcac10e350a8611782a10fad2b0686481bc85470a8c48e4abf894633c255cc929132a04745454ab38cb60c3a555c291051e3d5a23ccf211e4635ec7838f2706d6013423c4aa1867a44ba54aca47064a261a246c1b509191b0e0da86c2802b010400a4a878ce64cba53bc6812741299634e9032905f16d441742018b6a0802528c5310c09216e2a4885a9477112c5824a1584f64cf2002c0fd000927fe2a7913293cf18245da49d981ce4eba4d3c1571f41268626b8eb0933f149c6564023805e008a218c1c9210103de07b843080a701b402946b981da1ae24a7c2cd18710e861bc83a084d719cc135494582ae3972011c01b004518fe2a5863e92670b2c7e7492580ba40e2246c0e9281106f60de93ba80f70a0403d440588a210542be8405091a201a479c54b0b2d218e0e68109034606123f5c15b13411f5e32792368f6b1524299858e8f6704a409385ae8f270e7c21d46ed87e20fac62245a78542090a0c9c38b0a264f620bdc5192016411a09ac13515564d440c98ac1026a2aac499817b026a2aac2c1819320162b020bdc17b14ca04d42d38aaa8c4f064c56081351556189c54385130dda11ac2378a770d261fcc3f58ab303262b0409a8aab0c4e2a1c289817b19864b4c93846ed83262b0409a8aab0c4e2a1c289923a8d23)) (q (ReplayFast.packedGroup 6 0x9cc5164deb92420cc45264da78aa24ffa684cda716f50606015818089bb144c26e45458aa61512188c0f106211b7e07686de8987130c6844a658d4229925fdc08917f527fe25289fe8e9b1a7c3a6828896231a840278051036108a617d822890731a7441c496980ce3f9a247c163091d000e0dd800283fb091c0fe4949929225a2188c44b16210a3e1478310905b4cb4416486ba71621aa6f3c3211225379699b84a18402289a139c27309422cc26f1cb09130224540ec8a5e96130ca4936898a925f42e409a492d925a142428b892e925b24b42888b089bc3182c9db4ddf804202a402f92f29bbb017c1d84ddb8d060f2425185270bf9376605380629baf08149294dd58a0a165c1184dd387921a0c25187391951253e4a780369637153458d8c149ba30cf452348b98a6222e26e7c531167e087a6e6c0a31a5d0b561c282d49a7b028c5674cad94ce0c8452948ed995a2982475c8ed188e23aa15fc281057d2cfe0a6938b094e48c23fbc5270fed256e130820291df23bc59f851712b525fe69e897f12e52426484832b130a144c4c5497f864625fa6e5ca970a22249a4cec329133936fe2a48d8e913b1a7444e4dbd8a4e32a26dcc6650c161a7488f889c96bb04ac01b839510bd2d565aa8b5c902701740d4425fa5ca298a0c0c033003a20b4409825f0302038a1e7c4fd079e140a580ce611602477c7724af18cd62bc26dbc32314992b8e4b7832b1385251e57189469b6715446c74da78146289a514ca29064628026c7c6830792149c25187390f4935ce01984a90bf9350e0e981cf09f52b3e52683231421289e5678a27140934fe3b984fa9a7b0cac1928a0295e319b43378af09a7718445ec4d2f942e34b61918a52909f19944274d2b8cd21ab2690ca170656264a68fc1071c1508ce11982f89a3b03d41e3412d966e04b268bc05900ba06c268ac60f223d344616493069693284c191832b149e028c4c7496592ca2d2428c894c9a1b29e409a83ff1545342e2cb8493114934260868b509a0f0d141824cfb81ba336606582b8999f0a5407e82b8998b03340708494997f149c65f84fc926f42cc49b4cbf83a64e4a585ca5b0642291a286cb090a1a2c2a59dc687094630324abcdad1d1e057c79442e5852a0b924a4c957167614444a449578a2e14244ab4cad86422932649c5271e51258e2ad8a9c928f258c289894696d30e544114219806a008410c4b5d96ba2da2644c6bb2771317e204807c98ab271c19189c29897032c067857085bf0b241a280a305bd30f60659316984f0b241a282dfa61234a496882de981b199432f86a109992f6e3328627108d2ef63c38c4a970f0d3c1a880e296e309541444b5b9d9205646d54b53822e42c2589c14502552b5677384cc88ef19a423b4ad195a224642888a7c95a3142428b891a957f0e5401b4a238c5e165a24fc55d093d11fe0a2847e9087210c17c4a1d85920c6c85982f8929f049c42f4937820e397a492c94f196123ce1a680e290e31534334859708d621c21a3c3471059238e0a9930e918f152446348cf870a23262928abe918f14942c848bb891623ca234c54d06ce0abc85a81d30396457c0cc81ad08d2333a45cc30110a1229e05585530359214687d885106190b562a982d491433b446d981591e5d09261249240913b161405145898a1a1622427c4a3109d094e1298c369137154426981b100b634b2448c89d11223c440ae8ea4912322746bb488d9e6a3cec79c48839106223420b84151c4d22367be841b1c51006600c8d3f082a106c69e48839c563e2c20c8f7e90ff333c2cb4879839e140a439c28910df03d415e43179fde0c5a435cbf3035500360068a1c90bf00345ed485d801a2e1a23fc00d08fd215600689248f6700343d94851801a21422d7c00d0b5d213e0068f4e909700348664099801a0262424c00d2325211e0068ad4908b003462a4839801a436241ac00d275920ce006934c905b00349aa4829801a4b02412c00d22d90d1e0068346904700345b84175801a05d240ec00d16b51b5600686d4902f003498a4813801a288a3e1c00d226d1e4e0068c888e9f003458946e5801a2b42363c00d16a518e6006901e81c70034071462f801a3eea01bc00d006d189e0068fac8b6f42343e445a59db61a6476345898ab247522a2c4b9105d14b6170937889c718444d144dd8716064c31b86390f8616da1cccfcb18bd055e28b815685ab02ac59881af07ee1512139c61101560a220c1c3ff228d055e7e58cc481b73f2c3ee40c987321dea037c04504e607ac04e86e5108d01b6083814a804b138c0a540198c5e34ea006c849003200342f8888280330064064800d030614b483f855702ae44b417d822b0bf222bc45340198192036c00c800d004a47ac09881830a5a01bc03688bb1b7a3ef206dc00d030614b483f85570be217e441688af10650326064881681af136c6c040c985aa060c00c8025019204ac606830c8193060c064854905aa134c00680db01ae0f8c2ba87b481930b544358157001a0bec0128019026203246de84dd0a1617c442544dd909e0032064c019004a04c406482d58b4a00320c1c00d1026155c97a84dc81b30dac1c840c980de01b4806400d801a2122039c4150a7d003640b800d1a2a009400c84dd114204c4439887901b6035c2b8855b0d8d01c628693d08053) (q (ReplayFast.packedGroup 6 0x13fa5b2c6830b5e179231ccffd0bfa00cc9a145678ad2159c31c48f9867a23e2580cb011a612d7e8f3824723a5200611588fe8fc71f8c4008e909643132c35385c8963f3b7c0aa8e9e8407080c42e85e496032ff41238b00963b42cc1774b0b852e0ae257bc27926cd2bd629e840495df00f401d800095c311642c84237963a08da1c1c65b070508de5af855f046d2b7e2ae88ae95bb0d9c85a829719b11c3e387934095b7152429b84a30f4a19fc96383d10e712b66422881d22d12b5e2a48410948b1ef4846916526f60aaa4cdd0010b5e211a4ccc415083638c216ad02f22e2046416a40938126023c14449978b3a36a46ff90fc92c74e5c1fa4479859e09841c6c31f284610fa198c135066211e4488433188f20cc428b838d12c62b64194899692c70e3419885190a2211e44b18a45133226744cd4a4595b62b7c4cec5492821258e1c683310a32144423c89631332266c46483850cd236a44ce499b8652266a4ccc511065226624b1cadb15be2b844648b33070a2b5c0c18adc871b0cc428b838d08f228ba1c6c33108f214442a8838d282228c21c6c3310aa211e42888519071a258c4648385279628da4b1c51114610e3657a8aef1b1e4c0c1c68af68b730e2c0c1447988f216e42ac44798b720cc428b927312c60cc428885b90cde152423c868f0ff21f1c52294110bd6273c9d18a92948b19bc34787f30f7a4fd4464838522ca49da23cc9630662144423c85492822296a23cc96306621444337847892c70cc428c85b924f1255e48c8513123d16e62dc866f0d1e1fc47da8f9a8b7316e448a48cf8a32297a2dcc3310a2e29644e483310a32144433785510b721a3c3fc87c7282217ac9d18b208b7319bc52f847994c2296c4678da8866304d4198891108f20cc49a78a2a88f3255c23c83311c7111e623c83310b7111e62fa833108f216e68d08a3c88f30cc423c8a370d261fcc84687bd0b3a16e48b28a2f040a0e147e58df288f31a2c181833112ae182c34987fb0f6e11e451a81df198e28ca4abc33114551d063318d1486632d94198866f0d1a1fe43e389c9274617ac531433192ae49dc4ab855916ca1d04337868d0fe6255c19887870d160c0c4c08c05025e296452d811d0a563a3a3a0c9570ab20cc44ab866f0d1a1fcc3de91650e820e14464868b06060ca46e789868e8319bc34687f30f7a45941c288c90d160c0c3a0495796ca298448a83310cde1a343f987bd22ca0e1487e82050b3a1534846868b060639741398a571f96296498187419b9e296a250d2ed05110cc625083310ab3308448a43318d160c0c19884a10ab21d04097866f0d1a1fe43648b091cb618945b04741825e297c4c081d914b2047472d45598942156434583031612324c58545598d160c0c4c08a5f03b20c9479485270ab2296a250cb65122a0cc43a0866f0d1a1fcc3de8e5d211a12845308e0f1cc112862508a608e8319bc34687f30f7a297c72e868b0ff21b242fd8db314ce1d049a08a568e8319bc34687f3211a383c3a08b1f07da255a3a0c39d18891b2e194896e8b9f04a40938844866317d41984479a76e392c23c8ce486630cc493b83310b9e1d0498d8921150619bc34687f10f1e1a2c181896315221b2c7398aa68d9719bc34687fb0f6e077c3f785870642155c2358a4d013602fc54e8a73197a1b2a4b1c92104d62a723a0c3310b9e19bc34687f11f6a1a2c18187411bca182c7148aa712c630ea3a0c3310b9e19bc34687f10e822a446f58db91bc911e61f487288663173c34583030662291465a868b0cde1a343f987bd21fa45941c284d508f20ca492f92730d3a0e644c1852b24ba2e0a23cc12f040a0c0c5848f291cb60fb42f783f307b6178c23c822b0e623c5265ac66f0d1a1fcc3de9165070a23245848c92948b37942e78cb506621a2c1818e730cde1a343f9908d1c1e3a5c1908a451bce398a74bc9190732245a731ca81073229c26f3c66f0d1a1fcc3de908d1c1e45943fd87b703be44e42c385571bcd291652283991485379e04d8cbd198e29ba65ec4151e4932d6198866f0d1a1fcc3de9165070a4922198c66f0d1a1fcc3de90fd0b9e0cc465a8cbd06521d0a65ec66f0d160c0c65e832924be49cc08b869d07322e0c4c14cbd961232f265ac6651616152492f927b16f52c2e345830306422c2c610c32911e92c2e58493f50ab304e4754814d1ffe4de49d5811106363cac524855914950cc62e7866f0d1a1fc43a087f318422c2c2508cb504020cc265ac68b0606398c65a8617822e185a65ac3f30e511286337868d0fe62c2c846868b0a72255c48c83990942383c48b4b0b961629f24abc68b0606087c4ab8fff27162f02610c66f0d1a1fcc3de9165070a308465a84a08663379c1988a032312271a65ac60b1c9530862e785510cde1a343f88fb50d160c0c250886b1d2e308465a891e9d2f1fc47da8a8f20c230ea610c13918421612749c1d9192530164c08915180a2962739c52b1cc7497467286169cc345941c2866f2492297c52b819314b1397653090fd1ca327241048a049c974edc32a91108b9f17bc531866f0d1a1fe43e385a30b9e272271cc32912f938a69db852519c9389e30a8f949c1f494c2ce92131bff08141c2827296174234929859d24263f2c102838514da09cc1008b0a92af087c9c589569beb189c13091ca9be7) (ReplayFast.packedGroup 6 0x8c7aa9423041d02f62fa84930a9a08cc116868b017a14141a791190e8212ec496896d10ed12ee331894303da16b418284ba92870e5c1d3881d11df1a1c30783d104720c141788d4321291d062498741069f08cc51385f5017a14142498233045a1a2c011834f0d0e15341828f5506a2083a1a7d2cb11dd083e1a78a22817b17d4119822d0cc61a2c4ad89430c1e083c0f6865b0c9a16b411c83050b9e12ec05e8cb102864252107c94304661a2c2fa822d0c1e09bc2da83e707d60f8c1828f451b5a3e3c1078f63047308e490f49439286256e249854d046608b433193fd13691f0e30782c9074e1f0c422823912b526d616486930fe23ed43f9908d192e4c1c447494995c2165a4a1c233144d22261908a5690a7015c6b1483586ae1fcc3f8927124aa4dd496a4493845a08cc24945cf860a1552249c49306ad12ee90f86870aaa02f40e7909489271fcc3f8908d1f6a49c492a8d1125a908ce2f584bb04660e8c249860f1b4e38e4016808f254d14362a890fb0a62288a249c233074612ec92485f5262633ec2499349046617d498984bb074633ec7078493a49215d46a8428d8cb2173c9e44233a0a612ec119860f051a0abc4a482330c1e12ec14682af069b1a4c3fc86c90c4a1a4c3fc86c90fe61e8c4a18e2915590a363318e4f127108ce1168233069a0d141a584bb0bea0a34249850d1c1d124e116834d06960cbc25d90fb0c5e214c8af428d851a096e87d862f04b508ce25d822d0d1608cc2fa84930462383a249ccfb26261a2c1b38493106a4b2c44448358cd21a343fc86c90c4a34ba249c8351cfe124c8af4233897608b42fa82331c1e25263348e4a846733ec343825b0a56124c66789b51ce610c4119428d851a383a4a1c625151112ee25d89430459155632c8653156512ee1b384bb0746155428285eb045a25244bf860f03da0ab432c85ad099e0f1c953494985924c2462b8ad88aab12ec1d185eb045a25242aa8e6d12fd252625d85f5074617ac1168b210c1e07b49ca865b0c9a210c4a44b218bea08b467d897f05924c24612803103092b6696882f90c9e193459045558c1e398c0f644bb966a17d425d8deb0aaa2b6259ac5eb0bea2cd2587c687161d2cd625d822d166a25242aac60f0cc615548bb4b358d261fcc846897f1a52409c127934b169125268d09266897708b425d8943868a17d456c48538aae47f225dc9430bd608b425d85f515b21a2c1648d29049e4384421868710a62ec44a444bb8976250e1d191110cb207b42a494110bea4c4c67d8575257912ee11684bb0c1e0abc2f589430a562cd432d864d0b5a487c6dc834506ca0a74658801d280536e64218ad8966b0f9c0f6494389760abc1168943068a2b624a1c4bb055e250c56cd2cb24cd250e116812f097617ac15782c91a524c2487092d110861934333868703da1a341c283eb0fe640343c3894322e220fc4a644bb8bea12ec11685f512fe26d65bb8d29261242f4149803119f64f3c51144bb8a5608b472e86691a424ce4813897f1bce1a4c69487f30ff2093c5d88787211a1b242f190e7097626d46dc8b3487370ebc1cd8ad89d2f154409481b09d2301f41b287289cff4c240be85749ce715348a74e0fa472383a736c69d05920d147aa8e6d0c9a45a2736c2c9068a34a43d58b0e9cc74e5405e4e618a92164c2cb852506593976613897e92830b2c4a04e4fa03201f2707c0a31c1e3732408c063006d1436286832310210a36146866b1c9720fc4b244b787ce12da412c3a7072e2092707c1bf2682383a633c3e318cd38e62a881ed0b9e4b6a714cd0d25562a8a707ca070646290a418d365106240ba56ed2cb154519be1808adc837f06fc507422d8bea4b2c51e92cb13b604d433785eb1a1a2aec115822c9bff244c19288f49bf7283419589889bef04d44868b489be7074c2ba4deb9bce145c99c4de7920a0cac47a4de59316373e1958a0e9b730cac09a93571425363e0e680e28473438411c88729afb1a1c32f84ff05c201f26b1d403078e03341364d51861a33661f6915e868f098c1a34c57a1c24d6a612d0bd06ca0c625eec55b02f52d8e287924e95f739fc6a882471cd9288606593868dab1b5422245d38ba647d24d8c25507e210f2487c02d005e16ca485c90b121d26be66292b092c325841ff893e935b336421f42bf9fde2f7202cc059057d25461ff92c28cf319e44d6849d135d16de89f85b7274524366fb9327274519e624d8499136119de33c8af30cee2bea33cc6790cf62d8a485c90b121a1444510494392a230944a14b478aa62d1a621d2e903592c766fd8e4f000116ee1c585ba87fb0f1c1fe80cf1a2904ee9798057027602b421d80cf25c516662cc8c56961f2c7418d4afd87d6132a311c62320b2310a4dec62312c711ac522493b92c610ea286c50d0a12144c58741d783ae24ec0ef89bc934b4a5457e843e927724ec0eb89a496af18242438b2f873a4d4a57ec0dd04ce508a4b3c38b25760c1a480c90102ca056c6b149019afa0574755435b8632508c1ad488991de22220edc1db12010e0e32e838287730ee419e8b5715f9075e0ec81d7165d076e4b381db127534c65f99183063534560b883f499cb33141fa48798ca219740e9887888af126c22b4cb58ad632d265ec6710f3532d64458f929927194432e8c0589fa0f6c2814b8386f6)))) (q (q (ReplayFast.packedGroup 6 0x2bb40e68407054e05d2302c845033a214c282860490a7214c0ce868b040219ba429c2af033a211445d85050d160804234c30108d121163a080b08f5700d494b4709840a1c221e1c217016106760ce833087070f0c1c14779890a152c43d419d833a1de442287ab0a9e184497b47ab86ae1fe40ce87f3055e1f843fd87b70f461e1c3e38357108a06743bc854b0c2245dc3fc87e1055e1a2c3d54845833a0d5c3fc87e1055e499a0cec19d2596348241ac669026a458496589da900b4b2c697419d86ae1fec3db87f30f0e1de4402883512fe491c6fd8dcf267224240ce8ae8906b0d5c3f987bd0b6a20963a190fd132120163bc848b0a9618241ab87f3148a409a0cecdcf033a331a3e3c99315462a24556851315d243c40c78cc68f570c040978b6117ed161e28c85868ef303143a0c2050cd224ba384cfc30269173e32e91108b7b167409a40c5818a008c93a80b100462984062c0b1018a4bba09bc853094103160588779065203144c392710b3a1f0c4c440c581621de419485cf0f564a742de86690a4e128c194927124aa0b246d4868f106a0e143fd872b1b7a1c243a08c21161204dc062477981621de452d92710b3a29743e1c55f17651de605887ab14be1374939868b122a26043bc83051d251eae05892710cd236a41c2838b119249ca3bcc8cf12291666464859922d11d064c5851911e9173e05883308b7b261426e89828a23282c1958986897716c44a040c9894a0322249c6a10ad6165c242937d00fa12046f943a7894632fa1ccc0f117a50e5e6e68d2085470634151407ba7e201ea172c2e505f10d3e0d681b10212423a1a6c32512f90a8600e81848473030c117c27d1a51064e5438a96816302c40c983570ff21b243f982af045e4b2c53c422f8f7a04d48b2859d211a2dac09a908d1a1a0aaa10fcd29049e4d1c09a41938162008c15792cb156902f687e81348163087c05e83570fe61ef40c98023016208bc11c8233139508e615083570ff61edc11c89d318aa22744e889db0ab6240c28c924a85430d5c3f987bd04662b8a117c193004602f410f822f054214c4604887113b50a86058823986ae1fcc3de8232845f008c05e8193043e02c41ab87f30f7a19a4195896f0e863b547e283850c76232488889870cba26242af877912fd02c650380b1141e08e42a889050a3208bc501813506ae1fcc3de87f11f6a42343349165070a4c0c505912f0aba0c248078415186d08be507889d141a0a8450b40b1816214c46048871142d02c61ab87f312fe309c6948293261202c41c28beb181226b210fc1930046087c1ab87f30f7a08bc119d103026908b653a838b1509087e3348a0714120e6428b8904832702f40118a11131a08b40c9821e845b0d5c3f987a31b6e4c245398a8302d22a749b28134843f0d5c3fc86c9045a29ca0c9c5510a6221c42088ab4817b064c10f80bd04662b8c4e589d318aa22746d989db139e11bc03889d0854311bc23b42338046087c0c9834d0cd20a84119434d940e02f410f819306ae1fc47da8a0f069a25fc5148db314162a84501434d817a087c0c98357141e1fec3db868b047222746d9890b20c2492c50b4239941e379c4b98bdd141908ce53983570ff21b24508898d045b2a9c9a08db7113a2ad20c9c21f0046064c4ea89cb13a613744e641938046087c334822d0542008c1ab87f30f7a19a45048a0703260e2c9f985bc845b34f41198a10843f087c011822d045f0d5c3f987bd13aa27344e593fb0269087e05e822f0d1622e410f866900460a844c6421f8d1622e42988de70d160c040118dbf167e087c7a285111415087e10f93be845f008c117868b06020d9c428832f0a0a20142ab8cd8845f0d5c3f987bd0cd208cc508822f26164ce46f5839884670d5c3f987bd131a3b5419593390716260a117c74312ea16f205ec0bd046608bc57142338cd20d5c3fc87c7004608cc11c82a1a2c204d211cca1303da2802119c3570ff21f1c5588a3703db4e8c09a40bd817a07b4116c68b11722b8a0f6c023017a07b434585fb0a0a2b5a0f6c0bd03da1a2c1808233041208b2119c5311e8908b63458023017a22e40f6822d0d160c041ab87f30cd202c46f39027070a494c46493bf271614c410fc21f141508b61ab87f301620e145f541ed80461a2c45c898c817b008c0f680bd045a08be0518c54845b07b401180bd014637dc51440bd921219a434687f30f7a02f44c6933907164c2c3a18d0f135107b6345830103da0d9c14b832f21f647f42ab915f092233ec31741ed8d160c046f581ed1bce14ac1f9836726f201fa0f6c023025e1a2c1808f451d1e2edc1958742817b1a343f9898d01631ef446585bd0e860cac50940238bd6124c05880230746226471c4023892602c43078023046608b4331868b0bea02f4150822f03da507411c865b0c9a16b411883050b9e0bc40a2829d108a0294144422f816217d4119822d074e0e5c150941d103a02f428280230d1623bc11742a18bea02c43078233045a1a2c15081ed04721934182905310d10a86058822d16ee124c11985f50f8600c48298824845f4b2c7d840bd8bea008c1a640b1804608cc684402389261534119822d0d1602f41d1853119325044888905b0252049c182864f0cb219747cc81ed0f56008c107822f05420d640588c42841f382c2c840238a9a) (q (ReplayFast.packedGroup 6 0x3d641b48f5d15c20edc8728fd91eae313614f8f66858f106c1638ac498830f747ae4b4589b61b7a3bec3d11eb9139e2738c411eb910fe2bf816522420042003c00701ea3882003c0071e290eb62248f5e833f326c64e86a8800f001c6cc803b033e3d8c5a280fd1ec2004436990f9075a3d6c6f38dcc875b001c6cc819f1ec600ec00886d321f203f47b080cb08362b14626843e800f001c1ef8f5c81e70f4c7ae400781e638840cf8f63168a03f47b08dcf1eb6379c07e8f6108963c540798e21033e3d8c06583110efe1df487290f9189a39f46f58007076e135426d83ac9bd703cc7108dcd1e29373e78a80f31c4203f47b080e50836011c188877f0efa43943ad90f91cce03645f2809f1d7612bc73e818d12ed067e1f980f507b63d745a2819f1e2936d626a8a3a833f38846cc80fd1ec2112c0728db518820cfc3bf819f1eb6373c2388de78826105c6ecd38d1ebd373e2bb8c3c9b9b03940658c4d087e027a0cfc19f1739310626a84e90dbe3aea19fcf15067e36625a2cc41168936e61ed8f5c988303f47b08f650afa3c525a2cf6518823d7407a8e21168a3c526dbc3eb1eb52d165a280f91b312d167b380fd1ec211340728db50efe11c4209841708363d7c5a28f5a9b6b00ec03a80fd1ec2032c872910713b20044393815f1ec639f4083806d09aa28ec6d6cc391eb5369e2388413236131067b28c411ffa3d7a563cac713b1310607e8f61089a032c620877f0efa441c87c80f501f2388478a8d99082e313401d89d91cfa00443938f6309da01b26b3c3d31b31310607e8f6101ca11c420a8bb0976f10247af4bb187a23d6a21fce7d031a064421f8efa8dd73fb477d447587ae3d721d6c06d1d750cfe393815f09d2347c73e42f787da3d8a13fcf151b321c9c0af86b51cf907962ce80ab280a11ac0f242498cc20b5a109c2090491084655c85e31762454a0d7c81d05ed02d65db80778d421a743078077016a08442e2827f053e0cfc22240b58cae194c3258655073e359a03bc653075a045430781af051202d403b83eb00fa020c19786eb08e906be08a90f50b8a1a843078445228a0cfa08ac1af0b8a2cc410882131a46229c0848115100a470a4ffc69d1882415a0d7cda70aa602ac4ff860f0cc61aa432a864b0ca6195c3a68d1b1ace00c45a881ae9b4f02541cf8b30940307645004d678cc6172434f865e913f461c3cd8ab889eb27b43cd84f48eab157444f8a8688fb0db420c847d0eaa027a6b1c921044a249a283c50b0a0e247a68bc01f2779286650c89dc961f345c10a4869868a0b24587886894334f0450c473784c2028a31dc3570fe642343d1855b07fe47f48a08c6b065e18ec0b487370639280628a8a00943b0b2462b8a1c9a7b2bbc19b42e58c9a196c17292249a1f28d45178a310686244266ccdbb09b2359a47ccf6d09b23af247bc8f911ed333e035808d089e43a2663c1b1035a04249cd4cbfa7e6077c658ce5114c1320e3538289052648b2621c4ed029930de030805b09412fae64184d097cf193c827494192824ada5eed1150ae92f4e295830c8687141c2ae849906852eee3069280976f198c5904bb387921a0c39c4b7384f2085a0bbc41b1fb605da5b4c449082a201a1c9c1770ec643e45f3820907252d8e85790c109be114ca129210969305340a7801d01963f92212c42308492b2606e8b48928b40345dd8ac9128a05846ac4ac997762b246a349f78a16143c4fb490189be3712450c90111412d2606582bc87f703841fd40c781a6031c15a8b730579200640088f696833d246da82471ed12cd68d4840a964318347df4b098d021a6a496c12912592bf6166902095db0fcc57e49258c9e2492574c6150ad6222c7cb425d84ba1792380c4670e012b867ae84531ec92b6685990ee95af288c32c9110956714d481e49b7936e3bbc4db8e011ca52a8630784a09453183c9ca4a238c1e16b410885c88cb3196493e862694233fbc4974a019402331a507c55720212806818902e93ff0ea471c49b587464442311c68d0ff21b2431149ad94c2077c49049098c6217ea3c4c685121102fe62280bf070a0fdc3c441e58d56079496149a99a0a40c45b149918d3a08a23b0c9d104122832179ccb120ce435c17980dd02951cee38687610e7618143b54975a74a2412114c2c9068a08a49844973857627fa4b1d1a9081d256e29388b912af04a41d293c8924b196432e89248e4b1c9446543ab8192208c1d5812909a5250e50c832314a9250687b88ca925f4374a01492d87563762485d1650269120e07e80e309060ae2484d31f020e32c2477d3e901b1233e130935e9177029474b4869868a21a245ccb69106521ee8278b4103f11e6e0ba83308ac312242b0446987b61792210c6ad0f36258c4044407a16a0d9a0bac84502ea0e740ce8175108a101c6228b31100a1082203c1750cca0674422868b080e1514234868b02ea067433288450a8a19ba203c40702ea2ccc4224407880e0cbc334934920bd21de1ce843c82eb067442281751a4602ac2a981ad021218449738b5125e520161f383ed188905d60ba819d014620140ba88710bde06740ba80a30cd21a343f987bd017a21dc62a40fb81f6158243bc5b51bee4efa438c9570a2e14645404853820e4e42302c57d27e5101e345926a82eb067487d88450aa618140558611035a) (ReplayFast.packedGroup 6 0x4f686090af076e004c09e413f81e2003c01d89d90da643e404f907b08263762082c29f1ec63d84007800704a23d942bc844d1e2a041475d87cf1b324f9400a86db031a1e0c15e8806820b06ec078844d0af2003c26c813f1df604145b787eb0e0e06343c182bd08e104fe007810908da0af40c2847103961dfc4b48f5921920d0409f446d831a06841638e2084a33c541c2829f000e094475d81d10f9e0fd42318ff684a309442348d9884a306dc7b0829f1ec603c40038041087e0d7c1288f66853f3d84003829f08090d765a68a3a853f0a7c1ae42bd800e104c20d83c71c410a7e00783e71eb64f9436d87830dae1c74368870b215e01d478a80f101b204640038c9d031a2e7471081a1034e3bec04481b503c615f47b284e71a3e14e475d829f037a4ed415e894d0d7e40aa1aec0d9025d0af6078800f000e3664032804127ca4c9436886d706be1c740f1846d0eda0a2c15e429f86ba268a0d9cb451e29036606c8f6303663d8414f84e51eb612c47ae833f098d12c600783df1b324f9436d878309622da47af93970bb23d9a263c0d909ca3d6c7b181b31ec212bc00784ef1eba0f7c6cc93e5098e1b5a277c4e51eb603647b181b31ec212bc0078a3b098e1d9a272c29f01b23d8c0d98f61001e0f447ae8f150afe0cfc4a94311801e276436d878309ca135c7b28f150622105c70f8f5e89cb003c4ec86d70f3a099428e8f5f0af211f670f8f64853f03647b181b31ec212bc00784d5053e3d7423e84e5249111f60d980d9053e3d7459984d51ec63d84257800f000e0f1c710847d1eb613961f58d992186131e3ce851d096315fc78a447d9476011c20d88ee853f2ccc7b084af001e001c1ef83d11b323d6c924804127ca10241e386d31ebe220c3ac829e867f135c26d8f651a3e3aea06cc1b31ec212bc00384c71eb60cfc20980d9080b22946cc40d9801e01049f286d30eb203646dc433f867e003c293891a867f131c7ad81b31ec212bc00783db1eba0dac20284691b32010419f93e488d3001c4524405898e3d6c003841b1c42015c1e38f15031a068477d84051fca3662202c1b501e21354007804127ca4c9436886d70e161c740f1857d1eca347c75d832120e50e3e9f2841506da0cfe6b586d283670f8c0d98f5f067e3d6c1b684af001e135498189ef1c42011c20c83910eae1d7c86086db1c8627647ae83d91b310cfe007856b0d2a3d920d9c1b326f90bbe7058f6485d312c428f41b3836611d214fc36d072107fe445879b16a906ce0ff8f63082612bc0078f15073a3d6c3bd836b094615cc7b2847b0ada06cc0e981cd03a20bbc77d8ebb020a136c09e86ff0e0e1d643a8838f0f36147a13fc1bd1df5099662d89d883ff104c25784c71eb60fbc6cc8f1501da010400783d5066e3d74369875901b1003e0078f14839f04bc095810d099506be1f88f6082f314c4097406fa5a23bea007c007001e36640378ebb02a6229473e412d800e3f92068c41b0e0901be0078d99000e0fcc7b181610f9e39f2012c007171e0fa47ad8efb1cfa063c8ce8f6507de0f747b08ae101e215f416382551c41003e03a815f02ca1c9c73e8f63020e0cfc7b28025001e13b4621814b21661e2406f8efb126a4e5c7ad8f5f07aa14f42028f60801f009403a81651ec60cfc7b2815f1cfa1c9c08380ed1eba003c77d806f01a204bc25784c71eb601041b5812b0576015c710819108fa1c1420d8f5f082648047b040d1839e063406f80dd1df63d940dd810701da30e47ad804101a205341788681025a4b9c9c785391c4243bc12c847d08163d7a096cf650a622db2068cf591df62b840328c9b193a135427284ef0ac64374377406f801e01d40b28f63067e057c73e8727020e052c0378e210a4e4e3a037cefb15c23d747b281bb01da064401d8107029613540448065000e30e47ad8b0508fa1d8c872806f1ebd003e03a81651ec60cfc5708f650376057c73e872701da07240078e2101a2063496840d1a16613547ae8107007603447af8c391eb6390c20c91e081a3021c85984d50392041c032800718723d6c582876321ca01be87c90e9158a0a2c4258f60804b01d40b28f63067e3d940dd815f1cfa1c9c08380ed00ca326c64e865d0ca2196c0968e21010e00ec0ff82e905920b2c7ac8c391eb601bc7ae8ae1004a03442188efa81a33d940dd80ed03220342012c0dd0516009487484d521ca2c12068c1691eb23d9403281af189a3d5c555817880df041c64d8c9d09da052c85980d11df6064423e8f5f06f24e5c42a84691e860a7c0378f5683ff04b4710807502ca3d8c19f8f650376057c73e8727020e03b413f918317e64e2c62180dd1df613547ae8ae1032206be6d68efb1eb200ec7b28065000e11f45828f5f0ec6439487c8fd9013a3d5c1378f67231e0ae2096c65b0ca201d40b28f63067e3d940dd815f1cfa1c9c08380ed00ca326c64e8057035e073c0e48efb04ca4e2c62181ff0a4e04b20ffcae109aa3d6406e818d0ac607fc13d82668ac73d747ab8bb91fb2004c90e426583923bec04481cf1eb2037402b808f1eca06ec08382c9059620740a3812b06d206341328f5715560c4c0bc8b0d0a7a3d7c1bc8f5d15c2438a0bcc55f062602240bc87110ac5099613d8264835f015c047865b0ca20cfc3938c9b193a09fc01282e905920b2c0d784d509da))) (q (ReplayFast.packedGroup 6 0x39f402180131ec6048400a8e7d0202040c75d8efb0ee242cc6da8f5c80272b1437086f901d612cc4bc801301a104fe00a8e7d033615f409f41bda4364b420dac00710960a647b34185802a39f40c28d9901da123c2b78f5a830b005475d8e7d0206003c1f28f5b12f21bd485793c502f30f647ae4133802a39f4081800f0ade3d6c096c9a126ee25e2092c4d509be42cc75d409f87a2027a082c0151cfa003c0e881cd1d763c5477d818f0db1027e1ed809e81b34f948e38b68813f005473e809f1d7604047ad8f611ec6003c1ef8d9927ca1b4c84e8124813f12d478a8f5b1ec6005473e84b3002a39f400790b311f6063c77d4015802a027c09680d91eb604cc75d8107020a3d8415e818512ee36640da8178830b15242cb4105820a11d2099c1051eba04cc1eb8f60826711a46cc813302123bec0828f5d01b23d6c0078c9b193a4f943688f67215e178426a81bc8267027c0998efb030a3664028812a830b3c5406c8f5b025a3d8c04f80150aee003c08686d70e3a12341118e2082f30e1c710413382663d940968f6309b204147ae80d91eb6027c00a8577001e3c542ca83d91b32043436b879d0a3a12bc097413381b204b404f80150ee633c4097410d80820042082c0d9025a3d8c04f80150aee003c08284af0a92132c08681331d76136c9d88797215e2d8c0de86eb1ec904ce00a81050a92036409684cb021a23242578f5b06d63d8c0078f150ae60bba082c105000e005409680d90766121445283f4820b001c04f83c71c420ecc0968f63002a15dc00781331d76136c0828ae11e2a05e49ed8efa82f31f5c2464133825a3d8c06c8f5b013e003c4bb8d9913b21b4486089a11eca36240c24105813e04b47b180d91eb600542bb800f09b62c143b38ff30f3a06f42908efb018a042491940d9825a03647b083e51b32027c07b8e2107a23d7402f8f63001e276436886d7215e1c743ce8105095e04cc08381091d763bec26d81bc820b04b47b1809f002a15dc00793b10a3a3aec26b8107020903661e88f5d013e003c00381790efe441c06c8f5f04a238844ec840484a310ac1e3417987a23d7414f82c7025a3d8c225805f013e00542bb800f08d23664077817904a211c47108f5f082627641d886d70f3a1714062852109ae11f2163c09f1581094600a857701de05e4128847081b304b47b190e501b2390a14fc12d013e001c14f803306e603247af8c2f1c42105c0da83eb1b310a7e2578f5d013e003c00383eb1b320a7c3bf910713b238841ce83c6853f03bc0968f63089600542bb817908e238842098310836b003c4ec86db0f061b5c38e80e7013e00542bb8471089a04167b28fed020a3bea0bcc09f01ee3d8400383c7002a15dc0778264825b00540bc809f802a15dc007818d013e388402b81a11e2a3bec0da829f1eb60b1c7b080f103c61c6c88393e5025a3662163c29f1eb6027c7108f1503423bec0da8015031a15dc00783f11b320104076910903c50a7e04f8e211e2a068477d81b5031a005414f82c7067f0f946cc42c78aee003c07681e30e36441c2eb8d611e850a7e04f8e211e2a068477d81b5031a00542bb800f1ec203c40f1871b0e3e441c3c1829f1b32358413280591e850a7e7b0829f1eba112c78a80150aee003c0c680f1000e0fa41638f62853f359c04f8e211e2a068477d81b5002a15dc007818d1ec203c40f1871b220e001c64d8c9d1ac23d0c455893884cb104c21583ad08e1027e00a818d0aee027c7ad82651b323c5414f8f61027f039c00789d9027e1b5c7b2871d19550a7e14f8efb1e2a09946cc809f1eb6005419f83e11ec50cfe04880e7031a15dc00789d90dae1c740f186e903723d943638f58853f025c00a854d2599099678a829f1ec2005404f8f5b04ca001c1f48f63031a15dc00783d31eba112c163c13d0f9e3aea09ec1b70db2136c09e8716853f027c1f28f5a84cb03ac1f28f60813f027c0748f14813f063400a8577013e3d8c14f8ebb04ca0fbc1ee8f611eba112c1634265831a15dc0078d991e2a099436c429f813e3d8c00a818d0aee003c0038107233a3d943e78d991e2a06ec56342658e36441c4ec41859df600542bb800f13b21b5c38e8105891a3c5204fc09f1d7606340828413083610647b0937d1ebd0416023800f000e06cc3e78d98813f011c0c680150aee003c08284db1eba3c5436c871921f2099404f4105802a011c0c681850ece1b8c082809f1eba09962098419176d06160c680150aee003c38e86d91e2904160238577001e390c7af8f671e2a1b6438c90f9013e104c6814015993632740828015084a06120d9c9d901ce2e6a0c2c105002a115400386350929036626a833e802b041417b800703661f3c6cc8f5f020a003c1eb8f5d002a388413284d509ae3d9422c81d10ad900567af810507ae3d7422781851eb6001c0d987cf1b320104032808d011e03640c681a11e2a3bec0768011002a06d43688f650eda11640e8827f8516038a06cc05701b23f8c0d9cf5f030a3d6c0828ebb07da0f5c1f88f631eba366426d80411c86465c36d80111e290616082800f07c20f941e68f631b323d740c28ebb09b615bc7af82651c8638843b380f71fe6068413f418581b25082082c0d9020a3d6c02f941f1d763d8414f8f63020a3d6c0c28f5d07d606cc6cc4251882e38820c2c1051761) (q (ReplayFast.packedGroup 6 0x15f407880031ebe114400a8e7d001e001c7ae800b1eb6012c1b6841501b211c46cc877f07ba1d6c4688f6280171df4003c009002638840028f610afa03c40dd80031ebe003c003836f00163d6c1f38f6309ae33843b390e50e3a1dfc05989ba8017000c7af836f000a00247b0857d01e21144007841501b211c46cc877f004a43946704009800a06ec0018f5f002a39f400780091eb6012c005804307de0f546cc8f5d01da0cdc8838cce80873d8c0018f5f011a00247ad800508a206ec005804f1b32005473e84b306da003c1ec85731eb90096002801509ae049426f80251ec5002e005800507ae3d7426b82f6801702dc0058d99002a39f40048f5b0096000c7af800508a2003c19b86d10dae43043ce8b051eba0f547b1857b2099002e0018f5f00123d6c1b68005002a39f400783d907de3d745eb8f628013002477d80910016072419f80031ebe001400a8e7d001e001c032803d01da0cdc36880bb0516038c22d8f668017001400a8e7d001e3aec1f28d99007a03b419b86d116c60342004c00500063d7c00a8e7d0a7a1b0c19f400580063d7c002844f08923d747b08009079a3d6a004cf650016000c7af800508923d847b38f63002a39f40048d99007a0044369875909660db41c8841907f23884361808f1df6073404c400980063d7c002844f1eba112404f40059ece010c7ac81b900163d8c7b280031ebe023400a8e7d000e00246cc803d01da004406086d30dae2aac87c871d10ba001408281cd1c4215fc77d827b1ec2063c24783771eb500261f880151cfa3d947b3800700863d6402c800901ee2aac42e81cd1df6063c08181d11d7606e40058f63001e3d842bf84f1027a03cc7ad400980163d8c0018f5f002a39f4033800900d63aec7ae81011ec20f4c7ad84b3082a01ba080c06b02f103de7b28f6708ce010c7ac81b900163d8c0018f5f011a005473e8007231a1db487c8717000a388404780f7031e3bec0e6829901c503de0dc80031ebe02343b68717001e26ec0d740058372005473e800f0336004c60d81e104de0d7c00240c180ca420c00840b3831a0994617409f87b23d82037c0031ebe0db400a8e7d0096003c1c8875d0166048c0c6818f00dd016607881ae809f019407690830219010e0058f631eca000c7af80151cfa001c0218f5b009612cc1b680591b320434369875907221064027405987e20162021c059067e03b400a8e7d007a3d9402c800b1ec6004436990f9008638840cd809d04de0a5c8db4043800e010a02ccf65000e004c027ce210087023c3728f668017002c7b24013802a39f40cd801280170f6c7ae80031ebe005473e800b0ad613542748e4300863aea005c3e71eb6000c7af800f0aee16347b080d907e63662001c0031c423c5400a8e7d0336013c009400380163c5400a8e7d001e001c0278f6101e2103406f845f1eca000c0dd857d03c606340c780af05423bea021cff5181d000e0218f5b0006003c38d910727ca36646208717001e010c7ad871b220e4f946cc90e51eca3c540018015147604945b18025804a3aea027c3ed0005010e1f3800380b203dc00183d31eb5000e027818d01ee0de422e80031df603047b281c1002a39f408180431c423d8c20584271ec213c478a404f81ee010c7108059009e03047b280031df63d8c00a8e7d001e001c057842708563bac7b08f5b0af212cc087851d0a461354345809f020223f2087c0151cfa040c0078799213a25e4080c18f1e2903de0218e2100b2013c0608f651ec6005473e80071eba135c07b80af0826109c2158f611eb628ec9f48be481ef03047b28f631eba016400a8e7d00063bec081800f031a04b46db405981823d940018efb008638847b183f702423d84213942b00b23d7407b818d026503de26b80151cfa003c07b80c51eb612cc17489a081834e040218e21001710bc216819e8007000c7b2800b031a3fb40198fea801704fc7b08f63008638840018f6508be46cc7ad80151cfa003c0058ebb020225e437a90c11cce3ff47ae400b80063d940e6845f012a001c087843117260b245c38896800704fc7b080431c423d8c1fb80151cfa003c2bc81851e2a06ec06080f103c61c6c86489a71d7607240018f5b08560944205400381e215e400781bb03c61c6c37c8717012a0fdc00a8e7d000e1b14004800b04a209fc0014185827e3d840218e21031a0fdc090897b085a43b4308819e824336640778120827f010c84c8e20818315ec00a8e7d001e0da41b983791eb63d7425984d70181010e7b180151cfa025c0218f1501d2066c09f80131eca061477d856f1eb612cc0da8ebb11c615dc8ca41b588aa06f420641859e2a04fc7b280151cfa066c0098f63030a07440da413f87ee04fc00a8e7d1ec6003c07481bb033615ec00981e307ca1c6c7ad90e5134205e209fcd9901ce04867b18f5f002a39f46cc803d001e04fc7b08579089a0cdc36886db21821e0c238841304a2088c09042519ebe11847b342239ec604fc7b085791b32113400780151cfa00f419b86db0f06369a09fc0151cfa366401e800f027e0cdc36890c10ade3d8c090c1211eb504fe64d8c9d084904864d084091eb903461e68f5c802703446cc8013002a39f47b08043001e06cc20984171ebe0dcc70f8f65027e3c52068c3eb00273d847ad8ac50dc21be4872800f002a) (ReplayFast.packedGroup 6 0x4bc39882b10c2a3a2a14ec1bf166212b45388715150107860f08aa7026a0a9455682bd053907861528aad03c22aa496585e9155d01663c387a300b10b1e83191c8857b297c1528aad037e04d494e811502422a9a152c1e10bde2aa20f0c1e1155e0cc40f08aaf06ae1fcc8468a5f026a168c300896d1f72093c3dc8a4a83c3297c2fc8aad054a480c5128a3514960b2409a9307211a0782152c80d0d9217e495c41bf9bca028c0df42a1907e2ab214ec29d14e10a7e251895a853b167431287dd211a17fc145c3ff153509fe1d1860f0cc61a743548cf50126288c2e48659243e196c326827f06020946574899f098a094213fc34502ed09464348ae91a6213f488a939284474b2c49e4211824249920f7d22b119507863ee8624837b153c0ab419384561cc4001411f826a047c0c991651499064e03781351142047c8b2833d146d047e3dd87bd1f6a1f7431281931559046e25a88bf1271038e70a80a31285024674e936c80df084449381bd012224a4037892101c6046c08f4091837a084449381e10446247c2fb8921012211ac0f7422383c206f4108892704a2245c2378091044509460de8b3303c107be3da855703dd078610889270be2248c4af88ae823f01bc4908211023e249a0dec251124201bc494891901c6245c1c58211124e240c0f085f1124619c446581c120c61eec48886ad0f5a21040de891483c30944490806f12522464071891707160844493891f08de08940f04265896a0c342358a0e84a317dc114c92904224b2c49342238bee2482071c2231242038c1088927026a094448286110fc204844068dff18421a7448a92df0452247c488936f123909461088927212e240a111c5f701c7104c1088927125201bc0718920842317e4494806f0bea24820f7c5f1115e248a048c6210b6a024448f88c9070a17c46b18922812324742ad93c703c101be345806f0d164b2c49382af01210796138813483c7152c25c406f9252245409a859d0f360d5c3f987f1211a3ed40374091925219a4048890483c317c449141c18f8233fc46541bd866a0ce409a89131a22244208fc917123e4d043ef87f5261a17ac491411b8236040c01186630a9223242e391771bfd046e48d866d107d038e48b860d0bd60e7c491866b01c6046c31181348237245c2f589230cd6038c34687f3211a1e1c2da868b103220542a78553123a246447a849b205e45c408f811b0b021f9c09a8211227e100c0f786b281c7038c282839f0bd618349a4854b090a3f8412a893a81c717ac4918505166621c42a5848501c61b3a0ddd3a30e7a47220dad185060106be7d184511f3d067e16e814c830b27044dc83ff135505e64b0896a82ef0b24421415780ee32e209fc8f9048e336209ec6630e9104ce9df89c4825b25d449041258d52192418c412396ea48fc5d141218aa618440f2410f87921a0c6ed8527095504369c5938924310416287855d1e81040e2a8941082032cfc6f840f7823a28ba06cca310abe28ca068d227198d030651e822b13b502ee0688d2f06ae1fc47da87f30f4603445298aa301822a2484d910523e24b742ab8a3d155a2a5c05d83f71ffa036461a92a30a9a05a49c840bb8176183c3318fb9065e01f449c80d881a304d407b80d10182259434987f30f0e1fec3db87a301760e5c08a87c681ef03040688aad15122a8c9b18a7881a303442a680d9932619a40608a8915464a6449340d18176198c34e8b211a1a19a453c80c115122a8c24d80d10d1e1fcc3c387a30a7e20c42ab8505061903463318e3d1a4102ee06880d9152e0304544850923fe1fcc3c380bb155a2d8468240d181822a2406c8a970a122ad48ff87f30f0e40a453c866d01a102ee06c8a9701822a242848ab523fe1fcc3c3902914f2152c24289272262264c8af855701762a8a071c5570b1d036606c8aad156a0304544892702ae18fc53c40d981822a242898577156a13743498a790fe61fec3c387a3211a1edc06c80e3070a04d42ce839704e61f1a071c0c11512144c3488ab481b3030454485130e122ad2060c0c101c603645568a79026a499c31d8aa281c7038c55a855101ee504454b40f781b24abc55640e38182036455680e301ee2a5c05882050dee04d207bc0d9155a249c28c86930fe61ef492480f3870a242a071c0d9155a299c0718a97124e077c28c86930ff61edc2c1855724921fdc1c291791575038e53380d9155a249c0ef85891545036606c8dcb01c62ad446483850cd203c66d4813481c726746e580d99546030433480d9156a40ec3cd80e3195a02c46eb813481c71fcc3de869d059216640f38a9681b340ec3f9908d018204d4686913f0bd62aea060c0c101b101c6336807119ee11ac1fb901481b3153c3328d210972499a060c3570fe642343de8669026a03640608ab481b3294408a839681a342343de81350183265c50b882f1a5902ee3c387a321ce20dc15240b780ae04240d0812a8167155c8da409f8456000a048c13522c2240a037cd2b12da18041978913049e3492033ce791d12091c6aa405989360b52027c37b09f1012e5d28d78808701b40a58113099d00962258176802b273c1048a0a8027152c2a680c4801f3ad46c681591e0d002e5858366801300ac018847e800f2af4001888313e608ac575400380063c52002c3150539000e00280091ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca401e80eb0092058c0374049a802012408c8b0117f6104c212806b1c860dbc21687630856367a212cd81084a366a216c06b1c860dbc9f387631a6e10ae0f486b6882736742128d8281d70124a008e0301d6091c6a08dbb1b824f9c6e140eb9ee23db47b793e71c4500f6039903d007a365477c86b91e2100f608c868b007a36446c98e430ece1e7428f816101d500f60b1803d0a3e1e7436b89e1002203bc7874265823208148df84130946099465444138bc603dc209918681ef244407b897c884f25146ff442582c22002210c3b1025d02ce6d081611af1020e2fc80b3010610821d6c30d096a155c23592a88423154c0aec255198d020e33f903d0cc217c406c85f7156205742a28a4f0646284ca068fcd0dda18e4041415d8be240f414e8a850bee2ac455d888700de29d41c584250a2a06fc2a6830d042212dc68585690d6a0eb40ae4425871617dc7e587dd084a1d949a081bf0a9a0c3425a89a30ad218bc1538612884b0fac1f884b5163211bc1354421816617c454944059d0a00047418b8b1d010fe6996883c87cb00c400e901d107102ce2fc80b281830d9403940b3818202ca14ec67f05390ece4a881348183030409a426587a217f2108d03d0a9a12d40d583f117e62512060c5cb0c2a036481e82111eee0304115867104ca189413587db1f6a4adc2ad8a328423172c30a80d900de40f4108830d096a155c23583f107664f1c06043b39e3e05946d142118cfe01bc135851504222a2414ec4ad0946059c109c3d1076108462d186250fbe1f6c3df8fb50b9a4e8c95b83b327a628ba06cd03d0e6102ce039903d146208ac2e580b3048a48242d383191ba24d72059d03d146208ac2e585f7152202cc34e829d1ba23282059d03d1462084c5058661281a29b42fc8a970b3640f4518806f03821c3c1c58211023629f2039c5f9080a01cc81e83f921d60364457407380de0fe461490eb207a01cc0c989ce80e7101421083f90b360f9434d864f185240f409c819300e6273424c850b12ce0d0c4e985a10166272a039d04f139601cc4e8442187f21a6c875903d0bee2754548809f027218f453b8ece880b0fe4614903d080a28f220ad1bf20e910160c989da880717e44ed43f988060fe434d864f185240f451c8a8519e215241c285f71562319c2ab85df0269100e614840514ea09ac201855d0d36199c2fc8d191575101661483f9150a2f9c34d43f9985243ac549903d185228e41fc898f147201bc812855f153d0fe624c83e510a209ac2ae8d050f0a1e3c80d806e87cb30a41f28405082a2a14210885107f110861f28c290bc610561f28c2902321a6c327885b143e09ac54f8a75260204d2202c3e5080730a48758a9287cb0f9420190eb080a29f2209c22b1a0110162fb83e50d36046432790eb10b6133c1c28a9116da25021f2c3e50d3604643278c29207a101442d8a1f099e0e143988003045617e44ed81bf0aba4dc44a0880d0bee1b249a089f0880b100c1f2903d18521cc4001822b1399100e1f2869b0806104c202806f0a1604e404f8a771d951016428840512dd104e201885121d6261c202c11d00dd100e1f290eb07f2273c115903d0bee2a4400181c10c7a12cc7ca43f984d60d0c03743e58bf21a6c08c86670c9e43ac81e8a3d07ca216c50f826b145a2db468c43e587ca43ac81e897d10a2343a1f2d03d01ee01ba1f0ce3f02690f763948bd887b34b2c9a4868b030e302456843d58062049c08589a487a73a1c0a9815f1d7e36845f98bc08763128c39c404b80963a9a1d6c16502b635920aecf351afe057475643ab9b162ebc75940eb9e2235dc0b18e5681cf039c07780eb1a65039e6c280e71c250e9e7068e13082a3842082c1d902090e7e8b38982870f06fc287837b88de1d521bbc50f239d065e3538196839f073c2694369939a04744b7434793c627944f48af90f8627aa1a0c1fb00dd0cfe299854912824f1c3e5838508d60ecc2698d0b07e901ce24e855f278e4adc40487bd0f4601cc465418b82aa062a004c01d00110cde08e8a0086230e8c56b42fb8aa20eaa158c64d05610bde1f589b0833f04440cf41cb95e219da0c3c0bb1585055e32181870d3e1a8468d8b0f0502433c0e5916b0436055c8d542038b62080a177c07516bd0ba6083820e85bb034c1a342d588861b5215ec4a917050ae646483a6856319142aa42a185b6315a131c5271ba508e66949309047242f4131817d0906398415c411b861a12d481e93ab0cc215341f8894518de049c09482a10cba0ac411a811b03590ac618684b508b22f72150c54d0e8d0a7634e8c3f19d90a2e2d190f2837f07841088aad055e06fa135c2110bf22ab2108c1350fc2078413592cb155e0bec81e850505162a9c3c5821114e22acc6f78a8120522a3a108c1e1037e09ac9658aaf13220a2c1088aa6851717ac14585f7155d0a2e55486210cd60a82135c9d305162abc1358aa7146a24342f58aa8851709ac2fb8aa684d728d40f08175155e198414e8a8f0cf609ac1588a710be22aa44e9828b0b6d0ac60df86110a9e45dc525833d084109ae54782b114e22a3c5408a9b00de141c15e879104d50af654081bf0f0e0164898898a85632a04152c59d0a0e05ba14ec1e102ea2abc0378a350c4217c44e98aa9274616dc11581c10f920fdc1c287bd053a0a2c5388b331502) (q (ReplayFast.packedGroup 6 0x27d40488a80807301240378c2d00d63adc156803904de3abc0c68d6901da020c142827d1be23b0404e81eb0dc21c8c106408380de25140248c2d008e2f1c4d192e71bba069c76b8df1083213cc76d406b855a46fc4838283128a2f1c83a403980723f946b4803f00763adc1408df080c740f44e24049802201bc09c8047207a17c41a340478cc217dc023940d18aa15144ea40478d3e1d9458883eb01f63f92008c011139e006600880470bf240f44e5801904d627144ed846f0cea40442ad89d08033006481e89c50bf20eb44ed40478022006481e89c50bf2276c2fb83ad003240f44ea89db04d604d40378661053a2734108851504e21d94a0689c2803301bc4b780190be217dc4eb89d50b36011c09789cd06d21bcc02489cb00c609ac0ec85151cc9018e2fc89db0a96138c0f289c28093259c24d89d0808f17e44ed85f70be2275c81e8adb166609ac4e5846f1666272c4ea859b0766274200cc67f07e20fac12a896f207a01bc1ef806b084232a41b48063000100462f88049207a020c00885f70032011c1028075146208ac1258a9080930044549401980220064549404581ce36840ad8d5c803340f404180a11a2e09040088019008a17dc0378049146229b4548822b01ce05ac69b81350b6e10640e0416b8e8a0282073c8d505dd02860088a930022020c00c903d146208ac0378049128a01d4126903d14621cbc3cf81ec80933ffc9c5814d169200c41208048808b17dc0088083207a01143f691bf029a01bc35e8944810304bc028887a808b40f400880450e62020c0378745071207e44c38a31152629f4432826a808b40f400880190e62020c0228fff271601265808986808b0124037804518de34ea024c01101061442023c7ed007b46fc0a6836e803309540088083003200f402281f900ae21ea022c083025e0dba01ec07304aa40f4330852d029a053c00e80330196037c056817119a61844271843708660fd200cc011010640f401580830032016ca00401984aa0044041801906dd00ae0a6801d2801006615d83fc8023020c01e8049166600ac68e903d0cfe01242518083007a00ac1d883d1258e00445f98863180900460248b330cfe40f4041803d00560ec41e882bb078a102c68b824107ae0f7c2fb87ed15b600440228019008e02047878f0b08360e9a040c16500dd011e7a889991e95011603980830bee012481e8adb166619fc01e802b07620f7c1e883d71a2e090415d83c5081600443f684a3095e01140238081073d011e70b8d351c3a386470d8041008d020630c81911ae23bdc77c80811dea011e0b2838e808b2fec78280e71e1e3b8c7858f0d1c0a1124023836506da46ec78483910e0a05ac07287568023128c257868b002201bc0df839f03b201145fd8d7f1af235bc6c28d331b06011c03481e923760db40b69012808b091c0228f171c0e3b9478c804b014213dc78e404582ca3bfa008c019048e00fc02281b702ca47b400841b79e2e381c20c8f18808b3dac4cc8f7080572ccc25185f70cfe01cc81e866106be414465486a107a20fac1d2932900d613fc63b85fd03a210a401591bf06ca50045808afb00022fec06080450e8609bc414844701d606e407440eb9cb2091c6a340e981d22b4c04e82650dba039603493b28183352473b8e571c8e2bbc7514049807a17dc33f8083207a198409780eb17e6012412a83eb07e20f7c00080c1042e06dc0728bef274d030602483df07e20fac12a903d01d62fcc041812f007a0302072c00101ca0b4420941b785a21d0a024c66100e640f433f80eb007a020c09786f3274e2fcc02485f906ca0d3450a90f515f60f04037835d036e0c4c72a8d4502ca39121e0c26500dd0d3681e812f0cc219fc37993a7069a01bc132835d92b2293a1a6c073207a04bc1b286610cfe1bcc9d38bf300de09941ae822b069909961328d4a86bb263c3668a3884cb3a1c0b28e5881d70124041812f01d6109a0dbcd4d048e39aa075c083025e00f42fb867f207a09541f583f107be000403580c1042e0b443a18e6f1cee39c473a8e471c7631941ae40c1800209bc3988405084a263c115897c8093020c01e812f009206dc1e283c107a20f7c2fb85f90cfe40f433080c1265a0f9441480eb04c906de03985f706ca19fc81e8661265a06da212cdfd163a2e2c4db404980e60d940244413842e1d0c47f8e771ce239bc6328e7485a3085c6fe8bfd1cbe2c744db8c650259018e6fe8e5f163a31944db40498bee40f409785f9265a012418d80630631012699685f7042e04bc81e85f90cfe198432e82d1009217f418e83df17e60dbe4a2806e84cb099418e831917e60734649426584c2285440841b79ae60f942fe865d06364b4469f40eba65a20a457b9423063a19745f981cd180901ae5f9806a81cb000410b80e51cd239dc73a8bfd1cde39c4632880081cb1d0c9df822b1c91018e5f98cfb00c501ae4ae84fa80c7085c1af8a1526260a4c3c9906b01ca03f44a2812d1cee38ec6a48e751cae06dc577843e8093197432d82d1059e17f41ef83d1078220e450a8062807b17dc2fc8083207a046401e8ca90bc603dc5b091870f821efc3ef8624807b17dc041903d070a00f42f180f70382461a01ed03d0cfe0f441f183eb010617dc13281190cc212bc2518b3320a20e9463b85fd09fe1a8421480ff17e6) (ReplayFast.packedGroup 6 0x13540148b490e8a15ac080855d04d500a62fb80730d2e17e4006802b009200e4008903d0cc200a4135806f01061d94023803d156a28dc558804b14e5011e0378a2f150a29ac0258a88807b40f40088049005609ac01e8a2d043a28e201ec06f0022012401585f9007a2aec1c38a74807b0044039806f005600340418765009217e481e803904d613542cd822b02de019c3dd87851196439c89883850232260c01e804680cf3ed49b8404b827208ac2378edd274e3dc2014c029001a46fc83a801109aa40f4024802b0bf228840a7836e8053004426a903d009200ac2fc8a21029e331412183d7001a00e486a845900de020c44882ef005204fc4808d68807b012c6728242801b17c4006803d00ce47046038129113220cc81e8731239600ac39b800d007a019c8e08c0702522264419903d0e62472c32a8bc704fa43fa033c07307d61a5c1c2803d207a004426a855110d600ac024866107a202bc5e383650b8218c444c889b0252130c1ca88b921ba20b408f400d807a154400680670b8a132a033c00d007a19542e18bc6801b00f410b800d238219541418bc6801b01cc6fc87ab042e00f481e801109aa1544435866100c2086c0fb869707d60f44057800d126206c201ec03d0d7a019a040c1f503e64bf48034067a07a004426a803d00de17dc3f691bf029a251201ec06f00ce00f400884d5207a024426793890101024601e801109aa40f49c580818056004426a903d037e2db42878edf027225f40ec8f3c80cf00ac039803d0072004426a903d07d60d9405083a500ce04ac0858109063637fc0df8b6d0a1e00a2033c3eb207a01cc02480a100720e94a008011007a17c4015836506de13547ff938b033e0c6c58080811682019c47b408189aa15744d940678052019c287816312e202ca025c6610bba0242022c4d300a2073a01ec01109aa15ac015c045207a004426a802b169209542a4854d009200f42ab858b065a01547f280211c3e01bc097804b0fc6027430f404b930629ac8128a2c807b00ac1f88594805701142a4854d025e004426a903d00564eac1b7402b807a01142a4854d0d4217c40398595092212041b283d70a0240f4039873108d604bc01c86970bee0f8c015918701ee178c40d8b608057012401c801109aa01cc81e866106be2bec03381c700963ffc0cf814f00562c0459a8cfb000203045fd826f0c3203ac0748453035d012e8bf813f09be135c720403d8022011481e84d50a92153409785f70079011600884d50b22124c2fb8045042e0a0c4d140458df6046c2c885570b2e004426a84931292104481e807301ce17c401c8661096e064406c83650d520fe40b5816d105209f40e681ad063a04bc6788497033601bc45080450096091c6c380d71ab101160248039008a355c12381a7062602020d3cd5f02b636920cdc8911bfd05b600884d502d906462c885970022135424984110cc21aa4142816d99f641ba0b5d03d00221354073836e82370f5c2cb4091848603847ee4081826a290c5278bb5149101261c4801109aa15ac330808105ae012412a921b0aa601ac031904e80930244008806f037e143c04085f7042e154c81e84d510d600e444893bf009202862f887308103004403781bf012200e426a903d01424e2c0978d170faa2ce4040850f11221d0c9df81d919850286008806f037e143c26a903d01422d245b681019d3e3b7c0a98f3c8143004403781bf0a1e024401c84d5207a04040fc80a0820305340a78031186603745b6823d00510286097801100de06fc28784d5207a2db458f80a0812305ac08d81010aa6153c097801100de03ec0df850f09aa40f479b80f701222db42f3416b81f61ac4008411b8202154c2a7812f01f601bc00884d5207a108c08d93ab05ee251208dc46b002240f4097806f037e143c26a8b6d1d3e03dc04883768203004403780fb037e143c26a84e316da15ac69340fb8a9644a2073d3ab0b2102be3b286fd09b61d2a050c4d50ad637146a98d690d2a027609c80f68123135424e82a30cf1020e285850f150101ae0ae812e80c709548a491dd0359012609c82ef1ad100e6024801100de00e4287826b0be2275c2fb89d513a2157c19f84028073018c048804900d600e415d801109aa40f49c5806f138a04e41f0840f0b4901ae69d865522cd018e03580490072004426a903d00c64e2450f808280c70044024806f00d6018c09c903d09aa3904757894503b2066c12a810104d5024601c8ae280d700e44b74049807225bc024801100de27dc01c8369025e01bc0df81d91cc90126037803906d204bc00884d5207a01244e689c512de04e48128e410aae0534035814e8107004426a903d029a00ac49b406b926e164400e80cb0a9602ba024c06f0022142c4e6403980de004401c850b009227dc2a6830d096a10442f8855708d6276c9e389f88093004403780390a1e09ac00884d5023601ba023c3d31e3500e62fb8047139617e4023806f0022135481e803927123ffc9c5814d029e21ac9d58b4902ce00cc06e80df0a9a1cb420590d50c3622346e3815f1caa3a7c74a8e9915ea3a6a01cc9db0092011c01c931300d603f486a80830a9a095445281b0810700e40238613010501ae10b8eb7096a3b7423793f2807327541568063009201bc008803904aa01544528df1180e3b5c60a838b0832))) (q (ReplayFast.packedGroup 6 0x19a02dc089011a021c20e805b0eea422446e40c1818e030445b40c7811a021c20e805b0eea1e847e340c18112237c454836311b102ce330808d011622d447286030f9a203419091c91496228c34082c912c502be45b832111650286046809d918a455c45e4005834a198400280838a8e1aa2039c09d00e60016046808701161a740c480051786020c5ea40058312346c34e80ab01420014136807d01c21032050c18920fa02340458c1d19921ffc5a58ccc813b0234043808b00e606248958bc3199242645a5915e80c3018444980918a6e0042041d2eb13fd01ce2a38b3c80c3018403988e1011202340458c6b0f4e1f3430188f080e721d403980110a6a21b2039c089011a022c61a87a70f9a04d4623888124a2019e2f4888480c309ac474405b811a021c0458c730839013e195826f0b6a013c1ab87f30f7a2092027c26f01460d5c3f983230f7a08cc4e3404b9516142c54c403d869623ca015c3291075003630880a0800f001c5998023001a36cc3fb8dbf0a4e128c5d98c4b185e376c08785f117e60e8c1c28301237e2b3406289bf16660c0456689c1030a451a006c02b055e003400383a30bf500ae015803d1bc200340118303000e149c59984af0aee13541988e270c2a146c3cb90c11e9a3e3472183d11f1100f600383a3007a444c0068023074a0e54025804f053e2d3c40b826105520d6a027c00d254a012e0118330807b003400383a3070a2ccc01181bf007a0cc455b403d830e0cc455e8a7b08de0892006c527004600349cc40079b7a001c02e92490f02008c25188c90a4e2ccc26a86bd1a3a09e41c6803d00320abc18082bb238613cc083840703f628844418223127d00f69248dbd0a4e001c35e805d0046128c4648b3327320c0c15d91c309e6041c0fd8303066205e401e8f24800f008c02d93990046098c98186a7166636f49248d1d05120914464805b0a4e0aec00384091c3e102c279804f09f5001e68e80c5000e012c07e88a480b7492459980c50046098c6de852709aa006415782ad078e17ec511827f1541001e17f8006809f033c3e74047806e205c9eb402b8a4e008c35093030c96128c32b865304263032011c4a30d0e016c011802b1666149c0238395009e194c606840f00fa1a1c03083cf09fe118c0e987ed079a12d42b8406180c21a1c0a290030165013e015866500b6008c023868709460c5a023d3031b7a4924350805d22d21aec29384a316261caa015c02300b61a1c25186650056011c016808f121e1d3432f40478056013c92483950946255c0238127015e01cc3438665006e019c870904b060a1a7c5b8872880cf128c02792490a4e0244057807300b61a1c21a8b33009e49249c684a312ae0e540238127006e00ac0578527004601cc02d86870cca051c03390dd0d0e2c8c84a831f0342242414440678d3a02cc03e83590f9d00ae0279249072a128c4ab8047024e149c02d872b0fee051c0338037047600aa033c0af018d013e02385270946013c2658ad50091013e02385271666008c02d86870946199435386a10a9213248b4808308f2019c2d9802106fa0af402789fb18964ab2033c52709461cac1e487f713f63fec1fa40478a4e2ccc011805b0d0e128c33287a500ce36f459d81670d4e1a841d280470126213c04e40af815e008c15780730bf502be2938b3300b61a1c251872b0fee05140608653181a4e0405780d381f21f3a060c52709461cac0a28b3300b61a1c332900112660304069829f13364b4456a93090d4e020a069c52709461cac0a381450fee006c06980d50256096c2b840c18f4a36f435383a5012600da059c0af06e64d0a041c083026d02be394908b00f902862a78dde8047016c0509169094604f43438665133e0e8c9248023172e0ae41724023874649244cf8b330046016c05091690b5a128c09e860f00e61a1c90f81371a0e05da011c05b014245a42d684a3027a183c03986870cca2ccc4cf83a322225044924830f066605147fd812b0b7e28a42fa8057004604dc128804a81431a84a08407380e60e8c05090510a52128c56a807300b601240578653100602cc0558a648167128c3328f4d07a235f2057c05b0946199434380730a52028456a905100920dd4401800d280e507441190dd015e0f4427f9199028e049c1428895035902be0508bce8093012409540a180e6016c34384a30cca1a9c350854f0aa245a41ba85f1013b16cc15f8083803e24ba039c52900b61a1c25192c7095a1dec65486a70d42200c8b48d170fd204dc2fb86bb0baa174c8cc817680b701cc02d82cd05960b242938dbd24920284095407380b60b3416582c900e6153c3088443015e481401b812b06f22cc2039c05b059a0b2c16484a3015e48140958083114d016e02d82cb059a2afc1d182cb059a016c44c812b013a1e9202dc2cb059202bc02f806100b630dc05086a70a5206c403940af8946184405482eb00ba1282050c4a315aa1a9c2a88c3719521e0409b409d8d4e086c049409187a2452a041c2cd059208d45a1905480e7031492c4067872a36f2025c0c5060a00f40018f211e0e35ec7928e09048e10644f9404787ce1a1c0a28046809305143438ae5008f0f44255403d83ae076a01cc8cf014500ae34183c9003e080c5b285ef17e900a65fb8bf90d5100462f88011005600340378083207a) (q (ReplayFast.packedGroup 6 0x2e9c5c48b8117322e54229806905220fb41de8b9f0143465c06b4025826202fc26a8365004a2e4407c87cf0265009603580bf068a0d940988145004a13543528665014204bc9c7834e804b02fc1b2813109d2339c2768cd718b203b4092800300d60b4c06885cb0c861a8c1f383ed03fa335466f8c7f0afa01ec0128bc48263049403580bf01a2190432482f506ca4f7a092c0d10bb617740378131024a31d40ac8c30824b034432381250fc904fe331866502be05645f18415182d04f609e8c1e826301ac17680bf05c60d9a092c3f3175501ae331806b042e049467d80bf0cc219941808c7f143204b40ba8a830a2e338c1f9813e80d7135435286610cca04c4180806b02670fcc05041318266037c0988661060224a409fcb9118b21a94351815f02b200a435a8c1e826704c405f82ad054e2164330830112522e441b38c591742056460f40fd8d4a198c33086650d4604bc07e4131817e0ab409880b102ea034433083c902660c0409f88051a860d9a099c0bf055a04c40588175054e216433186610cca2124180813f128e20146714131817e05d409286630c9205047dc832f146e0c6419e8a4c824b17bc06840bf824a04c409981170d46058c33082ff01a2191432086430c8e0a5c958886f08ca4f744588c05017e0522092c1310266045c1fd80d10cc20bfc66886a50c8a190c351833113da049414d8f3327b904ce0b1866105fe198c10b8c7f196204cc43e833919a104c6098816396a62b22098c6410c9219840988297052a2c8a098c163022e42ac98882b520d6198c10b86a50cc20c14a16872118b232c4098812c82c7034415b92b110de48b413785cb09aa198433283c9060a50b42208c5919be335c2258b8b0dbe0ef466a8c1f0ec6051487c8b51183650ca0a6c6450c82026412e40d18cc6198406885fa827f1a9433186650d46461c0978028827b11cc5c841378cc62dca06cc1e9048e2eb45f040d181b203e408b84d50d4a198c32086610cca191c31a83eb0c5a085c1f983df09fe1f3c0508401060a1ff41e180d1023b286455c8e7a823728645f640fd913e00a206cc11b01b2198408b86a50cc6085c390942d060a28640968cb1023a03f462c813182b205940ef8c1f19c64fcc2748592823b1904324907105e20cc206cc6610cc6045c10b811b0c421904324811d026201bc50c8b8518f231fc0328365189e0be464081650522323c2748c9101b24fda098c1170cc6085c098862d192904c608b811b023a1994098882b0262046c09b813f027a000a09fc1170cc604b428b811b0c8219241b282f9027a314c659863509d214ac6578605196d04f608b86630786091c84d85570332013c4e14131826204de3168baa8263046c09182470c5a32ea091c66313a904763308663042e0c045c88c7f00062864123817513a9046e08b811d0236437c14a86630cca090c11f801f006204c40918b85172204b41718b7910422e02091c52b0a0a048c316813d07b604da09ec2e319d504de90b8557037e01bc8a1815902be2f8a091c1170cc6198450c806f18fe2fb40af8155023f0b8c609411d82e6487a08dd0df052a045c35286630cca090c11f82d3003e00c408d82e3082204c44a28123025a313c60b818b17d9046e26a86650262028202cc51500b1019e03390f0822704744d440598ab60162088cd971e26056475c410f8ab6126c726410b85924e0c09a41018fa6202c3ca40c1838a137c06040f7837e23b494684dd01cd03ae2a6911881d31fc47da87f3211a4b54983927081cf222452140e58c1a446a000c00101c90366000839881af00049e140d5800231f2063c00121d1005e00080168183000488040bf8222044c26a8107018213a405f40c18ba202860508ce2817f00cc911811326320f240a280010226044407f801d00620fcc31e85d10006335c66f8b9119b6306463f80ef104d01de30780771c9d02ce00882fc815f41d4332885481430c2c5fb409da72204ba046c37907021792045caf3013e27f2044c4591b1d021e06e834902fa06ac0d690231f3a0c72042d0fb0ace0c32041c38b19964d92039c0ab1829019e8c58ee880b3016405f87b118a101861d5815b02ca35b202dc3d512fd00ae034806504990006000802b0d1e19a4000402b80b61fcc3d1806100562392030c7a31891016e92280008057022404688dd186a33042a188cd11ae155c463400180c2219c015889300c201cc00040058d022872000c00110ce0c9c42b400180b6092400280012702021c207840d01be11841d08b6d1c6d0006002808700ce0004046808b1c4a2fec18a8e2d010638440428e330ad602741b0881e810b02340438e3508b638bc2be83611169020e0028bfb02fa02143a78082813b0234043815302c237b42748e308107021c046808b1c4a3ccc71a406780ce1a740028bfb0346198404140678d3a001420680df08be0ccc207837f07423e0c03381ad0aa24b9a033c1a3280e02cc06080a080b7219c1908860800b00140c480ab0112023402d85850be6019c46188c1117a31ac3d387cd188e2312033c88101120234043806711b62a0461a838b1995019e43a8089011a021c63587a70eee1f3420f8c470716233202dc00500ce02ac135808d00b60272033c089011a239c45b88df015e31ac2ad87a70f521f344078c3b1152471419788eb15fe) (ReplayFast.packedGroup 6 0xada00fc25516ae007c1ce8255087a448c2a784a515d9007e12a80e1019e3f9400f8267056e34a474b897e81732acc3bc8d08815b02b42fc85f10c2902b659987790c5a18542f5839d0a9e02b421e82991f8102b6037825500364a2c03a80ad06ae1fc47da80afa3e206fa056c56b042e222c50c8110809b01040268d76814300048bb409d8cba207402b9218810f222c674407b925a1ecc5ed407580da052c25384d080e70004354406980024114495405580021534308801d00e6503405588a71bbe346c10d84a0809747c400dc087003601ec02580750a5e004402a8069164e17e45968121165501ee02580750a5e004402a85f9165a01a4593807b164a2c542378087000e29641c586ab165501ee03d804a81330e2c0f74087809601d429780111de101d602585f7009601d403dc537002201ea03ac001153a012c00d807500f600442828535151a09ac5b6806f14fe10e451982c30272126452484e10a8a1e445de8a6e80f7015452e407580de2db402580750bf22d642f888af152501d602a804b00ea17e459688af0be22ca203ac04b156629fc035c343037d01a62fb804a80ab012c02a85f91545015602a8a33009618941908a490fb63ed43ee908d026a34442f88a9e80ab01541638aa280ab274402a81bb0269015654f85ed00972a9402a83310096292402a832114b90196000860b0156154c34e863280970b2455283570fe23ed43f9908d026a4c1c54f85ef00962a8a02acaa525962a8c5528055055e0d5c3f987bd0ec202f202ac04b153a17d4551404ba5962a9201fc4b5010e41ba014c34501460d9c1648d292612309450a817f04722552012c2c91099007600081e28037262496c8a490652297400d8a9d003a2a942fa8adc803b264400885e91466274454f873104561a64001401b93120ca452e801b154a004429a85370a5e01bc53f81bf02262a3200dc5b525b229240ce898906ae1fcc8468329153a087c52e4015824220ba000c8590d4a199400e815d003a00fc0008029002a2e140378c4f004a006a00ac01d0cc20004332806f002a012c00e86610cc6005450c800100de0154330800100ca19945458a9914f616f40b740658cc6198455b4015800200fc3308029060a01bc058801500d20154032812280d31984332850501f6095a032c3570fe61e8c3c386a50cca27344e1804f1aa2155c41b89d0802b19840c6803f00520d5c3f987a30f0e0c140588665000201bc1af86a515a201540328209002a4fb424f81bf1aa2155c41b8a0c80cb0d5c3f987a30f0e0d7c0c680010d4a198c3328a911506127c0df8d510aae20dc54e4055900a348c6368ba300d205646154029800200a4037403f8d4a19949f88c7a8053019401f401d803a01ec332812f0002198c32086490cc201d401482d3060a0d7c1b282f92166026455c805517022e545be818f0e262e3409b8b8500d61d0a02ac6a50d46015204cc0010d4a19843328b7507e60fc46ea8c0a80f71994097866100ea00a4171807b12522ae45f48b7517c60fcc0ad8c0a80f70884332812f0d4a1a8c1ab87f90e6a0934037836900aa2dd2014c665025e1a9433086a300522e4455c805581f21af412a805507e2111406240758cc20c0407e401d803a01bc332812f0d4a1984351807517d200a40ac830105c62f8a03ac6630cc2199444f815502be047c62c401d803a01ba035c11725962d8200ec0750cca04bc000866100d6007429c823118da057c605406b8c8219243308d4f036a0c1200ec6a50cca04bc035859707b6164c25b80010cc6198435181d11c1600fc018801d18320c1403d829908ce45f441480f504b202c455c811a80f7199409786630c8a190433086a30bca17ec08b82b3015a0964058811c80d71a9433186450c82198431a83ed0b2225140e8809924d101a635286652166214a032cb9118b21a9433286a3027a057c0e48029020e027201fcc590d4a1a8c5c8813d02be01b40144025989e198418086a50cca057c09f8bed0392050c04e401b827e057c0368bec800303442e584d50cca01ac169812502620514012801b00d213b427483e707da0194076800103fa00fc6538cb7194632bc611845318220e4c0af8bbf271e2fc2032c06518a6318c62e8c7118d2318414881c708a603bc1dd919701a900060348663017e01ac0928641004a034409884ed07da0f9c274801b00ca05140a385cb09aa1a9432186650d46191c0508df900f61eac10b928f015e035c63d826f088e2ffc78180b900022fc4063c15f00dd02e667c8cef19e62e2c5e4400181da01941488001018e1b448728d3d077a057c60040a198f232446438c81190a3234229829101420eea034c01b017e01ac0928641004a04c40a2814705a60d7c06885cb09aa1a9432286610cca1a8c323806925f64b5c14c870101ae036418580b9189e2fb40b2938f16a224a416a80b081730c2c332803f0172314c5f88c9f02ca04bc0dc818d264902e60f4824703fa02e40768acb18c503666368cb319fa323c076829101b1035e3318df91052085a034c3c901a1006e06883c900d201ac09286410262051c06886450c8e4bec96b82990e02035c07c8fe5003641aa06bc1250c8a034497d829900d604c40a2814709aa1a943328ba306162dd40978b51223205341fa4069824a009409880d10b96135427684e907e6)))) (q (q (ReplayFast.packedGroup 6 0x941578089a59602ea012c0890f360d5c3f987bd017a08148468135009e16748b2838504e61a2c0f083570036495416480e925361a141978305004902261ab87f30f7a02f4102908d026a013c2ce9165070a09cc3fc868b0a9602240c3802724a902262a586110d9226f2027c13501120d5c3f987bd21fa08148b28385017242340588609015e013c881801313ce028405640af811205d41ab87f30f7a43f410280b10fe23ed484680af05924c1c0348c27142502be00d83570fe61ef487e87f11f6a16d450183250e8602bc05c808906ae1fcc3de90fd040a02c430485530916291205cc08902ea0d5c3f88fb50fe64234169835f106a04d42ce866921364d1c35682ab038e0a3c360853b003501ee32a807a815b0fdc12989c681132dec0449359144e0d5c3f987bd192e20bc9fd93308113006c1ab87f30f7a02241c288cb111e17bc15b408981123422055c1292791022651388c9257e173c0f3407780ee022415782a700aa02ac12a80ad0ed6192c32a870d0172449c83e86f30dfa054c394869506ca317c28140b980361f647e081dc81131a8434f869d0942346c0d640778d420a040ab81ac80ab01542a68cb90bea02242f5915b00ed022602a90fb062215341408c7a80ab153402a82551636305468580510de1015602a80891aa202b69c08e9081130a9c15690fb0a9a01cc14281ad015a12d4044830c815b15340398285035a2c6c141809100aa14ac2988ad9017202fc05682351aa102e660a8b1b187201bc00780b9160502fe04883008173081405893f9156d00d601a80cd05b902b62a6822f014102a62978010814f156c00d409d8c22152c039409580222dea046c01124a9022e84687bd0b3a2dac8b2400180023222043c00114210026000800880f7000449240798002258a03ac00115f901a6000854480c7000413b405b80025032029c001259101060008052807b000488f403380022cda017c001127100b600087c4804f000493d401f80023fba006c00d0a6a004400f839d0bf200bc15b401f801a14d400891670caa2f643088b7a801b2ccc00d8069003e1de4013805b0019009e00f806924b1003600f8069001a018c92c401f94a200341ce8b33021a153c00f84d300de0c04469401f80d20034599856b004e07fc00f8032804f0004599856b004e00b4006839d021a153c2f5860d051a322c0e586890ac20c040f8890703ea1ca432f84bd127611ac1eb803d11162af465a8ecd1f0e136c045403d8d1e1fec3db806f037e356c2c3401f966600340ff856b00d20c0401e8611042e3d1c00f8a18807b00341ce8b33021a0c047668f8106be04a40c685611fca36bc0208d751e5500ce1aa8078804f0e74013854f0066110c17d83ed165d00ce03486110c1a00ca013c00d00d202ac01e860d004d00f603a8b3300d20684006839d021a00f203cc30309ea3de201ecbd90ad6075401e83030662021a03ac06901560034599856b06aa2f1c03a888b0f362d542fa866e80eb09543b5407180020b5a034c00100d20b5c5288069801a4be4306861100d21e6c4c64069a5f2184470a40638f36498a01ec301080d00ce006802781c6007e3cd8ace801b003400f8487056e003400f848508d60e742a78b331566009c01984cb03f200f405180630036085c2b58069125228644458d971ea605947894069837e01bc28c8476807b006c10b8e15007a4fcc3a1855b02f604b201ec56b16da0f647a9403387da007a013c01f004e0fb459c40278002007c244847b282600f4306800d0a9e417466986a8801b000400f8027001a0fbc29a83050e5250342a7861101424952006c39d03f200bc006887a805f03245a340278a9e0e74013802f0995009e00f83ef0a0a2acc243848508d62ccc013888b247608da013c56b0ed634ea00fc39d0a9e2ccc00f8611165e0954013893b0a6a00cc0de85fa80b706fc0388a9480670e742a7801f0c22110c5978c4504aa2ccc013893b0a6201bc29a80a90066217c5ae8107055e0c142b58b6d23ad00ce00f8611165e0e740548c4500620b64017c6551a75009e00f8611165e02a41ce854f0796110c6228b3312e602740e7853504aa3ff489180e101be111c2308075006612f405b802f004e4c24182403389a2490c42f402f80020fdc16984bd1a2e04ac13680ff004e0c14354836500f215943b7907701821bf2013c0010e524c7c2ea8846803f153c5998779003e009c30485f5042e00ca013c001005e007c056839d0a9e2ccc02d94130bd6183407280271276027489180e101be01d403490d717d630cc25e81c300020be4676885480d31834a09839d0a9e2eec903828d0275016e017801f01721de41ce805b012a448c07085fb0a9e0adc10b82df12fe09a449684bb129d016e017801f0ef20e742a7843b10ee1a7c046805b011e0adc10b82df12fe029c31390ff0975016e0008685073a023c04e854f243224cc034865f00ae01ec02d85ae811b02e42fd402f805e007c3bc854f166618242fa8219006700042b5873b0d5100be017860d0b5500be00084a5003e02e4056839d0a9e00bc21d83810bf61a1404683dd05b6077432f402f817e129405c839d0d3e10bc2fd8001004200cc0178383133502fe00084a5004200cc01780b9015a0e742a78b57165e039421e869f1ffa0e042fd86850bca0b9c4cd82db06ce) (q (ReplayFast.packedGroup 6 0x38ac78081951d1900260188080800f001c00c8009002500660048007020602fa009c01301890026294801900120bf44014009806a17dc01180d1006a00241d48029004644342a48525004e21fc09390fb14ca0e6a004c03500121a9ca0840098946008c34380350052012c00f85c90b52014c6de804b005208a401a812b098a051400485f507be185401c4053a82200d200fcc33042a04ac00f86a109a1012e464802301460312014c03509460ebc0558028806b008c0258551006a14a400c8b7a8097008c02580350a520064684404b806a12dc9634035804603140118013802602fa014c023017d002e00a80530096004c05180550c0e002c4da8c990cba04a488b8035056d002e00a80b1002a004c02980a301d6012c02a86070052016400590ee80b300540518135009605a400d80a1077e089c056855717a5014e00a805280270164025801280ab032c0be9150807f017c2c84013802a004c100850500aa1a7401786130a9a0c34042803e80bf25242ba404b802a012a02cc0150145015600a80b0809301247c5400b8a9a0c041b390b700e603d4142800a809f3b240a98f2680933e4429e8f00807714d4008403980c20eac77081591b8d009e02f80488033135400c4025807606ca00ac01500aa061a00ac0150142006c0138013007201e42dc8134802b006c308804f026a005401281be809f006c05e80c900ee02740df800d00f2016411440398142009c00981350b3a001c05687c30035009e01381870bd6013a013c0270071013e06680390d3a0194050860f026a013c03381bf276e006c01e807880cf03342d1870f268202243ee87db05924dd201ec5a30ce20a2c1ff849b0fa64e7c9628ff0807300f400d860f030e00e40df80bd019201dc0174065816a01540c381bf0072006a02ac2af004e032201cc135002b4c040508015022a019a00ac0132602028400a808b064a048402a4015807201e4009930101420054032805480cf015409a803900f2019619b822880734c0400680a0804f0abc05782af011e182c013869d005e06fc06a8079003600e418e831902d20b244a580888073009c00d82af011e1a74305802f01aa01e401c81bf026a17d4009859d049e4cd403280890cea0ce40878753058205a43774065804e020c00d82af011e1a74305802f01aa01e40df81350bea004c2ce91c500ca05a403380a08107009c34e860b005e04d42fa80130b3a0fdc04d8557232a471404486750fa100d6286853101c200d445c403d81920abc0624027804e00f415780c1015d009e157860b01b202ec14480970552024c07181350bea004c013801b04ea035c05280b906a22dfc0b4807901420ffc04140b986b621f432d8879102e0dc49c24027855e02bc01e80d9065e17d409a80130b3a02e418f80bb032e009a05cc2c1059202e205dc0e3040a04d42fa8013003602ec0b480790142126c2dd40bb855e02bc06c831f0176029440940bb8bea0b3c10d40b9803602ec05c859f1c99038e34e805b01ad036606c827b026a0c542fa801301ae06b40d485510232006c050845700f1036618a88a701ad00f6305803d01af0abc05740d581820d7c05740c181822274064401380262ada068c01301c503360098abc8193004c5a740c58026250a05fc0131c2902f600992588177004c44540b980260b12058c013212102be00992a4815b004c54c40a1802629ea047c01314d1022e0098a548113004c51f407980262a2a02ac0131329013e00989dc8097004c4179291156d00b614d82410b4e4d7a012c54b0141004e96580130bea02ea009c013005a00944c640138d16004c96581868027004c016804e8027012c0168025004e004c02a928f24ed01561578330809f0094931404b8096013c1ab404b804a2a9a016c089004a00b4476802d004a012c02a8ace805b012c2a68027005a00941e1933680970d5c3f88fb5009606fa027c7f11f6a012a012c3570fe61ef401280bf06ae1fcc3de80bd004a0814058808b015a013c2a880c5179612f4047879b16ee197405c860b0caa193c012807909460f641ab87f90d921fcc3de80af026a45944cc862919590316056808b040a013c05c860b0f360d5c3f9908d003602bc2da868b026a1674774824f117617ec25d8626817302b432a8bc7011502b63cd83570fe61ef404580250e82031405680f3238102b604580250e82031406480ad019a0b240938c3906ae1fd40578135222202e40f040cd811600943a080c50192049c61c804f004602b41ab87fb0f6e1fc47da806f222206fc0668321150e296a066ca41148e077c65240c9811600943a080c506ae1fcc3de80f3279102be05680af06620d5c16487f50191030603b85848117022c3cd40af804a039a045c02506ae022c05780c10fea039c16480c9826a19a408040c186ae1fcc3de80c0815f022c1ab87f30f7a02bc060c38b060e18dc07840af804a02c401283570fe61ef4057820521fa2c1c57b8d28815f022c1ab87f11f6a1fcc8468025015a19a405780c10d5a0c249a340c186422c5a057c38b01e1022e045802514d5022e0578a8906ae1fe436487f3011604d205fc0c5040a02f2057c741009e009406280ad0d1602bc30b83050e522c4480140af804a02b41ab87f50b6a03dc16481bf026a02bc05cc62b003502be53592a1003502b64228025809e) (ReplayFast.packedGroup 6 0x1c01d86ad10121e8c0df90610a81009601b800d004e00846fa86128047005400f84cb094e009432e8011006e00340148021000e002c68b804507ea008c06e8351144208fc10782f88047005400f804507ea0034003803f0045009600a801f0996129401b8029000e02a40b8400580720012010c02100e2007c0148037000e1e344a48591096e0fc45ef82e90aea0374601803900dd008601b8029037e006c056808f0ab622ba002c0211b923e9c71b8fa5082e0092001c005000500b61508002802b0154001401385c2000a008c0750015003e025808d00d2022a005c0490007000c03b80290006010c0088075000600542da8071006a002c3d58df9237e0bcc83a865d0cae0104027400b806a0044158805300ea000c03883f307da0f6c394801300163aa47908d7b1e460134037836b0896476403f8d4f031a00cc9c78e0908362b1437086e721ca1d6c3c18a3b0722201c26f8d128017000c00a8071002201d4029803507da004c1f987290562003c7618eb5005a01bc03f8d4f100a4dcc019938f243e002c6f4400f802a014c01a806f000601c4008807507da004c1f987290562056403f8d4f1606003c9b98033005a4e3c402921f1a72002e03d841b0106002a01ad0b3006a00dc30a8057023206a412a8f2d018e36c201ac059006e396c796803500d901660018071037e01bc0ef806b0686019a02bc037015e1854796405387ce000a027cd4f00dd00b62da80b112e900560138a91005a00dc00a81bf01363cb2016c02d0aba06fa016c0370769004601b800300860044016403581ba037c30e402d805200d40018043037e014c035805900de0174030809f058600b40274053806a01cc0df8053138a000c282806f03be160c3d78fb51875014e001807100a6015c0c98a8480af000c0388a2e80a7000c021805300ae2a4a029c03500a601cc0df806f0fde1ec43c386af21cd01ce01a81bf0006010c2ae8a93139e015e0c98a3080a70fcc001403580ee000e01b8057013a01e40018037002302840a74003868200dc03980b5014202a430a80f901561e4c05c83df00060c643288052800700dc00180791ef6025c04280a5006a08ac2ab80108173095407c8037015202840558079179a3ffc0a881a90302024a05ac09d0e6201ce0398052802b005466e40318d960172008c0110061008e00880228167004443940b1802232fa005c01101cd0016002800a815f00446f140ad8022097a055c01110f902a600883fa814b00444ef40a180222b2204ecb090015026e00889ac812f00441dc409580222d9a049c01124a902460089358811f0044656408d8022289a045c011266d0226008888e810f00449a24085802213aa041cf8300150206008927e80f343ac00540778a6e002a03ac681001501ce33e800a80e314d4005406b8022296a033c01114b101960088a5680c30044531405f8022299a02ec0111391016e0088a6080b30044515405780220ada02ac6990015014e34d800a80a30044502404f80222902021c52f0015004e037800b0022004c6d585f91e4e05940af8b5b1f1e3a342978ac900d9004e79380131f1e056c0b08ec901a63a32009c00b00a609541f485350a5e004c0278e8d00a24e6c973812f1fca042487780cf0ac230f4021801a8027002c008852f00a609547938bcd216606a400981bf03be2602029c00b0a6e002c8968f8f1612014c746938b1d92056c793405382c23c9a025c01116f5012600882fc807719c43398a928023002c025803b002229ac024806f012201aa008c0370016012404881bf002214141bd800b00a617dc55a40538016012404881bf00760044282805306f617e45444053801604d402480910549012600585f9001600ec0248a7d009629b4029838b0bee2a42029c00b012206fc024804b14da2a5c2378011001614141f383ed1631012e005804b00a6024401b83970016015401d804b00de02440df805300ae0d0c50440578016024402585f700a601c40f28ace80ab002c025809100e2014c0248a470646282a029c07700b5012e00585f90016012401d8091037e01bc0258a971512044c4c9404b801601bc04881bf0096014c19b801a80a7002c2f88091037e01244c38adf131d012e005806f0076012453e8985012204140df40498152002a021c40b009100ee01d800a806f17e400540359f2a3e5c26c8bd08043157c0104031915e1c0c57340218ab6254a00fc00b0bf2001c00880210d36193c3408035003e0fac03781fb1592053a010c00b0042153c2a8897b0bf2004401a86bd1905008600585f90aa200c42608021012900c600580110aa2001c01b91bd0be2010c01881708087002c01b85490bf2153c00383f51442010c1b74037801600442a885f9097e00845bd40358016154404a403181be010c4a285588043002c2fb8021005317c40054021801600442a78021003e1a9ca0e86a100521a04043839500ea00da014c0b30015007e678877b003e002c0088022804f17dc00540238c6a26ba00fc00b2382008401185f70436002400f4023801617e426585f10d4e1dec8e080212806133c0038011052648b41fd83f5057605c2010c00b000e00440108ad50d4e17c41d284cf00a2017402b82890bf20a4c5d483fb1a29007e046800a802b037481f400b802a03140058015017d00669f1803e8027))) (q (ReplayFast.packedGroup 4 0x2600481350b3a001c31287dd211a17fc1b69347006e1f7c399802b0f7e421c1058207064209bc00a80290c2a003483288af0b9a0cec8b7873f08a21da400b89a1076e03fc26a84df0142052c770400d800208b2004c13524564592003c02900120174030800700a2009c1a9805a800f009c09a805b0002019c005803700be00a403086250fba418c3de908d217e344438a82ab065e01941fb807d0c22001a004c03700bd001e4578007014e06fa003c02f0125001600389c313b6002401389d5005200044e689d7001a001400e8135139600f400d400d800227343928cbd070a0e2c2358031188a272a004c1bf0012009c4ea4009800e270c4ed80090002273404a803100c6189406d89ca801300047f44007864e0172002ca1b00b9000e8328ab0800300840058b770006012c00a801f0002134c1d284cd0c4e00140058029004200b46fa40058006002401040038016005400f800109a60e9426680290042030c92b81b1005a009414388ac8003000c00c80210d3a004401383a500520002001c02100320f8c00a801f096e0fac1ca83a5006e00340148007031a049c00588990006028c0098615008e006c05b856b081e001200cc029002a007c01080070996125c00d8023018604a40058899000600b4313832f0032009480381690052) (q (ReplayFast.packedGroup 2 0x12000c001000e009c005803700522ad45588003066a042c5264001806e00240438007000200242da8327001e281c04c8029011100060008091001300dc0048081011e04d40008a8900d229e41c58183003500260038329006e04d41638625210e1f74102908d268e093c0048611024202cc4be90ad0125) (ReplayFast.packedGroup 0 0x1006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39782 : (runProg 6 (evenMask 217) (s39782,get4 s39782 0) p39782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h55 h63 h64 h76 h80 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39782 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5193 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z6142,Z1885,Z1885⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6927,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z4291 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u88 Z1114 88),(R (R Z5375 u26 26) u90 90),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u100 Z2061 100),Z6366,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3048 121),Z7099,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4749 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5516,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2240,(R Z6600 u55 55),Z2240,Z2240⟩,⟨Z3425,(R Z7357 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z637,(R (R Z4939 u26 26) u90 90),Z637,Z637⟩,⟨(R u65 Z1704 65),(R Z5970 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6786 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3692,(R Z7745 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4006 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5278,Z917,Z917⟩,⟨Z1951,(R Z6196 u28 28),Z1951,Z1951⟩,⟨Z2878,(R Z6961 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z270,Z4342,Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z6416,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),(R Z7169 u55 55),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5620,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2267 u36 36),(R Z6672 u55 55),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3489,(R (R Z7445 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z683,Z4972,Z683,Z683⟩,⟨(R u100 Z1751 100),Z6012,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2516 57),Z6814,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3733,Z7827,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R (R Z5327 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1974,Z6260,Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z7049,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4527,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1235,Z1235⟩,⟨Z2169,(R Z6456 u28 28),Z2169,Z2169⟩,⟨Z3325,Z7234,Z3325,Z3325⟩⟩,⟨⟨Z519,(R Z4859 u76 76),Z519,Z519⟩,⟨(R u63 Z1571 63),Z5759,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6727,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,(R (R Z7487 u55 55) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z5052 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1793 100),Z6052,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2598 116),Z6870,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4259 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5346 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z6318 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4643 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,Z5437,Z1373,Z1373⟩,⟨Z2212,(R Z6552 u28 28),Z2212,Z2212⟩,⟨Z3375,(R Z7289 u55 55),Z3375,Z3375⟩⟩,⟨⟨Z559,(R (R Z4881 u76 76) u109 109),Z559,Z559⟩,⟨(R u30 Z1609 30),Z5800,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u63 Z2417 63),(R Z6754 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3642,(R Z7592 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z779,(R Z5089 u84 84),Z779,Z779⟩,⟨(R u100 Z1855 100),(R Z6100 u55 55),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2656,Z6896,Z2656,Z2656⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z877,(R (R Z5198 u26 26) u90 90),Z877,Z877⟩,⟨(R Z1919 u109 109),Z6152,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2812 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5379 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2069 100),Z6376,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3069 u127 127),Z7104,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4774 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1449 30),Z5542,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2245,Z6612,Z2245,Z2245⟩,⟨Z3437,(R Z7402 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1720,Z5978,Z1720,Z1720⟩,⟨Z2481,(R Z6790 u80 80),Z2481,Z2481⟩,⟨Z3710,(R (R Z7753 u28 28) u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R Z5313 u26 26) u90 90),Z924,Z924⟩,⟨Z1955,Z6216,Z1955,Z1955⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z6995 u28 28),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z292,Z4359,Z292,Z292⟩,⟨(R u88 Z1212 88),(R (R Z5398 u26 26) u90 90),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u121 Z2123 121),Z6424,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7192 u28 28) u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z484,(R (R (R Z4797 u26 26) u76 76) u90 90),Z484,Z484⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5627 u109 109),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2271,(R Z6700 u55 55),Z2271,Z2271⟩,⟨Z3501,(R (R Z7449 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5007,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1755,Z6020,Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z6841 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,(R Z7850 u55 55),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z5332 u26 26) u90 90) u109 109),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6280,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7055,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4566,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R Z5423 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,Z6472,Z2180,Z2180⟩,⟨Z3335,(R Z7252 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z540 u76 76),(R Z4863 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1582,Z5771,Z1582,Z1582⟩,⟨(R u126 Z2386 126),Z6734,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3606,Z7536,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1799 100),Z6066,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2611,(R Z6882 u55 55),Z2611,Z2611⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4271 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5350 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2024,(R Z6330 u80 80),Z2024,Z2024⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7082,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4667,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z5441,Z1379,Z1379⟩,⟨Z2222,(R Z6560 u28 28),Z2222,Z2222⟩,⟨Z3382,(R Z7298 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4896 u76 76),Z599,Z599⟩,⟨Z1659,(R Z5817 u109 109),Z1659,Z1659⟩,⟨Z2434,Z6760,Z2434,Z2434⟩,⟨Z3649,Z7602,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R Z5097 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),(R Z6110 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2694 116),(R Z6907 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R Z5202 u26 26) u90 90),Z897,Z897⟩,⟨(R (R Z1923 u109 109) u117 117),Z6172,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),(R Z6940 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5384 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2073 100),Z6390,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7146,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,(R Z5559 u109 109),Z1458,Z1458⟩,⟨Z2252,Z6632,Z2252,Z2252⟩,⟨Z3446,(R Z7407 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z654,(R (R (R Z4948 u26 26) u90 90) u117 117),Z654,Z654⟩,⟨(R Z1734 u36 36),(R Z5990 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6799,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3718,(R Z7760 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5318 u26 26) u90 90),Z940,Z940⟩,⟨Z1963,(R Z6230 u55 55),Z1963,Z1963⟩,⟨(R u116 (R u88 Z2917 88) 116),Z7023,(R u116 (R u88 Z2917 88) 116),(R u116 (R u88 Z2917 88) 116)⟩⟩,⟨⟨Z296,(R Z4408 u117 117),Z296,Z296⟩,⟨(R u88 Z1224 88),(R (R Z5403 u26 26) u90 90),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2140,Z6432,Z2140,Z2140⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7199 u80 80),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4818 u76 76) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1554,Z5715,Z1554,Z1554⟩,⟨(R u100 Z2279 100),Z6715,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3509,(R Z7458 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5021 u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1763,Z6032,Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R (R Z6847 u28 28) u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4162 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z6296 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7061,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4590 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z5427 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R Z6534 u28 28),Z2187,Z2187⟩,⟨Z3351,Z7261,Z3351,Z3351⟩⟩,⟨⟨Z545,(R (R Z4868 u76 76) u109 109),Z545,Z545⟩,⟨Z1591,Z5786,Z1591,Z1591⟩,⟨(R u126 Z2393 126),Z6739,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,Z7557,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6076,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2640 116),Z6887,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4279 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1081 30),(R (R Z5366 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2052 u36 36),(R Z6338 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7088,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4715 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z5476,Z1389,Z1389⟩,⟨Z2226,Z6572,Z2226,Z2226⟩,⟨Z3388,(R Z7303 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4914 u84 84),Z615,Z615⟩,⟨(R u65 Z1689 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6765,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3665,Z7623,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R Z5142 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6118,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6913,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3987 u26 26) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5206 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z6180,Z1931,Z1931⟩,⟨(R Z2874 u117 117),Z6953,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z259,Z4328,Z259,Z259⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5388 u26 26) u90 90),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u57 Z2086 57),Z6404,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3117 116),Z7159,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z440,(R (R (R Z4789 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨(R Z1495 u94 94),Z5608,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2261,Z6656,Z2261,Z2261⟩,⟨Z3470,(R Z7417 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u30 Z660 30),Z4957,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1743,Z6002,Z1743,Z1743⟩,⟨Z2507,(R Z6808 u28 28),Z2507,Z2507⟩,⟨Z3726,Z7808,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4058 u26 26) u90 90),Z35,Z35⟩,⟨Z954,(R (R Z5322 u26 26) u90 90),Z954,Z954⟩,⟨Z1969,Z6244,Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z7038 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4514,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6440,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3320,Z7212,Z3320,Z3320⟩⟩,⟨⟨Z503,(R Z4829 u76 76),Z503,Z503⟩,⟨(R u63 Z1560 63),Z5754,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2291 u76 76),(R Z6721 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3517,(R Z7475 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R Z5034 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u36 36),(R Z6044 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6858,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4192 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5342 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R (R Z6310 u28 28) u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z7069 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4611,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),Z5433,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,(R Z6544 u28 28),Z2196,Z2196⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩,⟨⟨Z551,(R (R Z4872 u76 76) u117 117),Z551,Z551⟩,⟨(R Z1603 u127 127),(R Z5793 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2402,(R Z6749 u80 80),Z2402,Z2402⟩,⟨Z3633,(R Z7588 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z771,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z771,Z771⟩,⟨(R u100 Z1851 100),Z6084,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2645 116),Z6892,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3823⟩⟩,⟨⟨⟨Z158,(R (R Z4286 u26 26) u90 90),Z158,Z158⟩,⟨(R u88 Z1103 88),(R (R Z5370 u26 26) u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2056 u36 36),Z6350,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3033 57),Z7092,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4737 u76 76),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1393,(R Z5495 u117 117),Z1393,Z1393⟩,⟨Z2236,Z6582,Z2236,Z2236⟩,⟨Z3415,Z7316,Z3415,Z3415⟩⟩,⟨⟨Z623,(R Z4929 u109 109),Z623,Z623⟩,⟨(R u65 Z1698 65),Z5962,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R Z6780 u80 80),Z2459,Z2459⟩,⟨Z3677,(R Z7738 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R Z5152 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R Z6132 u28 28),Z1873,Z1873⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6923,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z5194 u26 26) u90 90),Z859,Z859⟩,⟨Z1888,Z6144,Z1888,Z1888⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6928,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4294 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1115 88),(R (R Z5376 u26 26) u90 90),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2064,Z6368,Z2064,Z2064⟩,⟨(R u121 Z3058 121),Z7100,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5519,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2241,Z6602,Z2241,Z2241⟩,⟨Z3427,Z7367,Z3427,Z3427⟩⟩,⟨⟨Z646,(R (R Z4941 u26 26) u90 90),Z646,Z646⟩,⟨Z1706,(R Z5972 u80 80),Z1706,Z1706⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6787 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3696,(R Z7749 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4010 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z919,Z5283,Z919,Z919⟩,⟨Z1952,Z6200,Z1952,Z1952⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6967,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z288,Z4343,Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z6418,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z7184,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z462,(R (R (R Z4794 u26 26) u76 76) u90 90),Z462,Z462⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5623,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2268 u36 36),Z6680,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3491,(R (R Z7446 u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z685,(R Z4983 u109 109),Z685,Z685⟩,⟨(R u100 Z1752 100),Z6014,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2518 57),(R Z6817 u55 55),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,(R Z7831 u55 55),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R Z5329 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,Z6268,Z1975,Z1975⟩,⟨(R u121 Z2950 121),Z7050,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4531,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z5415 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6460,Z2171,Z2171⟩,⟨Z3326,(R Z7249 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z531,(R (R Z4860 u76 76) u109 109),Z531,Z531⟩,⟨Z1574,(R Z5766 u109 109),Z1574,Z1574⟩,⟨(R (R Z2319 u46 46) u61 61),Z6731,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3575,(R Z7491 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1794 100),Z6056,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2599 116),Z6874,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3782⟩⟩,⟨⟨⟨Z87,(R (R Z4260 u26 26) u90 90),Z87,Z87⟩,⟨Z1060,(R (R Z5347 u26 26) u90 90),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z6322 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7077 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2217,(R Z6554 u28 28),Z2217,Z2217⟩,⟨Z3376,(R Z7293 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z561,(R Z4883 u76 76),Z561,Z561⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5809,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u63 Z2418 63),Z6755,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3644,(R Z7593 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z780,(R Z5091 u84 84),Z780,Z780⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6102,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2658,Z6897,Z2658,Z2658⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z880,(R (R Z5199 u26 26) u90 90),Z880,Z880⟩,⟨(R Z1920 u117 117),Z6154,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2813 126),(R Z6937 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5380 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2070,Z6380,Z2070,Z2070⟩,⟨Z3071,(R Z7106 u55 55),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4775 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1450 30),Z5544,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2246,Z6620,Z2246,Z2246⟩,⟨Z3441,(R Z7403 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4945 u26 26) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1729,Z5980,Z1729,Z1729⟩,⟨Z2482,(R (R Z6792 u55 55) u80 80),Z2482,Z2482⟩,⟨Z3712,(R Z7754 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4028 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5314 u26 26) u90 90),Z926,Z926⟩,⟨Z1957,Z6218,Z1957,Z1957⟩,⟨(R u116 Z2910 116),(R Z6996 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z293,Z4380,Z293,Z293⟩,⟨(R u88 Z1217 88),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u121 Z2125 121),Z6426,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7193 u80 80),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4815 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5628 u109 109) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u100 Z2273 100),(R Z6706 u55 55),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3503,(R (R Z7450 u28 28) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5010,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1756,(R Z6026 u55 55),Z1756,Z1756⟩,⟨(R u121 Z2541 121),(R Z6843 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4150 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5333 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z6284,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),(R Z7058 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4570,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z6476,Z2183,Z2183⟩,⟨Z3337,(R Z7253 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4864 u76 76) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1584,Z5772,Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z6735,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,Z7542,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,Z6068,Z1817,Z1817⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5363 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2030,(R Z6332 u80 80),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7083,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,Z5462,Z1381,Z1381⟩,⟨Z2223,(R (R Z6566 u28 28) u55 55),Z2223,Z2223⟩,⟨Z3384,(R Z7299 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z603,(R (R Z4899 u76 76) u117 117),Z603,Z603⟩,⟨(R u1 Z1663 1),(R (R Z5819 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6761,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3651,Z7608,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5098 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6112 u80 80),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6909,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3978 u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5203 u26 26) u90 90),Z909,Z909⟩,⟨Z1924,(R Z6174 u80 80),Z1924,Z1924⟩,⟨(R Z2821 u117 117),(R Z6941 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5385 u26 26) u90 90),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u100 Z2074 100),Z6392,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7147,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5562 u109 109) u117 117),Z1461,Z1461⟩,⟨Z2254,Z6636,Z2254,Z2254⟩,⟨Z3447,(R Z7408 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4949 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1735 u36 36),(R Z5992 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6800,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3719,(R Z7763 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4038 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R (R Z5319 u26 26) u90 90) u109 109),Z941,Z941⟩,⟨Z1965,(R Z6232 u55 55),Z1965,Z1965⟩,⟨(R u88 Z2920 88),Z7024,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z297,Z4411,Z297,Z297⟩,⟨(R u88 Z1228 88),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨Z3317,(R (R Z7201 u55 55) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z491 u90 90),(R Z4819 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1555,(R Z5717 u109 109),Z1555,Z1555⟩,⟨Z2280,(R Z6716 u80 80),Z2280,Z2280⟩,⟨Z3510,(R Z7463 u80 80),Z3510,Z3510⟩⟩,⟨⟨Z705,Z5022,Z705,Z705⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨(R Z2556 u117 117),Z6852,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4189 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5337 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z6298 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z7063,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4595,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5428,Z1341,Z1341⟩,⟨Z2188,(R Z6536 u28 28),Z2188,Z2188⟩,⟨Z3352,Z7266,Z3352,Z3352⟩⟩,⟨⟨Z547,(R Z4869 u76 76),Z547,Z547⟩,⟨Z1600,(R Z5789 u109 109),Z1600,Z1600⟩,⟨(R u126 Z2394 126),Z6744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3619,Z7561,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1848 100),Z6078,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2642 116),Z6888,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R Z5367 u26 26) u90 90),Z1082,Z1082⟩,⟨(R Z2053 u36 36),(R Z6340 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7089,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4716 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z5479,Z1390,Z1390⟩,⟨Z2230,Z6574,Z2230,Z2230⟩,⟨Z3390,Z7312,Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R Z4921 u26 26) u90 90),Z618,Z618⟩,⟨(R u65 Z1692 65),Z5956,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),Z6771,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3670,(R Z7626 u55 55),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),(R Z5146 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6120,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2703 116),Z6918,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5268,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨(R (R Z2875 u117 117) u127 127),Z6954,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4330,Z267,Z267⟩,⟨(R u71 Z1167 71),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z6410 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),Z7163,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z447,(R (R (R Z4790 u26 26) u76 76) u90 90),Z447,Z447⟩,⟨(R Z1496 u94 94),Z5615,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2263 u36 36),Z6658,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3471,(R Z7419 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z663,Z4959,Z663,Z663⟩,⟨Z1746,Z6004,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6811,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3727,Z7809,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4059 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R (R (R Z5323 u26 26) u90 90) u117 117),Z958,Z958⟩,⟨Z1971,Z6248,Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z7039,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4518,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u88 Z1232 88),(R (R Z5409 u26 26) u90 90),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6446 u55 55),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z514,(R Z4836 u76 76),Z514,Z514⟩,⟨(R u63 Z1562 63),Z5756,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2306,Z6723,Z2306,Z2306⟩,⟨Z3519,(R Z7479 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),Z5037,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u36 36),Z6046,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6865,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4200,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,(R (R Z5343 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R (R Z6312 u28 28) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4623 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,Z5434,Z1369,Z1369⟩,⟨Z2198,(R Z6546 u28 28),Z2198,Z2198⟩,⟨Z3359,Z7279,Z3359,Z3359⟩⟩,⟨⟨Z553,(R Z4873 u76 76),Z553,Z553⟩,⟨(R Z1604 u127 127),(R Z5794 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2404 63),Z6750,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3635,(R Z7589 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z774,(R (R (R Z5085 u26 26) u84 84) u90 90),Z774,Z774⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6090,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2646 116),Z6893,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3826⟩⟩,⟨⟨⟨Z162,(R (R Z4287 u26 26) u90 90),Z162,Z162⟩,⟨(R u88 Z1105 88),(R (R Z5371 u26 26) u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u100 Z2057 100),Z6352,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3034 57),(R Z7094 u55 55),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4741 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,Z5501,Z1427,Z1427⟩,⟨Z2237,Z6584,Z2237,Z2237⟩,⟨Z3417,(R Z7322 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨(R u65 Z1700 65),Z5964,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R (R Z6783 u28 28) u80 80),Z2461,Z2461⟩,⟨Z3689,(R (R Z7740 u28 28) u55 55),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5157 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1874,Z6136,Z1874,Z1874⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6924,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5195 u26 26) u90 90),Z864,Z864⟩,⟨Z1893,Z6148,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6932 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z194,(R (R Z4295 u26 26) u90 90),Z194,Z194⟩,⟨(R u88 Z1118 88),(R (R Z5377 u26 26) u90 90),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u100 Z2067 100),Z6370,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3059 121),Z7102,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5534 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z6604,Z2242,Z2242⟩,⟨Z3428,(R Z7398 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4942 u26 26) u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6788 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3707,(R Z7750 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4014 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z5289 u109 109),Z921,Z921⟩,⟨Z1953,Z6208,Z1953,Z1953⟩,⟨(R (R (R (R (R Z2900 u24 24) u52 52) u54 54) u55 55) u64 64),Z6976,(R (R (R (R (R Z2900 u24 24) u52 52) u54 54) u55 55) u64 64),(R (R (R (R (R Z2900 u24 24) u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z290,(R Z4356 u117 117),Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7188 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5625 u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2269,(R Z6688 u55 55),Z2269,Z2269⟩,⟨Z3495,(R (R Z7447 u28 28) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z687,Z4989,Z687,Z687⟩,⟨(R u100 Z1753 100),Z6016,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2521 57),Z6825,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3737,(R Z7841 u55 55),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4098,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5330 u26 26) u90 90),Z969,Z969⟩,⟨Z1976,Z6272,Z1976,Z1976⟩,⟨(R u121 Z2951 121),(R Z7053 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),Z5420,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2175,Z6464,Z2175,Z2175⟩,⟨Z3328,(R Z7250 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z535,(R Z4861 u76 76),Z535,Z535⟩,⟨Z1580,Z5768,Z1580,Z1580⟩,⟨(R (R Z2320 u46 46) u61 61),Z6732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,(R Z7527 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1796 100),(R Z6062 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2602 116),Z6878,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4262 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1070,Z1070⟩,⟨(R u71 Z2022 71),(R Z6324 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7078 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z4659 u117 117),Z334,Z334⟩,⟨Z1376,(R Z5439 u117 117),Z1376,Z1376⟩,⟨Z2219,(R Z6556 u28 28),Z2219,Z2219⟩,⟨Z3378,(R Z7294 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z564,(R Z4886 u76 76),Z564,Z564⟩,⟨(R u88 Z1637 88),(R Z5812 u117 117),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2423,Z6756,Z2423,Z2423⟩,⟨Z3645,(R Z7594 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z783,(R (R Z5094 u84 84) u109 109),Z783,Z783⟩,⟨(R u100 Z1857 100),Z6104,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u26 26),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6160,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),(R Z6938 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4302 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5382 u26 26) u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z6382,Z2071,Z2071⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4777 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1453 30),(R Z5551 u109 109),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2248,(R Z6626 u55 55),Z2248,Z2248⟩,⟨Z3443,(R Z7405 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z652,(R (R Z4946 u26 26) u90 90),Z652,Z652⟩,⟨Z1732,Z5982,Z1732,Z1732⟩,⟨Z2485,(R Z6796 u28 28),Z2485,Z2485⟩,⟨Z3713,(R (R Z7758 u28 28) u55 55),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5316 u26 26) u90 90),Z935,Z935⟩,⟨Z1959,Z6220,Z1959,Z1959⟩,⟨(R u116 (R u88 Z2911 88) 116),Z7003,(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩⟩,⟨⟨Z294,(R Z4392 u109 109),Z294,Z294⟩,⟨(R u88 Z1222 88),(R (R Z5400 u26 26) u90 90),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2131 u109 109),Z6428,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7194 u80 80),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4816 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z5629 u109 109),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨Z2274,(R Z6708 u55 55),Z2274,Z2274⟩,⟨Z3505,(R (R (R Z7452 u28 28) u55 55) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5012,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1757,(R Z6028 u55 55),Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z6844 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4151 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5334 u26 26) u90 90),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z6292 u55 55),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4575 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,Z6484,Z2185,Z2185⟩,⟨Z3339,(R Z7254 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z543 u76 76),(R Z4865 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1585,Z5781,Z1585,Z1585⟩,⟨(R u126 Z2390 126),Z6736,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,Z7543,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1845 100),Z6070,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6885,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4275 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5364 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2038,(R Z6334 u80 80),Z2038,Z2038⟩,⟨(R u57 Z3021 57),Z7086,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4711 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z5473 u109 109),Z1384,Z1384⟩,⟨Z2224,(R (R Z6568 u28 28) u55 55),Z2224,Z2224⟩,⟨Z3385,(R Z7300 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4901 u76 76),Z606,Z606⟩,⟨(R u1 Z1666 1),(R Z5820 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u109 109),(R Z6763 u55 55),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3661,Z7614,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6114,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2697 116),Z6911,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R Z6176 u80 80),Z1925,Z1925⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6942 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4313,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2080,(R Z6398 u55 55),Z2080,Z2080⟩,⟨(R u116 Z3105 116),Z7148,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z5600 u109 109),Z1487,Z1487⟩,⟨Z2255,Z6644,Z2255,Z2255⟩,⟨Z3449,(R (R Z7413 u28 28) u80 80),Z3449,Z3449⟩⟩,⟨⟨Z657,(R (R Z4950 u26 26) u90 90),Z657,Z657⟩,⟨(R u100 Z1740 100),Z5994,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6802,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3722,(R (R Z7765 u28 28) u55 55),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4042 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R Z5320 u26 26) u90 90),Z942,Z942⟩,⟨Z1966,(R Z6236 u80 80),Z1966,Z1966⟩,⟨(R u116 (R u88 Z2923 88) 116),(R Z7026 u55 55),(R u116 (R u88 Z2923 88) 116),(R u116 (R u88 Z2923 88) 116)⟩⟩,⟨⟨Z298,Z4443,Z298,Z298⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5405 u26 26) u90 90),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6436,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,(R Z7205 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4823 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u63 Z1557 63),Z5720,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u100 Z2282 100),Z6717,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3512,(R Z7464 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),Z5024,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,Z6040,Z1779,Z1779⟩,⟨Z2560,Z6853,Z2560,Z2560⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4190 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,(R (R Z5338 u26 26) u90 90),Z1034,Z1034⟩,⟨(R u71 Z2007 71),(R Z6300 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z7064,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4602,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5429,Z1358,Z1358⟩,⟨Z2189,(R Z6538 u28 28),Z2189,Z2189⟩,⟨Z3353,Z7267,Z3353,Z3353⟩⟩,⟨⟨Z548,(R Z4870 u76 76),Z548,Z548⟩,⟨(R Z1601 u127 127),(R Z5790 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2396 u109 109),Z6745,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3620,(R Z7563 u55 55),Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1849 100),Z6080,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2643 116),Z6889,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3806⟩⟩,⟨⟨⟨Z141,(R (R (R Z4283 u26 26) u90 90) u109 109),Z141,Z141⟩,⟨(R u30 Z1084 30),(R (R Z5368 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2054,(R (R Z6346 u55 55) u80 80),Z2054,Z2054⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7090,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1391,Z5488,Z1391,Z1391⟩,⟨Z2232,Z6576,Z2232,Z2232⟩,⟨Z3412,Z7314,Z3412,Z3412⟩⟩,⟨⟨Z620,Z4926,Z620,Z620⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6775,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3671,Z7627,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5149 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1866 100),Z6124,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6919,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),Z5270,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6188,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2876 u127 127),Z6955,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z268,Z4334,Z268,Z268⟩,⟨(R u71 Z1169 71),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6412 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7164,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z453,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z453,Z453⟩,⟨(R Z1497 u94 94),(R Z5617 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2264 u36 36),Z6664,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3472,(R Z7420 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u30 Z664 30),Z4960,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1749 100),Z6008,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z6812,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,Z7812,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4060 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R (R Z5324 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1972,(R Z6254 u28 28),Z1972,Z1972⟩,⟨(R u57 Z2946 57),Z7040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4523 u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5410 u26 26) u90 90),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2166,(R Z6448 u55 55),Z2166,Z2166⟩,⟨Z3322,Z7220,Z3322,Z3322⟩⟩,⟨⟨Z515,(R Z4856 u76 76),Z515,Z515⟩,⟨(R u63 Z1566 63),(R Z5757 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨Z3522,(R Z7483 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u36 36),Z6048,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4254 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z6314 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z7073 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4635 u109 109) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R Z5435 u109 109),Z1370,Z1370⟩,⟨Z2204,(R Z6548 u28 28),Z2204,Z2204⟩,⟨Z3372,Z7283,Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z4874 u76 76),Z555,Z555⟩,⟨(R Z1605 u127 127),Z5796,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2407 63),Z6751,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3637,(R Z7590 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z776,(R (R (R Z5086 u26 26) u84 84) u90 90),Z776,Z776⟩,⟨(R u100 Z1853 100),Z6092,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2649 116),Z6894,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3827⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4288 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1106 88),(R (R Z5373 u26 26) u90 90),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2058,Z6356,Z2058,Z2058⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4744 u76 76),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5512,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2238,Z6586,Z2238,Z2238⟩,⟨Z3422,Z7324,Z3422,Z3422⟩⟩,⟨⟨Z628,(R (R Z4937 u26 26) u90 90),Z628,Z628⟩,⟨(R u65 Z1701 65),Z5966,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z6784 u80 80),Z2463,Z2463⟩,⟨Z3690,(R Z7742 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R Z5163 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1877,Z6138,Z1877,Z1877⟩,⟨Z2738,Z6925,Z2738,Z2738⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,(R (R Z5197 u26 26) u90 90),Z868,Z868⟩,⟨Z1898,Z6150,Z1898,Z1898⟩,⟨(R u126 Z2809 126),(R Z6933 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4296 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1121,Z1121⟩,⟨(R u100 Z2068 100),Z6374,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3060 121),Z7103,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4770 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5538 u117 117),Z1447,Z1447⟩,⟨Z2243,Z6610,Z2243,Z2243⟩,⟨Z3430,(R (R Z7401 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4943 u26 26) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1718,Z5976,Z1718,Z1718⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6789 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3708,(R Z7751 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4018 u76 76) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z5296,Z922,Z922⟩,⟨Z1954,Z6212,Z1954,Z1954⟩,⟨(R (R (R (R Z2902 u24 24) u54 54) u55 55) u64 64),(R Z6993 u28 28),(R (R (R (R Z2902 u24 24) u54 54) u55 55) u64 64),(R (R (R (R Z2902 u24 24) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z291,Z4358,Z291,Z291⟩,⟨(R u88 Z1210 88),(R (R Z5397 u26 26) u90 90),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u121 Z2119 121),Z6422,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R Z7189 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z473,(R (R (R Z4796 u26 26) u76 76) u90 90),Z473,Z473⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5626 u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2270 100),Z6692,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3498,(R (R Z7448 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z696,Z5005,Z696,Z696⟩,⟨(R u100 Z1754 100),Z6018,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2522 57),(R Z6840 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3738,(R Z7847 u55 55),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4108 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R (R Z5331 u26 26) u90 90),Z973,Z973⟩,⟨Z1977,Z6276,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7054,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4554,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1251 57),Z5422,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,⟨Z3333,(R Z7251 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z538,(R Z4862 u76 76),Z538,Z538⟩,⟨Z1581,Z5769,Z1581,Z1581⟩,⟨(R Z2321 u61 61),(R Z6733 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3603,(R Z7528 u28 28),Z3603,Z3603⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1797 100),(R Z6064 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2605,(R Z6880 u55 55),Z2605,Z2605⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4263 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5349 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z6328 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7079 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),Z4663,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z5440,Z1378,Z1378⟩,⟨Z2220,(R Z6558 u28 28),Z2220,Z2220⟩,⟨Z3380,(R (R Z7297 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z569 u28 28),(R Z4887 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5814,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2432,Z6757,Z2432,Z2432⟩,⟨Z3647,(R (R Z7596 u28 28) u55 55),Z3647,Z3647⟩⟩,⟨⟨Z811,(R Z5095 u84 84),Z811,Z811⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6108,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2693 116),(R Z6900 u55 55),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R Z5201 u26 26) u90 90),Z887,Z887⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6168 u55 55),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),(R Z6939 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4303 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5383 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z6386,Z2072,Z2072⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7133 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4782 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1455 30),Z5552,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2249,(R Z6628 u55 55),Z2249,Z2249⟩,⟨Z3445,(R Z7406 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z653,(R (R Z4947 u26 26) u90 90),Z653,Z653⟩,⟨(R Z1733 u36 36),Z5984,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2501 u128 128),Z6798,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3716,(R Z7759 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4034 u76 76) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R Z5317 u26 26) u90 90),Z938,Z938⟩,⟨Z1960,Z6224,Z1960,Z1960⟩,⟨(R u88 Z2914 88),Z7022,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z295,(R Z4406 u117 117),Z295,Z295⟩,⟨(R u88 Z1223 88),(R (R Z5401 u26 26) u90 90),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7198 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4817 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R u100 Z2276 100),Z6713,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3508,(R Z7457 u80 80),Z3508,Z3508⟩⟩,⟨⟨(R Z703 u94 94),(R Z5013 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,Z6030,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4154 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5335 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6294 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7060,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,(R Z6492 u55 55),Z2186,Z2186⟩,⟨Z3341,(R (R Z7256 u28 28) u55 55),Z3341,Z3341⟩⟩,⟨⟨(R Z544 u76 76),(R Z4866 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1590,(R Z5784 u117 117),Z1590,Z1590⟩,⟨(R u126 Z2391 126),(R Z6738 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3611,Z7554,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1846 100),Z6072,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6886 u80 80),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4278 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1076,Z1076⟩,⟨Z2044,(R Z6336 u80 80),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7087,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4714 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,Z5474,Z1388,Z1388⟩,⟨Z2225,Z6570,Z2225,Z2225⟩,⟨Z3386,(R Z7302 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z609,(R (R (R Z4905 u26 26) u84 84) u90 90),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5821 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6764 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3663,Z7619,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5107 u84 84) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1862 100),Z6116,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6912,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5205 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,Z6178,Z1928,Z1928⟩,⟨(R (R Z2873 u117 117) u127 127),Z6951,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z247,Z4316,Z247,Z247⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5387 u26 26) u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2083,(R Z6400 u55 55),Z2083,Z2083⟩,⟨(R u116 Z3106 116),Z7158,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z436,(R (R (R Z4788 u26 26) u76 76) u90 90),Z436,Z436⟩,⟨Z1490,(R Z5604 u117 117),Z1490,Z1490⟩,⟨Z2258,(R Z6652 u55 55),Z2258,Z2258⟩,⟨Z3469,(R Z7415 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u30 Z658 30),Z4956,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1741 100),Z5996,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6803,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3725,(R (R Z7767 u28 28) u55 55),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5321 u26 26) u90 90),Z943,Z943⟩,⟨Z1968,Z6240,Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z7035 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4459,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5406 u26 26) u90 90),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6438,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,Z7211,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4828 u76 76),Z493,Z493⟩,⟨Z1558,(R Z5748 u117 117),Z1558,Z1558⟩,⟨(R u100 Z2285 100),Z6718,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3515,(R Z7465 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),(R Z5029 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u36 36),(R Z6042 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6857,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4191 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z5341 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u71 Z2010 71),(R Z6304 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2960 121),(R Z7068 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4607 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),Z5432,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,(R Z6542 u28 28),Z2194,Z2194⟩,⟨Z3355,Z7268,Z3355,Z3355⟩⟩,⟨⟨Z550,(R Z4871 u76 76),Z550,Z550⟩,⟨(R Z1602 u127 127),(R (R Z5792 u109 109) u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2401,Z6748,Z2401,Z2401⟩,⟨Z3632,(R Z7568 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z770,(R (R (R Z5083 u26 26) u84 84) u90 90),Z770,Z770⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6082,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2644 116),(R Z6891 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3808⟩⟩,⟨⟨⟨Z155,(R (R (R Z4284 u26 26) u90 90) u109 109),Z155,Z155⟩,⟨(R u30 Z1093 30),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2055 u36 36),(R (R Z6348 u55 55) u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3032 57),Z7091,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4736 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1392,Z5489,Z1392,Z1392⟩,⟨Z2233,Z6580,Z2233,Z2233⟩,⟨Z3413,Z7315,Z3413,Z3413⟩⟩,⟨⟨Z621,Z4927,Z621,Z621⟩,⟨(R u65 Z1695 65),Z5960,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z6779 u80 80),Z2454,Z2454⟩,⟨Z3675,(R Z7629 u55 55),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z847 65),(R Z5150 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z6130 u28 28),Z1871,Z1871⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6922 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3999 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5277 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6194 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6956,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4340 u109 109),Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6414,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3197 126),Z7167,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z458,(R (R (R Z4792 u26 26) u76 76) u90 90),Z458,Z458⟩,⟨(R Z1498 u94 94),Z5619,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2266 u36 36),(R Z6670 u55 55),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3475,(R (R Z7422 u55 55) u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u30 Z666 30),(R Z4971 u109 109),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1750 100),Z6010,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2515 57),Z6813,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3732,(R Z7822 u55 55),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R (R Z5325 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1973,(R Z6256 u28 28),Z1973,Z1973⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7043 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4524 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2167,(R Z6454 u28 28),Z2167,Z2167⟩,⟨Z3323,Z7223,Z3323,Z3323⟩⟩,⟨⟨Z518,(R Z4857 u76 76),Z518,Z518⟩,⟨(R u63 Z1568 63),Z5758,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6726,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R (R Z7485 u55 55) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5045,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z6050,Z1791,Z1791⟩,⟨(R u116 Z2590 116),Z6869,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4258 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R (R Z5345 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R Z6316 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z7074 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4639 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,Z5436,Z1372,Z1372⟩,⟨Z2207,(R Z6550 u28 28),Z2207,Z2207⟩,⟨Z3373,Z7287,Z3373,Z3373⟩⟩,⟨⟨Z557,(R (R Z4876 u76 76) u109 109),Z557,Z557⟩,⟨Z1606,Z5799,Z1606,Z1606⟩,⟨(R u63 Z2413 63),Z6752,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3641,(R Z7591 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z777,(R Z5088 u84 84),Z777,Z777⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6098 u55 55),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2651,Z6895,Z2651,Z2651⟩,Z3828⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4290 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1108,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1108,Z1108⟩,⟨Z2059,(R Z6362 u28 28),Z2059,Z2059⟩,⟨(R u121 Z3047 121),Z7098,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4746 u76 76),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),Z5515,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2239,Z6592,Z2239,Z2239⟩,⟨Z3424,Z7328,Z3424,Z3424⟩⟩,⟨⟨Z631,(R (R Z4938 u26 26) u90 90),Z631,Z631⟩,⟨(R u65 Z1703 65),Z5968,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,(R Z6785 u80 80),Z2472,Z2472⟩,⟨Z3691,(R Z7743 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R Z5173 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6140,Z1879,Z1879⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6926,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39782 ok39782)
