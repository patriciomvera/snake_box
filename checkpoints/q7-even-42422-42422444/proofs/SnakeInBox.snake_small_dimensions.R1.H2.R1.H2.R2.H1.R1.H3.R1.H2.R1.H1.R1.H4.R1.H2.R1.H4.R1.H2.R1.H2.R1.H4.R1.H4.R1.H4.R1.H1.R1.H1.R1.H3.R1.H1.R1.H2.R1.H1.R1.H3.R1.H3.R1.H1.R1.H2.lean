import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890281211904064) (lf 57349) (lf 57349)) (node (lf 720662262378037388) (lf 981883680853655604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 7674755370644922777670) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 684626317392527492) (lf 8486276976612030644248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565667) (lf 8412634131997808754742) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509461699) (lf 8191246156226359771144) (lf 129206509461699) (lf 129206509461699)) (lf 7583957040)) (node (node (lf 14026940557) (lf 8855247889082935050268) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 9150503900445091135552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422757008) (lf 93468555034646) (lf 131955422757008) (lf 131955422757008)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 9372062967922403770396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140413874196) (lf 9150539935839179931724) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967070875) (lf 93469628776486) (lf 14967070875) (lf 14967070875)) (lf 3211591))) (node (node (node (lf 1204359) (lf 13691347020) (lf 1204359) (lf 1204359)) (node (lf 14966579351) (lf 8412670159695316156468) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 8855491123045232099428) (lf 55531042054213) (lf 55531042054213)) (lf 60480320978986)) (node (node (lf 81000834017453136398098442) (lf 10201137176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282290339) (lf 8486529194683838267446) (lf 12282290339) (lf 12282290339)) (node (lf 43985633050636) (lf 7969732107153134878732) (lf 43985633050636) (lf 43985633050636)) (lf 1859795)) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 1433771) (lf 954875276826345544) (lf 1433771) (lf 1433771)) (node (lf 48933972254741) (lf 107762474844186) (lf 48933972254741) (lf 48933972254741)) (lf 3293455)) (node (node (lf 88520954929301) (lf 11543314476) (lf 88520954929301) (lf 88520954929301)) (node (lf 16577388695) (lf 9372062994310682837068) (lf 16577388695) (lf 16577388695)) (node (lf 8523604059) (lf 108863060230186) (lf 8523604059) (lf 8523604059)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 15301927012) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893785) (lf 136351522422836) (lf 106113677893785) (lf 106113677893785)) (node (lf 5302198343) (lf 7305577260705321746440) (lf 5302198343) (lf 5302198343)) (lf 62129856929839)) (node (node (lf 385055) (lf 119856968712216) (lf 385055) (lf 385055)) (node (lf 96768164659336) (lf 112162668904506) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 7969876222341210996748) (lf 7449747535) (lf 7449747535)) (lf 16712130791)) (node (node (lf 46732801122309) (lf 9150503880653881835548) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 1144030862041055304) (lf 11879702701) (lf 11879702701)) (node (lf 6376071191) (lf 96767761055776) (lf 6376071191) (lf 6376071191)) (lf 3293467)) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953542815) (lf 9371972926716181774420) (lf 12953542815) (lf 12953542815)) (node (lf 7181459491) (lf 7674728336952530599984) (lf 7181459491) (lf 7181459491)) (lf 83571943997464))) (node (node (node (lf 73735) (lf 1080989262411497483) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 8486340043499488362550) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 7305703361494888349704) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735727)) (node (node (lf 1695919) (lf 9150666008041444212760) (lf 1695919) (lf 1695919)) (node (lf 6862972516324592599178) (lf 136351925076026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 108861583835156) (lf 1712209) (lf 1712209)) (lf 8523792494)) (node (node (lf 117110136348821) (lf 131951865233436) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 1080989262411497544) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 7969930276531855818784) (lf 66526426865689) (lf 66526426865689)) (lf 3195179)) (node (node (lf 18143888236557) (lf 100067638165556) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019870952112286) (lf 139652607492186) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 6778552356) (lf 114362765934666) (lf 6778552356) (lf 6778552356)) (lf 11543863340)))) (node (node (node (node (lf 548869) (lf 1116998270033264704) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 1053941275965325364) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (node (lf 16712081639) (lf 8191327255104513048646) (lf 16712081639) (lf 16712081639))) (node (node (lf 352267) (lf 8486313005409049673752) (lf 352267) (lf 352267)) (node (lf 15369347237) (lf 8486457137089800208438) (lf 15369347237) (lf 15369347237)) (node (lf 8634004080183119200394) (lf 8191327221019652587528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16174948529)) (node (node (lf 11879587985) (lf 7527091322972686172188) (lf 11879587985) (lf 11879587985)) (node (lf 96768634421388) (lf 9150539929242110165056) (lf 96768634421388) (lf 96768634421388)) (node (lf 745555) (lf 111060741341206) (lf 745555) (lf 745555)) (lf 3293449)) (node (node (lf 819742003734659206) (lf 9150395803058917769260) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148162708) (lf 128656551526476) (lf 12148162708) (lf 12148162708)) (node (lf 122610245066907) (lf 111061815083046) (lf 122610245066907) (lf 122610245066907)) (lf 3342663))) (node (node (node (lf 1335435) (lf 14228185172) (lf 1335435) (lf 1335435)) (node (lf 35736342732825) (lf 9150539922645040398388) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115943859833552900) (lf 9372026978707803340900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407411962059)) (node (node (lf 112711552868493) (lf 1116976278525247512) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875298467) (lf 9150666024534118629430) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980293) (lf 7453250294686092181516) (lf 13758980293) (lf 13758980293)) (lf 2023543)) (node (node (lf 12013756563) (lf 10469572636) (lf 12013756563) (lf 12013756563)) (node (lf 1958063) (lf 1035940071326974024) (lf 1958063) (lf 1958063)) (node (lf 46734747664404) (lf 118757591285786) (lf 46734747664404) (lf 46734747664404)) (lf 3227925)) (node (node (lf 119307817394327) (lf 112161729380396) (lf 119307817394327) (lf 119307817394327)) (node (lf 32439015923739) (lf 9150566961834990714964) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177917086) (lf 122057199960106) (lf 122610177917086) (lf 122610177917086)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (node (lf 725166411895472272) (lf 9150611980239078457396) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6912860231) (lf 8191029983444245594120) (lf 6912860231) (lf 6912860231)) (lf 69826572574767)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 8634031091878768312378) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 84672327663636) (lf 7449731143) (lf 7449731143)) (lf 16577781943)) (node (node (lf 86321931657363) (lf 8486457122796149047324) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686289) (lf 1053962166686400584) (lf 11879686289) (lf 11879686289)) (node (lf 7986536471) (lf 111061412429856) (lf 7986536471) (lf 7986536471)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 8634103141776224976940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114341559) (lf 9371981933915436531796) (lf 17114341559) (lf 17114341559)) (node (lf 15369789603) (lf 8191327243009885143088) (lf 15369789603) (lf 15369789603)) (lf 1035911486239457304))) (node (node (node (lf 1122439) (lf 1117021359777448042) (lf 1122439) (lf 1122439)) (node (lf 15235113123) (lf 9150449851752004452406) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 108860778528776) (lf 48933703852041) (lf 48933703852041)) (lf 140203773485263)) (node (node (lf 2214731789) (lf 7822194192156302082076) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695749628042) (lf 9150611983537613340730) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843385361) (lf 122055723565076) (lf 62127843385361) (lf 62127843385361)) (lf 17114783983)) (node (node (lf 7822230220957885309074) (lf 8634103132980131954716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 1080990361923141704) (lf 12148170915) (lf 12148170915)) (node (lf 136354006204568) (lf 7969759141945038684196) (lf 136354006204568) (lf 136354006204568)) (lf 3326251)) (node (node (lf 15944663597068) (lf 8855256909476329340980) (lf 15944663597068) (lf 15944663597068)) (node (lf 1581121) (lf 9371972930014716657754) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 118761215164496) (lf 1892455) (lf 1892455)) (lf 98965106786356)))) (node (node (node (node (lf 548883) (lf 1105992) (lf 548883) (lf 548883)) (node (lf 10805829787) (lf 8412634130898297126964) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 139653681234026) (lf 15235375299) (lf 15235375299)) (lf 1974501)) (node (node (lf 1400971) (lf 100065759117336) (lf 1400971) (lf 1400971)) (node (lf 125905692565637) (lf 119858981978166) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 7231799293808627335180) (lf 1679437) (lf 1679437)) (lf 974899)) (node (node (lf 1204243) (lf 9150404801462079504412) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 130851950936086) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 48929945346069) (lf 8486322023603420708908) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 8634103159368411021388) (lf 1499191) (lf 1499191)) (node (lf 1794261) (lf 130853024677926) (lf 1794261) (lf 1794261)) (lf 3260747))) (node (node (node (lf 1597603) (lf 1117009263874179083) (lf 1597603) (lf 1597603)) (node (lf 10625612834976808796184) (lf 8486484157588052852788) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1026937276964839618) (lf 9372063008604333998182) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857656139978)) (node (node (lf 6346382602072256233604) (lf 112160387203096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1368229) (lf 918836583665827898) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 7969786150348663422988) (lf 114912724033677) (lf 114912724033677)) (lf 8121147447)) (node (node (lf 29138736029715) (lf 1080949679992668188) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 1144026463994478664) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 90170691190816) (lf 119311307530389) (lf 119311307530389)) (lf 3162391)) (node (node (lf 119307280490633) (lf 116559775957036) (lf 119307280490633) (lf 119307280490633)) (node (lf 32438948806682) (lf 128657088397396) (lf 32438948806682) (lf 32438948806682)) (node (lf 1144036915530023070) (lf 107763951239216) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 16107044871) (lf 13221568645) (lf 13221568645)) (node (lf 864779649611399312) (lf 9150620987438333214772) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 126457193447558) (lf 7231862342004387381256) (lf 126457193447558) (lf 126457193447558)) (lf 110621361578709332299202606)) (node (node (lf 1302667) (lf 139648178307096) (lf 1302667) (lf 1302667)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 6272631656766815633428) (lf 14966989007) (lf 14966989007)) (lf 991350)) (node (node (lf 117110136283283) (lf 9371900838335818137628) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 15301640264) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 130852622024736) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 120409073868947) (lf 9150620983040286703660) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550856863) (lf 9150666041026793046100) (lf 12550856863) (lf 12550856863)) (node (lf 15772442819) (lf 118760409858116) (lf 15772442819) (lf 15772442819)) (lf 10469212171))) (node (node (node (lf 1122313) (lf 702645109585575960) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 12214403126) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 122054918258696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 8633850931400998748188) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 9150639005135377612858) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540187664) (lf 8781532965983954173972) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162371)) (node (node (lf 30238247673875) (lf 8634112140179386712092) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 1144042956669141064) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 108862657576996) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 10805813403) (lf 102266661453876) (lf 10805813403) (lf 10805813403)) (node (lf 4362469408) (lf 9150639022727563657306) (lf 4362469408) (lf 4362469408)) (node (lf 531481387455791142) (lf 130856380121176) (lf 531481387455791142) (lf 531481387455791142)) (lf 100064618414134)))) (node (node (node (node (lf 1138821) (lf 126452897726536) (lf 1138821) (lf 1138821)) (node (lf 10671579287) (lf 9150503893848021368884) (lf 10671579287) (lf 10671579287)) (node (lf 55530236715075) (lf 8634112179761805312100) (lf 55530236715075) (lf 55530236715075)) (lf 1925227)) (node (node (lf 42334217805837) (lf 105563317338136) (lf 42334217805837) (lf 42334217805837)) (node (lf 10846928735012479320070) (lf 128655075131446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 87970325725196) (lf 44535388872717) (lf 44535388872717)) (lf 64877763379250)) (node (node (lf 1812127763) (lf 864776895194464284) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 9150611986836148224064) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 8191327228716233981974) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162383)) (node (node (lf 18143619751945) (lf 837764093523214380) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388647) (lf 9371981929517390020684) (lf 12282388647) (lf 12282388647)) (node (lf 1745053) (lf 8191327237512327004198) (lf 1745053) (lf 1745053)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 14630871130) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631641) (lf 125356405981236) (lf 88521357631641) (lf 88521357631641)) (node (lf 8412670172895966150788) (lf 76974940848136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1071985919098699946)) (node (node (lf 7527046286980775231620) (lf 8634031073187070640152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879620745) (lf 1026922976333332538) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 114358605185036) (lf 1695823) (lf 1695823)) (lf 974951)) (node (node (lf 46731190542357) (lf 8412634117704157593628) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678124) (lf 1035944469373550664) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311307415701) (lf 7674593220167616217120) (lf 119311307415701) (lf 119311307415701)) (lf 3162395)) (node (node (lf 972861642219094152) (lf 9371900847131911159852) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 8486529211176512684116) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806339) (lf 118759067680816) (lf 6778806339) (lf 6778806339)) (lf 85771235328007))) (node (node (node (lf 11074183301) (lf 16644137080) (lf 11074183301) (lf 11074183301)) (node (lf 2886000675) (lf 9150666023434607001652) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 93467615510536) (lf 48933166964805) (lf 48933166964805)) (lf 132507192090831)) (node (node (lf 1433735) (lf 8855473066865280729112) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 6494019607249497178132) (lf 16040714443) (lf 16040714443)) (lf 16712122584)) (node (node (lf 117108257235077) (lf 9150566931048665137180) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 16643981384) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 7674755349754201849888) (lf 8120901705) (lf 8120901705)) (lf 3260711)) (node (node (lf 8043618171440365453450) (lf 819754093060210740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114259631) (lf 126458467762266) (lf 17114259631) (lf 17114259631)) (node (lf 55531981545509) (lf 114362497499206) (lf 55531981545509) (lf 55531981545509)) (lf 1116978478823964700))) (node (node (node (lf 9740205143286557491204) (lf 9150287705672744402968) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10773348923200854310916) (lf 1080963973643829302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 7969876220142187741192) (lf 120410282221763) (lf 120410282221763)) (lf 1974385)) (node (node (lf 5436219409) (lf 7822230220953321111580) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 9372062984415078187066) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912791199888) (lf 7453205264187376533526) (lf 114912791199888) (lf 114912791199888)) (lf 3260675)) (node (node (lf 3691241495) (lf 9150638988642703196188) (lf 3691241495) (lf 3691241495)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 51683154018330) (lf 122056797306916) (lf 51683154018330) (lf 51683154018330)) (lf 3227973)) (node (node (lf 88521223348365) (lf 864790089333997620) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 9372063002007264231514) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 7969885260326791331908) (lf 16040911047) (lf 16040911047)) (lf 12483387450))))) (node (node (node (node (node (lf 90117) (lf 12886007872) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 12080185396) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 139653278580836) (lf 13624713411) (lf 13624713411)) (node (lf 16175128805) (lf 7969930297422576746566) (lf 16175128805) (lf 16175128805))) (node (node (lf 1138699) (lf 8855211858086892765208) (lf 1138699) (lf 1138699)) (node (lf 125906229436579) (lf 9150503894947532996662) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314800843) (lf 7969903241739952013320) (lf 129207314800843) (lf 129207314800843)) (lf 16175194321)) (node (node (lf 10805715081) (lf 9150395794262824747036) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470564) (lf 116561118134336) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728595) (lf 96767089967126) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 711652314142883974) (lf 98967589650476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557064724) (lf 119860458373196) (lf 3557064724) (lf 3557064724)) (node (lf 14698569931) (lf 96768163708966) (lf 14698569931) (lf 14698569931)) (lf 3227975))) (node (node (node (lf 1335431) (lf 1026932874287022156) (lf 1335431) (lf 1335431)) (node (lf 1826975) (lf 8486457135990288580660) (lf 1826975) (lf 1826975)) (node (lf 55531042086981) (lf 9150639028225121796196) (lf 55531042086981) (lf 55531042086981)) (lf 60480320782378)) (node (node (lf 95117487743109) (lf 1026904284635660312) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282355879) (lf 9150611981338590085174) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 91268860657676) (lf 114912724082885) (lf 114912724082885)) (lf 1859763)) (node (node (lf 10403111059) (lf 9371810766343270563868) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 981896874993221704) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547396) (lf 108861986488346) (lf 48384216547396) (lf 48384216547396)) (lf 3326223)) (node (node (lf 84122774184073) (lf 1026915279751938092) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 119860995244116) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913288357382577569822) (lf 111062083518506) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 15301640203) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893777) (lf 139650057355316) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630151028807) (lf 82472499068936) (lf 56630151028807) (lf 56630151028807)) (lf 69826572574823)) (node (node (lf 647199) (lf 8486484142194890063896) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 8855355991966666555450) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8191327223218675843084) (lf 5302214727) (lf 5302214727)) (lf 16712130743)) (node (node (lf 83417800140907063963435012) (lf 9371864809538799108124) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 14630469704) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973270551) (lf 7969786161343779700768) (lf 5973270551) (lf 5973270551)) (lf 3326235)) (node (node (lf 32437673615379) (lf 128654404042796) (lf 32437673615379) (lf 32437673615379)) (node (lf 17114341563) (lf 8634112170965712289876) (lf 17114341563) (lf 17114341563)) (node (lf 15504023779) (lf 7969876242132420296752) (lf 15504023779) (lf 15504023779)) (lf 10201653272))) (node (node (node (lf 188423) (lf 1117018061242564708) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 8855274924974350483510) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 7674638242969750470664) (lf 48933703852101) (lf 48933703852101)) (lf 140203773485287)) (node (node (lf 7600842271574581133446) (lf 6641602571436743295004) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633859947400709554314) (lf 139650460008506) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434573) (lf 111060607123476) (lf 62127843434573) (lf 62127843434573)) (lf 8523792478)) (node (node (lf 117110136283269) (lf 136349911810076) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 1117018059967332424) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026649) (lf 8191291205416773091360) (lf 136903762026649) (lf 136903762026649)) (lf 3244331)) (node (node (lf 15944730714125) (lf 8412535051706494795828) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019870952046750) (lf 8486529214475047567450) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 15369789637) (lf 118760812511306) (lf 15369789637) (lf 15369789637)) (lf 1116987274916986924)))) (node (node (node (node (lf 548871) (lf 112159246352456) (lf 548871) (lf 548871)) (node (lf 2080595991) (lf 1116991671688036404) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 139653412798566) (lf 14161600707) (lf 14161600707)) (node (lf 1974503) (lf 8191291228506517274698) (lf 1974503) (lf 1974503))) (node (node (lf 614411) (lf 8855247886883911794712) (lf 614411) (lf 614411)) (node (lf 12148056197) (lf 8634031089679745056822) (lf 12148056197) (lf 12148056197)) (node (lf 8634058124478226456714) (lf 8781623031379431981064) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507124760752)) (node (node (lf 14027071633) (lf 100066027552796) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 9371900858127027437632) (lf 1433647) (lf 1433647)) (node (lf 679955) (lf 114359276273686) (lf 679955) (lf 679955)) (lf 3326217)) (node (node (lf 1253401) (lf 819749695013699628) (lf 1253401) (lf 1253401)) (node (lf 99517749035156) (lf 136353133035596) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245001371) (lf 114360350015526) (lf 122610245001371) (lf 122610245001371)) (lf 3162443))) (node (node (node (lf 1597579) (lf 14227767307) (lf 1597579) (lf 1597579)) (node (lf 35736342732817) (lf 9371900851529957670964) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182403) (lf 9372063007504822370404) (lf 125908377182403) (lf 125908377182403)) (lf 131407411962027)) (node (node (lf 95118293049477) (lf 1143997876692123672) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 9372062982216054931510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 7969759128750899150860) (lf 112713566560397) (lf 112713566560397)) (lf 8523817079)) (node (node (lf 14161240211) (lf 1026906483658915868) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1053954470104891464) (lf 1450033) (lf 1450033)) (node (lf 48384216432660) (lf 122056126218266) (lf 48384216432660) (lf 48384216432660)) (lf 3277077)) (node (node (lf 119307280507017) (lf 8633995055385167888428) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959832618) (lf 9371927890719907987540) (lf 3959832618) (lf 3959832618)) (node (lf 139652943790238) (lf 130853293113386) (lf 139652943790238) (lf 139652943790238)) (lf 3162479))) (node (node (node (lf 9463472261) (lf 15435874315) (lf 9463472261) (lf 9463472261)) (node (lf 864779649745649816) (lf 9371972909123995729972) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 98531217785703672605851654) (lf 84671522357256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438324327)) (node (node (lf 1302673) (lf 128653061865496) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8855392020763685584954) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 7231817312605183361044) (lf 7449862223) (lf 7449862223)) (lf 1144050661371723958)) (node (node (lf 99516071190675) (lf 8634031075386093895708) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 1080983764853276744) (lf 16174686381) (lf 16174686381)) (node (lf 531476438982475846) (lf 114359947362336) (lf 531476438982475846) (lf 531476438982475846)) (lf 3277089)) (node (node (lf 102815008792731) (lf 9150611975841031946284) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114341551) (lf 8855491114249139077204) (lf 17114341551) (lf 17114341551)) (node (lf 15772475619) (lf 108864805060676) (lf 15772475619) (lf 15772475619)) (lf 1116976279800709144))) (node (node (node (lf 1237127) (lf 1144050653250650119) (lf 1237127) (lf 1237127)) (node (lf 8338730055520019054755) (lf 918834384642572342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 111059801817096) (lf 1663051) (lf 1663051)) (lf 140203773485231)) (node (node (lf 3288473613) (lf 94568469331996) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 9371972912422530613306) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 130851816718356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114783967)) (node (node (lf 7822230218758660702340) (lf 8855464061865049227292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 1117019159478976584) (lf 12148170899) (lf 12148170899)) (node (lf 136354006204568) (lf 96768029491236) (lf 136354006204568) (lf 136354006204568)) (lf 3178801)) (node (node (lf 17594132365324) (lf 9150404814656219037748) (lf 17594132365324) (lf 17594132365324)) (node (lf 532528) (lf 8855473103149164445786) (lf 532528) (lf 532528)) (node (lf 61029808136231) (lf 122059750096976) (lf 61029808136231) (lf 61029808136231)) (lf 918833289358835764)))) (node (node (node (node (lf 548899) (lf 589835) (lf 548899) (lf 548899)) (node (lf 10805829783) (lf 8486421107193269551156) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 136355548954736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2040037)) (node (node (lf 1663115) (lf 102264782405656) (lf 1663115) (lf 1663115)) (node (lf 8412526040113556504708) (lf 9150566945342316298294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 7674521151578461880332) (lf 44535388921925) (lf 44535388921925)) (lf 811091)) (node (node (lf 1543675923) (lf 837755297430192156) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 128655746220096) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7674728322658879438870) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 18143619768329) (lf 8633895976193365557292) (lf 18143619768329) (lf 18143619768329)) (node (lf 65424633159703) (lf 9150611993433217990732) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794253) (lf 7969876236634862157862) (lf 1794253) (lf 1794253)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 1117009265149542484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625612834976808796176) (lf 8634058110177997701172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954875284410613892) (lf 9150666053121420951658) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857656139946)) (node (node (lf 7526974222789667537028) (lf 9150503878454858579992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879637129) (lf 954865381221662778) (lf 11879637129) (lf 11879637129)) (node (lf 14027432077) (lf 107761535320076) (lf 14027432077) (lf 14027432077)) (lf 8523800679)) (node (node (lf 29139004465171) (lf 1116978477548503068) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672337) (lf 981901273039798344) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916693) (lf 7969732118148251156512) (lf 14295916693) (lf 14295916693)) (lf 3227927)) (node (node (lf 119307817394313) (lf 8486457131592242069548) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550824107) (lf 131955623329876) (lf 12550824107) (lf 12550824107)) (node (lf 1859683) (lf 108863462883376) (lf 1859683) (lf 1859683)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 16643981319) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 9371981916323250487348) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 7969732104954111623176) (lf 126457663250566) (lf 126457663250566)) (lf 110621361574202983892762670)) (node (node (lf 1433739) (lf 8486529178191163850776) (lf 1433739) (lf 1433739)) (node (lf 129204361732267) (lf 8634058113476532584506) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 6493992585651732906004) (lf 16040730831) (lf 16040730831)) (lf 8121139288)) (node (node (lf 99516339658901) (lf 119857237147676) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 15435874376) (lf 12953460881) (lf 12953460881)) (node (lf 5973385289) (lf 7969876233336327274528) (lf 5973385289) (lf 5973385289)) (lf 3162407)) (node (node (lf 6862900449933387776138) (lf 9150638997438796218412) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114292407) (lf 9372026969911710318676) (lf 17114292407) (lf 17114292407)) (node (lf 15772442787) (lf 122058944790596) (lf 15772442787) (lf 15772442787)) (lf 10470121500))) (node (node (node (lf 9739988966106397196292) (lf 85772107743256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 1026920777310076982) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 130851011411976) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 9372026984762365821102)) (node (node (lf 5435957257) (lf 9150359765465805717532) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 9371999934020294885434) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 8191291198819703324692) (lf 132505178595533) (lf 132505178595533)) (lf 3187075)) (node (node (lf 1677910035) (lf 8855473069064303984668) (lf 1677910035) (lf 1677910035)) (node (lf 12550824099) (lf 1117024657037197384) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 111061680865316) (lf 52232909840411) (lf 52232909840411)) (lf 3326257)) (node (node (lf 86322065875085) (lf 8412553066105004310580) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953460897) (lf 9371999951612480929882) (lf 12953460897) (lf 12953460897)) (node (lf 16040911075) (lf 130856782774366) (lf 16040911075) (lf 16040911075)) (lf 12214919222)))) (node (node (node (node (lf 1204357) (lf 136348770959432) (lf 1204357) (lf 1204357)) (node (lf 1302683) (lf 9371864822732938641460) (lf 1302683) (lf 1302683)) (node (lf 55530505150531) (lf 8855473108646722584676) (lf 55530505150531) (lf 55530505150531)) (lf 61030076801099)) (node (node (lf 80999653353768227677749252) (lf 9150449835259330035736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794593103878) (lf 131953610063926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43985633099844) (lf 7453205258689818394636) (lf 43985633099844) (lf 43985633099844)) (lf 2023651)) (node (node (lf 10134659219) (lf 7527136358968959959068) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 9150620994035402981440) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 87971265249306) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 48930482233365) (lf 9150422824656682041388) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282388631) (lf 9150639015030982262860) (lf 12282388631) (lf 12282388631)) (node (lf 1679517) (lf 96768432144426) (lf 1679517) (lf 1679517)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 1117012562409111563) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910173) (lf 126455917625396) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276964839556) (lf 7969624018563054534664) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1957999)) (node (node (lf 139275) (lf 8855392002071987912728) (lf 139275) (lf 139275)) (node (lf 1450149) (lf 1080966172667084858) (lf 1450149) (lf 1450149)) (node (lf 5436465227) (lf 118756651761676) (lf 5436465227) (lf 5436465227)) (lf 7986798647)) (node (node (lf 29138736029701) (lf 8486421093999130017820) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124826914795126800) (lf 1053958868151468104) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295802005) (lf 93469226123296) (lf 14295802005) (lf 14295802005)) (lf 3195163)) (node (node (lf 972865490711134344) (lf 119858310889516) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 102816283967642) (lf 8634103163766457532500) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181492323) (lf 122057602613296) (lf 7181492323) (lf 7181492323)) (lf 9060286475))) (node (node (node (lf 13221666949) (lf 17046757502) (lf 13221666949) (lf 13221666949)) (node (lf 11476967587) (lf 9372026952319524274228) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 7969759126551875895304) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090799)) (node (node (lf 1695879) (lf 9150620972045170425880) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 126456320278586) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 7231889370199221420052) (lf 14966972615) (lf 14966972615)) (lf 2089087)) (node (node (lf 117110136316053) (lf 125354795368476) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 17046683720) (lf 3691421747) (lf 3691421747)) (node (lf 5973286937) (lf 7969903254934091546656) (lf 5973286937) (lf 5973286937)) (lf 3309863)) (node (node (lf 8043618172539877081226) (lf 7527091336166825705524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114259615) (lf 128657491050586) (lf 17114259615) (lf 17114259615)) (node (lf 6778798148) (lf 118760544075846) (lf 6778798148) (lf 6778798148)) (lf 864785690750451723))) (node (node (node (lf 9740205143287027277830) (lf 9371648634557661675544) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185315) (lf 1116992771199664182) (lf 11611185315) (lf 11611185315)) (node (lf 129206375243971) (lf 8191237149027105013768) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849)) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 12885491776) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360118928) (lf 8191075027137100775446) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3293443)) (node (node (lf 84022336846697872777953286) (lf 9371999917527620468764) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 8486457149184428113996) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033282596890) (lf 130852890460196) (lf 50033282596890) (lf 50033282596890)) (lf 3293509)) (node (node (lf 10805813397) (lf 9150449850652492824628) (lf 10805813397) (lf 10805813397)) (node (lf 5033730115) (lf 126459138850916) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 7969930296323065118788) (lf 16040911015) (lf 16040911015)) (lf 1053944576715079738))))) (node (node (node (node (node (lf 155653) (lf 1026926274868150283) (lf 155653) (lf 155653)) (node (lf 2214846491) (lf 1026919677798449204) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 128658296356966) (lf 14161584323) (lf 14161584323)) (node (lf 16711999717) (lf 8191291226307494019142) (lf 16711999717) (lf 16711999717))) (node (node (lf 106507) (lf 9150359763266782461976) (lf 106507) (lf 106507)) (node (lf 12148121765) (lf 116560447045686) (lf 12148121765) (lf 12148121765)) (node (lf 129207314768067) (lf 7969930263337716285448) (lf 129207314768067) (lf 129207314768067)) (lf 16175194289)) (node (node (lf 11879456905) (lf 9371756723147742019612) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470540) (lf 8412670166292385923136) (lf 96768634470540) (lf 96768634470540)) (node (lf 696403) (lf 107762206408726) (lf 696403) (lf 696403)) (lf 3227913)) (node (node (lf 819738705199775878) (lf 8412526040109193527340) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 99517816152213) (lf 9150566957436944203852) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698504347) (lf 107763280150566) (lf 14698504347) (lf 14698504347)) (lf 3260743))) (node (node (node (lf 1597575) (lf 1117004867103031372) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 8634031088580233429044) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9371999957110039068772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 58830449360938)) (node (node (lf 95118293082253) (lf 1035911484024619032) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 8855473083357955145782) (lf 15503581351) (lf 15503581351)) (node (lf 14027432139) (lf 93467883945996) (lf 14027432139) (lf 14027432139)) (lf 1728691)) (node (node (lf 12013723795) (lf 918820090991411228) (lf 12013723795) (lf 12013723795)) (node (lf 1433767) (lf 13690830920) (lf 1433767) (lf 1433767)) (node (lf 48384216547348) (lf 111061009776666) (lf 48384216547348) (lf 48384216547348)) (lf 3178773)) (node (node (lf 119307280507029) (lf 1116987273641525292) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107986125593821334) (lf 8634058127770183745620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202699612367) (lf 114360618450986) (lf 140202699612367) (lf 140202699612367)) (lf 3244383))) (node (node (node (lf 2483200005) (lf 15301959780) (lf 2483200005) (lf 2483200005)) (node (lf 106113677861009) (lf 8486529193584326639668) (lf 106113677861009) (lf 106113677861009)) (node (lf 6912811079) (lf 7305586267904576503816) (lf 6912811079) (lf 6912811079)) (lf 62129856897103)) (node (node (lf 81605370723245044590002182) (lf 9150566928849641881624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 9150503897146556252218) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 82473304375316) (lf 6375989323) (lf 6375989323)) (lf 17114783975)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 1026940568519524424) (lf 12953460911) (lf 12953460911)) (node (lf 5570617367) (lf 107762877497376) (lf 5570617367) (lf 5570617367)) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 136350985551916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953510063) (lf 8855473099850629562452) (lf 12953510063) (lf 12953510063)) (node (lf 15772459235) (lf 7674737344151785357360) (lf 15772459235) (lf 15772459235)) (lf 10200743947))) (node (node (node (lf 319495) (lf 1144039659006836836) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 9150422830154240180278) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 7969786148149640167432) (lf 44535120437257) (lf 44535120437257)) (lf 131407411994831)) (node (node (lf 1187857) (lf 774704902646890524) (lf 1187857) (lf 1187857)) (node (lf 8633913991695816810634) (lf 8486529196882861523002) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434569) (lf 114359142055956) (lf 62127843434569) (lf 62127843434569)) (lf 8523726942)) (node (node (lf 6641530511650192507012) (lf 139648446742556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 1144039658134208584) (lf 12282405043) (lf 12282405043)) (node (lf 16644776148) (lf 91270471270436) (lf 16644776148) (lf 16644776148)) (lf 3260715)) (node (node (lf 18143888187405) (lf 8486322028001467220020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019870683611294) (lf 8855464095949909688410) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15369543845) (lf 122059347443786) (lf 15369543845) (lf 15369543845)) (lf 864790088797028363)))) (node (node (node (node (lf 548875) (lf 116557292929096) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 7822338320538517733428) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 131957099724906) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 8191327260602071187536) (lf 2040039) (lf 2040039))) (node (node (lf 1155211) (lf 9150395792063801491480) (lf 1155211) (lf 1155211)) (node (lf 15369412773) (lf 8855392018564662329398) (lf 15369412773) (lf 15369412773)) (node (lf 8634058123378647646346) (lf 81373255860236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974947)) (node (node (lf 14027202705) (lf 8412535038512355262492) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 9150566950839874437184) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 118757322850326) (lf 6107586627) (lf 6107586627)) (lf 3178765)) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517749035156) (lf 139651667968076) (lf 99517749035156) (lf 99517749035156)) (node (lf 120410684874907) (lf 118758396592166) (lf 120410684874907) (lf 120410684874907)) (lf 3195211))) (node (node (node (lf 1335443) (lf 14228217940) (lf 1335443) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 119858847760436) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 9150639029324633423974) (lf 125907840311429) (lf 125907840311429)) (lf 131407411765419)) (node (node (lf 112711552835717) (lf 7822338305145354944536) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879637157) (lf 864793387868880954) (lf 11879637157) (lf 11879637157)) (node (lf 13758980237) (lf 96766418878476) (lf 13758980237) (lf 13758980237)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 1035913683047874588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1080976068271767624) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368595) (lf 8191291202118238208026) (lf 14564368595) (lf 14564368595)) (lf 3293461)) (node (node (lf 88520954912905) (lf 9150503889449974857772) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959832602) (lf 125358553464916) (lf 3959832602) (lf 3959832602)) (node (lf 1144036915530023070) (lf 7969876238833885413418) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 15704342539) (lf 10000343173) (lf 10000343173)) (node (lf 864779649745649808) (lf 8634112153373526245428) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263053914246) (lf 87970057289736) (lf 113263053914246) (lf 113263053914246)) (lf 69826438324271)) (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 9150539925943575281722) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 87970862596116) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 117108257235091) (lf 8855392004271011168284) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 1117012562409111624) (lf 106114751766673) (lf 106114751766673)) (node (lf 531476438982475798) (lf 118757993938976) (lf 531476438982475798) (lf 531476438982475798)) (lf 3326241)) (node (node (lf 102814874558611) (lf 8634112148975479734316) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114341535) (lf 9150639019429028773972) (lf 17114341535) (lf 17114341535)) (node (lf 15504007363) (lf 111063828348996) (lf 15504007363) (lf 15504007363)) (lf 864776899690758172))) (node (node (node (lf 1368199) (lf 6346382606463792283672) (lf 1368199) (lf 1368199)) (node (lf 1351717) (lf 954863182198407222) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 114358336749576) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762366017742)) (node (node (lf 5435957261) (lf 8412490002516081475612) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 8855473085556978401338) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 7305793440084505690132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114718431)) (node (node (lf 7822230220957683957892) (lf 9150611967044938924060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550856883) (lf 1144040757645852744) (lf 12550856883) (lf 12550856883)) (node (lf 16644776088) (lf 7969786163542802956324) (lf 16644776088) (lf 16644776088)) (lf 3211569)) (node (node (lf 88521223397525) (lf 837768491569725492) (lf 88521223397525) (lf 88521223397525)) (node (lf 532512) (lf 9150621008329054142554) (lf 532512) (lf 532512)) (node (lf 531485236082262086) (lf 130855843250256) (lf 531485236082262086) (lf 531485236082262086)) (lf 1080962874132037643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319071) (lf 8633995059783214399540) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (lf 2040049)) (node (node (lf 1155085) (lf 8855274908481676066840) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 6272586616372495335436) (lf 44535388921869) (lf 44535388921869)) (lf 811059)) (node (node (lf 1812111379) (lf 8633913981795782049820) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8191246163922941165590) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 48930482233367) (lf 8855256905078282829868) (lf 48930482233367) (lf 48930482233367)) (node (lf 64874877435942) (lf 8634112166567665778764) (lf 64874877435942) (lf 64874877435942)) (node (lf 1794205) (lf 7969885243834116915238) (lf 1794205) (lf 1794205)) (lf 3342667))) (node (node (node (lf 1089541) (lf 14630838362) (lf 1089541) (lf 1089541)) (node (lf 10625612834976808763408) (lf 8855419039062914973748) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1026932878448541828) (lf 9372063010803357253738) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130857655943338)) (node (node (lf 7527046280383705464964) (lf 116558433779736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450151) (lf 981886979388538938) (lf 1450151) (lf 1450151)) (node (lf 13758931085) (lf 108861046964236) (lf 13758931085) (lf 13758931085)) (lf 1040503)) (node (node (lf 46732801122323) (lf 1144000075715379228) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446929) (lf 14227767368) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564368581) (lf 91270202834976) (lf 14564368581) (lf 14564368581)) (lf 3277079)) (node (node (lf 720660063086346376) (lf 8634031084182186917932) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824091) (lf 136353669906516) (lf 12550824091) (lf 12550824091)) (node (lf 6913040483) (lf 111062486171696) (lf 6913040483) (lf 6913040483)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 9150639001836842729524) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 91268592222216) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192090855)) (node (node (lf 1695883) (lf 8855464059666025971736) (lf 1695883) (lf 1695883)) (node (lf 102815948431523) (lf 8855419042361449857082) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 91269397528596) (lf 13893198023) (lf 13893198023)) (lf 991320)) (node (node (lf 117108525703317) (lf 8634058096983858167836) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 15704342600) (lf 16174817457) (lf 16174817457)) (node (lf 8120901717) (lf 7453376406470775062560) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 8043492070650799079562) (lf 9150666019036560490540) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114292399) (lf 9372062998708729348180) (lf 17114292399) (lf 17114292399)) (node (lf 8634112179769926238370) (lf 130855037943876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1116978477548142599))) (node (node (node (lf 79791760533807327459983364) (lf 8486204919017992585240) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 1035927976699035702) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 7305793433487435923464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9372026984762097385646)) (node (node (lf 3288604689) (lf 810733699665920028) (lf 3288604689) (lf 3288604689)) (node (lf 26391299309580) (lf 9150666026733141884986) (lf 26391299309580) (lf 26391299309580)) (node (lf 132505178579089) (lf 84672461881366) (lf 132505178579089) (lf 132505178579089)) (lf 3195139)) (node (node (lf 30238650343447) (lf 9150620974244193681436) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 1144046255204073544) (lf 12550824083) (lf 12550824083)) (node (lf 51683154083914) (lf 114360215797796) (lf 51683154083914) (lf 51683154083914)) (lf 3350935)) (node (node (lf 10537361557) (lf 8633913994989921583156) (lf 10537361557) (lf 10537361557)) (node (lf 12953452704) (lf 9150666044325327929434) (lf 12953452704) (lf 12953452704)) (node (lf 15504007367) (lf 7453376426261984362564) (lf 15504007367) (lf 15504007367)) (lf 12214951990)))) (node (node (node (node (lf 1335429) (lf 139647037456456) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 8043735278220454035508) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 9150621013826612281444) (lf 46734412161093) (lf 46734412161093)) (lf 61030076604459)) (node (node (lf 81000833945388945089052676) (lf 918817891968155672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912193109417990) (lf 136351656640566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099788) (lf 7969714092754625363980) (lf 43985633099788) (lf 43985633099788)) (lf 2023635)) (node (node (lf 10403094675) (lf 8486367050803601473564) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 9150639008433912496192) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 91269800181786) (lf 48933972369429) (lf 48933972369429)) (lf 3244303)) (node (node (lf 48929945329673) (lf 9150449846254446313516) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 9371999943915899535436) (lf 100617327796375) (lf 100617327796375)) (node (lf 119860996178076) (lf 7969786166841337839658) (lf 119860996178076) (lf 119860996178076)) (lf 3260753))) (node (node (node (lf 4630585349) (lf 1117012563684425818) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 128654940913716) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 81372987424776) (lf 1630279) (lf 1630279)) (lf 62129856929895)) (node (node (lf 253969) (lf 9150539907251877609496) (lf 253969) (lf 253969)) (node (lf 1351817) (lf 1116994970222919738) (lf 1351817) (lf 1351817)) (node (lf 5436465223) (lf 122055186694156) (lf 5436465223) (lf 5436465223)) (lf 974903)) (node (node (lf 46732801155093) (lf 8633995046589074866204) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 1080980466318344264) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 972894631594852500) (lf 7305676353091263610912) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244315)) (node (node (lf 972865490711117960) (lf 9150566939844758159404) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953542839) (lf 8855464092651374805076) (lf 12953542839) (lf 12953542839)) (node (lf 6913024067) (lf 130853695766576) (lf 6913024067) (lf 6913024067)) (lf 1105931))) (node (node (node (lf 13221798021) (lf 17046790270) (lf 13221798021) (lf 13221798021)) (node (lf 12013838499) (lf 9372062981116543303732) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 96766150443016) (lf 48933703852103) (lf 48933703852103)) (lf 140203907735783)) (node (node (lf 1433759) (lf 9371981900930087698456) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 7231916391796985692180) (lf 16040714439) (lf 16040714439)) (lf 69826975227999)) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 1035953265466703944) (lf 3959857203) (lf 3959857203)) (node (lf 8120901657) (lf 8191264183819008819232) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 1286173) (lf 7822239241346715402292) (lf 1286173) (lf 1286173)) (node (lf 864793395251757214) (lf 131956025983066) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 6778798116) (lf 122059079008326) (lf 6778798116) (lf 6778798116)) (lf 864785695783780396))) (node (node (node (lf 10268778629) (lf 774702703623634968) (lf 10268778629) (lf 10268778629)) (node (lf 12148056227) (lf 1144014369366540342) (lf 12148056227) (lf 12148056227)) (node (lf 129207314784459) (lf 7674737322161552801800) (lf 129207314784459) (lf 129207314784459)) (lf 7584202832)) (node (node (lf 10805715085) (lf 8486313007608072929308) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 1026926274868215872) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 90170020102166) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3318163)) (node (node (lf 100615582834835) (lf 9150666010240467468316) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557179428) (lf 8634031101774372962380) (lf 3557179428) (lf 3557179428)) (node (lf 14967070931) (lf 7969885242734605287460) (lf 14967070931) (lf 14967070931)) (lf 3342661)) (node (node (lf 10805813389) (lf 918833285130944564) (lf 10805813389) (lf 10805813389)) (node (lf 5570601027) (lf 128658162139236) (lf 5570601027) (lf 5570601027)) (node (lf 16577781959) (lf 8191291225207982391364) (lf 16577781959) (lf 16577781959)) (lf 1116994971498381370))))) (node (node (node (node (node (lf 286725) (lf 1053947875249963072) (lf 286725) (lf 286725)) (node (lf 2214846487) (lf 1035926877187407924) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 131956831289446) (lf 15235326147) (lf 15235326147)) (node (lf 1892581) (lf 8781587036667273412678) (lf 1892581) (lf 1892581))) (node (node (lf 221195) (lf 9371720692151699734552) (lf 221195) (lf 221195)) (node (lf 11611185285) (lf 8412670160794827784246) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 8191291192222633558024) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507191877809)) (node (node (lf 14026940553) (lf 819740898920677404) (lf 14026940553) (lf 14026940553)) (node (lf 95119165653132) (lf 8486457142587358347328) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 108861718052886) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 819742003801809030) (lf 8633886968994110799916) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12148162724) (lf 125358016593996) (lf 12148162724) (lf 12148162724)) (node (lf 122610245066955) (lf 108862791794726) (lf 122610245066955) (lf 122610245066955)) (lf 3293511))) (node (node (node (lf 1204363) (lf 14227767303) (lf 1204363) (lf 1204363)) (node (lf 35736342749213) (lf 8855392017465150701620) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681079912863791333380) (lf 9150666049822886068324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 495454789460115498)) (node (node (lf 112710479126669) (lf 1053925882802536472) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503646887) (lf 9150639002936354357302) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 7231889365801174908940) (lf 114912724082829) (lf 114912724082829)) (lf 135255098540210)) (node (node (lf 14161207443) (lf 981870486714122268) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 1026932871938015304) (lf 16040452263) (lf 16040452263)) (node (lf 396363501956268052) (lf 114359544709146) (lf 396363501956268052) (lf 396363501956268052)) (lf 3195157)) (node (node (lf 88520954929289) (lf 1144008871808401452) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 8855419056655101018196) (lf 1531963) (lf 1531963)) (node (lf 139652943790286) (lf 118758665027626) (lf 139652943790286) (lf 139652943790286)) (lf 3277151))) (node (node (node (lf 4630683653) (lf 15435874311) (lf 4630683653) (lf 4630683653)) (node (lf 7084274890716363292816) (lf 8634103146174271488052) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6912794691) (lf 7969669054559328321544) (lf 6912794691) (lf 6912794691)) (lf 62129856897071)) (node (node (lf 1187979) (lf 125354526933016) (lf 1187979) (lf 1187979)) (node (lf 58827831894059) (lf 116560715481146) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 7231799298206673846292) (lf 7449731147) (lf 7449731147)) (lf 17114783927)) (node (node (lf 83418980840614172431630340) (lf 8412670146501176623132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 1035947767908483144) (lf 12953460909) (lf 12953460909)) (node (lf 6375923735) (lf 108862389141536) (lf 6375923735) (lf 6375923735)) (lf 3211553)) (node (node (lf 85232590831888008332066826) (lf 139649520484396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953510047) (lf 9150621005030519259220) (lf 12953510047) (lf 12953510047)) (node (lf 15369789635) (lf 7969885249331675054128) (lf 15369789635) (lf 15369789635)) (lf 1026904287253135384))) (node (node (node (lf 581639) (lf 1117019160754192486) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 107761266884616) (lf 48933166948361) (lf 48933166948361)) (lf 131407411994799)) (node (node (lf 1140957193) (lf 7527046286976412385308) (lf 1140957193) (lf 1140957193)) (node (lf 8633913990596238000266) (lf 8855464078357723643962) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 118757188632596) (lf 62127843418185) (lf 62127843418185)) (lf 140204310388959)) (node (node (lf 7822122132367603810436) (lf 8486529180390187106332) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 1053968763756265544) (lf 12550840499) (lf 12550840499)) (node (lf 14564360344) (lf 93469494558756) (lf 14564360344) (lf 14564360344)) (lf 3309867)) (node (node (lf 17594132414484) (lf 8633895980591412068404) (lf 17594132414484) (lf 17594132414484)) (node (lf 1144016572148727966) (lf 9150612001129799385178) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 125909249589412) (lf 130855440597066) (lf 125909249589412) (lf 125909249589412)) (lf 98960878764039)))) (node (node (node (node (lf 286739) (lf 589831) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 112162266251316) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 136355146301546) (lf 14161633475) (lf 14161633475)) (lf 16712081637)) (node (node (lf 1269899) (lf 9371756720948718764056) (lf 1269899) (lf 1269899)) (node (lf 125906229502117) (lf 9150539923744552026166) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478159274122) (lf 82472767504396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974931)) (node (node (lf 7674638256168252833928) (lf 8855256896282189807644) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 122055857782806) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 13745439023113) (lf 8412535047308448284716) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148048020) (lf 8486529206778466173004) (lf 12148048020) (lf 12148048020)) (node (lf 999919527894007962) (lf 122056931524646) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244363))) (node (node (node (lf 1597587) (lf 1035944471588290644) (lf 1597587) (lf 1597587)) (node (lf 10625473221738958618640) (lf 8412697181293080428596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377182341) (lf 9150666050922397696102) (lf 125908377182341) (lf 125908377182341)) (lf 129207851638955)) (node (node (lf 112711552966797) (lf 8043699234030272217112) (lf 112711552966797) (lf 112711552966797)) (node (lf 11208532105) (lf 9150449853951027707962) (lf 11208532105) (lf 11208532105)) (node (lf 14027432133) (lf 7674638245168773726220) (lf 14027432133) (lf 14027432133)) (lf 991351)) (node (node (lf 1220629) (lf 1053928081825792028) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 1117004865827602504) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530437) (lf 8191327230915257237530) (lf 119311307530437) (lf 119311307530437)) (lf 3326229)) (node (node (lf 119307817394325) (lf 9371864818334892130348) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959767066) (lf 126458065109076) (lf 3959767066) (lf 3959767066)) (node (lf 139652943691934) (lf 8191327239711350259754) (lf 139652943691934) (lf 139652943691934)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 15704612970) (lf 11074084997) (lf 11074084997)) (node (lf 864779649745617040) (lf 8855473082258443518004) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1035941177349128326) (lf 90169080578056) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 110620845065368920025317422)) (node (node (lf 1695889) (lf 136349643374616) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 9371900854828492554298) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 7969714097152671875092) (lf 14027448519) (lf 14027448519)) (lf 8121139288)) (node (node (lf 99516339626131) (lf 9150539909450900865052) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 1144034160575987784) (lf 132504104607917) (lf 132504104607917)) (node (lf 531473140044840982) (lf 122056528871456) (lf 531473140044840982) (lf 531473140044840982)) (lf 3195173)) (node (node (lf 120407060603027) (lf 8855473077860397006892) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550856879) (lf 9371999948313946046548) (lf 12550856879) (lf 12550856879)) (node (lf 15504007331) (lf 114362363281476) (lf 15504007331) (lf 15504007331)) (lf 85770967253020))) (node (node (node (lf 1630343) (lf 6862891440528599253016) (lf 1630343) (lf 1630343)) (node (lf 29140078338083) (lf 981884780365283382) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 118756383326216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372026984762366017710)) (node (node (lf 2214731785) (lf 8486276978811053899804) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 9150620990736868098106) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 7453367392674450538516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140204243271902)) (node (node (lf 7822230220957885309060) (lf 9371972895929856196636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 1117021358502264904) (lf 12282388643) (lf 12282388643)) (node (lf 136354006204568) (lf 107763145932836) (lf 136354006204568) (lf 136354006204568)) (lf 3244337)) (node (node (lf 88521223397517) (lf 7822257255745224917044) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362469408) (lf 9371981937213971415130) (lf 4362469408) (lf 4362469408)) (node (lf 531485236082262054) (lf 122060286967896) (lf 531485236082262054) (lf 531485236082262054)) (lf 1116991671687872523)))) (node (node (node (node (lf 1106053) (lf 125353386082376) (lf 1106053) (lf 1106053)) (node (lf 14966595743) (lf 8855355988668131672116) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692867) (lf 139654620758136) (lf 46734143692867) (lf 46734143692867)) (lf 136355549855972)) (node (node (lf 42333143932933) (lf 9150422813661565763608) (lf 42333143932933) (lf 42333143932933)) (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 84671790792716) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 5570207763) (lf 9150422815860589019164) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 139650862661696) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 7969930271034297679894) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 48929945346057) (lf 9150404810258172526636) (lf 48929945346057) (lf 48929945346057)) (node (lf 64874877435926) (lf 9150621000632472748108) (lf 64874877435926) (lf 64874877435926)) (node (lf 1745101) (lf 8191291208715307974694) (lf 1745101) (lf 1745101)) (lf 3178833))) (node (node (node (lf 872488965) (lf 14630469643) (lf 872488965) (lf 872488965)) (node (lf 10625612834976674545680) (lf 9150566944242804670516) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1026937276495052932) (lf 9372063014101892137072) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 129207784521898)) (node (node (lf 7527046286980976582794) (lf 8486457120597125791768) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1368201) (lf 12482838586) (lf 1368201) (lf 1368201)) (node (lf 936861435992506508) (lf 111060070252556) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800631)) (node (node (lf 29139004497941) (lf 112160655638556) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 1026937269984591944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368533) (lf 7305658338692754096160) (lf 14564368533) (lf 14564368533)) (lf 3293463)) (node (node (lf 972865490711134356) (lf 9150539918246993887276) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12550758555) (lf 139652204838996) (lf 12550758555) (lf 12550758555)) (node (lf 7181475939) (lf 114361021104176) (lf 7181475939) (lf 7181475939)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 13221601413) (lf 13221601413)) (node (lf 2885984291) (lf 9371999930721760002100) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 7969741112153366380552) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735787)) (node (node (lf 1302663) (lf 9150611964845915668504) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 9150566947541339553850) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 7231871355800711905300) (lf 14966972619) (lf 14966972619)) (lf 16712130777)) (node (node (lf 99516071190661) (lf 8855419025868775440412) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320592) (lf 16107044936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385241) (lf 8191246169420499304480) (lf 5973385241) (lf 5973385241)) (lf 3227943)) (node (node (lf 8043618172539944263818) (lf 9372062976718496792620) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114292383) (lf 125358956118106) (lf 17114292383) (lf 17114292383)) (node (lf 1876069) (lf 111063962566726) (lf 1876069) (lf 1876069)) (lf 1116978477548142603))) (node (node (node (lf 9740205138888510980100) (lf 8855139800492854706200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 1053942375476953142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509478091) (lf 7674728314962298044424) (lf 129206509478091) (lf 129206509478091)) (lf 9372022478413690945710)) (node (node (lf 5436088337) (lf 7527082315773431414812) (lf 5436088337) (lf 5436088337)) (node (lf 24741830492172) (lf 9372026955618059157562) (lf 24741830492172) (lf 24741830492172)) (node (lf 131955422773452) (lf 87970996813846) (lf 131955422773452) (lf 131955422773452)) (lf 3227907)) (node (node (lf 3691192343) (lf 9371981903129110954012) (lf 3691192343) (lf 3691192343)) (node (lf 6863008549520194945170) (lf 1144050653250650184) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51683154083866) (lf 118758262374436) (lf 51683154083866) (lf 51683154083866)) (lf 3195205)) (node (node (lf 10537361549) (lf 9150422829054728552500) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 9372026973210245202010) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 7674737355146901635140) (lf 16577847527) (lf 16577847527)) (lf 864793392365174842)))) (node (node (node (node (lf 1597573) (lf 13690830859) (lf 1597573) (lf 1597573)) (node (lf 1302679) (lf 116560312827956) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 9371981942711529554020) (lf 55530505183301) (lf 55530505183301)) (lf 60480320979018)) (node (node (lf 81000834017446539126980612) (lf 954846689523990552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336164282380) (lf 90169349013516) (lf 42336164282380) (lf 42336164282380)) (lf 2023603)) (node (node (lf 12013707411) (lf 8855301932278463594524) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 9372062987713613070400) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 93468823470106) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 48930482233353) (lf 981879282807144492) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282290327) (lf 9150666036628746534988) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 107763548586026) (lf 1826911) (lf 1826911)) (lf 3293521))) (node (node (node (lf 1409392645) (lf 15301640199) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 131953475846196) (lf 88521223381137) (lf 88521223381137)) (node (lf 4899528771) (lf 7231790284410349322248) (lf 4899528771) (lf 4899528771)) (lf 69826572574827)) (node (node (lf 385041) (lf 9371900836136794882072) (lf 385041) (lf 385041)) (node (lf 1450121) (lf 1144016568389795898) (lf 1450121) (lf 1450121)) (node (lf 6376005711) (lf 130851279847436) (lf 6376005711) (lf 6376005711)) (lf 17114800375)) (node (node (lf 46732801187861) (lf 8855355975473992138780) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333661712) (lf 1117009263874179144) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376071239) (lf 7969759139746015428640) (lf 6376071239) (lf 6376071239)) (lf 3277083)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 12953542831) (lf 9150611997831264501844) (lf 12953542831) (lf 12953542831)) (node (lf 7181459523) (lf 7305793455477668479024) (lf 7181459523) (lf 7181459523)) (lf 702645106632753159))) (node (node (node (lf 1105927) (lf 1035953267681312868) (lf 1105927) (lf 1105927)) (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 7231916385199915925512) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735759)) (node (node (lf 1695903) (lf 9150638986443679940632) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 131953878499386) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 107762072190996) (lf 16040845519) (lf 16040845519)) (lf 69826908110942)) (node (node (lf 117108525670533) (lf 128653330300956) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 1053967664244621384) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865737) (lf 8781559994178788212768) (lf 66526426865737) (lf 66526426865737)) (lf 3162411)) (node (node (lf 18143888236565) (lf 8043600170231632674868) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019870952112302) (lf 136354072559706) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 55531914428452) (lf 130855172161606) (lf 55531914428452) (lf 55531914428452)) (lf 11543085067))) (node (node (node (lf 10268844169) (lf 7527046284777389129752) (lf 10268844169) (lf 10268844169)) (node (lf 15369281699) (lf 112162400469046) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 7969885227341442498568) (lf 120410416439491) (lf 120410416439491)) (lf 7584202800)) (node (node (lf 11879456909) (lf 8633886960198017777692) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 1116998268757803072) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422773392) (lf 91269531746326) (lf 131955422773392) (lf 131955422773392)) (lf 3350935)) (node (node (lf 100615985504407) (lf 9372026939125384740892) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557179412) (lf 8855392030659290234956) (lf 3557179412) (lf 3557179412)) (node (lf 14967070923) (lf 7969930278730879074340) (lf 14967070923) (lf 14967070923)) (lf 3162439)) (node (node (lf 10537312397) (lf 954862082686779444) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 131956697071716) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 8781623064364780814404) (lf 15503777959) (lf 15503777959)) (lf 918839886428602432))))))
set_option maxRecDepth 524288 in
private def p34450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c01c8f070e021ed437887390ea600547c481c71dea3ae42de850d07523e3635d86989f17067c1174f339e6601ca7c4c087022a077c0e2407b88d201ea7c3c5d100653e1608d818580d606127c1c4b109f53e060788f069eff07741244f618426061e03581868ecf03f4124476185961d843b387b70f521db438a833701360fa47b04719841603c4382c7050f661d2411740c5818a12fc38c87b50e8a1e5c11a833109dd3df634184fe88ab01bc22a4f2b842e16ba39fcf2b0e7d1e563ba87949ef71ed439c475b861e03ac75c82ef0eb53de604280eb05e6010404d4f77822606340bd4f758426038a713c0511c4d3dce19186769ee31ad4370429b80ca0a6a062c0f9097e031238fc71f01893dbe08684cf01c53db62848e209ed704347b4c4d101c53be677c809e9ecf0d14071472b8f5a1caa7b2c67b09d93d8e3bf87008dff018404586ff1e953d3e0308f4e9ec307741234ee59dca03127afc3131d711e363db878c9ebb024418c80e28917024c2454f5b86a2038a7acc10904913d5e1cf83e6891f024c2474f0f88ca13aa03dc07b1e1e08d27aac6bd0d313d4e01b809e9ea33c343b14f4f867a398c75c4f4b897601841ff8f4a9e9b01847a5c45f08953d263cb84ec9e8f031438c87b50e0201da23ac61d08e93d16786879a9e870ea434c4f258e32031275ecebd05351d6e04d8f250eb53b760308edc9e833c343b74f3f81de3cf6030807a9dbb00ec0394005832603bc18780049d9b018476e400580c200143d4875b0532003c0038ecc800b0184384873700093b96772829c9da700540628ed30de93cee3d487669dab024476a4f3982363cd279bc0e109fd3cd6035822103051de63d987788f131dd43c44ef99df2031238dc71b018938be06284f11c5e1c62799cf0f04593cc603080e7013601d4797cf0d0e213cb618d83e2859302241644f2b8f5a1d92794c7a10eea1c5a793c7671e4b1ea438a4f05811a03fc17f8f048dfb1bf43d047218e420312791c35d06fd398630586768ebf1d7c73083369e43086c1f34f1f86c60eb276fc0fd1dbd1c9e39387b70e053c761ae83ac9e37141c34c4f1989a6038a78bc4df0b5923be07d88ee9d63032c0688eb09e2b0d741be4f138f6a1d7a788c089018a3b9475c47578f661d5a787c7491e1b1ecc3824f0780ca3c1a785c10b049d3c2606f83e69dd31d84774833a9cb3013472c4f07807201ca387c7b70e1d3ade75b833a9e0b01540584f038112019412c8ef505961d54780c7b70ec13b9677287569dff019477a4efd883e178277dc20503c2031404e8ef98e321ed43864ee181d60bcc19d48ef811a012c058472391de23f413989668dff1e2437ec0c50dfe1c8a379c7530eb61bcc37e87010f0e3b8238ec71d01893b8677080768f071ecc3c14ef78eb61ea43c34ef584b20a6a779c2c515d93bc6071802703053bbe08c8ee2800b01cc002817a9ddb026c19b8eeb8e1e3ba63db876c9dcf024c26680e29dc73b8c06247338f661cca772c7b30e393b8e38f8e5702f51dc637e87709dc300242254edf811a07e475847318f6a1cc276ec0731d6b031475a87009db71eb439f4ed9841605ea76bc7b50ea51cee3db873a9dab096c174477f8f6a1dfa769c7b70e353b461f983e283af023c0eb4ecf818a1c643798745045d1cd639a87ad0eb13b360bd80731d971cc43da87009d9308b40a18ec78e8e3b163db87269d77024475d4ec38dfa1d6a760c5b70c3d3afe07b822c9d7b1d6c06286fd0e413aee19082e483b7023c0ed4eb984b20a620edc12303b53ade062876b1d6b1ed438c4eb385760fd2758c05301613abe0658ead819a0f9a755c6ab0dc13aa635986e09d4f0a341c34ea5811e076a1f0c6ab0da10f7e1f080dd07bd099606f83e284c7098c13286a69d470914750c35307e93a7e35686ce83cf07040f34e9d8d561b8a74dc32b07d53a66085824c9d2f14142924e958d7211142a54e9386ca0e22748c22307c63a3e07085ae9d1b1b0c36c4e8b84be00ca744c6b70dc53a1e0a98e8586ce0e22741c3671d03056c1c44e078c8611147034e7f82ee0e5a73ec02d005e175273dc32105c1140618f82e289ef13dc06785009cf31adc1ca4e778aa639d628285229ce7006c01784329ce30eec737c09104b60c841714e6d89b63912735c215049139a61c2811f02c938a62048e289ccf024c26a8409091d399608d81649cc71d4c730c7b50ed5397e06580cf0b51397626d82210b51396e06780df04911136037844c9cb301a408181ad0101395e3d687349cab17d42fe86a69ca70d9c1c34e5181aa036c019425f84ba097c3534e4f80de13542264e4d8d7e169a725c4df01c5392609085189c8f1344722c2170b51390e25d84ee9c8300bc202840702da0e143534e3f8206084c0d382489c7b040c71dc069036602023d1c7b50f45094608d816684970944065824a9c73300c71bc6bf0db138d626884fe9c6703741264e3189d61dfc717c7b50f2d38b635f86c50c2d38ae18e86749c53024c26a84869c4b085c12445ab8126100c712444f80de100422745a78b56037c2d34e2780d2041c0404e25894613342434e23899e1132710c46d0ae9387e13082e09c3b11b42bd4e1b82560752369c6b10da5386628885130065385e1b183aa9c2b098418f82aa9c2714242ba4e118ab22bea707c4e71715) (ReplayFast.packedGroup 6 0x35cc22180cd019604046f0807b1bc61c640398f3d007a117c6e68dd70bca14e47d4471981ea0c3c7f344438752014c10280f51c02110c17580b1016a077425887191fd23732700c20501ea022418780651bc2380417580b1016a07742488719018a01cc79e8de5007a117c6e68dd71f6f10046f3c4db08990ea61d48ce28c8b3edc07d850d1b123f6c0d88ff9040a03d46f18ffb04b20224187806505963ba43d68f010cf217a438d84b90c8a15046f38de51ffb1bb47dc4ffb85d607fc4774fb781f63eda7fcc0fb1fb6068c6844ff79ef6071a7d0c2f11f413e7e01b80e71f3d3fbe07a81e5007e3fba7fac4cf1fc53fce24c809c9fe303d40f08fef85de3e7a7f6c4cf09f13fae1ae83aa9beb04040ff84b30165110e07a810104b20194186808905961eb477487631e0217a433c8f0d0e3601cc79e84b9007a110c27d84b108a637d27f4c03d00e53f9e38087071ea21d2c1f4823480f701ec23483e91e7a3f967a887009fc710042264fe1806210d2700c20501ea0964032830d01120b2c3d68fdf0ec63c042f48f0d0e363cf425c844308a638027efc30d01120b2c77487631e023c3438d84e51e793d263d58f489f730ca433a4fb78a1a36247ed818b1f723eda7eec52102893ede07a820504b20c3416587650e963edc6714fdb809602027ecc2230b513ede0ef822e9f333f241ee4f278c6e17142e982928ec33c9c04d450d9b1209640448fb701e214347cc850d1f6e36243b0810b1fb13f5e7a887011fad3f660788259061a378465b82ef006e0b2c77487631e763c3438a807709ce1eba7ebc073006e32da7a8c2591dae3c4c14c82cf07220e9c1ee47618a1a3edc0788d8904b20c343b0818b196e0bbc01b8f508ec3085412c8cb701e20c3404482ef006e1d827eac21f030d14362868d488e7f071439f82ce8ecf0e9c0e2450d9f6e3624286818b042a07f43b3425f84be0a4a7e8cf0d00ed3b7e26e844e8a1b08540788fd11dbe07e4175850d07d23f4e07e824c9fa33f4402a8fa701fa3f4a7c9c0f108d23e4a7e9c259061a338c08a8f8100721c043818f131d8a0b2c16782eb016207747e64fd19ae63e9e078830d05da3e9a7e6cf1502853f2619486ee9f6f3edc7e48fcc9f9f0fe42254fcd81d632da7e4cfb71a9231ac10a80e51f9207e47e5c1ad04913f267e482eb03fa23ba7e4cd89057a096418682cb0ec61eb42f480f900ca02247e481a70366338c6848de11ae6378c08a80450a82150c37b8de51bae0fdc26884549f93012c07280809f33326c1778f989f8f046c0c04fc5842a093a774c30d1dd20b2a7dbcfb718d53f0e3cb84ea9f831bb42d74fbf8f561e5c2774fbd8dda0ca41f24fb79f6e3ee61768fb89f7700b4092838905251cd675c87351cf53ede7db8d889f730af46b94fb784b202247cc4fb58bca10da7d9c119040a1c4438687130e663dec3a5817b038a08b41c883a71f630fa41ee450d861a022419b850d0ede001c7d7cf0d00e53eb610281df00723bd27d5c101096202d27d4c401086d1c660c987189f4f095c01d8f5185963d440394fa58e0a01ca7d1c74b045d3bb6177830d01123bb4003850c9f43010412b8f9f81363c9c1654f9d81120bb412b850c9f37042c1244f9987da1432203c407080a1a9a7cbc20d0f553e560398ecb1cf53e4e33d84c109d93e461ad837c8ea309dc3a887629f1f05942cc816a9f130c3c7bbc0eb00820bcc7764f6f821613e27afc4e709353d4e08d81829e9f141c20e85229e9b02d42cd80b09e670bac24880b49e630a7477bcef70895031607c80c480f7018403d450d861a1432776c0851dd91d6e042875a9df3021477c4ebd80ca3af2772c0651dc93bee0748efa9c83016c72046ff89861bfa792c30f1e9d1bce03386f29e1f03cc7874f19897e13c223ac08b08e93c1e0428f309e07166c7354e118b3239aa3dbce1116291ed61038f768f6701bc7b74005840e00123d8c4bd1e991ebe0428f528f5b0c4c781407780c201da039c06100e501e6030807880eb018403a41c5810e071214cc0650531027e042809e8597022416541c7810e071a0e4c0870391112e033844a8137021404d4471811611c214fc065053d0a76032829c82f7018c0bd446f811611ba239c08b08e50276042809c8143021405042cf81120b3a166c08905991bde3d986f68ea31ecc3a847298f661ca23d5c7b51e491bc63da86f08f531ed43d5478b8f6a1e2a3bac7750f611e863ba87a08efb1dd43be47a78f521eba3bbc7ad0f4d1d2e3d6874a8deb1edc37a474f8f6e1dda37dc7b70e9d005637d80148df31be400a46f78dee005237ac6f500291bc637880149deb03bc0308f329db30c8432b83c305d13ae60328f5e9cf704640318ed89cd308147c4450181221402727c0911cf538f602c8e689c4701bc7114e1f821638d2243c093090d02e604680b8816b023405a448981261222246c09309190aae03682aa85d3024417442e181220b82171c09105c50b9604882e49c37024470f42e781220b9a0c0c06b030106260358188810301a404040b3811a02ca058c08d016102de04680b6830701ac0c14e15811e386a0eac08f03a9074e04781d283b3023c0ec445180de1142229c06f08a51d7e2048e4e8ea7014471e473980da38522dec3291e3114363af82ca875303d41028259010e0c3c03281150332)) (q (ReplayFast.packedGroup 6 0x24480a50e58b6e1772871c285060d438615c83f4a1bf096437850dd83820eb286dc03700ea3cbc3d750d9804e03440c450d78a0e149286ac6570d153b2e765817aa1a7015c05a50d1858a0eaa867c26704d21a9a866c089061a1c82865c06504aa1bc2864c08b098a1eaa863c157071d431607f82fb0169430e10d83b703a5430630c82e2a17f042485ec21501c542ee08490b9842e038a85bcdd108ca37a285ac4dd08a542ce18c82f92163096c17050af9a8e36cc856c21506360fcc1ee50ab809e0202854c4210bc1429e2838576a14b16dc2ef50a380ba3e9a411d09301c6023c1dd480b902e202c2108822902f108c20e8816a1430cc41f540c38c3a030a84fc037213b125404e509b8ae611ba84cc61d08e1425e76d871301393ebe7d78710a12b3cbc04d501181ce00dc74c84f903ba40427eec0471fb9424e048832101c542460788072a11f119c29080750e4e0512846c1fd0499422e0948ea4a1130174019508784ae0bc416450858b9a420e36486a6a1030d340548304a0ff0c3412b82ed059541f633d833ca0f708640918188a0c313548305079876e393a83bc0ff016941d618d83e6a0e716d434c50718b6a1772837c34707e941b60a98388a0d70a141c350698da22bba0b7c11d03a505a60b7801b02d1419e31f86e0a0cb0c841f2506389be19d2830c40908a910ee2828528886310c400f843aa0bf015c25584030865417635185e6a0b7105424f505986ce0eea17ac08501120bd282bc28d07154156146838ea0a70d941c5505185b20eea827c5550a49413631f8622a0971714318504986b20dfa823c6ab0d9d41161aa83f4a0870c841f150418e9e1e6281fc5250d1e1b3a7adc3431eb540f633080e285eb0cc417a503b827e07a281cc5550d9d40de16c8632a06b1abc3675033869e1a2a818c35d076140be12d82e2a05b1aa4367502b8b6e1892813c5070af53c8619083b71e41407e04680fd01c5407602b80b2995f03cc07380f1195d3d8e2258f6300ed3da610b810b1ed1404e01f806301d2401c3da87310e19401e0f2809a9fcb172c3184fdb81d6125c021809e9b8f00f422d844b1ec601d26e1cdc31b8e119c6df4dc388b611846e14fd7809602ca7e9c2190246074a774c09b1fb608ba671c12906ce074a3d9c0ed0086126404f40c385da095c774407b80f64074061818b0f6603146714f87843e060a7a8c5d31f0d357e2b885a89abb13442d74ce39a92064c68447b399c606646a4407b80f6042480e80c303161ecc1f9821503f6091a3d9c10903161ecc692c21307e6093a3d9cd09031e338a39fc6c70ddd1036206840b0d4d030e0618da283f312cc0fe80b281873494061901d01ce32dc061901d01de01ec39f8d4907e608540fc8fd28e7f030c80e8d8900f603bc6a480f319c6378418d8215011a1ecc05f83f31ea21c0401c8079022a1c9412c80bd1abe0774809873f028a34241d38dd70a360f7422d83a1073635746e64d5f842a0fcc072824c9abb015c25884070865356600d818299f3046c0d181829937197c37740c38186368a0e1c365070d030e6c4807b203a34947f2820d040a080c18d831304b2022403280c319f2326c6ae803700e61c0476b8f131d723bfc16783910bd20e9c0e183e70de21bb41fb8d5f0bd637d46aa4cf981863f94101831b06260fcc7eb40c39fca407c80380ff011a083410280c304060c6c1898cf91aba01ac81587651ed6136c6af8d591aaa17ac22f86f31dfd407e102820306360c4c76e87011ea20fcc6a44fe59fca407c8135029897e1eaa813c32b196e35241f58f9ea03f3f9418d831307e608547eb4fe59fca0c4c813870104b23c4c16582eb059e0e9c383874b1dae3ae41c88d492052407c6715029863603fc02980b103ba08b41f4902907b940ae035821f01c540a60ff8eb0a04f3b7415d8d729fcb0c6c18983f3042a3f9476e9007a00e35ca812c03708ca126403a90239e5e0272810c2210301407e01c81df1f49407680c807aa03719a43775019857e31aa80bc2150499405632b863499f308141058cf8a02708541f9831b0626096410581190e7e0e9c1ee83910e693dd60358f74a023124404e500f8b6a177a806c0e7006e01ca805c3150e39402607084f8a00f07f4782500587ca400e1b683baa0030f040714f6b8636088c7b54fff84461d927fec16702de047c1c34ffb8cea19cc7fcc5cb0c6d36d632c80e280f701ec6da4ff1823606222dec21f00d616f27f4c5e908a93f9e0c1802f08993f7e117809d1fb71c3c3a3407b80f6368a7d3c407086d3e7e01b81e11de9392e26f8ffc9c030e841cd86a69beb136c22a47658652392a38cc4db08a519162e286368a1b026c0a184e38e521c4203dcd250c8a062c6c48259061e01ec17782cb1e761c54075808900ca143410281e11fe21c847cf80a1008631ac6e68e271bc2138c77446459a4a362412c830f00f60bbc16587650e9603ac286820508870784117407b80f634921d4cf4509d501ee65b850d1b121914635807b031606640c98ce31a12031610f8f5280f708141d4844301ea0c3c684821f0236031406681011bc201ec6f181a5030503160298259061e01940628df51bc1031608d805301ea02247ef82eb016202d40ee8491018a379438c8de3034a3cd238cc4690e0a3cf2221c3a900a63e9c10280f5061e) (ReplayFast.packedGroup 6 0x45ac14b85630f851eee01e80750a4f109c3a78702852f184c14b4447869e0fd214bd16b052e04bc2a888111052210421085050a4d0e562c985a8852f0a5c3e08025002e204461f84370c0a01bc424844519c10a5e306880b007231041ca806900d606d412082250f8203cc0ba806f00be205c6ee8d0f08be044c3dd880d00ea1f3c40c8701088e04fc37887e9052e455c3f8481781e6036c06b806f004a005c2d783c90c2610dc8b98819102e1bb401c806f00d601a402f8ddf1a22329c6ea81130f7601d43f883f90e020a5c3784817804a005c21b83c901e601bc035805f098217ac18b8d071b960f0c23290af0f7620343f8867b102e05e47a4439580d201ac0da82410f82036c06b806f00da33fc6c38d8f08be16bc40687cf0792152409f87f10fd20e241ac8394988305d43e1480b81b6035c0348025002e31044068613086e31c4633880b0b5131060348025002e3104676d15318cd31063e0806f00d2115c6344c3f80de30fc22f846519d930fe03780691882115c61f481d80d601a48b3417582ea0f243e080db01ae16bc8aa881d22e31ad43715155a2aa01a422f8c7082eb45ac3e0917102ea45dc22f846500de01ac6838dcb031e14e46705177a2e2036c06b806b0fe205dc68791758b2216a20bac7f300d601a40bb8c4282e305d40b88ed2a2e7117c2328dcaa2e3217c8b5516f88be37728abc6c322ad371e1fc8dc68f831f048b5d16b00d601bc6f78ddd22db150c687516b81b6035c36c86bf0b5d1f26637819518851f0606d80d70f8216bc3e45167999a459c61e806b00d245a60c68c42a2cf01ac666806918993336666819303323312666cccd031e33da8b2c0db0192164c27c5163831e342a3e4c7c901b603246f591618b2e13e28afc1931a9d1f263e4885f8316159a417c0c901b63c0c27c47c98f82036c06b806d0b5e363c3e087c901ae036c2d7806f1bd63df46ee85eb1be51f263e080db01ae032441787c90c1213fc2d78dea905f1f0406d80d70ac616bc06d80c9004a005c6f584ff0c12183c40c882f10be10dc2108dd2a2ab01bc6ee5151828a1c9e3938072a29b166c21947c1a2aa453406d80d7019201bc03580690c1a185427f8d0b1bb231b43e09151031e339429c8dcf049e116c1e481770fe14576037806b00d2341c63481931a8d1f063e484450f81456e1479159a0ba0e1a8abc06d00d60d941d25155804a005c30a8613086e036c06484ff00de01a46ec8c6d1b9e116c408515180d601a46858c6d0326352a8a6c6bf0ac6453406d80d70b52032401280170c2a13fc8a891538c2610da8a8c06918da01bc6ec8dcf08b62034309880b8b26202a8a7c6b920e545363778deb1efb036c0648f7ca2970c3c75e46f38de60a6a8a4c2190356060a8a3c255228b0c5c14d4fd189d63f443cd5143809603ec0405141803e009401580311c3214f289fc4bb092611bc212913d8ef21e3a89dce5108a944e626e8454a26f172c31c4f57864a3d5a89ac0cf019a1bb433b5133895644c62018486a25f0c44075871ca25b11c432787a70f2507262b981c88e43018c1078720a257104435351298192031c201805b0065449e0d08182a24b162c714429f86260a7a3bac12703110cce2f5808b0c3a096475e829b0f5a1d7419987750c9d448e353912189b218a42088488a1d707048754ef180d63bc22bbc1c10aed447e04c81ea8cbb197488ec6c50ddd446e21091198b6e176a88bc68f0a49445620f85daa227085484951118b6a176a887c099094144361b5815107193ece31e8f9f8b76187a69ec0af060934de02b80b89a27024c0488ff899f70cac33f4ca79baa31cc22d8dde994b31546c2845b1b0d324e6c08d890c3a3642648c07b011a02441a38c49850a0c02427c285071d20b62b186d880f701ec3fc4815827243da3fac6bb0b761a623e9c36321a117ce1798ca480f7443442c87f50fa620b403d8595109e1afc1bbc6d9010716642b3407b8b3e077440a83e921b2035406980d1018e024c046802b004e00640488029011e062c12082010b360fd40a9815507ce16541bb85190d7e1bbc35386d90d0a17cc0d884fd08aa19c4219861900f613144108c490a8e020c65a4c499892324c2498c909893125424b8d128107020c048806302f2151c63480e7006e01cc77a87011a7a34dc18987aa905b1f4c0ee87f507d2436406a80d301a202340158019011e329c35f86d90b2a16a465e8d2b0dde16642b3818b048208042cd882d036210cc62481791a9e03a47d98f9f18f6321c0218ff2989333ec62482051f3d43762c88566994f034c06883e6909f20e42d0885c908b0ffc76947e182ee343a3e9c7f50fc20d8c3e990dd107120b606a80c71ef9205606980290c1a0aaa3f0d10f0db215442c8808d005600640488593086620543f087d3105a208420e80990a0a211465382c5109d443e06a80d10126023c34e86bf0b5e163a886d1050fe9442e3579038a213108c2ed4845812602443228845220f108c2914cc9999a33240f08c8ca20b1ac43685103811a02441a78304a1ff0d6c87f510186b60dfa87fc13706fd43f626386510f4e1c8287dc2731e2943e6236861e9cff1af473f50f78a0a155c29250f5827e0dfa879c5b7058a11b431250f184da3c52877c08d01220c12876c5f30d4d43ae16283b0a1d30d8c86e50e78126))) (q (q (ReplayFast.packedGroup 6 0x8e1648f3b219900862a38c88802f15240348017004600840c7819118dd0086011802100d601a462184611a19008e2a4801700d2008403580231886116c22f8d0519de458a011c549025e005c40e818b0042035c0648547049e05d42b64017804201ac03480171886151c00b80690042008c663855100da3154037806b18e20a5c42a805f0fe63a7442d86ed0dd631cc1d285eb0d461804424405f852e2154034806b188601b41c98c548047036c06484f900d2005c2598c39094a0084034801718d6130c04584910a9233bc633804707f201ac621811300da315406d80c900be008c27f86850d1230fc62e8c4b01d6082c38d4023810a01b40348c5501b2017c011878d0e1e1bd48bd847104aa316430c8c4f05c60bac17c809f01d6317200bc3f101de03c4073802108be005c6db8cad230a350200bc0db0192005c34484fe802f0fc4073802108be01bc66391531972009400b84b522cd0fc62a4803900e60fc43d487bd198e009400b84a922cd1ef62a4802108be01ac685811300da362c66387010072378404583ff219635d429a8fb48f5333bc1f847099be6379430e8da887e3008422d806d1b0a117c6e787090ee21c043d48ed701b60364064806f00d2008c27f8f7d0cf21a246538db1099217ac188833b1dfe193c17590c11b3d00862a480db019201bc036806b0f7a00846c38d07031e0fc48b98dd909f213fc7be86790d12377c6d9831101e23e043848771067a0fa48bf43f18f7a01bc2a48039004201ac683818f1df63764079806d1b0e01a402f802307e2377410784bf105e36cc1878f810e021eac0448085010e368465a8d2305820bf483c482f8f7a1524035806f1a0e063c0898039004220bc77d8dd901e6035c06483f3049a0774808851b22a140460128017086e200e309856487e30084808806f1b6608941f983f1100540463de854900d601bc683818f0072008477d8dd901e601b46c3822501b6035c1878f810e121dc42d783ed0dda41f46ef4efb80de036c06b80c9230a13fc7be8cb50cf21a246ef80e700e636cc18887030e121c3c3b8833d07d24042417c7bd0a9201ac037802100d204bc77d81b9105d461e25185ab0b2210ca8c2c0c9002e07e28c1c2f301354606107817aa2ff035c064859b0499008603780211a8d3e9628d8432804300843de80ef0a9200e4037806b1f4a341a8bec2071de900862a481dd22fa07940378cb501ae00840ea80c9002e164c059517d83be01bc6914fa5840e3e928bbc1e522ed45ee04482590de945de074809ca2bb166c27c4cf18e521cf2420c1e51fbd138e01f80e909c51ef6034806f18d115263de88410a911fd63fa8c68908301a40378c6900d61fd62a38c428f7b01bc03691771b0e33c43de9177108201bc6708d47035e20ba3deccf10fea00f48bb854900de017c11280ef041245747be80731bbe1c0426583170f7a1eaa678c7f508ca45dc6784fa583263e928bcc2f3013d1fd68bb87f500de372a8bbc45b0fea1524035916b8a8e34128b3c5350865459612a8298a2c3190c7544cef81b60324620c4af09f120d661e8cef19c11fd6420854900de009400b85350866164c25487f522c231046eb88351a4545860348025002e14d421985930fea12a46358c4b106b15cc41a4c41804a005c4208535086612bc2a4806b08be151c685484181b603240128017198e21048b084af18814586037806922af455c63484671b95455e230845918cd2106663806f00d2339c6378ddb1082455622d8dd0998f01bc6638efb9df611847b1c45f1bd13bee6ed8ebd88d2376266ec2591d79336e13983829883310427d4ccb806e3e52663c06f00d231a4637845d18d921060128017095e14ec21948298aa240d2406cd4b08be351a2a4c80d0a92111442445498a920a5c6638f63198e20342a4882901b603240348c6708ae332c6364829804a005c414853919b920a622f80db019201bc30584ff22a51526406829710aa152423090348a93203414b885500d601a477d8c470a921b3a406c29710aa036c064806f00d2455c66d88290abe203463f8df908ca108470191551081336e8b08551052e336a8b0c06f00d2458477d8c7ea2c3455c06d80c900de3bec6fc846522c2380a8abccc700de455c29c8efb1bb5455e14b885500de20a42af85651bb5455630884fea25b1a441bf4efb852e156442a4cf180de3762663ccc700de338266dd03510a9331e66d845b198e33be22f8ce499bb181c21b439387261b3a66dc0691879335e0438efa9997182c27f4cc781b6032427c84ff0d123df42578cf119ba03c466384a519dd331e0368cd70bd60c5c264806b198e036c06484f9092213fc33c80d901ae017c010802301160ffc89686190c3a336c17182eb1d6e4594105859b03aa332a8a9cdd9215f116c6e74fb5804a005c7da4f638a721592676cfaf0139138e0f284e29883184421a4c3f8b261fd240cc6ab0dbd205e12a914a901b0a5c2b2480b87fe11ba3fac0d70042166c0ea47c38a0e148a3e0c2730bc1138e04e84e302891a1618b830f18e61a1462e429781ae032403487c122d60a5c40887f50ac6093c405845f08ae319c29c881d0f85202e2b1915d0f851fd60378069004a005c3fa8c6922a645ca3fac069004a005c22f845719d91fc68b98c688fd3004c0038f628f9f0d6c3fa429782ea) (ReplayFast.packedGroup 6 0x287447c8a25038227d68b186248763164c51f83b10c220b0c23589f5147a181c52749f58762184418f8e67058611ac4fa8a31146a24043118625237a18f42d989f311f928d681381c113e128c6161846b146a188c31291bd0c7a16cc51889f38d8a18021d8c2c308d646444fa902b076227cc51781c111f527d64fa8a3311fe413e0e090269ee71afc3778ed9864213641748031091d28fe76c85931ee6466c82782c308d628fc8d591df17624796312868d0da1477e5e6904d17a946ae5e98bd1167a15648234a3f947e3b642c98f732336413c161846b23be47948d5904d0c4a1a3434a86cf0abe43d449a51e78abe2d528f2d1ad23c92fae3138beaa3cb2fdc4bf91b58a0e46d28efc2c308d647948ef904d0c4a26042d986930d2a04fc1c051e597ea25f4283813f0a4a154c5b94a3f88d60b0c76c8f730b26466c8278a3f1479478e2af86ce947f28fc8268a42a35f086409181d4a09f413c161846b235e2ecc311863d0c0e2eba8d7d04f058611ac8d789610c4618f4303895ca39b1a5c29251af88d60b0c82791af027e18942d986930d2a0e061c0852904da10542f351c5821613fa8d7d04f058611ac8e291af144e188c31e8607144546be8d786a92071471631285bb0c0e2942827cbb112be28f409f8c0f209e2f6a8d7c6ef09b21fa424785c3081e47328cdcf731db2164c161846b238a478c8d7919aa3c7478c8d991df23570f848d551e394ae0f8452a51e1a05641344b751d9a3b218928efcc3517e247762839198a3b31a4c292512da25a1b428e2d1c523b2476e161846b233d47168ec82c308d647128eccbb108d60b0c1e9919323b21364374848f081e10448e651d9a23a1bbc3548bfd180a2a6428285b502e9468609f8970a33316842ba4f738b263dcc76c846b0c260b0c8d08bb10586464c5aa8bfd12be2f6c210813f0a0e14a25f7c04f0611296e8a88bee94a70d1c8cc4a4f94a6293c3114a5394a6296a8ebc50723ab16d48e8c35b1f192f2e8e88bcaa3a71a9c36183e4a3a3190c5e14b698c7e192c5b451cf8c7e192c60351cb8c7e192c5e2487b827e04f443d4a4f8c7e192c5274f738d7e1bbc26c848f081e10447b94ed99db213cc26c834b0d1547262d08e88a38f1afc64d51ab97e6141c8d54ed986963b627b9c6bf23993b662c9848f003e1854017816d1db2471c8e4824b094a472c34582bd0c163dcc2b281b907a606228e6c3b30d4d472617e848f004a0b4404991c901c6472e252868b0c160f5c7b951c989ea0af408751c7895a0c22827c507209d42de28291b4913342dc63747b7836a15b43db8fd7113147168158a389db30b541a791c5091e103c20884a50d160ecc76c86a70bee3dca8e2c4f3238713643454ae5a056188c573863d15c9470684881ba869b0d3418451bf8c7a2f228dec2c308d618ec31151bb888a17b240cc63f103146e62108e76a36f0d1c18451ab92f604fc8d551b5827e413a48acfeb122946ce5e791b187c22f32755c63f1d5546be885902b1856413461351ad8aaa411a8d5d04f186946a609f9100885b10b48d3c2910bcd469634a837ea347084407151a1a0562ffc8268c02a33f40ac3128bad12b61a5487a4f7d9efa154c4504873827a04fc4394383827e0e0a8cec2890bcd294e7d98a528c4f192c2dd8626a33740ac5e0904d177946661448308863f098418f82e8a32f04740b6519586920c228c9ca39205628f28c8ca21205628928c7c69706fd4636823897aa3170c8c33943b18c4a1a542db83b113e53f460798fd086670c341994ee981d23ba28c4c22103113eee08d8fba8eb701943ad40d781ea035a037c0e900dd44fe1fd913ea25f02148975185883e44427c5c0ef1f153fbe1868fee9ddb03ac77646ff81e61bfa792c0f11e491d9604687648f7b08443de4d25821234928bcc04122f1072610681c89fe703b47f9508d842e423285fc31b217d401e01f9006a04b03b48124fad83323eb278cc0f71e3111d626384749e0f00dc7834849897621228c1c21d00bd45de01f9176a24f084c8934f57843e3d5a8a4c12322913ef61118fbc83f303f40fc47b580c61ed23d7c0e70f5d45fe0a98e929c370c7c70d517b80aa0a4a8b3c60b08a91bce2f586f2a2c71a4c2bd51538646038a8a8c5bb0c49451613982f6a273108c24f50f7827a43da866c6b50dbd430607886f2a12b1a941d25091830e3fc40de47e989b20c8c31686708de71fa4379507d89be088c37685ac853f096414f504180b205b2808c42321493f5e6668c6e9f6b1ae435786b518613df66668c43199a06546264b95a0e217742db8b949dff30ac6118be717263bee2d08f6c9b3f367c5b6863d16e1367e321863f16cd2e665b6841f17312e5e5e38423172d207601b881c8ecb01a407d876499df06ac8a14cc781f63f5a62cc04d0236068c0b34c3f91ce23b421188e890b71a9c20388558b9e00ca424c3fb092611ba420c3bb07cd20be2fc91388a030984280481d81ce4254039473f87c61cfc1ee47f38ba211ec31847bd83e209223d4c03921211bae5818555162919be10f83e48cdb19b4070866e8d0b0b641814549897a0fe42318499008603b42ab8425208213aa1f8c5570aba2ed21c9c05101010a5e35686d082eb0d6c34c40d98bd6451206bc1e5230503260f780b280df00fc420406d8eaa0a6202fc58b03a9)) (q (ReplayFast.packedGroup 6 0x238c5e789430c1e46c24a1c6eb0ea2238c4da8b7d013211ac5dd849f083e2cea471c6110ea21bac471493b80aa02e2471c46b11c6250c49d846b130a25bc4768bbf0c122ee24b7c9b70c1226ca4a1ca2b144228a4760864b0c12288a471c8e307c224ee4dc8bc111db09cc87248e3941a28842db911513fd1d462ca86eb0ea2238c476893d11e224ec3088968927709cc211893b12f2177c2da860912e124ee2ef86930aaa148a476c6110dd616543a8910b11da11ac49d898712de25b44c28ad2927711ac4a08943130a182449d48ed91da30fc88c4939927224264848a0984e63e424d5c27319b61b5429090a491c711ac48288e311fe26ac301898511f926ae23588ff11ee23ec4c3c4232056127c17890108ea318443758751130e11ac504813f08d626ac50a80992272127c20e8b5e942b18545cd49c9881e44aa4d5c9ab174a2722504c6cd027e07745048a150132127c2118aec942b336c5c84a09827e26ac4e484230aaa14aa4c3c46b142a261c04c849f083a2822502c35515cd274e4eb898513a11d463a889d3027e161482483ba8ea318443a849858b76192c30f47518ea21bac23589850b6e442450d8a190c122f8a4c2c46b1422261404c849f083a281204bc09720551d462358ad7074e2bcc583809788463b0418a849f2022026404b82570ea2421a583caf3223627f2579d1ad1495274e30889d315e62c1c2ca894a960f0b0c235902b0b2a251a579c9d30dd618441618b0b160e0b0c2358af2961711ac161861113a64642583c9b516fa2c2c5dd4af3a0562eb2569c60912cd274e30882c308d618544e98ad315e616544bc4af3a05616544b64ad393a6185430882c308d62b4c2ca8b0712d215545794b0788d60b0c815895a95a711ac569859511fd2b4e815859511f5274e3758b070c2a1844161846b15a62e244e98b9b1616308a5c4c1dd23b52b4e5698a47205618245d54b0b84e60bde04c82f6960f42dc161846b15ae46b452b4a47930e291c50a8aa18846026424f49f580aa02ca375c61517122a844fa865d07a60f0c5da8a1f16162c1c35686ea96170fac1958a8506060d6c5de49f5971246cc2ca8b89128a164c2ca8b89154227d450f8bb5174e2c2c35586eb8dd61b3a5d3c5950cf211ac5d382eb07d60fb45db88271056467c5d68e9d044e08ac1868ec109963ada5fcc34b06052fde195830297d716dc8844be9a2022a725c4caa1174e2e224fac34f15ce0c0c18280550166033408089f4974f0d2c5674b899542164c2ca846b17d22ff44af8b89174e28f25f4d10b18022e2c211849f214a09b404a830697cb40441a5826d06052f8e5088a130c963b02550c61115412ef6136837c95cf13348e14a81a2022a02550c2c30b2616542358ae707a62ef432e8be3154240ac5f28bcd052e2f0a5f2d02b17ca25e48d48aa697cb19742aa902b207e0a5c8d04aa18cba2f8c5508aed17752a86550915117712a868a8896723522a825f1cad3175640ac14b8a4c977b1afc37783b30b06448a5d5ca4722a22912575d18f0a512b9e161846b15ce2eb48158bb095cf2b9c16185930b2a11ac5758609175640ac5c4842312be10ee09f843a97572fec8a88bfc95d72b9c16185930b2a11ac575902b15e615544bc8b9b174f04fc5d2c42308752bce8158af3027e40fc5cd8af7884614aa579d18d12f12bae573859515d615546004aed984642dc4b44aeb92b6300409f903e95cf0b0c235919295cb14148834ad78c4a1a3481c4ad586da4212569ca4920562952567c28906052876201919c87030e042568a1c959307548024a5b86b6293e2848698947f18ec7604a35877628c610d81d49023005c4084a1d86960c124face612065255e065895692ff237c2ad8b6e92f7180430b49778452231a4b9c6b50b421b8a4acc0df07c9255e0ea80cf005e123a1c0c59b07012556190891584360f8a487c02f003e05aa39fc68d0c49036e0578a52804b009406d4627a05630aa311c1bf204d0ec635b86e0847308e407140db81b6123a1c0c593147e3b6418f8e67058611ac1d8873f122a0e044ab895512b2189c82686230c4a254431e868d12ee18144c091e31269189e4bf862712e6170c30086c92392243a4acc959209a27d431281c10d2a43d4567495992b2181450e8af70c4e2bb24aad02b12aa478482689f503822baa4abc3811db20c7c73382c308d63dcc4ab897b146228d431186250c7a1a343688974946b25f414b897292f725644fa86230c4a070431e85b30d1a27cc8344959943a2bd48da8aca92af40ac4aa89f50c46189431e85b313e62b940e0896692ab2ef44b5904f15cd0e06161846b070225544bd895912ad25ee826862517f22eac34686cf0abe2d3a4accad513de2e9a4aac9550c0a25648268a5a92b32fac5fb4955a0562f948268be887033b6418f8e67058611ac7b9895512f628d41c091e512b128d68f28ba887030d7409f86250b661a4c1c0497ba3ca2b5a4aad02b17ca188c312863d0b6627cc5f149158b2628fc1d8846b12aa245451a894b23ba25ea51ac915058611ac50e8af323ba2b2248aca350586245251acf730586287456491b515e128c636285c30c0125562c98a3f12aa0ec250ec1c1206125565698955174a27be09f8f228e7f3b6419082e90062123c06f84f320661cfa1d8ca3f0b260b0c23583b113de) (q (ReplayFast.packedGroup 6 0x14248cc47518c7e3dc236ec63f0c3e1a343704625866219fa17cc0530161009630a86dd0ea2122c42d8c9b0d3e19743b080250b3212342458403082200bc26c84cd01be11ac0ea88ed07761a2c16182f90bce1892476c0310f6d216e3b08a41004a166442d4625a05618942dd8c1c90b71b743a8848b09b213344769033091a00bc06f80e10ec211ac56482c310b640ac600485b8dba1d4424584d9099a23b481980df091a00bc0708ac90806104442d48ed8dba1d443b0861108d6182c77f88ed13a523de36488f18b9e1a9a42dc5e705f21a2a3dbc3bb06420b8a3b0c6dd004a1d842cb896e8ec31b743a8848b0ec223dc64d47618dba1d440128599091a00bc24580df01c211ac56482c323c91d462cb80248e83154436746dd8b220092355c13703d10fbe02d84348703305c4c28c08812f1b2442d40258c2a009404b8bcd07c22f3c32e83d311fd025e30a809686f70db436186a683e3441454240978c2207c41bd8025012e0fbc1c083d308d61d841e9865d220a259a1f7c3d30916326c35486d117522efc54785b714b50dee30883ef004a0dec5ea846b1d82192c3058bc686f700941bd43ef804a2f041f08bbe86f7182c14b83e1179107c650f80258c22185404b837b0cba0f4c01281f117fa442c6168aa723ae2fc20f8ca55149a23a44f340258c220dec1e9865d08d607c401286bf0b361bbc31d86dd0d7e1bbc31d86cd0cba11ac4a3402587de025c1bd81f107020f0c35583d30cba11ac012863b0b361b7676088f1129500962478031004a024c37783d507ae1a7c17180e30b36255c1dd46ab87a6033c06f8ae70656166c15f824d0aca42440dd816907d61eda1f7c37b0cba250a0f8c09706f60f4c24591c707861aac246802f0062007c57383ef07a6037c64d81890d52471c06780e111da0d2c17182bf0aca07c40dc824f1efa06e47eb86cf11090fbe19583d301be326c0c483c30d52471c15f856507dd07c61e980df1936062434f816d02d606ec0f883ba87df0fbc11281bb1f1e3df40dd8fd70d9e235a1f7c3ef161d1aae3a88a408c9b108c2108b2a86f70dec04b846b182247745ed437b8c2a0dea313c05d086d188e0df82c30775147635986de86f7184432688fb012e11ac313862306f6141c8d68c010b6e3b0481582c30aea409c36e897086f70dec4de88ed18010dee3558bd70b6e44b4823851d0d3214841bd90a48c4728b452085070d5628e42db86250d320b0c1ac86228c4f11ac5218be10e8230ac4eb862704e60b0c7c89027155606fc80147418a0e19e41d38c031d8240ac8968315026a15d481384cb041a07143a087a7052e1942326c8fb132625a41c082eb074e11ac1f08c010c9a2e2a4b4c0970702290451c8a0f12d228b24c9c097070211ac4c98c2b174240ac1618be49327300c5c68be112d3141c2aa910691f7184447d809712d2264c09f8bfd19b6270a4c9c46b1466477452b49698c22025c0ee8381091a00bc24580e101be133426c9033159223ec208840f12d22b9c19589930766474a4c9c3eb163925a604b88fb07020f845f98c2514ae2e74283813f084614a247dc6111366264c1c08969134e04fc23589b51d82192c66d88fb0c1227024dac46b180226144da49b9a34a187a4dac60917f5269e4d98993070225a44d386151855269e872911b04e6269a4d9d0b712d1264e04b848b091a038426684d9006200bc4c982e31212037c07081dd1591264e04b848d08061044017848b09b2133406f80e112d204fc0ee846b20662b24161902b13262b9c19582f90bce26cc304915123b2154c5ae49b3a0560fac58c499388d6077424584cd09b240cc246802f01be038456482c30806104409f8ae705f2179c1f0902b207e157c5b2488f8272223a4c7c0991979188e31183ba92e31a640df8359077525be502848a92d325a488d8a0292d3025c2358611145e477452548ff97862a2c4748bcc8ec323fc5df464d88463b04815864d2022127c24d8275210e03b43b04967951e0a5c544494b9f3e259a4a3cec1128d250e52086d10d5a28ea49ec6c9074924e62c686a6921b0374123490986aa1a2a47dd11b1349025e2c9809691e304fc471d10115291d4650189e10abe1b4a375c6bf0ddd025e37587510c22025c1e988e311e226d45458a09177523c61e9846b11e223ec47fcec10c761bbc35f8a8f141226da47dc65d08d62ee44a18bbe91e319744788ec10c761bbc47bc6a90da123c65dc88e9150d238e3a88611012e0f4c32e846b144a288451189dd11d2238c51448e98d761b4204bc6eb0ea2165432e809711d223dc49e88f112e225a42118273201d23de23583d30b2a197447b865d11f62fac48488e691f7259c4a1896c91ef23dc5f5893911cd23de4b3890d0b761aec1ad81750d9e14741bf48e98b2a23dc47f8beb11f5025e3a883d30dd6025c47490b7027e11ac4a58a1522022a844c9494b8c2a308a474c6eb0ea2025c1e9846b216e04fc4748beb1d8218ec37786bf22022a0a474c13f150223a404c849f083a440453948e9a202263a04bc46b148e19741d3846b012e19744748beb128f291452489438b7623e635f86ef0c76187a474ca191422238e35f8a3f0ddd025e4718097052e2912471c29714251d462ca86eb0ea2238c4a888f9129623a423589851292250c3018946928723b44a548e38ea2) (ReplayFast.packedGroup 6 0x2e9e1b88032974b134427c4ba3a21a0e341b48032973b05841c74b9182a60e3a460c5a111812e265d9855316ad048608f81210d4d2df606780df049d08e611f8238965b0d741ad8a5e96571ba43534a1d8b2a166c16c85c50c6e18cc26c8a1d090d22e61df9000914f229c45c4b0b8aaa156459d4b078aaa156459948a78aae154c45348b99172156c59d4af385e62072576c67b1f7d296606680cb07c9293615083a49493124c7e84a3f9ace35ec30e8d72945f100422849e182ee34324e3c31b07c926ae4c383868abb108c2ae49938c7a46ea429cf2909dd1ac64ea827314b116fe3c687988b63033c2d8455d88422cba1c0c42308422c8a0a0c63d10a504d62cc8993070204d40a08c010aaa2eb21c0c55d06b20d9c1c08a3d149a270a1c0c599070216fc2db855d06da0d9c1ac89e1143e1ac42ca8f1b14592636120904490ab173442a455d8b3215742df910b176115762ae8381870216fc2ca898d135615545d185a11d3926ae5db89ab138d263636a85be91ef23dc019455d8b32157450f898d0aaa28ba2aed06d131a28bc2aa855d116928be5179047131928be2cc8993131a0e045db8a430ac241b446849bb84da17724c9d035131907162cf81c4931b16642df498784fa0a2c019498388d615d22dfc141026a30040a089830b2a166c2df498382822ed21c0c381026a260c8858bac93070e040a081351801255e25d8ed290af3ca42754853a1ca19fc1768a5a907f0a2c1c64023861a008a407c0f90cf60c4475b43818702050439f910b0282303c520880f07a62a72407c5050b6e2b5a39fcbb50c471abc36843818b2a05041c0859b221616fe6078bdf138a261c5c543818b2a0d9c5d88ba30a12166c1c08b7883eb108c2108b2c828316540fa813517ae05041e185be828307d409a81410b2a188c5eb414183ea04d454a81410b322eb20a0c1f5026a166c5c389bf161e2ff4421883f03ba0e9c2ca8bd708da0fac2838a3f037e215c51c835b1f220dfc176873f0281188e0fa813507a616fe4b98c0283eb07d44e18853147a09cc2ca8bdb1f222a641e98973182107d62ca880f0b3607d41b68623128625cc2df860917b1188e5f08b8d0a120e06236862283eb07d4407859512ae0e044dd91c913190e062ca81f50b36203c4ab898304e60e047c88efb14fd260e51691c913c1255e4ab89c68c4715ec311902a92af2a7c5048a428b7f2f743a88be0870328b45048a9083eb203c2ca83671d0e166c2cc895707021b0c0fa838887030d9c4c985bf130647241c04983a3922eda4abcba311822e0c2828557220d203e2ca85b707a628bc0df83b50b36166452488531306203c1398f9106fa1a5c4ab480f945a203c5074983960e260a524cba314922de2517c59907a61afc2ca85b7145e0d641b38aed15e60df41398b07937626342838ad695e726c45048a8495db28b44f08a1f0a0e3d522afd1cf0abe305256bc35b1ea9261e236898695a70ac41d2499393260e1a564d1cd06fd2a861368386951709cc544c37d0d2a1772543c6bf1503159c36c4a5b8b6e188252bc4d70b512936139837c949311b48158623101d28be3db83bb005a28ba51bc40d08a907d61b3814f03ea1edc1dd8a2f806214648674a1588461f0a508c12f0aa2149242bc36710ad28362a985571141277e06f84f8826b252c09a49db8c76167c375494b86ce3a9a47cc4df0b51215e738838690a70d9c1c3838903ea39c2407c46d1c3a15e4349859f11f11f3e1ac8bbc8da711b47d945c1a0ca0eea2dfca8512ae141c548455f8c7a302a1c0cb8d147e2f8209ac613026909be06785ae826b165409a41f189ae12220e2c63b0ddd05067c8804506b605d42e08e210d32387410685bf022a071209ac59b026a166450681411432282c5148f4f146d050609a859b0b320e04506814103e21b4c4ef41f183e23d3c36989d883e31b4c4ed4141826a16641c08a0d0da6277209ac3810b360e9c0ee8599026a07c40a08b8b16b2284c5ef8c0f0f9e1074710894b0b3e19720a0ca4d0abe479c5028b2516862684407881308da0d6c3588507204e0dfc1be8e210d3204540a0826f041a16fc0e241f18b3207c236ed10514d907c60f88bb4826b166451781dd074e1b7454e8b8b16b2305c42b885314262f7c6078a4906b6107435b8e210d3211b424f8a11041a17042df803f026a07160e28edb0df11b7650a8a4d0abe479c5928b4308da1b744c28b570c062d4a526c6d314fe29c47a78a90945f2ed41f08bb68703166c5178380949704f4454438187a60e02524cb8b14262f7c70e8c0e870316641c08bb4948f107473b438197162d645ef8c0f08da10741c08603129528fe2838e1c946700740188432945f1664512c9ff0da928862e19082942b2d6c5f08a150abe1f0a50acb8d083a2d6a3e7ca9d1812284c3e78c0e94272f7c2838bb4942314a45da4a0d9482280c2af8a1e940b2a142af8a7093ff28142aa89fe940b2ed42ac8b3493ff154c5ac49e78b9209fc2f349d3857a06e24dac48b1367135c26c86ea934f16ec31e8620932706fc73849718aba1564450494b92962f7a4b7c37306ea00ca4b4c0e10b51259e0a28ec7045d255e5488e1d14fd252e6098b8b16b211b47af494780c63bba4a1c64b1d5123fe2d090cc8dbb11b436e48fb8c8619f2476c5a10dbd216e2738e068ec3))))) (q (q (q (ReplayFast.packedGroup 6 0x39c86d50e380a605b27d1c493129218743cc878d08e132a602d816c9293124c8e7490584163e8a47ec0f308d213c47a28074911f3ca4276487b84360eea43ac875129204f447e480790f6223c48248018d4e0ecc31b41d38252074a3ffc10720d112a6254857f23f91fde00e8031086d1f762dd90f88f9b1f743e6880710021ffc3fb87fb858a1fea64ac08d0122438a3fdc093011a024404780991952325423681c10ff5359e8818d67026a1a8c92a526181260244047858f0d4218da92fc2c514b5334e17882ef19a5324682c8c90a26f024c0489136a4bb035406980930122090482283f5068e497403d81351ff73fec31a517581aa03448ba484589862112801c091011e400a92ec3c3068e01ea92dc0d301a201ec1ee52598362059a92bc2c50be5495604980910c6d494e29c84369f1f03547c750598122023c82c4923850a2e42478c6c511e1247e48f892322c2247217dc2fb06360eec10d80e2a4a3171401782d906ea40dc32283bb09b20744243524f8122024c32251a7885e469a926c2d90d0a492e18380ff01650d861b0813306fd49261048ef4a48f13647dc52459e5e1eba921c1032155490623b8630a47f440c03d523d8b16391291dcf41067948e62538101099a13ea8dad1b512c948de15f83f485370c3c14d52358e1e45da919c20900dd48c659a813f125148be258901ca45b0aac16050b781e642da915c4951fa148a64b1813f1769489e2b088c8929f253c09e8902a44b09040de4a5191b604f4528519b808e466a460c8c111a1488e2e58632a443172c3318632a43f385c1f58bf785862fda90ec623119d486e1959126a4330f6c0c1440f881e161c2474be5874a087c5f281828d1b09cc3464fe1803a3f8290bc0f11db9485602980b8a41b040c124503f89be40fa04bcba7012d31160308c4486bf0d7c1bf4c4580c6019c622520980c203c4186871ea27b3dac37549678226081c4b34ff387f611c489e84269adb012c7f9493992720eea64bc4df241116e62e58d6c883748549068c9684f30bcc00980090eaa1c3c37d910704f216e420d85da8cab19547f2521583ca325a2abc8db0aae2f1a379c4c90de5149e01e83fb092e149c909c0e700ed484619182e8a41f133c2294c979932077c64b520d83c6346a905c03b00e9482619486728f931f240cf81931a19481e0168164a40b00ac21a5203806e026a900d0cf05c147fe26b858b226147f626b9130a3f715c40ea51f985de0c3419b51f78bca47328fad0cf1c9d47ce1ff84c3089547c601b8074a3db006c8f651ef8112021c64a51ed805e10d28f5c30d067947a60f080410139479e3be8716a3cb03dc1174eff82463bfa732c04d1cc9478e026816aa3c3040c12751df830e061406591dd803602028edcb1712ca08a446851d988ba13aa329c4cb0ca5475e8a182c0a3a7056c1c7468d8d1a1b428e7c4bb09d9473602e8292a38f2ef4019814b07111a3634685dca387135c243465995ce196431851bd851a070a8ddc555128946d61f089630c1a257430a916112c1449e2db91270bb946ce02e8caaa36315cc68e50c1861e43028d6c21103a53d9607c8f649da3085476851ab83e607527a3c0611e8d1dce07c833b09da1e843b951a5807204540ef80ef038e3eac03a51a1822a08140e342e585ca0b8413486309f1708247c5519f8246460a847c039211d466e1fc84590a4210928ccc5c50c65464e32b8632a323158c71b518f8b9640da8c6c36d0749332e0738ccaa2f3376c7ebc5471a1915362b48fd68a17044c285854ca2bf343c8af8c709def132412a8ef6a2d318b4244516384e641c289ccd870a8e363a896c6a30d360e92895cc550bd631a2893ca5b04da448e1618302a21b02cc18440d7807e035a3b2c2230ec9441e0759178a11b03f4846500781d2401a87ec11b224d05c60318170a19b022c87e4ee380c63b8a77bc5eb1dee036285bc465007a01d2843c04f1d15420e02d8e7302cd3f2635f8fc8a0d30134040506580b610ca827c189209b0dac1c4503d8cbe40f2824c1390a4940fe18e90baa0730f341e580e2a06b339c637818f1a190d36052834ca01f18cc70d86009f1336e46bb8cbb1f123632802cdef0a8e376a800c17d07493fce07d80b48b93172413f8fbf854209aa7d5c73b0e053e7e100907b03693e3e06885ae9efb133427c4a05940a2a727b9c05b02d53d7e1b88ea49eab0c1c184834305d13d3e10a85c09cef0d948424d9d8cb60c643454ccd999a31348b48c3c930b11b44c24d9b85da0faa6b6c6550c6535a610a8a55049d359e0478091077517ce6cd85f31acd32c66d38db905de32ea655c0931ced32866508d9d19620bc46b64ca199420bb41798caa994332841778d6886330c6418e86329e370c6417049df8196277a77fc21903053bbe0218ff29db3096c1734e9d84363a9273bc4030065398607082e09c0f0d3c1844dc986420ba26e2c61d0595370620784869b5f3e1c1d24d998b422f7a2d8c0cb0b6119de19486769ae732246d78dc91e4a3662631cc631b82116c6e24c3f901a3132002cd0d18de36e46c680051a992fce3648ba70d4d2fc601c807497cb0e945f1c1270d4d295606680cb07c527de4fb82c514a92f2631b865b05c12f060a78032977b0da41b58032974f0dbc5d34bbb80ae3eaa5dcc22103752eae06680cf0ced) (ReplayFast.packedGroup 6 0x3aac5ee531396864c4c5c1cbd7083e2e0a98cc44d09b61144417911ca62f037c07080d512de2e9c1ee5315829a0564019531397ae44645ed409782fa025a221c20508854c0e0859302891b166424651a5840a469293ac22324e943e607b90f8a3f303ac8fc5209811248228f4c0e923d14c460788f3c9ecb13047b2480b8986202a953c49324f909e60868278a11f0e7c84752a5836241a2945c21325154a8e10992a6992f1bb464b4e65834639928f8c0e723e14a1e1a78302a42700dc9094ed186363b428d0c1df2341499636d8fb484231b347da41ed83da08428f7c08523dd076e10c81daa45f0404917508780d2421a407c4c1101d0cce26483329f77006c7dd40258c320092901c4cf1edd454e318863709ba454a799c0fd2039032607e80c894af162c52b4e8b80b23a2a221c0e9088516fe2c881688747131424988490b7e3c3a1cec02f030a0e741d1840c8f130bbc90140098f12002465d478984aa036476b870100824a8463782770ebb0afc6dc400984aa03643ae87890bd63f3c6e887570ede0c5c13682951e66378c25580091b720b0407c867b254a35b2799c25501b21d743c485eb1f9e374402b87570ede1e8418b83ff1e9649946378db901f63cca84ac057080612ac21a40098bd6451c76b870124ca00249509094a4cb17ac8a3875d0f121ec484ac2bf18dd3cc626692a29bef0c8c316902e98fb0c5c7984c778d3a425263acc7524ca118422e845918ed31d69438c7508ce118c63e4c759bee11a463a5287a50e37e23f8c7f11bb14c3e34d86a325b94c3619786470cfd4c2e09c8ccea6130d4c12183f485530aa4135530786c639fa982c6c10db141262829048a607134c85e53018b6a17b2960c139223d4a1e9608e02959f0d1c5674c319b5632fc1778dbc985f30c4617864b186530c631f864318591bee6188c370c7a30d213cc4d3250d09de12a806505e60104042875504f21c3c37d86f51ef20d8413b4f31899217ac798528f81c61694334928ea5ff198c7f252198d8e48641d252fd8b96173c1744a0d8c6e18c41918674916b283459a855b11694bee29c92daa4a7016c92952f98212093a97bc05b0a7239cc0b552f59a6a33fc0c98c54a5e70b04978c32505554bbe10d83e483cf08a40f352ed870e4bae34f86d8a21316d488452e9897a13b28f3c043084a479c04e4b7f9ea218da0fac1f5167a107c5bf52e7840e08ba972c59520f945f60c9917ca5c7066c8f252e183363f728d2c19923494b7e51385d51cfa00740b25099898e426296dc05b121e10da96cc09505de17ca628c0370082010c628509b881a1132486c01d005a059a45bc0cd1219222602d8fa690eb21d445b8139027e222245bc8b7026e288a847c21f064a0f72763c19b23ca3b1c7ee4e77822a423a6aac4c5213521160458844946b0b144d348f785b2494450e8a3490530d9473b88f68a9f04740ea4211823a08440ea452d80a602ca246c597171a2d6c608882912ca164429685970aa24b6496d818b0ada2f840c5846d0a12302c22286b90af60704571848d153e05dc2a7448d8d860db41de837b23b6092c2468d5525bb103422852d990524b6496dcc170ac6234296cc18b0c1a15b25d1cba320bb41741c652d7a3b6092c6a652d58c6e0c1c26c9132a5a7366460b52d180620b8417383230fe5425e02180e903c2425c0e352cf83621ffa966c2d9060d1236208848c9b6b196c6da52cb86ca055c1c549bb9376414a964c2850385289e017801f02c924065138139027a2402513c94d026e289a963c4cd094e122a913d227175d42e604984d721714b166858ce5031e31b281ad2c5119d295e10e8a569ebf0db47af4cc5a06a4b1c662819d18854b1e0cb819118794b162aa88b4a5870b142228da0a58349942328c7ea57f172c2e28616a57b021418682ef1d6d33761898cdca4c7043471a47c98f92498a5d1c42b085e14ec5d152bb8e52051295cc55515c933ee31d8cfaa56f088c2d752b585b218da23ec47d0c6d42f619490bca35704748d5529f81ea4a7a959ccf503c2323a814c0f7205142661fd9098a563015c65552af8cda19d426c8636a55b27fc67352ab807a119493552a98bf242d2953c1a903054a96175833aa547128c27d46518f4e1942950c45f24d54a7e188871c9f9f12f422b8fcea53b17142f3529b82164a6634184d309fd4a5e200882ea1930824864529589ae48f2790d11d1e414a4e3169210a52313442d445b18dda16c27dec3e91f7907261d381c88c5318a4247859309114a3e377869b0c6138be1048e2ea51b03bc0cf8074a51706a47854dc5862a3712944c01f01014a1e34384fea50b433c174528381e63d1a940c21f031149fe0848f74a4fb12ec93dc3fb08e149e6194882f09ba00ac0714be3824a2f8a717c4bf1c5d3f061118fc0a4ef19ec19d527589a63f02939c5f920c149c62048e22a113101c844526f8246060a936c67b09e149ae0798076881f135c2074cdd81123372731ce63053949a607c831708be1bca3d6c2ed0f59499e2c58e669e6703e4260867b09de3ccc19d50ed8bee43b264dc0e3207a326c268868aa4cb499463c845f1bf5499622b845b190933261c38e9300b2059a20dc41b1991498e6a68c4d032e33da4fdcb09124204fc4fd48bf900e22fa8e7c21303052e5e5cb8c1ca1f312f422e84f0a1b7)) (q (ReplayFast.packedGroup 6 0x19a4375535d965e0a5c594535b966e2d8c74f8b5ca6b32cfc14b8b38a6af02e469b805525394d5659f855d16c54d4e47a827312553d464088f50a6a3052c4d5534f8cc6463a4d5c8111355261e408827d130e174428b534d849a47029a5c5d123854d26331911ca68f155455953458b2e05a29a1c3b703ad2f06408815d17812f8e5f18182932716ec4c9534183f61f22440c31711013bde1fc8424846f0fe477b421184221b3a118c237017a08c299fc6710ddd4cf62cc8568a677046499cc571038d4cde0578308a66b082411753338d4a0e22998c5b50842176a997c26d20e14cb62e5866313e54cae16f83ba9dfb1a9c1dc92009d0320444c3474193a6158c3a08c0113a6158c1c7859704da3a0477e8b8a9d03274c2b18b588e831abc3a089d382b60e3c7408e931696274a4bdc2b112f54ca6318863706464802993c32117054a3e07091ac8c3f18f430f867ca4db12543d751a3861214024a9c9530b422592516c08f23451cae3958a2ca4c3498465c80f91959498607580ed1b6d382e26084cb098e382a64fc2ed193d46b637783e6a33b1004067844c928f021c4a345878b0e135c6e051699a9e32f40f08d2aa06b034482c83e29e5312ec24a84eb1e52027a1f8c3f12069145e35385158a2e145401950df9be219ec6dc509d807e078c84e50d9898249b2860c10907e60d5a85ec5c526262832859d0411952179a416c6c310593a7e2aa8e9e9f9712d480e4fb1a56a136481b4fab8b8a46727cbd1a11f5602ea768c2d906093b262af8c0c9cd713648b44cd38a2e04b25f7c0871f2d2e3e25d80f721923f0a5bdc21b076a074a521cb2916f610845c7488788be4302440c0e70de521fe5388445152d216e06580df09fd20061fa824521791cae2d08a428e4f1684601461f8926187a2c1c39f25e1098644188871102216c43f406999a606fc2ca826106420ca413480688afb3a1474983de84d31744242863880d306fc2ca8cd304c21cac190832901a6069c03486330c6a160c35185d30e4d09860d3872b02060854034824d07e609a413080e321de496c1e485af24c1098603480d509064a3c1f3857d0b1e137c31a86310d461a6c2e8812d04c20e922bec4830d42145c28a8c770c6e09861308e1b1ca2012c5f7426980d20ef41e1857d04d21a9428b851510820b7c40042698906163c26f86310c6a1a8c13485d1025a200603e8e508afb038c411809324c215f434f86a31001334e2ca888b820639aa43bc90110ee04fc445472b842a040c7e54727825a01f401946f999a63232286c2bd18d901ae1098188802f339400b8e851d923f4c693806b06f23a4c1c7838921b20dac2868db71e0a42cc1568cb91b4a362c01f81e304b2019437c83f7130d1be608a80870df21cac0a1818b030914361c782851d260e241b58ec9043e06040c5869f0d4a0e3c67280171d0a3f4c693811506f21c9c8fa8cb91b4a00fc0f180eb05de1432764cec9071e0a143934ec9871e0a147648e851f6236dc156821507e60c6c76883dd06ca423e36383a49f633a147d8825b1c9d3ec665c8ce51d92005c74283791b4a3ec40f18d27235a04a41c44fb185de03ac672803f1a16044c04d87110e52050c0c5924325891c9e00b80550e4e02c2764cce51a16352c00b8e8506f20e3c1c486a50d3e3b2465c80550e4e0a140584ec9840e0634089803f03ca03a40a18ec90e521c4404d82eb26520faa7c0d32b04013a7610085951d391c9e00b80fd1a96339407d8c6d033200e407f8db701ca3a141bc87271a163f4c693811503be08140a18ec90e560fa43838f81211e362a393c0fd1a96339407d8c6d033200e407280cb019a081c67281131d0a0de4749838919c6349c0ef8fb11d9102ee01c80ef033201ca00bc38f057a0e241b5838f03ba3a14672837918da018401c87271a164b1408981430e4a1cac383807300f21ea405d80e7002e36dc65c90b3055a02346d28d8b21be261a393ce9320f60e241b58e9319ca1c9c0c593268e4f3a4c74290d900d633946938115010e00e4030838906d60e3c12e81dd06f2050c392872701ce03c465c8db700aa0ab485980331b16369486fc3f721bd1c9e67283790072077469381150e4e050a995c59503b54ca608980eb007e050c394871101360bbc8fa8da4a64f06640c082131a954c96044830d0e394c8e08684fe985f25c45ac40099be235dc6f48ddb0012363237dcc2f0df54c8616c91989f7f0b5c2e98fbea63f01fc160531da1361802902c21d03ad3bae8838eeb1dc128ae00c920492a3170c2f348bf842a3e62403c807117e254409b8a2aa637009c0b25319805e007c0b653138cce3f92192c32518ed4a1602e85e51f51253e13d828700652236446894f027204dc514488d917a21e409f888c8ac315845bc4eab8e720aac19391989b33077c1f64b838d3e1a949424b4b824a4a02301c12903b1152e3038c00887b1d7c41786a30c62180c2b193191696154421e848d0a121abc2a54b4b981e16449698f6d0b2e2e2a40cc6b50d7a2aaa2a5c5a10a95180e98c8d990ebe1644228882f0ac6180c5a78b4d0c1616447558b4b10322d22301cd990ebe1644228882f0ac62f845ef8fe50b222f6c5c1860310322f725c1cbd72232165c5c14eab8d4618c26ccc82f0ebe1a8c31884510b2e16442b1931917b612346cc93130c06) (q (ReplayFast.packedGroup 6 0x195632a8e3715f7188c5ac465595f602bc32a856316e6228411483ec96e72bfc49446558aa219524b4c22312d20f725b3c3410692038a5afc0cd1c65091e06780df048d2d267a88638968b2d145a3cb47092a124c6594b479b9a126465b4b459972378424b8dce96770c346c0416182c23a12585c6bf0dd63f245858f98966f25ec1d24b33820a0202591c1611d252c8635086a526392c2e06f867095ff1664057438d921a0e324fcc35313f128b604c8c9c9023204451645179022145a28ac8110a292006408880095fb2044745494f9022253a55dc8112629025e40880969573204498b4ab59022454a559c81126052ac64088b7e955b204485c48559022215253cc811174520a6408882894eb20446da4a73902249e2537c8111dcd29ae40892b0944b20448444a11902246ca500c81119350bee40882fa93fb20445f949f990223d9a4f6c8112279276e4089038934b20448e349a3902240f24cfc811207d08e640882389333204465548b9902222e24c5c811177925ee4088ba692df20444b7492f9022444a496c8111eb924ae40890ba924f204484948239022208a48cc811217d244e4088f5a920f204480f48f590223da2472c8111ffd1f9e4088f6a81c720440714033902200ca36ec8111c311a5e32b903705b21a8c34d90150776295c37743ad85761a2a057cb350dba0eb40578a03246244041e98a70875b0eb40578b511d0a04bc71b8e530aa209b434b85248d1f18f434746dd8dba0eb4057859b16a216541e9860d1c6e15443f389fd14d62ca428291d48fcf108c3e18b428dbb0eb40578e87150d1b461b3906a8d333d4481b46558daa2d62283c75f0c0102be05785930a0d193616286208a0f2cd41d68b5126c22b9459240af875a185405743ad8c9a2cd21b1c6a306d20d36727919285db172c80740af966a2d5c1a680af05da141c55b86bf079219542cd86dd133e29bc1b185050d7a1b4434c9073169216cc1d68b468dbb1b7487489288dbb1b7448346d18b6e0b14310863d0c1a2d1a32ac59b0ca9141e176834d0b362adc36885070b3624a41e486dc8da30d3405786d105d91b768748a708da338dc2aa859b050a213c8db80ad1ff919565a2892b0792070478f8a728aab0d1c42781af07e90bb659a80af069a0bb436e43ada5fe198c3af900e85db0bb42cd83ad0a0f28044f78926875b2d5c1768b510a0e12441d681c10a0e15dc2cf90270dd618ec33e867f1e3a0ebc18689f90fce2e3c1f643ad8b3623d41ae860d229e24b2176c6d11686244c17683ad14f2166c8748930875b3a342a885070a4a04bc74942ed85da43a417685070b360d8c47289190c4a276c8688e170c7611ac49782c30c690bb62838555038215dc2cf86eb0c7619fc1d683af0d2a177417686551315155628386550aa9244e5b08afd2142268a368cb430a0e1b4236ecab515762ab428386dd13da25ec09f859b122525ee9b085248dbb141c36890a113311b4614293688cab3a345088e92815f02bc32686548d2f1a4c2ee4655967e0f2436e464da2162d622aac59b120d02be0578623167d02be5a1834d0c9a19542aa862316e62dbc872826d15fe02bc34b8a7a815f0d8c70b8f1f21a20b0c0e089a5126602bc183468fa43619fa2aacb630aaa1b52326c64d169a1abc58386ce8c9b0d3432686550d1e25ec5128b6b0cc61b424bdc6550d1e41c4136829716e62bfc34bc6970da31b1c28386ef0b36167c2bb89328d2f18ec312867f134a0cac99b83091266025496481c12076282a347c5070d1e1a5c70b82c3220a48845b5469794ea4bfc331846b0aea167c88e468f8a0e16d434783631f191a3e74f8a7a8cab2af49a386d48c9b2d1455c864d16ba429c0e0859b125519365b186ad0aaa1b3a1c0c32105ca406c8fa434d870218541a643aba02a4d2c8c94381a6c60e045a2935916650e061a6864d07020eac59d8b3f08da0a5c59c865d0b3e15d434786d08757108c5f58b6f16161f0a1c0c381069a25ec59f82971672197432a85b90b3e11ac16185750d2e0eaa4bdc34d0c16193421187c3222225ea326c381069a2cdc5b185070c9a2d7c2368e1d1c42167c32e8b5d0d5a16ec7a191508c9b2d8c2838e9f16ba197432a859f130515562aa8b6287032ae455e8ab51566108c9a387c2869b4ae41a68b2315622c84306936c869b0d345a8864d16660e049ae464d96a24ae4326846d1d8218ec9b386ea8c9b2d441a692b916761934888860d16cd4ae695c9363965e442c59052b9869a4ae45998b3b166e11b49b18b390d8a3b0431d86ef26cf167c70953639f662cf29aed11916914ae61a68b510846446495c8b6ea6b739641fa5359a5722d32853d0a70b3e4d221a6c34d20364bfc1a693590a064d6c590936b15614d6e59a935916a2108c9b19366a6b30d349ac866325fe1a8434e8dc11c52161c07080df13e60a9c8d65359a6ba4d6c9ac501b8d3a37042c3901aa6b70d34281935b08464444291897b8aaa2daa1a6c34d0c1a0d344bd8ab116422c8c9b6c50726d72c9c59485b520e209b49b489fd06ba1ae434c5369871e2844976497b966a2d442119367069a4d8c5a8434d9022185c36285cb0cc64bfc9a486331c52135c1119093064247d44f9897b054e0f741a6859ca6cf44445a349db8c4a276c2ba536593fe148a9b1c4230f864d862a88e36a6bf) (ReplayFast.packedGroup 6 0xfd482e9323036237b422f8c728f8708f40d781b3048a29dc639845f002d19067428e530bdb06bc7594555a2e6115c63344e981c23c22163c223256e03841f341c5838a06945a58388838b18340e2892912ba264c4b041c58c1a0f0c35f8551031607142f68fc90dde424c31d90b50ce2134c06789b30c2602bc86385551d7602c48f7896b09d219040d781b107ea45a46228c3f057608241c382350d4a0d643a288d50b1e18a485c82c714b519061c486a506b2163c320911b21722b62320c9b1175a497c56345ed8aa21afc30681c50c261c641e1818b015e431c64885551d4641dc75d80b113b638d4472909323de25ac25c89b30b4a13a42f683f520ba0afc15d880d188a28fc9598207046a1d243a28f0d0f56190476e8c728bdb15440d783f307121a941ac86a3082610542f68c310f862b42618d0d1223626fa2f6cbaf136218f461841c59536301c5ab8bb30d7a16ec22285051d2a07142f6496b802e43840d78d4a929b25ac88d894ca1c3349c0f08cb8a0bb30441fa480d835e06c41fa8c4d24c620346a58fb708ca3512782d16f1bd52dbe4538a3c84a30e1c1c4805904a12d5618e867092ff1bec91848a7914e1d044bf874116aa154c5d8497f92fe2dbc5e685050a46149420a812f20b93046742838f21263c1420d4b6f92fe308c5e691b916dd25fe4bf89d38ac6274a5fecdd117fa2262606c1ad21c12ff615e920f162731bc22d8dda92ff2d54309897e94ef38d427f929b251d25fe5d891b917f9229e5898a7712fe154474692ed1c6e1b64453869f17b70e2462482bb07ea085412480cd205e21042c881ec94ef2c4c6078a7718192b7672d91c494ef29dc54cc6c306ca070c1e382b11eb529de53b83c311962a649838adc94ef29dc6248a7717b60d9c7298e851ce20f040a8859103a92f6e4af8c1115ba15dc2c88bda94ef4ae453b428fa2b60a3c5b8d14f071d29de3068613176229dc0578bfd084244446024a77a5aa29dc5b88d9f07614b565fe92cb8842148c34985daa03f01640b3802f08a2376c30982bd086e407a95ecd111a1619ec68152b983863d5674983650d86332408d8ad291ab2b6c4c98ab691a723544c988d29b333c746cc8f22920324040598f54a0bb0a3482e52b18aca36328e8c50923a105e60bc8396a4f30eec43d854e9ecf08a44b04b838856262a2f8c4450be12406066835117060c0a45dcf6702cd21de43b8901117548c63368df0a44f0d2c86f521b815e2d028ebc0f712cd437e18183090e72475a4bbc95b12ee2c3a86cc36721bd4276076909c903303e486c46af8d5e20623c4c0e70f11455607b9154a2a703dc8a951d984364d0a860c31b21812d960578b64a3ab0ecc9934b4b87362d2a8e9c1af03f614dc0b451c7a5aa18ca7d1c4bb1f4521160338844a36703ac95e4cc986ca33227e0c4df1f810bee04682faa32b416445c502986564b6273bc19d1ced18a61049028882310443144557a44e155a379c3170de5455625e91d8a2a7082411949938d72264a80fd15518dd1d0680f8740a29f016c7fe504d9f0a41340c24c498da2312289ec0a923290f9643d83e498930d1c42781631891445e184830706820ba2624c28506060c7c624511389ee2262624d06b050a0b048a18081189203345c14439880e016c21c4f438d8a3d0a41fc889107e3e9a7a1c8551e8540d606990349d170a9c1d2821f1d1544360ad8e92a21713fc25b50eb8516016c1c75077931641da289c6a50a2614444d550bf8b3609047cf8ea3016941de4d2802d13550bfe17f9076837706ec85f9280a1bf4d4474250cf89a2134c88e50c78516431a60fc63f183d42fe0de811b037519ce26986729f2f15cc7cb4fff8f923ffa85dc01d04f6443285cc95b137e2ff48758bd6a14f16845ec509396f6086c0b783889783424c145827d1781424e1c3838f02ba262a5e0cbc113160e22844c0cd049140fe1b38e5325de39c21c6c3690719406e04c901a9f1b3e34181503d81fa0c1281cc28d1721409e2158369196d407e14691d2a03704e4646500f819e0d5a800d1990c8a19a42434d2f8242059a68cc323216105260be8149039d332e2ca8fd299871f244608cc3191234646658d2e9fff23046f74f9992ba08a44644e9993be3a627c6c9f506093dae6378ce70332353227ac4f509e6038a7b4c0cf01be09327b3ce7d02413d7637187278e4e2f5a172c2e50c693d6e74583a49e871b74353426f819609ba4a9c13712a53b9e0d483a49d830c8497e4ead87b2038a74fc3cf07a2038a745c3650306046c1c44cb782c632da719cd0b032631b270cc21b01c536d611180e299a704e488b4cb782a200ca2bbc5090b4215da655c6c9054e326c5f5882899370dc480041cf839e334a5f9c11b07492fae14592ca977b0d9c1c3828b1ce23a145d3c11d02cd2e8e86f8de8971f121495a4967831a259a5bfcabd16b12dce10a8ead04912d36242863095ff16845a14abd87c202bc8828a7c8ccb199433380e28a0f141c7f24a7ba19e0b9a1c0c657070119764b4865c8cab16a47cc43ab88da14240e0857a87030e041d540af957a02bc32a8a7b15fe2dcc5a68591232222841c891911faa0f0c5a1817703820f340eb8cf4969b19541e18ab6957b19541e48a7094f702bc32a8aff0c4624cc1e48a7b07862af478f81c10b222d323a0c15b0e81)))) (q (q (ReplayFast.packedGroup 6 0x431c15d83f50562264464890770ba200bc1428ea30c1a236413e8551035e0e2474286a51892393c50a82830c6d28560d685d119220a34209848508f612044ed8555142a29dc8b84c5b9c1e304a629c1c3070e394c35182151f361a2c6ce865707cd31166ed8f6318dd2e8e6c3845f1b1529ee9578632926329dc6f7433386460b820e2c6330c6a024c7a841ad838a0ccc0d690451cb20e3a0d6c1ad06660e340e181c510830d5430592f2907f22645bf45ed98a635fc22f8d7c894b016c21b4333894a06b40e282850c2a0ccc10a8f9b0c160a2c0e281ad177a184410a8b4113fe242419490b50bda3a4c1f386ed16e917b610a81671cfa34bc3748bab049112960d681c50c2a15aa23fc4310aa90cce82281c4842312947be41ad838a084415e838f035a4112108c1c5208a0d5430586150aca08f460a821103860e1c1b492f28423071430a861113fe182c19980af04222d62199c1c5208a43f41c2814b218e3a8c14280b11cde0ac413e86150aca27fc305861106aa062c33c83e90bda023c84981ed1d020f0c1de919508fe1b2c41f8a7b174631d4498868309a231946238c7f1906322c62d8c89041e0cca2f6c1c5208a43f41c290c71d460a140588e6f056218542b289ff047a182c3088355031619e41f48c450bda42d41948c751f4e10c4374859310823c5c1c891791ae517b61aa867907d217b2622c18b07d2311262fc4af086130567498c14988b19e434185ec9263370c1878c45006e24c262bcd6519460bc46c04c49912a13a42294ba39746315a622c0f1067a3d040394c31a16a104a5b7cbcd083a2e6a0e2c3e906f207145b74c15a09e06e25b7c62316dd30461c2814b15a13036017801f02cd2f6e2fe909a9747364c22d8d949713033406e824896eb40146864b698aca06ea28bd05906ce145a0e2c62307d207125a0d04d06ca0942598c44d18e92c4e1e38aff86ca1b247ad4ad18bfa29ee2068e5121350a0e5088403050610da53bcaff16b528560578b4116ca2cc450a8b4e94c70e245a581b494c312d418249cf807200dc64649919d1a0d943618ee690ff21fc2298c7492ff317c22b8c6091b3183490790c711b213dc43f86d901aa133434e869b20ee12bc2094931807a330246ccea310b621fc71a84d30dd6236415d81c31ca641d246cc85b0dae0fd40d78e851d2629da320c1c5058e190246ad0ab0102058c1c747f1857e4d6c1c745558fe215548578c6c8c831d0432088d38ab6233a443cded1bc218746d2486f90de31b422e8c6890df118475e46418c821d042b6897f0bd21d044438ddb10de31bc8a182bd056e0afc65d8d771b1a36e414dc25504ee0a6a443c74118921d7c2fc85fd1bc637c430e8da70122236428986a706ce29ea437c45f102a37a2436c4f718e920562cb84f68c831d042b688d5110e19044988de90b2e383a320c7410c2e41548de8ea719220d4c0b18597204e020488942c7858e154474692ed0db238dc34f874117b50b1e32082c70db238dc360866d1be219366cf8b56858f18344b5866d0e822a644368b571b3e413468882c709d237cc22985471bbd190632692ed0db238dc360866d057a37c415882bb18de2ff43208d8d1b7249a45178dda8c9b1934306866d10da1d0454c881490db14dc74248158c1a0b1c27484530c1a1d0436b8815042a0fd415d82bf071e14e42af8ca6902b41d48d6908907e9193640a8741079241341e1860d1892324444a90930c9a3aec1e5860d10da21bc0bb88d30ce2325c72d84d307ea0afc8af8c3f0a8e064c63448d39bbe36ac2228a61058a2642437cd0719ea34442228671192e26cc2c88d0f1a1215cc5ec486d8c1a18f44368177152d21b631d8d010c3a34244d9887f13b60d4c95e464d8c1a22543a08c490c2620541e188d30b6e273c531886f0c9a21b2531c3c919220f2c28987410c1a298c33889b31cb60fd460882bb02c614e41c3898b154b1a8c2094a639bbe111446449cf8c7a232246cc6a30b9a173c441ccb7071120563a083c9209a0f0c3068c491d76205444a88d902ee34046838445110523665318aa52586265244ac719216a1baa441cef3139d205644a888311b20b142dd84450c42368431d87190dd507160e28814947f3a4c66486c9024127865898dd092d7184c057481592d620544f088b5119e258c8248bb493c322d42b386d925da1a7c36083890cda407c6cf8df0902b25ac4f088e112fa20545e849e1916a159c36c92ed0d3e1b041c4866d203e37c45b48b7492d7159c45a8e37079a0f240c3896b1a1924ce4998b3f209222a24b5c8cf129b05dc54e488787ea36e41e583cd1cb6092443f81031bd22e8c6378c970ce237bc2f485fb0bf212fc6c688871bb5235671b88e1079241344f08aa88a970b144db41c5838a23545ac8bb52236152a498d0cf10fd23565ac8c091326304a0e2c1c50db24bb471b93050d3e1aa43368389181a157c6f88c73171223548338b5a91ab119c2308dd5145e377a320cbfd1bd212bc27b45ed9be231bc6dc8d8d19760c5c078923b201907160e281c30bda3a4a0e2c1c50c82235430289311216259435bc6b720cd24c64a6893091ab19040e2895d12c2259435c906690ff4c8c8e283f48c831834320480d80ba3ea23e1cc150b422f72320c1c50cda19042af84e908a6377c43f87c307622d6a3e1c6d70f86) (ReplayFast.packedGroup 6 0x6b603d859b00f6234c2fd82c721d606b427b88810b321794739843303860e3c0c28401025e23542f68e97113d17b60ee83e90bda0a946428d17007645f40fd8d6091ab0b1c03d859911a6070c739818526820e3a163c2c7051a4562469c153244922ae26784fe858f01ec2cd81ad00f613dc2cc828313fe22645ac8abd058e070a440c5990e83166c21841ad835a01ec2cc859b0c2210c20d6c07b050616642b381ac850709040a98a62835b18440d6807b0b32263445a90450c2a182c0fd8e9317fa2dfa0d6c07b071e07ec822407b835a1d0403d88d506a6040c1fa407b835a1d04141807b0b2e41141aa85911c22314c10a8e5b1ede16a4063828b04fa242432086150c16195c85a802f0ada17ec0c180208a2743ac04984030c8101ee0d6807b0a2614ec1c7487f8b4e0a944608e0c8a2706b4141807b10fe4afc8758741050a0a3413e82c719221904289840311023a141c4869f2651220603d853b035921fe03d81ad0a6a1b6434f853b071120fe4378c44854b233427388b080f70a0c0d6807b054a070c94e8b7f0c2e20fc2cb84f713410a9603d81ad0e820a34145827d058e185c6488641005e21fc1528597070a13dc568893490ff06b43a0856c80f706b403d838f0a6e4bb2406c75f132101ee0d682830b2e184c3068741050a0a2c13e82b1057622ac03d80b90dba0fd482686410ba220342c886d91c6e2e2472d8e4d0cea114c43f8a77113a2204638480d8dae13dc72d86a708a60d9c406489d90fa22744c7887091571d0454c48a797463152441c18f1a0d01ee82c807a858f185c1588b12850706b4141838f0a760a0c0e18387058e229c97686a3035a179c5bf85970e82220c2fd8898914f06b441fc537071d20365b98555015d0b1e0d68283071e14ec141880d25da06b43a085fb070e165c27b86a30bce070c41f4283835a0a0c8228741114e0b1c2b685fb0b2e396c7b7828d11562dfc3a082150492031c13e828b0c82100462248ab835a229c29d8e92914f06b414190450e820b1c2b685971cb63dbc1aa828d0c161a2c229867718ea02ba452c5a718ea24c2441c68913be3e6c1fa42c78c2a0a0e14182c711490a0e311880d260a2d6431182828bf717ec617480d835a1d042b682c78d9a06b41f482c7114d1fc672d83f48c83262c44145fb92e2234a152d3330a790a0e1f48641114d06b60d687f1057a06b2134c09308f641da0d6c1ad04d22d041528283208a314c10a828d051609f41428f9b0ace28fc34586150c16195c85a89ff18ea0e346628167004e29d41378b74871b22ac82388a885070a9413481ad0bf60a0c0e1838d16e2203494e8616850717ec1348b41035a09b4146828b04fa0a1450a8a3f126602bc46c8add165202e44518b4915324bc41418b45248e22045a78c6d18d2319c2a48c38969f31e461d849919092d262fd88a5851a185a451c8a520e2228a594cadd051a0a140d68269051609f451f8933015e164c45a8b278b4e24c256ec2690acd220655f8add032e341c64788811a212b7665d8ddb110237c255fcd8d032e33fa51fc431086e100c3f9802f0ba218dc1918abe926706b42fd8a1511b224cc63a4a158ebe42d49878630926709a42b58a990dae1554624845106ce10322ffd15713c117ee1528269035a24cc1c38e53071e0b0434f8ffd0bfe17ec02991b705d924ce134860d13fe06b42e58a3f0c0e0a2c13e828515ba285455e893295bb172c21b84030c6e00bc9898abf85c2059c7424a1591b209a4306856b035a268663a875f0bf23f9246cc269054a2b741fa42a584d206b41aa83470576070c1c68b71070e394c1c7929d0d463c6c7fe801f11b20a9430b856725d90d169418f4701ce32e2152c34506a60d54306856b16fe0a9463a48d98ebe20bc31c4841957a22a2152c85b04f229bc7f24283965241c459342698506070c1c383691082431c14181c319220e1c4c58369035a09a4160880d16d2091411e82a51d56185a406c60d25e509a60d690c705060e1c351836b06d2394c1a38f1b090226840e18c91131609a45bf861711b2203463a875f0bf218e246cc2690ac9120694e89990c8909a61418347218e0d4c0588e53070e0da478d81c31922262c1b586a30d4a06b446c860d0c26312413489a10826155424080af1f7126864cc863684d31fcc31c8269086212044ed92b7100315544d08a77197a35e41788da8850706b41419045047a3a8c1aa828504fa431c30a82b10aca30540a5838521fa2004648907714ea3d4448487f30cb23dba400c3bd074a393c34d81c524aa196440042a58cca0a947f2848101c513ee27d84d314de03545a44991a16a18e2406c4f704f21fca141c27d051a431c0d682b105760a0c30b8565101a0fd4122823d182a0e1487e8c11127a324483b86650fe610c449acc7516fd203615d8283051a185c86381ad09ee216c1fa8d13048a41dc33287f285070aec1588285051a431c0c581ad0c32236430683f513223a8c64880b120ee00bc1fb85d12502285436c8e37126a203421882830922164c5068e4d097200844378a77157e1c043c584711bc900864988b4f18c231fc0108c4698c3117c6ed4b4f9a2e380c2a38e0c926b38dc2e8823d126a1d7c55a4abf98e232bc79e49358d521a742e88c75082612142408a7714e222e43718abf126a43a45a74a15835a)) (q (ReplayFast.packedGroup 6 0x2b4629c8ad096c3418476f8630901b4c3c4064b5d81c20aaa5a8cc5b177a37ea5a4c6e116b52cf62c888c095a3303425249358ba624d218cc31906ad28de5dc91c0885f10bc5c146cf8d9e2b144598959a60e2a0a162cae9058a272a4a5cf69238924d67a8894b01220712499c189036922967558a7d00fa0b02365cb3d158914a62068e51146d0c9e18e8bfd064e0b0227dcbbd1ba10e3627d8554804300845d1905906ce2f0483581350ba20e3429486311392182c30a86ca8a532e8c010836720d604d482c8bc1071a1fcc8368e53051a058403d82bd0a52183421884f70ace22d444c84530b2a229244cc0e112b114a65d18e53057a00841b3906b026a41645e0838d0fe63a140a7828b051a09f483681610c2e2b4421884f70ade24d21c6c38d0c2a01ec3068fb9065225621c6c02117460d9c836816113fe15bc7428f851ca60a3482c8bc1057a14a4341859b126610c43e48899071914a630b85f921da166c2028528967b2a0c4d687d317352ce68889119185929b63058a6c8a972f342a58acc88f311e48e58bca954b1a945524a6d850a248c9134a43851a4a72502cae915462db44e5498f819a033c33a494b8cda3d4431580d3169123a62f08c1c913b174444e431d863a0d5a436c2bd0aa914a64368b7e88f32f4c8df8bce804314a45d1905900424364729807b11d211e461848e9805e0d9c2c98c1088f32e8c0108e8308f21b5c2b244799746416401090d90da214a423c8e8306ce3a147588407096e159430a885a88f314a45d190590042436401786d106ce431c03d826908f240fc06e8c108a5314a430a8ba320b2008486c83670a52182c4a58e8300f63a14729826d057a23a4365840c91d304bc47484310aca290c63a48e991d2263c59e8a0516a244148388b6a91d32ce459f88e914d92cf68238b630aba14aa521ce9913be4702294c021174630d45ba807b1ca6252c82c90d906ce0af4294840d0dae114c2eec0cf01be4d32294c4f71d0610c4742812f1ca609b461d8c75167a1774349852916a241c42118a428bbb17745ae8b6122c22d9259ecb39167a458490d4c3b9d063a1409785511d2e13dc218855516692dd661a80211746252c74190c71ca609b482c90d9005e0d9c61d86cb130e188c5ba4c3b9d06167261ac60d1746416401090d91296431c01780311ca63a0c1b3843109ee15945bf82bd15a231d2618c2bd042a06ea617c43120d61a8c352859d090a30ae6188630984f492c1814c1fa14a2f2260ecc271856458460e487f871e0e1c0ab86a50d3e1a8c43f4b998bc241c45cc4bc9979a2b945cd4b85970a2f0e83890a518592ef65c28c0086670a2c146827d04d20ccc351869b0ba20e2444488d513490cce31b83330c612e1620f842117012db63e98c229663383c5ac4a7da53a2664994487f84d24ca2420c2291629115643f8940804301ec81a807b08aa00844208bbd174528fe3e488ce914718542b6487f958a2e140f38b009083008403d8ba306ce3a1481f815101ba21fa320c6a3204e179a2bec0e1201d1156835836707bd0086010906b06ce2e8a010c0210c2a19042b38bc3051615f4451838902ce04742c9825100f6092c4ff85a707be170406590ab1ffd00865e1828b0afa228c1c4864102ce04742c9802f04a201ec2b388410c1a2e8c2e080cb01be088c42d90ab08aa22d4010484180f62f0c13e828d0516190451f857d11460e24128856702ce0474017824b1746170406580df10b642ac3e48b311081228e1b3898b25a22de22bec57d0c2a15f43208bc3051a0a2c13e8a3f04da01ec12584f714fa18344378b6d131600cc2288389023a2e8c2e080cb21561f2463a88a296ef0af463a4b6d805e059c975838894fb19042b3457d97860a2c05c828d04fa190451f807b049615bc4ff857d131600cc1c4811d14fa32ec6a68d2903c224a253ec56f07be170406580df13be42ac598457d805e059c2be486f9f760612320c86f0c2a2f0c145827d0c82174436e8ba306ce1a9c30586ca931f2ddc5b688e914f922765e4863090df2f0c13e828b0c82174401786dd051a01ec5d183671d0a1a9c437898f019621fe2c88c1090df164401781850496169c60880dd01be3ac442d8c2f183e1b04460867508a61fcc36b889d10de21fa617c02f030a17ec2b687c91082165c43f4c1f8dae1f2260ac0dd01960d5a608c1d50b812ff61ab922c9787394c5d1c07b07bd2e562298e611019275627b8554918b43948388c2c912f237c462889711ae22cc8798884934327544d088e0970f30248388c0096f31a8c5a0898a96eb30045b9d0e50bc22e54838842317852dc61708a7a93432e7c5e892c112f9155e2ab89a096d3083c6954b4f986a2e845ea901118552a662d38a98969317440e28e510ce92d0623d86368c73174431c4a638b4e298a594c63d183d2c4e5da8b8b180244246044adda0e2235a55ec2bd0f912a669698dee94c71f0c6f749a197da435c5e34991a14e302a4c7d0ab010201341c7493383f63a12498cbad083a2e1a484c41f08422de246cc47b0c8923560468093018e035488548d38a7215522f6c53921050b1e2498b248507119422f8dbe835b00bc21b407b850606b403d838f05720fd41209242850706b403d815302ba39647508080835b01ec141808300f606b436c869f07124bb415d81fb07e9) (q (ReplayFast.packedGroup 6 0xc644a08c0086330a3453c41e79d26079a114c83310ce2094884886283cf0c6411480af03ce10c430a84f70aad0cc6273893683eb0cc429481f5259644445e24529a59610be31289b086632ffc31289be8633188c0f3822918020e3c13685e120e22e5a147c431015e27fc2b284f716a108a60f3884f005201ec309828d0b8a18445219057146639cc352869f0aca229418c82bf021206f20f3c84f07120d8c01491910c2e290c927842f20ad00a60f38591150e0cc401481e7051e0d943638591121a01ec1258623119e15a41148611186222ec02685830f9108a60f38029051e0d9419885910ad20fc403d8623025e4b2490a88cf04963aec114828d137a2e6c69f8c9d1a660bc44e2433180520a3c1b28330851f079c29885290052188c03d854d07e215a414785c7050a489a147c56907e2188c03d88090b8e0a3c46b86cf0f6d171e125812f242a233c4de8b01179225645cd8a2c8a9b16440f3452983ce14a4298d0dd1c6d14a603d884f03ce188c125859107e215a482a87b71166268447780b9003615320f3c02903ce0d9429885290c26185471b8895186213dc15b80af11a6159a294c531025e079c363802906ca188c294890d181a392435385d50c220fc43698c128a53188c01481e7259215fc298921500f61b1c1b28ebb049605440b19219054214a465b86dd1392101c20985c7112e160c2b685fb0bb21f244ce82af056632822eccb9b0ada17ec6a98d5b193a125c5c5457f90d21f643fe87e3104a1fec41e453183ce0d940148331a0a60a3429841e7805215fc0f38a87025e188c1f8833108ab1edc54988b28663184419841e78afe01ec014816303ce184c30a8e370d7e225427b80af0a72144c62941e782c604bc03d862303ce1edc320828520d60da448088cf1012115459c88c50bb2302430f8c0e8c8304bc4ba899b158a225a0f3c07b0c4604bc0f3828d0c82233c8358b15158a266a2bfc57f150e188c1f888cf17924124547457f805215fc30986151c6e225405784f7071e0af431cc5350aa915fe427807b0496188c4ba8b0120aa225c5e48b9b12b202641c7893b1931155e44a886d071d14c61588c30866304bc311861315ea27fc36940298a6200a41b5833102ce01341b281850c4601ec1258a870ad228fa298c84f066200a41b2838f150e236a1c6ca432002100c32243318b220cc471b85370719144e06580cf0ca90e3603d8331049600a41b483650c2602bc30a84f7112a0dac0c2884f1c9e0e3c14582bd199a0a942aa8513086a18e431d867d11990cc60148331070a0e3403d862306ca30ea1c6c33100f6188c014836511c10cc6311802906d2213c7278331071e0e061368b8686632c64800402987022a1c1c0838d005241ac11483870afe0ac4128908e845341ac311807b0f9608a41c3825104960fc42b488cf173627443e483310572350a1c6c28d1486420c1c543818b2200a61c4812f0052303458d8a870c4630042ab8aa120e100a61c4906b02a2058c75385310d8e0f645e79219070200a404880c701a214a415b80af14560e32298c38902c605448358acd1c6e1afc29886a724b63d42566c38920d601ec31188e1825e266c4de8ac5119d08a611488e091b724ec146826d00f6188c5668bf515ba236a566cc2d113525064a080ae8da73a5c5d48bcd17021b4c5e34a9392b22bdc547ca8f260e2b32532ca651546265c54990f3154d22ce4598ae51179235e45988db117a442446b4b0196ea265a562c45517922e6c88f49a1985a25645e48b9b193a333c04c8b6292b32564562497592422c045578b0d07562c720a0c8f312f225d40a0896c845325f411489a0985b26744908b0120362c225fac3ed04522f264889307122d2bd66198b9f12fa2fd41d58af492831b2c88a91850b6e30b2367cbc90b6e44645cb861f12822e0466986ce917f391445f454d830a0fc42a641eb83d62e6c4674c3b962a2b8490f8a9c937b26f44ce49d1935a27444db910913952dae8508b6b07d92c6e8328a42963310ac521480995ea23849838aa88f972c6c58c426b948609ac8328a33080630ea0f3c7d90f961ff440481e7107926f64908b011082447a4cdc99d1336221447981e713792c6e58d8b0122122c2263cc6330c6a17442434c658436075a5b5cb6b1109255e045895698c30a944504c5381021552624c03b2541311e37c8cd0988b266461dc2e10cd6412a61ac593090130c636392191cfa2f925a6ca750c652ac62d38cc2934b00cc2428ab08caf07140488f51169a00ca2bfc27d0042195c7279193202a1a6c2bf86ee913b041c16043ad8042195c1d6827d113a26941a6c3810d360d324d2c65709e6393c8c9869b1fb21bba44ec27d134a121444e49a5851609f487389a498234c7c0714bfd856236ba5e9c5a9267d18de7a886370d4e00c472446379ea200cc4e486310c6e19ac1704bcf8d8e3d443538be505421b725e5c5b50bdd2e8e01086c50cc6172c89b8ba31782180420492fe9747386c910497192e21b52176c6c50cc60bb47f243818cae0e0437742ed8ebe0bb24f9c5d10d8a198c20682b113e52e6e114896297072b8470b8a9c96eb266c98388848f6f235c551930715d112063db84810a9d210644d88411241120606e82e310f509ae2e2826b09012db65e689b7159a1f4c5474b6b845223ca5b1c139136d) (ReplayFast.packedGroup 6 0x9a45bc803305822a94161832b082a14a431d867f0a562a3470b8aca875b0b140108e370c2a00a42cb838d8ace0cce199887e870f1aec29843818b262a6218cc2d924f10b16162831906ce188c1c0838682bb0fc40ae43198052166c18c4363951e22f218cc1410c460c640b0c12f02c10d3622288a8864f111468343199d2600a42c982f78c462b844b18bdf03823c7c54e42c5a0aa04bc01485970c4605864ff815d9d2e2ed209cc12f02720fc42b488cf151e2e6c9858bc88297233c1f68b6b1ecd05062cb80288273248444d8139161100a6014814106ce394c742906d029e052c0ae81e7004105760a580290282394c146836720da0584311861505ed052e01481411ca6188c146816116250506014814100420d948bf8e930386053c0f380290c4605740a08021259246f48bf8b23038609b476c8318828300a40a0884f20d60da4142815d03fe445a0a0c0290c46050430986150b320c9c0a542299f9219c20a9c0c70101052e0a086130052057444085990b2a26d435f8e3700f6159c44a851320da2e440a990c7016a0da41b58aa5057a3e7c72888be828300a40a581c304da188c5918e9302ba0d943638ebb237a10e48bf83ab13fe15bc6d681410589052e114828d04da188c0ae814b13fe0eac60f8a048453188c0148b9d071e04bc5c883f108aa18443118029172220245ce8569071e0fc40ae812f09ee2d641148c5b1bf619f45b7863d18110c6621889ff075615ac6d68bc3058907d621880af09ee27fc2b78b5082bb00a4311807b029607d401092c906ca46f48bf8e93038604bc0ae814f04da09f481a8f51063218541f88e97178e41c45df4319886213dc2b38b9516ee079c5ac41f5805207d48738595178200c41a692c914d907d60a580290c4607d418c892305ed0c660fa814b0052188c18c8327a2fe0bda18cc029063241b4351869f0d4a431c0a98b9103ea052c311807b051e0af42ca93290a2614a404989b3016a19ac11c8f9e863307d40a5862305ef2a1c14741f5829600a43118613237a40e41f8856d101213dc5ac8e0f1bd1079e3618bfc83a30ac40e1414b8b3200a617b80291ca60a341368623029607d40e88615169e303c4a18c0883a307d40148e5306ce41ac0a58e7105163a145d3905903ce074474082f700420a34136862306321b0c21c840d0a0a13dc1368b770c9a2d245b986b516c90c665a786fb24ca1b820a5c1f505ee00840148e53051641640f38e8506ce0c64361898702963d5217bc1f50052394c14682f7063307d431180291ca60a3458941f58b22079e01483671d0a079c18c80210d8607d472985051d1907d618c80291ca6079c742827d05160d9c835848103ea008436182b104a10c660148e851ca609f4145836720d612040f381f5051a0bde30a8895057a10c44ea80ae83eb0d9c82c81510dba3d44353837b0d7e00820f3c59d0c4600a41b3906b00f63a140978e830496233c0f380291ca60d9c8358e8500f6188c1468e83119e092c29b83d310de2af20f3c5a725a626f45cd8d4e805300a401081e7075a0c9c2c8838d05ed079e014862300424b2427d81f5237a0d8c18c826d075627fc60f81e686c713ec193814b0c4600a401092c9075a07d48de8beb063209b413e83630cae18ec32d90b1134a206c43388631f6a14c622293008a2b40d428a41f58052056c0fa44fb8c4614c44ff856b09f610c41d58327025e30342288df90a56152e5e38445167d14c62c883ac89f700a48de802084a300841b2825107490eb60148021075a3a3418c802900420eb419384fb25720d943618505834a2b4a27dc02900420eb4361832706ca05440ad8daf05620c621d6c62300524b4c60b92650dc50eae5de9354871b3d54158838b8d860d941d281a51d190d8e4748b9720e23072193c02903e90c6601482f783860082135c2a105462dc20face93004105065c280ae805300a40a081f51c6e06c444a8613015e056c218861513a907d60fa80290282055c135828520d64754613426b805205040ad826b0c4627fc2b28611015e10c427d426b8c4607d4014814102b604bc4ff828f051a4564114c4150a562f345e3854b134e2f420fac0290282052c0ad815703ea41ac1b48c95006608a43098c2e845300a40a0862303ea0a140ab8c2705864b245c141f583ea184c0578e370c2a00a427b88950282056c21881b10aa907d6014814103ea09ac36391bd06ca052c0ad81570c4608a44c381c284d700a417b80290282052c0ad81570c460a3c14685c514862c6c51984051d5629f434f826a83eb00a40a0815b0c46052c0ab81f506320d9436382290c6d0c66014814102ae056c0a581f50c2e0bde1b183ad070d07d6521838d146631120a0ce930281079e5c9896d13960b1417b414183ce050482a859103ea38dc0578551071e09b45b989311cea2eb2162c2c5184507d60f3814120aa1644311884f0d962db41c7826d140a108c5e1414183ce213c31181410c2a184418c81f516da14142ae936483eb2e4c6118ae912da0eac5f3414183ce01ec42780290c460c6482a81411c6e1afc44a89b5086202bc27b85130aa214a431d81f50f9a21b4427807b07160da4552832700fa262a294c9690dd5050657a8b6d02821b2c53285290846444457790e917d914a66118ae90fa6272a18cc1e7109e00a431191910afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18046e483c7078a038c07292b70cea3a342b383e90b2e122c412848d132245843e14251878e0f1412891b7120e41ba128c619078e0f1407180e5256e18543068e8d0d8618041de83e91c9e20241fa8567238a165c2c888c1132229dc3e1855522c22b4412892c4904b1c24404481b9182254c39548099b7636a47ce8d7885ab410c7968304851f0b54147422984521baa403c90706111ff65c48f5905d21f623fdc9290662258236ec6a1234e1b723f1ca2722811f6681e8f8c864b0c941f147278e4e45c4601426184c221f23e6c5c50f9a4a723e9c03d1de91f365198b708f971ad47ae47b78c86309218cc5d1171e0c6237ccc8d0df20bcc66c42e5878e0fd412183c505c91dce7a98f808dcb23cc09b88848da7070478e46d19496282a33fc34720de19fc0548f028d9f2f8c73e81828d971b8c5cc46c58b4e13dc8f692f70306333463088c11ac634b46798fad190d19fe182830904b60a2a172c0e314ea2b9c172465d86de1972335c99111f61f0a334c6c30ccf1a843528be48ccb165c21a853c8cab0dc408d865482930dc40a4431d931e0c720accb31182505360a681591576253c4bd8fbe8cbb09ec7df4659947a09cc4e14657a23217848888a3d04e627320e7c17d039d1956153893c8c830164149463788ee0b9230fce63066d1806016836f054236ba2ecc34b1da1173e7a28f3c8b9b014421b45c7808203a47ef459d8526096c7934583839a0eea2bfcf2f242515ae76882bb259915a62b48b6919e915a6105820d1a1d158607c80f118d915762d68f172481155e2b088b08a9b0f341e589db14021a6c32c453382a24902294c26d0a0d0f9616c83e48a4b1e2c7e1451785b23ec484088b88a2b0b648c7866707c9070e0e191168a271b1c33182a702ad141e74d86848a0b172c4fe45038ae238a227dc0dd06422d32240c67b0ee50a3e2e7828e8823136420844558ba22d0221cc59913fd097e00b825e885f03dc71743ad87f63e8a1c7c20b128d0e3607090bc8717081484b42fb81fe0bea1c3c3e1100d0dae926801b003e16441b586a3146241421b5d2b51f62121a1b1c2d9206e21ec3328a7a86670c4457642ff921224c217bc0ed1e51070e02981c285db2b0c50b8d99127d09960708264858b09041fa42a9824242ca147c36f05510a362d78d5d09be1a2a145c3bd1b910a16160839f036909f62d38def1bb637a4637845f14ed09a66308de884a32d6c2738b8c83eb08f4122816283d70b648e341e7a48a40320dcd24d00ae4b32035c1bd00d606e20e8c25504ee03620e1cc270a5a03341744163a49e05420b0c3db1d5905761d58dd082af172c28341518cd619a4071414f80aa0bfa0a0c4f71bd104e62358644805303341a183211f1a0c14259868a8043135c97f401780f6188c014801720b20d9c01086c9054e24f474981c307a6046c097827d051636bc4d5882910aa3a0c20685150c1a180431d89ff25a63a5c3728bd4804300a43068021028204e20a5c55d1769050601486c5002e0d9c82c86d121b241b48638e531d0a00c42e689f30a2e120209cc139025e188c0ae8029002e41641b380210272058c0a88f430a6623c209cce85002f00a4306802900f6005c01083650d920a9c49e821f206a0f8c070832902722c84655413986ca074449e4017827200a400b86230c0e182c2c9828e8273164400bc02900f604e400b802106ca1b24153893d02fe40d41f18cab01c20ca459040178c4605040b08e93002d050609c910d002f04e43118029002e0bdc4918ba320722e441368a0516da42a45bf40178b3204e40ad814b02822dfc311807b005219742cb8af509ee383c00b414b909e0bb40144139805204e401083650d923a2a09cc62300521b1409c8365054e24f490c860717ca046c60085b3137504e603d8623005219740a5813910b22f040f3814f06c60574097838f051a055c3db41e78052188c30386630fe607d209cc07b0c46052c125813902b9052e014814b06ca0a9c90c81511d25052e014807b0cba166403d862303ce052c58a884f025e41ac1b482850c46445c04a81eb179221e20f3c623005201ec17682851875074610f8afe82af446c057414b82962c520a7caf111be4c1c55341418c0e00a6162815706ce394c74281d100523a1c0a781e68053055c729827d06ce41ac7428029186a0504162815703a20f4c36186151ca60a2c1b3906b1d0a4164014825121b209a42e887f31c8228344c784d31e9a12da128c141058a07440ab8f551ca507460ab8e851ca60d9c835802900420f540e8902f0b36164c93c41d1858a055c74280211c6e154430980af0d7e1854097836720d64164014807b0b2e159c86c85d10fe61a9c31d850303a20dac2928b0483a314945d6842f151a0e1c5e241578052166c199838d02ae07441c582c482af0ccc1c683ad02ae094416243ad858a1b0c1b2815102b607446d7438d9d260cca0abc157058a0ccc36183651c6e3a4c1c68567034a07441d2438d858a0d94309919103a230c2199c157058a00a403d80210c2a164c4b48b0a82af05041c6802902ae4b2416286150666094636181d104a10e36014815725920b1430a8e3702820e321b5cb110d7214c2141cc63050625fa0abc029058a01ec01086151c6e22542a883ad050a41ac64a85970b26213c1b4836b0ace04bc0ab81b125e2) (ReplayFast.packedGroup 6 0x18542b685670b22092c8a186c30b2e14d427b815d06da0dec6d783a51cfa3bfc20d83bb0c5e08dc5a382ed124908de1258d4b046e476a176c331168e24fa11bc5a70cd637aa0aec56d0d86159c2cb85910b4e092c8a1815d225a0e9452a91f50c06020420d801f05da0f8c5b892af01be0be4245823685db165c2d380e10652121c63c82f9046f123419b87cb0cae2a2432c891f083e1c8c4c982ec82bb087c0c18a5523b9055e2b38599000a02e42b6866902ba18543618567049616440ab92fb144e143c11b894f1c7a2fca11bc5670b4e0b042cb84f7081a155453b823722be38ac06f8f528a1f1b0c30086150c820b0460a8f53231a3cb20abc005017215b4334815d0ace16440ab415da61e114c1bd826482af00142b686150ace165c28740b98c460a9c00280b90c2a15b42fd81570d8e0fbc6ed82610b32166c0ae43ef8e3242d4377439d8bf615b41308a2708a2376a1a6ca990b22339c2ca888c82af0adc05c8615000a17ec2b68a99054e16540ab415d88620572134c2690a95055e2b685fb049609846a68ddb108205bc228839d144e055c1f542698da2111452842618bf615b41258d4d10822e6c1a68f9881730a9c30b80b904d202bc71b88950ace0adc1308269054e185c71b83778b2e159a134c005054e185c30f82690d860dda134c2b709ee0a9c1258269144e11441f78555114216fc27b85550b4e1932134c24b09ee19542b388b51ed609a232ac24b0caa11441ce8591199a103232ac5910a1f092c27b85a7081a143c53b8c7119d206646a7461f856a0ac499b9345000a0ad41589337054e165c2b388b525ae339c43a916110ed143e2d3883510363c1463840b981720a9c30b8e370a1e159a05cc2a70c2e1b0c05c8a808a1f0a9c15b8617017202bc71b88950543165c130c4f70c7107666a08d311a7632641868fa0817302e42cc850f054e185c36186a525ba144415b80050b2e187a05cc1d90b32165c15386170d860db496e837b05620ad415b82a1000a092c32a85010cda175496f839f003e333405c82608cab00142cb82a70c2e0dec361836d25ba0adc2e885910c3f092c27b85a7081a187c2aa864d94ee0e7c8af461f881a092c1f7839f199910362d384f718c223046f5438789a619d20ecc5970b320a8c15082e1054e185c15882b7000a164436181d9070311441cc840c84c313dc63082611b6e40a465c41d989ee169c0ec8a27242a0fbc40041d98b4e092c27b81d90aaa29dc6388ce91a9e37ac0cc8c6083b3092c20a91ed1a6e076420d833f187e24a219fc9772222257219bca3d0e561c22002c623000a0f24309856d0bf60b963088381028305640a0429f8c462a6211bcd8f1af237cc6ee82371ba509f670883f484a31a74333415f8c464b4a0abcd0d18de0e446628ce70f52044c765400587920012078c02d00360a4a002c25107d215b42fd800503ba0f1c1de81570c2e17a436482a70c0203c413e91430ee624f41b88e9d23c6057c0408353057a3e2213ecd4d02de363463783f501de0d1c78d89f91b4e12e466e416f840e08146868eff1a5103c66c683bd078a0fa41c883f31b720c3c14e87570ede03c48a192431f1103c66c68db9061e31bc16080f1066e0bac858917b1961055e1e383c503ba0fa41aa9045261236e4071815718de450c9218cbb1aee381c7bb816f061a369a0abc4b91b7219e41de83e901e2055c6d3816f05d616642cd833f086207f4573876d1ba232ec6f1870f1fb505be1de82e51d75055e078806103ba0e440448f25061a47ac6c6876d0ed63d5c38787ab1a1a1e241058cbb03de34a2002c2510bf615b41f48391000a450c65d83c5078e0ef49068d4d01d2055c2f486c9054e18046c6816f05d60d1c6dc830f0c3d05be1f4839105c2369c14f87570ede47e43ae4157a41a411430b400584a217ec2b680050c2e0f1c822856d0bf6396c1248453021609f42c8816919ce0e1c446400587221b2415383bd0c020f141e3816f1b4e393c76082e9068e2f945f181570d4a2dec002862d1f8217e4559858f04f905be1e382a71b1a0ef463783e907223ae43ab8ed70ede1c043268d4d0176339c32a8f5302de05942df8053156119367ac824901fa36e48fc8cba84a33a342b3859904a10be62d3866d0c9a29dc6f9425184a20f1c3618601077a1b1417c867f0ffa41ba17cc2510d860f1c30686c50d9e0e941b88359077a3a342b3859103ae169c1f486cb06a60fcc15f8809025e0be40b280350e4e0dfc39547278ad231c46a7916922be3bd2365c2510d8a0f1c365920d07e91b2e1de86c30c1a1b3c1d28e8d0ace16440eb860107d20b041368293239a38f42cb848d003e20247cd84510aaa1c9c53b86b50d951b161e38e8d0ace16442d383c50c2a1834362834720de396c8e28907241a14d4229867524c2155453b8d8f18e237743798df28d8b18641de83c71d1a159c361859103ae169c1e286010c2a18341f48e4f101a1fc4412835307e60afc2cb86c509ee02dc2aa8a771b1e31c46d48cbd1af245a418980e71f4120961de8e8d0ace16440eb86150c1a0b048a1920d14f644b4732841b23691fc636186010c2a0a4c00d8a7b0d4636ba128ce8d0ace166415a87f104a120262d38ccd118231c46a78d2b1f5a33a2128ce8d0ace164430a8399077a3d5c15b82b1056a1b0c30692dd04a2)) (q (ReplayFast.packedGroup 6 0x32c93a8d8f0a8e33fc350c1a51ea516060838c55021634d406586688993041c62a8101194600dc0858d3501ca16043628d8f0d42329426480750cbb062c97a81991e723352264c6a11b0e13243628d8f021a360c188810718aa01840808ca3010a042c69a80e50e0219743d582051a391a863628d8f0b0236140868d830622041c62a80610202328c01b810b1a6a1a843af8d89098e125c66b8d1d0cba4032362c581021a360c188810718aa01840808ca3006e02140858d3501ca032c2658209225e3c3433f8ca51d9a1a86083810b019e032c0c58fe725e919fe62a8d350cd747c4334c18b25ea19960cc86548cbb1c0c38787010b0236140868d830622041c62a80610202328c01b8085021634d4072865d0f56081c67f81230cca125c6c4858b233e076c0ee87890ccf0edc6c04665813e027417781dd2186360232ec4c71b12162c72f45819fea361c264810d1b060c440838c5500c204046518037010a042c69a80e5019616048978f0d1d9a02ec32cc18b25ea19567a98cd48b03042c69a80cb041208146c78d1d0b024a42326c43524a612448bb8cd48c5f34d462a92f503323f1c66a42478c1a2eba096c247116e20447ba812c8c3f06cc97941638cea058c33841eb943a07aa2e4cf1504da0fac5fb8fea85a30b441824139858604e42bd45ad8d6a18fc476455d8c46223227ec6bb0d662aaa216c5e508610f162c591c286e3078c01f8115010e019c26483110e3e1c6c76d870f038e02742b88491090d0d4e2688db4869b1a84351812c85cb06c416dc5391ee50a762978436850b1be4623426b803a481a0ebc0892015053615f81d706aa0534931883f0aaa08c62cd8599100610c20a6c35306aa08c4268814c846309ac1188241057e3132135c23104d60afc63481d789b6075c068925d079216542d6426b84624b94135827f857e31cc2f582b518a909ae111826b25ca0ffc118818b03ba0d1c1f491f30f0a1e1c3a58ec304fe0a1475f8207057e0b6c621428598da37b415982b91b16451c6ba427f83160e4413f8ebf18da37b41598c7d1b1509fe1c880c1040e0a7415f8c43073e31520ebc4db03ad09ae118826b203108c60c5824104fe3cf4383874b07d20774118824104d635240c58241044609fc79e87030e1e0774142909f05ca0d3426f89f9011a32621a6c2411aa10b960ee818b0482088c13f8f3d0e061c3c142909f05ca351c64c84db011a27e2172c2410de60ad469a42db83123fc400d90be850b09046a5427f81de03cc6a5426b8126135c0ebc22313f1073e2b885a6829b166c27e40db802e493c002826b1f56294c02b865d0792184c92780db006610ac2b2862313fe0b9206dc26b078e062c7d585c50c0e2d8456782d314a60a241e48613249e0ef41c8811102fa053424880db0b26165c89e855d0956075c4ff856501c6378c2b48ddb1a5234346f784b90ae60ffc237817b1cae1e420a6c17d06e200bc1358fab14a6015c3088347051219741e48613249e39cc27b86dd029a10b409681cf0192331c142426ba49e005c00286130b8a493c1de86110c0e0f2413583c5078e09fc1b785c913ce0b6c30f862f0906164c2c8834c8c5f18bc1c3842d0b2e27fc2b2829e885b169c216462f8b4e412c31b85ab085b188c216461f93f230421e2c6110c0e17141de83c516e1180e019897b1499145e2b792ac869b0d343e6442da5a605646f541eb8b8a10b42c982d9206e4ad446c896f248e414428b887b0a2a385428241b98b8a287416c929d03d611f40dc433f87a60cfa2a5c45f0a95054e00c81528b7f044c8c0454b939e01d2287d1bb12c5122e2f584c922951036033808b09861c721f2c30f22c90ed6635839d98e215cc625438d84b6005c149437ba0a21a8c95a434d8c8a0e34858433f8b26171499082d9085a11544b7832920a221ec1f28e1516550cde139801713d50cc624c8e311f9d03ae075932485f312ec2498f0e85db115c97440f981f23adc7a482eb092235b2150c3b5211509a601e8075216e03bc69c41ad803606b2130c0cd201105be2298451019e4a220abccc50426060c00d802f024e199421b4141899613246ee40b992e2020e0028083015e02e4305860d0ada17ec0a081570b3605020abc24b1a9a165c4bb92cb176902e604186c70c0202bc05c83d3000a055c13082690ada17ec30b8d8d0cf201941f78ddb0542450c3ff804d1cb202040828cbb1bd235346dc90d5097a05bc6e491b31b4d0a8636383ef0bf615b405789e10b324b6a134ce370a6e159a130c6c7073a057444a8059009a016c160855503b309e44f6415781061b1c00281571c6e17ec67383ef1bb609842cc826882af159c2cc85670b2215b40ab82bd057e450c002824b01720f6c33486150ace0f4c6328377083614d4184914309ee498405783d30d8e0e441ec91f503b20204071803513660bb46c58db719721d6c6d241d9a3ea092c0678e5f17a61bac30c863b054207644bb841f123624fc31288e68543092c8fa833f03b1055e2b688950c2a159c15080ae8107020c0ab860d0bf62a64305860d0b2605020abc083000a055c17c85fb073a165454c42f981063a320aeca2702ca25ec5f941579d1a17ec1a640838ada183404181570ada1b0c05c800502ba39940268a27166d05768a1815d046f0afc15e830882bb15b436186010cd2) (ReplayFast.packedGroup 6 0x31403b8d84818b12fc01e8a4880ef362404580fd1a6a082407f8d8301f63154033828d1b16035c06780cd00ee360418686ff085e17a433c898f0ce21914057407780ae362407e8d3501fe360c07d8c55051a362c03b80c505fa17de2f2838c818b31546248d6480ef0824033828d1b1612fc06b80e5019e032c06687010e0e1c2c3bf90c90e961e847a584f10bd2151c33c832f131e19c467f82350dd218ac0c58be2801b03f469a820901fe360c033828d1b1612fc06b80e5001a1c043858f0d0efe1e8499280c509d620646c083f7092239ac6c8400d81fa34d410480ff1b06019c1468d8b097e035c072807709d613c440c84910cf236442938d81061a4c9400687830189149e73587e90bee2722006c0ff1b06019c07280cf001a0fe438d8d851e02015c36540c581ae0a346c580ff1b0620646c884bf01ca13ac248912109e219e407e8d35041203ec62a80cf01961ec42a385e919fe1fa44c78d810db648243bb85a30ae2370424386a7005e1b1c0c4407781fa34d407d8c5500ce0a346c584bf01ae03943cd87970f061be407f8d8301f631541468d8b019e0c441868d911b0218b403b848907ee27243d886e90bd219da03bc0fb18aa0a343828d8a80170a346c58d8f001603146c4840900ee328c07d80ff18aa360c188830d0a4e36446c0879b1cd63c34382c4ab0edd01de6c7800b018a3624204807718aa04146c18311061a36446c08e6b0c5a164c7334077818a362406080d701ca1dcc6c181091a6a01dc66a819903ca1c148f8477381ae149c3cd86599e1a484a03bc28d1b1612fc06b80e5019e196438587a100ed1d760f08d1c8cb301c406b80cb0ee647c2062c28d1b1612fc06b80cb0eba1e6c3cc8f0d0f1a1c3c0628d8301fe04240828ca31a6a315424a91770cb247c23b9c18b1ea64bd2062c28d1b160c346c080c519461dcc8ce8d848ee7212477785710ae607748ec8d1c818b035c07d80fd18aa34d498880bb03164bd40628cd48edf4aac6c2475d81ae0a346c580e509d612542498ca31b0a03fc6c183110eb9002e1468d8b1b1e035c0058ca301f603fc07e8c551b061dbc40c85271b22362494b82f91b091dbe62a80611a6a0a346c584bf01ae03943cb86f98df22fbc0c592f51dfe347237cc0610f361e5c7868629000601d2293c0d7051a362c40c852680170a346c58d8f097e035c07280cf010a002c67f8063041e1eac3cb807789d6126437c400b851a362c6c784bf01ae039406780cd018e002c69a810324fe31546c1803700ee3f4438584990f42361440c875da52e36423adcc55006e0a346c584bf01ae48aa005c085051a362c6c784bf01ae03343ad878b0c520184000800b18aa04146c1875f1b12125417b847105d60bcc17786191aca40bc6c0475b81ae0a346c580e50f2e13ac24a87278ebe362206bc28d1b16033c06b8d8d08c611746c287239fc6361a384ccd50de7017c6c440d781ae4aa406b80cf1b221bcc37ccfe31b091bce1468d8b098203942328c55020a03ec6c18ca30cf6126442985ec81af0a346c580e5114e361c08280fb0206019c25e84571b06328c69a8d85010a035c387848f1b220c44367c71b0b03081410384c99a3a452467f448f820a360c033828d1b1612f40818d3501f6328c06b870d0f163c4c02886cf0992363c2478d89101615c483e448f820a360c0818d3501f6328c201840f1b02123c2c044ef835633fa264c1051b0603ec6518051051a362c0818d3501ae1c3478986cf0e2e1e8425e80e5041213bc33c84c8881f18b48ea840f21da44d2247c0411e2602141468d8b019e0c3483f8cd70c52186468e8d8f0b16123a367c28d1b16033c24884951b121b2e2018e6b091210d46c086190bca41fc6b240d780a217b424884951b12100c06b84330a7233522f6d1070b030af46b244c980a203ec65181031a6a04146c1828d1b1612f403380e5099236242018581031606c40d58cd519fe079406b87110e261ccc3a587b50a8e08b41c88fbd1b1d035e32680d70bca35922c0c05101f6328c04281031a6a04146c180e5057a359402082f30b021c3404f90071ef2124466a81dd0bd9160620180e50f560c346c08e6b0c5a1fa48ea85f70c0e165c7d344c980a203ec65181051b060a346c584bd00ce039406780cd092a0ffc15e8d650082441c179870d1df21e2c18684711b0218648c5867123aa1ba430390ed080e0a72146c101020e328c62a8581201a16042648d91020e042c69a8101194604346c180e50e061c3c14686cb0d9e335462a80372552329402d868309ee1244883809f1aca0bac17785e50d8b0e346c0428d8e061c3c3808f7b020e31540858d350202328c0868d83019a0a3466a81e501ae401c3c48d6505d63604858825b074e41e47348d1c851b1b146c687030e1e13246c8810718aa04046518037021634d40868d8301ca032c14686f31b0e14fc6c7805f01363de43c482eb0df1017e0ee81e11a3a047402f46f99aca37dc6c046f38992149e9398d90851b362414685271b0d0a363628d8d0e021dfc2648d91021a032c8f9853f0bd2363c72586ed0519149e6c484c91b22041c62a810119464a5c34185f91b0a263c29386d18bae02ba362c581099236440858d350202328c07286cb0d9e335495486c48d9f1c1c3a581e5045d1b2e10492751b1d1b166c384c91b22))) (q (q (ReplayFast.packedGroup 6 0x18400580d701ca032c06380eb1b0e12f41d48d91062219ec40c854311fa1e5c67f8003007200ec3d5909119aa3594102811b074234742038afd0b1246aa1d4c527001508ce0878d8d045a315403b8ca301fa34d40cf828d1b1603fc6c1800b01ae0cc4134870b0f42206417c8d911b1210242fc8df480ef08b462a810f1b1a032c24780771b0a103c06380cf001603341198d351256360c1168c55021e363406b828d1b1647c486d87010e160bac17982ef0f161e846b28d811f2640bc6c886190c5a4a9c6c44077881e031c067800b019a08cc69a892b1b0608b462a80d7075201dc86d452589763622247c18b157e067432a43a9845a31540878d8d03162afc0ce83a919a9103e005828d1b1612546c48499095236121d4c0cb1ea508ce1168c55006e043c6c6800b01ae0a346c5928d033e1c0c383870b0e1e1d2c3d084431a3a08cc6c283a9092212542bf43a981ae0a346c580e5019645dc04e84eb19aa12ec3794233845a31540878d8d006e035c946870b0f421c0c387828d1b16002c06584991dde0be48bb870880bf017c66a422d8016035c1468d8b01ca032c07d8103194634d41198d85093208b40ee81e503c2335468e805f0a9e36242b884bb0a4a2122116c0fb19460a346c582331b0a12641168d87020a360c06b8eef0e2e1e847b2838ba5523642119c22d233a361a116c0fb194602140818d35020a360c0878d8d00160a346c580e5045a36141c58491092a362420191fd078a15c468e81e1040a08cc8d081c719aa044408c8cff03463cd2119c4bd00ce1d0c76d8f7b0f421c7c3a290f9065e08ca1c5c28d1b16040c69a80fb1946043c6c680cb22aa1e64387917719aa150c67c8cfe86e3153c68e422d820634d407d8ca301ae0a346c580e50932010c8aa879b0f321de438785431dee466c04e8cff0a3633540ee8c58821f002c0758d87081e328c087822d1b0a0a346c58499020a360c06b83711b223d943cc870f0bd90dc62d88043051a362c24c83f901ae15c41b88d1d0b163624424878f0ef209bc368842686e30a346c58499020634d406b80e503c20e2c8f38111022a146c66a92e5009a4962116c10f020634d40828d83081e328c042828d1b1603ac6c384bd00ce002c07280cf00a208b424884951b12100c8fe83c5086615c468e8539040a33548d083711db6364438f842f167508b608781051b06103c651828d1b1603ac6c380d7045a359488387170f423d942478d90845b002c06b826f0bca02ba087c40f194603ac6c38c55021e0a346c584bd01ae03941d49212821f103c62a8ca301ae1964005840f018e033c06680eb1b0e031469a892b1b061e6c248840f19460a346c5800b092a36242c380eb1b0e12f406b80e5019a13c440c86791b22448421790ed0d4e1b9c95740c59946315401b828d044a031408782fd0e221d243c7832b045917de68e857fa3fe3622116c28d1b16039472f85710afe12546c4858b1a3a078410283eb045915fe07280cb22ee02744058708881f002c06b80fb01fa315469a82fd1e7e0a346c580eb1b0e12f406b80e50e021c2c3d0840f09e1149e376826e881f1dfc00580eb01f603f417e83311b0a03fc6c18c55051a362c6c386790cf6364472585e921da3d2c297905f1b110cc607f8d8301f631541468d8b1b0e12f406b80e5007a371c03a85e90e163c343d083310cf219ec7258d9086630a346c580fd1a6a03fc6c184bd00ce035c07289491b12295c68e8087040a4a7c9928d91081e360217ecd350cba3152075c00b019e2f6c38c407785d60bcc1778d651b0201742fb400d81ae15fc3d7400b9b1e002c6c3800d19460bf469a810300ee1d6c6c440778206315401b8077051a362c25f80d71fa204246c1810318aa0214033828d1b1612fc06b80e5019e032c2488499085e36146c08403061a122430c80eb0ec63c0479d8f0d0e361c848f8820d19fe062c9378d1c81d70bbc1868067059641fc1298d6514221964075820d041e34740918cfe85fb01dc0428067051a362c25f80d701ca033c10482fd0c521c7438d8797018a3c042758c550922125424c81051b1236146c180510d950bf603b828d1b1612fc17e8c55020a360c1868d8106621e643c6870f0a4e36241ff84951aaa11bc2a38d1d0ae233fc1db81da8a4f0a346c580e5019a18b421791071aca096c817929305d60edc3ae80a0885f124424c8e6b08063612198c0d7051a362c07284eb09e2124424a86790a4e362217ec20900ee18ec1468d8b097e035c07280cf018a1e6c3d284eb0922125424c8d891b0a44c42b88f710b450316038822501ae032c2174077851a362c25f80d701ca364403b8d830212041469a8c55018a362424a84eb05fa1e6a062cd9100ee360c0828c55021234d403380d7051a362c06580c506623c643cd842f9e1a19aa198c0771b06042469a8209020a31541468d8b097e035c07280cf0c8e19241988d8505fa1e6c3d284eb0b4612442b8913085fb035c0658f0d0a8e47c467f818b0cc9031669a8085051a362c06b80cb0c521c0433f4077810a019c1468d8b097e035c07283110cf62064217879b0f2e34d478687ab17de040c1078d1d18aa33fc8f8818b1dfd00360058d8700ce363c06b828d1b1603fc07e8d831a6a00346c4808b00ee3644188867b085d01de6c480fb18aa0a346c58d8f01ae) (ReplayFast.packedGroup 6 0x3466a80771a6a017c06581dd03c20dc204fc28d1b16126404f8d84801b0a346c580071b1e01dc69a84bf01ae039401f81e5001a361404f80a790ae027204fc05f051a362c0678491092a44c46c44077800e363c00180cf0196033448381091946360c03b8cd5014e1cf404f82eb05de08b46c08d1d041a099c17081e3022a1d9a04fc0a70e22032c06680cf120e328c0818c55006e017c1468d8b01ca1ecc936809f1b0a36242489130814f01dc66a80cb019a033c4838ca30206315400180d71e1a47c40c7819d19fe008c6c6407780be001c6c781ed1a3a0834001807704ba032c06680cf120e328c042810318aa00dc0848d83051a362c0038d8f097e035c90983450e060c44186870f1b2236048ea83b305c218b4175926d1b1101de06580cd019e241c65180850206315401b81091b060a346c580071b1e12fc06b80e51aca484c1a282f30e060c44186870f1b223604936809f085e362202fc00b00be347403b8ca303c2078c69a8cd50206042405380590581029e001800b00be347403b8ca303c6335408f859101d501de00380030d4a017c2c985910b1e347400581dd018e03f469a81df19aa047c029921521c60e141b3898b06d212140e1405f801607745bd800280470494951400b8016328c1468d8b000e363c25f800301ae03945a58cff001a36140038d8f019e151c391400d8932215c777400b80062d2c07e8d3501f6039467f92f525ce1d247868166800f000c06b828d001a34d424780071b0a008c62a82e504d21c047bd80a71a3a01dc72f805f1946003469a80a71a3a077c66a80530006047c0038d8500460b9419880d7051a315413487010f16002c6c580c70ae221246c484091316164487140a7800e361406b828d001a008c1728c5504d21c043c5800b0006362c065812903aa460c119405f800e361406b828d001a008c1728c5504d21c043c5800b1a6a000c6c580cb03c2017c68e8d89025207542b888488047002c0068d350006032c07d8ca3004607840f28d1d19aa04a467181d5009a16440b64023800e36141468d8b01f6328c24c81051b06002c001800d1a6a123c06b8eef0e1a1c5c7bd87a11eca36445a58b7b0b6233fc99d8d1c8017001c6c280d7051a362c0ee800b004634740ee80071b0a000c0068d35091e035c1468c5505ca09a43808f7b00ef397c2b88b4b038e046467f402383ba001c6c28003001a34d424786a30d3e1a9406b828d1b160394066802318aa0b940308269204a3c3465180ff066202940538d831dfa44946c08d8909764c92011c1dd000e361406b828d1b16002e08280fb1b06328c24c8eef0e2e1e847b281d2800f000c0068d35091e0a346c580e5018a315408280fb00a2360c6518085000e36347db8d8700ce12f4011807700163354100803f045a026c38687ab0622074e9728d9080ef003469a80c518aa014407d8ca3000e3634011800301ae2d2c67f807700fe21c2011c003019607740f081e51a3a33546718539232d001e0628c5501f6328c0828d830006003469a848f01ae0a346c580e501960bf40ee81e100be34746c4822d03a612ec17b83a70772000400380231b010bf61d480c518aa03ec6518003001a34d4247828d1b1647943a687a105fa103c20084031b0e362424a915485fb0a346c583a9001a34d4001848f23ca1d1c38780c518aa03ec65181051b060394774809d05fa1254293c4031b11123e1038b4b19fd103e07d8ca300061a7c35280c7008200fc6b28cd5023e421a1d4c00d1a6a000c351869f0196062c0ca8be319fd017e0f2805e821f469468e40c5801a34d41d48cff040e01c4172806100060a346c580e51f6e361c25e80c501fe360c0878f0d264a3604133840f0116021c6c48d1d025229aa207c071001a34d47db8d87018a03fc6c18061075233fc103828d1b1612f4172810f1e1a4a7c7e08d9087532d2c00142e5801a000c351869f0196062c5f192f4801b000c351869f0196040c62a800d1b0a0b940c58be319fe2afc0c78cd50a72159a172c00d1b0a031c06780cd1256360c06589071946040c62a80030d3e1a9406b828d1b1647c43808f1305ca124424a8d8908060f140f88d1d0c320bf478381e319aa047c02d803315fa099c6b2907f1b010bf600180cd018e0bac17982ef1aca360412e805d12de0b82172c0d723e21c0c387803700061a7c35280e5019a031c86d9107013a0bac177822d1aca07746c08d1d04ba017412f82e103c625bc215836726323352006c0c7019e03344958d830196241c651810318aa000c34f86a501ae0a346c580e509320b9468e800d204a436c0f182eb05e633546b2811f00b22bf412f83f70bae1eea006c0cb019a033c4838ca302063154063892b1b06000c351869f03162f8c67f818f19aa397c00682f31aca165471e400d851a362c24c800c85cb032c06680cf120e328c1468d8b0932031c4958d830206315411687af0e1a1e2c1728e5e846715c4119422d80061a8c34f86a5019a0bac177822c85cb15c42c5823390923622116cefd1b01059e62a810f81ae3cfa03bc003021e040c03b8d34821f062c00180cb019a315417e818f19aa047c02d853902ce05ac121836706ca0f72075c1dd002e05b203bc18d19aa002e00b811f05c9000e1198d85021e36341168c5500ee328c07e8d35033e0a346c580ff1b06)) (q (ReplayFast.packedGroup 6 0xbe20ffc03d251907b626b91c32266124465180ed09d5074e24884ab0a4a13aa0aac0e7000647c40aa87071b1e1d2c99a41af9b021e246c1418f9b220c446c14167a3e2039c811415d8cf21a243418d831b220c44770415581ee000c01b91f10e061c1c387874b013a427c22184910bed04a607b80030b9d0416000929f11ca3642003c10502aa001c69a81af0acd001e0008155254a074c0948d8503fe07b40b3815d194a063c0038d8a83db04a46c28001092214b4651849903da362a0b3c1291b0a08b41fc8166845b05540018001254a31540948d85007a03bc03a87030e9e15440978e97084907fe0008155254a31540948d85000607741168d8b03fe4094651422d82aa4b3c62a80ef03fe04a46c28155259e315401e81dd0006000465181ed013a1c4478691f1194a166c7f641ed8002124424b89df04c229bc6c441d382aa04142b241a1870a41020c7c15502523614000815d194a22ac6c54155820a05544ff8d8c82ab36340948d85020a000471b8155116a074c6c581a1031e361c30687188343169c2b8800318aa42dc380878b1092362426b8f2b177216ba0aacd8f1c6e36340aa81a11a69055687e8154834304a46c28003000214fc6c3875f1b120fec26281a118aa00f423380ef00ea29dc38085710f160e8c2378d8b034712447f641a1820a22d40d181558a8233fa094c1291b0e05546c681a1038714fc6c741a182aa04146c689ff116a04a46c3818f0a8633fc0d08e8d146d05560e184af02a9074e30a8e3482ab070c24881050ace06bc69a81a519fe081c000815518aa04a46c388a70a8e363c0e980af03c3164c2d341d39b0e03bc2b280030c1e2d5c2f28d6524161c043818f0d0efe1e2c38781d31b12417c52b8ca323d234720e9c40d23e6202c323857120fa36420e1c00102aa04142b285510252105409784310386229c2958b348387183c27b415583620e4a090c5e3024104a602d81051f5204a40aa8a2f0b86048436089ff2561055600b8ca88253041402d84012299041629b8d8d020a361c0aa8cff025210040adc5411bce363a094c15b18aa04a46c581051b0e06466c28003216e1c2c3d082f90e4d056e0948d8b0a6e36340828d8702aa33fc0ad80631cb234d407b82071026070c6c281910812165c1638d88838704a46c585371b1a04146c3815519fe056c72c8d351026081c07b80630802064615f882f1b06364440c84c106221bf20aac5371b1a04a46c5815502b7118c29d8d8482ab04146c38191000622840aa875f02b506462c88e5c82b736246c78591168646bc8d841058a6e36340948d8b08ba04bc29f8543020a363c67f815b04423fc450185910b4e0f4c7918ab6831f150c08281a319fd05ae7368d8e82cf361c1fd872682bb000423292a518a904a600085970a763fb427c8ba51b0e134c6c7859102324b3c6528a770a8e1bac67f81a50ad904666c78d870a7e3632082c53f1b1e3ce406bc54319fd013e00185a71182363a003c609241d000e0038d3501ae315402780d718aa001c69a80010316000c124821319fe063c66a824b00f6474a07dc017000a061a001c0031b16062c07d40d78006362c0038d350316000406b80eb81d603ee99e86150b3613da075c2491146216a06bcd8d0006362c0038d35031600043ff808119aa006c0c891cf19fd02866ac80808007000c0038d35031600041248007042a34d2001c003000e00360fe8d348007000c6c2800d01be3f8c0508cff000e34d40068217227103162a38d86801b00340038d3503160fcc97c40a1801a001c69a818b1a4901de08d82da801b000c6c2818b00020e4c006405f81da223c04e400d800e34d462a800d009f363455f819d21fa3352006c0031b0a0b042f2805d18aa003400b8ca3000e34d40c5800125f633540c78cff0426013c24884950a4e10d2027c03724d61c0c38780ed1efe0272006c4e1000e34d40c580010726315445382c108d210049428d8d0a5e14e466a818f19fe008c02f4003994603b40c580010932000c22b84651b0e315415e8081057e359400f8d8305e6441c41787151b221dc418892768007328c24c8043082a13840278077000600340498d89096e0fec21280170a36009c00c818b0fd605ac09e8cd4801b315424c80ed000e34d400692ab0e061c2c38787a10f5e13b417586792181000e0278c5519461df40014077809e31546c18ca30cb21264388878f0f361ebc8838f6505d60bbc6b28d911b02096c6fb832305c6362430c927c80bf3954228404f9946017c00f804f00ee359204fd2a319fd01de24c804303160afc6c191070e221c5c3bc87a11eca36444178d870a923bdc6c6851b0acd017e0c580010101003626084bf1b22267c6c74007831600040038c55001a33fc0c6906919a9010624c91e6801b001c62a818b001700048ee8f86800f01c411292f5043e01c4112866880071c2c9094001818e032c001869f00ee34d40008ca301f6315400581dd000e062c0cc862f19aa0d94029815c800f000465180fb18aa018407f8d83000e363c03b8d3504120a346c5805f097e000c06b80e501963cfc38087070e161d2c3d082a1046a3c6468e832f17dd00060038d8f00ee34d41468d8b097e035c0728085013e13ac3cc87970f3a1c3c3a5800d22a602740008041006e18a46b28c550572360c19680a0801b) (q (ReplayFast.packedGroup 6 0x1ca41028ec71b160304110828c802702846518d8d012600040348d8b012e363c26b858b043a038c899830b1b0a118c00981dd2306006c05980b109220bac472831b1b22360c2608480802701a46c58d8d0142328c04b8d8f09ae162c8998d8508c6001c66a8521008e0874000809301c6000c06b8cff02263f74392872f1e261df42a18d871c52499c2488425002603b490281ef23ae34d2076c61906160e9c16e82cf1b01035e04b8d8f0b16135c04980010246076c74f918880d3161400080a11946035c6c784a71b1a38a403440d7894e024c2c5821d078a4b1c017801f0ba23a9405a903702a23c5a050c0971b1e03b40508d35012e363c0038cd503ca00fc6c68115040a0a3411080c10e524b841638d850e8e16ac39d933881831d2417140a19b1a024c0038cd50006028462a80e70ebe361c23091f1018234740f18e77035e00fc1508d84818311ac0608d8f0b16391c23580c11b1e36343af8d87007e07748cf80d681db295c68e40a18142102471180a109aa36340038cd5007e07740f18d1d1c7e33fc2a0923d1b1d02866c38d8d01ae000410981a70141030604b8d88814f001c66a82130432043c69a40979b1a14fc15240698a7e361a02fcff51b0d01060738cec807f029c6c1806918aa010401f805d000e335402f81151a3a044c67f80030bca025c78382eb05de1b1204bcc5500ba023c6c588a708d210049428d8d08a23bfc83d852f012d029e15d803e80d30af401fc0691aca001c66a805f022a3474047811319fe01046c580ed007e000c00082bf0726360c0d382f31ef234d438a8ee90ee20304104833b1b1e23941a2406980d23154001881c80d30da462a800719aa017c0898cff022a347410c81110082362c076803f012a000c0008c57125a01cc381870f213e36241b884d509ae361c6c781550a7e34d49518d8c80bf010402f8d8b000e335401f8003023236340f6838500d231540b391f109221c0c76281450a3610c4311861302b101a60f6875f008204646c681ed000e335401f80031b0e029c24883a3028a1c947bd81c30806001c66a83c523fa07c468e8571234201a469a43a3814e1244020805103da100c7d240a79b16361c25e81191b1a07b41c280ed000e335401f80a6870b1174152c75f1b0d07b608c8d8d0082362c076800719aa00fc0018d89092a027438b87a103da3154152845d1b0e390c15f92971b060d1633d8d90854b001c66a803f1b16362424a80ed013a1c5c3d084bb09d507b623481668233362c076800719aa00fc00182a518aa04646c48faf213d04661528c550082362c3af8d87114e0e1469a81191b1e151c67f81a906890466003800301da02543af8d870a961c2c3d084bd0806024c0f68a5702310e166c5815500810a962a88041082a362c076800719aa000c00080510ea60e4c69a81ab19fe050c6c382a51b12100c103803f00de259c2488fa4854b125427185450a45050e02087531a6a00041c981ab19fe081c6c5800719aa000c3af8d89092a01ba020c05f1b16001c66a803f012a000c6c290251dde3154388870d0e521ccc3c5804108ae118c6c38d8d070a4aa43af8145028636446c484b70a3e4a9c30d82a5036606ac69a8cff15ae1ed2020cd8b1b0a3bbc38887290006409462a8499000e335401f8095008236341c281430746361c3af84b716490e8e77787110ef21e0c3868499010a019c1fc8fcf084e1bc41389070870b001c66a8113022a1322020ceef0e221ca407685211fba0044020405f9b1603b40038cd5007e000c1c28d8d00be361423185211dde010438880112575017e33c8d8b01da001c66a803f0746017c3059060823315c40d78d1c80bf0e146c686791b16001c66a803f1b0e117425e805f092a36242548118870b19e46c580ed000e335401f83851b0e1d7c1d1cd89092a12ec429809c870b19e46c5800719aa00fc25e83851b0a126422b805e870b362c1c2800719aa000c0008753072634d40d58cff02260e8c6c4849509c6146c30a85648747001c66a838500020e4c0d58cff02261d4c69a8051007e000c20186110c9a10dc388851b25750e1633c8d8b000e335401f800318aa0e148f881670e1612543d08d890ebe361c07684bd09e10e166c5800318aa40946c288a7145e17f42fa8609080215942b6852f087a1a9a1b8c0010ebe229c3448f3086d331546b2800315e6360a1b3c4a305c105560038cd503ca05520d7c00719aa078c08a87010e063dec38781af038d0d960038cd51a3a078c62a80031b0a40946c584cd1edd06be0038cd503c600041068d8f09ae24bc48c81ae868b084c0008f6104920cc6127804f87921654027432d800e33540018cff040e0c8c248806e864733fc17cc0011fda2e9489c42f7894e0bdc65187130e960c8c68e927105f10c8e001844285fb06ac2b342f985f208742c5929085f3361c1338d8e85c3133400084f8858f001c66a81df022a000c6c682c71fba31541708d8485ef001c66a8491094e0b968bb8ca285c7000453782e30636360a171c205000603d411742e1880601448c342c7800e335410292e31b1603bc7c58e771b1e36147db85ab1b0e15c423091a4854315c42d5428d99fe150c9388d8684cf151c12e8eff19fd09862a38cfe84bb14fc2a384ef1b1908d63038a2e8467124424a843300ae328a116d0b71e8a) (ReplayFast.packedGroup 6 0xaf415f8d651b06026c6c8868306521bb43398ff91c95026e07a8257001a36240038cd5000218740618fef0cf23e0c651400f816e01a46c6800f08c2017a007c0ef000e335401c8d8f0446000405b84d1124e36040348d8d251a1c0c387800f1946079404d878918ae0aec6c1400f8e063b143808f13000e335401c8223000213444938d81001a3624001808d177648bc47283530fce0bac0ee8d9119260c2c6c18dc5059a41fc0078fcc816f01a46c68d8f001a36240038cd5000600046c580d701ee328c04688e51b2202dc62a8039045a11a494688fd1b0a1c04385867b00ae3c4c3d08d8303a602d4862814f05d636046b282571b8902de15f806901ae328c00b8d8f1b1603dc6c680b7017a361c0338001011a23946c8800d1b12022c6c18819062219ec07c879f16ae1dc430a833d06760af430882271aca10e49a940bd800202344728d91044600346c484db01d6038c493830b063636046c188190cf61e7c1d687a71b0a193c2008fe8816f3634231845d1b0a3edc6c340699b1e00346c4808b000e335400180691b0e019c26180b7017a362c06b88a701ee328c2c09143057e06ac6c18cff02261d946c883110cf63b8c35e84450dc64332075c00d00021d941118927192502f605b8d8f001a36240348d870986019c045800719aa000426884f909fe124405e8ca50b021a243418d831b2203d4188871b0e1e45dc060c4b3194502f66c784d10002310205bcd8f000e33540018001016e02f462a803901de01d4381870f0182134427c849109620b92060c003000e33546c780bd18aa00e407780750e161e843808f0d016e01a46c38d8b01ae328c02b80eb19fe081c11180c081d7363c05b80d71946015c0468d8b00d2361c0068d8909860ffc001800719aa02f462a803901de01d4380877f08961ae438587a11e1a019c2a8808b04420304102848f1a3a048c83d83a1080e00cc129850b0de10306046800d1b12130c1ff877f0896019c04580010f560c2c08280e31b06137c6c881d70c8e360406084ec817b02f406b8ca3016e000425a82312039035e0038cd503ca00fa05ec001016e0e4c0d584d109f212c407640b7801a36240348d8707fe130c6c280bd0896035c05b80ef01ea360c13c827e816f035c0068d8900d2361c26183ff1b0a02dc381800719aa011c033808b0006000403a8c550b021c6c18580eb011a0d4a075c00101ae1344001800719aa3614023800d1b1201a46c384c307fe02dc381807518aa019c04585810e360c2c07580ed865a328a075c22103563bc206bc00d1b1201a46c384c307fe361405b87990e0602f42258067044a022c0018d8b04d203dc249894918aa1b3c33c85e9000e3354023800d1b120c2c3238d9109be19c433a8619015e175c7f940bd801a36240348d8707fe130c3c080b78e9e1e340038cd5008e00346c48001017a362c26884f9092202dc23740bd8e9e1e342498849016f109c2b885d7015e169a034c2250e32183403484db089a007c0008007002615942b685910b3239742d480b3036a0874651841b028501a638c85970c1a1592009c4db09fe182c38c400d8ebe01a4651800d1a6a001c66a81e5007e004c6c2804700060b8424882f718aa32940b340978006018c03087bf19fe06ac62a4069895a003469a80131b0a001c66a800300020b846c580f7012e037c25c84d509ae13646c38d8f00d2364422b8209045e07740ef8cc70166347462a801b216e371c09481d50e023c642b887a30c86168a04bc0b718aa331c04b85951fb102de1708d8b0026361404b859f001a34d40038cd508d6000c85b87011ef6295c68e8115040a077c70981c6812f003469a82e11b1603dc0098d85000600046c784bf041201a411781dd198e02cc62a801f08ca42dc09484871e321c042b8877f0f46168c04b8d8722c23f3a04bcd8b00260642034c2a50006004c6c287491e1a42dc62a8d8f001709742a3800b19fd003604b8ca3001a13342538f6e801b362c15280030026361405b8c55216e1c2c3d087010efe3c340798061012e328c00680011f9e02f467f92a3035201a410981870036347404380d7041a363c26b8aad07b23caa06bc4bd0026361404980010e3a0c2c07184d91b22075c32383111b020bb46c180c18922431205ec4bd0006004c6c280b718aa42dc78680f300c200042a38d8f14ae2ab468e830b010e082c38e409f800e33540888113013d02de04b8ca3001a00040258e3a812f004c006800719aa000404b8d1d03c600fc05880b70ebe329205bc001000e00340098cd5012e34740f1803f016231546c280470006059c2488364816306cc07540a198aa0afc6c14097801a01a467f92951b1e151c1524013801a001c66a801319461d7c6c38367007e07940f18d351a3a01a467f8547252a363a034c1232545004e02b8001095602cc20185990865003600680971b1d00360508ca3095a135c0038cd50026347408a80a11946363400180010952361400680b7016a35b40ee801f18aa3f7473b84870e4a02f42b88ff6801b001c66a84a91b0a011c26b80131a3a045404380a11946363400082eb001a007c0258055090e07c462a8d650ae218640308467234a34d4556830b05a6360412b82cb0ec61bdc1fc82a4801b12a46c280a11946000405981dd001a001c66a8d8d0026347408a80031fba))))) (q (q (q (ReplayFast.packedGroup 6 0x1e848f9880b08e201a4276405f9b0e002c69a800d1b12000c723805f0ae212c44058ca30f1e3c348f84097800e335462a8039001e33fc0068d891b0e002c69a80031b0a32942a38d8f00de362c723857110161e3c786807880df002c69a8217001a36242618003216e03cc380870b1b8e1e2c3d092a710922524034c63d0ae223e46c8405f80022e92007ccff001e03b46c5400f892200346c4800b1a6a12542498ca31b0a07f4799400b80060004007820900be362c06b80f7194601a46c2806f092240740ee822f0e92025c6c3800b04c1025e02f80d7194601a46c2806f0922015c2008235086901be02f80691b0a362c037806100ce31546c382bf252e360c6c8867b10a2182c517406f801e017c6c580f7001a362426282090116000c0378ecf03ba017c06b8ca300d236140008fca80df01a46c2806f19fe025c00592971b220c4404d8d828017017c06b8ca31b16361c00588a708ba03e48a1400b9e1a017c6c580f7000e3354001800b17e2315204bc05f01ae328c0348d85001e362c07b8209000600043a4822f03ba3f2a037c06f1b06026c04b8d908137017c06b8ca300d2361402b83151b0212d4862406f80d23614007805f1b1603dc0068d89098a0824045833300de364204bc0691b0a003c037d297018901a602f80d71946003c6c580f7001a362426282090116001c66a800307f6124c1168c55228601a423184571b1a361c0d582bf19fe360c0318333071501a600b804701ee13ac3cd879d0ef21d2c212822f027e280a02fc05f1b0a003c104800d1b12001c66a800300d201bc651406980d2017c00780971b0e0284053800719aa017c6c28047001e08240068d890006026c2068f0d00ea002c62a4097800212cc7f64069812e01a40068d8900be36141fd800f000e335468e857323421d0c3ca8d550922125c20e8ca3234a31546778322812f001c66a805f1b0a011c007800d1b12000c04b8d1d022a077c2b980bf028901be24b806e812f029c0068d8900be36141fd800719aa011c00784c50412022c000809709ee13fc24884cf1b0e019c04d871d0ef21094050c2671949026e07780f50141025e02f8d85001a36240038cd50006025c10c89df19fe044c05b80c0812f023c03480a7000e335402f8d85008e00346c4800f098a08240458003018602f404d8105012e3154030871d1e1a01d465284cf08a6043e3048564812f025c651867900d2029c0068d89001e1314104808b198e33bc47784f519fe0bac1a080631d6e360a082c0f50456360c1aa8b028137030c02f80bd1289025e03480a700be36140068d89001e1314104808b000e335407481e5092e025c04d40bd9b0a00346c4800719aa000c000859103aa165c00d8111016602f2061c1050b32030a082c0a7000e335402f8d85008e00346c4800f098a0824045800318aa03bc76640c380d2017c6c2800d1b12000c06184f303ee328c24b832d035622b2061c00122b901a66c6800719aa00346c4800f00be36140828d1d0116131410480a700d2315406182190a7e41ec6c384cf1c46114c205908515aa332c7af4105822a077c2b992e1017f33c48d040a780be3614007859f001a36240038cd500020c2c0538c550016361c2678e2308a600ac20580e3017e363406191410c1a148410c8d1d0b1e15cc5838ba8817f029c62a80010016361c711830b099e00ac07180bf0436347205fc0a718aa003c000800b1b0e388c00f8081035633fc05f800d1b12017c6c283fb000e335400181df120a1e446aa80ed89220be2005c00b001d029e038805f001a029c65284cf08a617e42fe8d911fca426c18a91d51b01029e02f8071020a0c2c0038d85001e089400080ed1b0e133c711802b01c6029c0da837709f103b600180bf061600346c484c50002371c2a385e919fe03b46c180a7021e134c343838702c602ba087cd910c8e03ac5ab40a7801a362410c91b1014d041662a8d85044a001c0018d8d037a119c45040f983563632076c001061a0c446c08d91012216f2075c6890d06063a02fc00f01d600346c4800f098a0824045800719aa000c02f8c55007203bc0768d1d043203e42b881db1d9a023c000830b01c6134c6c883150ccd03e67fa8d8700be31540768d1d0432023c077800719aa00e40068d89001e1314104808b0006000405d8ecd0e020c2c3c580e31016134c2488d9109ee0c443448d8281db31540038cd5001a36247cb800e80bf003c71381ab1b1a14fc02f40eb99fe151c02f400f801a362400784c31b0e131c1c540c3800e33546c68521044a00346c4800319fe06dc0899143017b328c05bc49709c5026e91a871a80d3018423380ef1d6a07fa007c0691b1a363c112800d1b12001c66a8001044602dc26889271b02003c6c280470a420fec04d8c55037a018423380ef03fe1c043818f0d0f161d3c2128497194602344728d9103ae11d410282070ae2347467f81db02463a7c810409b800e33540348d8d001e36142908d8f001a36240018001013636443b288e51946023c24b84e3022a347204dc00719aa003c6c280471b1e088c00080b709a2249c6c08225001a362418a809b0fce023c0468d1d0402106c65187b9092e335a04dc00d1b12360430e8d850002360c15e8d6520fe1da43ca9099092213e2007cd8f016e003c62a8223000213444938d81001a) (ReplayFast.packedGroup 6 0x157c60240c18b2e06b2041c6cd010502fe00b80b8814f07ac1e180a6813f0fac1f68335013d008e9278022817b101414e40b7823e0682014c329005102ce2ab8b8a8163172c49a40a18d7a05e204fc35b07623a247c88e790996082440b407780ee028451d407780ee027c51c4077940601dc8c28a0e80ef01dc50140a78b360cfa050c6230c1a290204fc6230c262902041c6130105026e1a182d0812f2ab497f4023804606e203cc13f001501a60348ae10daa01e457080698c2601a203cc559156d01a655b806915c2156403486d515c101a655b8ad9002e01a43fc8079105a02e203cd1b9001501a6306806880df4cc4005406980de005c03489f080df184c56c8ab715b601bc03bd111084201d62cb800a80df2adc56d85d71582107c30a8adf09ee139c47d8dcf15c646442184069965a224c73f8a5e80bf054434c404b8096265a027c1a500ed012e19b8aa2808f163470a403f851206e2011c5c5256a0a041489251090a00ca00dc031003e0a4a00acf5109f5004e94081b6801f02ac182400da25631ca005c73f048e184c5d6932f0e7e0034581801313621854306800b1c6e0f241a383f5001e2ec418190df05ae187a007c73f001a2c0c00989b1068e18543098bad048e16d45d9863d22461882006c3e9002a1cfc0078baf002e003450f40158c1a1cfa009c0231606004c00a8047176900560118b0300260ef400a8ac680272a1400b8a1f007e004c00d8ac68027004c5d9804b176e4584123404b80460f0c581404787c20f245db403fa20a2ed2011c01321422eca00ac01500373c54139800e802718545da8013002b005c50f40138d1a18445d6400f8c262eb2006c00d17660a5c30a8bb4801b2c0c544911104da09cc4d8930d001a003c56385070d1e2ec2007c27504e216d42eb882710563c8c59a82ff0832166c4a281330dea1d548b286b90be10036544827504e209cc13691110b6a209c415835b0d7605d488083fd022e1bdc3b1800d158e3c7c1f583ed072e0cd40ef8966801b4c344d883a70592269c2838bb080172edc5d99161175d001e7a98183024e14f2001c6ad09f900060078001007e362c00380030026363a003c03f1b16003c01184530036361400a8c55001634d400084671b1a480c27f8597021d000e0038cd5002a315401c800300f200346c484c5008e006c6c283fb000e335400a8c5500721c04381878b0e9e109c23785d70ae202bc53b4047807e362c0078001034500fe0068d890036361400a8c55000608b2011c01b1b0a005462a800f001a362400184cf045a362a00dc00719aa005462a8039001e00346c4800308023fd42268d8b097203cc00d8d8d08d201d4034870b0f4213ac2cc82328037003c200844d105e28bc0058d35013e006c01181a91ec2094472a401b801e136c6c7801518aa3fd46c580f31b2212e42f4800719aa00e40068d890116000c67f820f007e006c6c183111d9900fe107801518aa03cc6c88061001a3624045800719aa000c6c08c9303ae0c5478687210e362fc43d3878d0ca6193c2d084e708e5006e00784db1b1e33fc06f80e1001634d40068d89000e3354001801b0e021cc47bd85bf07220fcc79083dd0392347200dc01518aa03cc0038cd50072000c03940158036363400780150802002c69a800100a202040d3815b19fd00560038cd51b0a011c0068d89002a362c00d8d8d0a42118c89f8571001e002c69a8003007e227c0d38cff0a8205aa01fcd85001a362400a8d8b0036363423184930b2e2c9200dc015001634d40038cd5000206cc8a18ca3007e078c3de8d1c802b002c69a80010162003c7fa800f099e002c69a801519fe084c0d38fe6802b36346c2800b1a6a0af46b280151946012c0fc4015800e33540898063001a36241fd8047001634d4045804f00360052027c00d1b120fec24b800719aa1484023804f0852044c0058d35000609c40a3801b0e59013e0058d350ef6006e3b885411b1e057470f400f801634d400782131b0e0004027805f1b1a14fc6c7824d00de362c7238d5d0b2238dc28783c9001634d4109800719aa00040c4907b003634742c981e30166328a037cd8700be3634007800b1a6a013c71f8c5508c2001c66a8039000214fc6c7800d1b12000c03780f31b0a01d4381870f012e41ec68e909d0135025e6c3805f1b1a003c0058d35009e38fc62a84610006001c66a803901e601d438087030e1e1e2c29f8d8f00de36140008213049205f404b809b9f96328a04bc00b1a6a003c1098d87001a36240038cd5213a125468e91fb101501a60058d35001a36240038cd5000600e4079822d00ea361438587a109d6124424a8f331945017e027800b1a6a003c109800700024a8c0d48027024e049407d812c809f002c69a800f0426013c0d48187001634d40008330809f002c69a800f0426017c120804f030d017e6c38d8d0a7e363c0ee800b1a6a017c651803f0b2a391a02fc00b1a6a361c6c6853f211a363a007cd87001634d40008cff001e151c2a18d8f1b1a06cc71281dd2286002c69a8001194602c401f400f812e31540078cff001a36246c384c3001634d42a38d8f042e017c45384451c3e391c6ae86790ae21b6c94d80eb10163644328879280bf002c69a8217000e335401c800d1b12361c1ff84c30006017c6c580f300ea1c04385877f0f16)) (q (ReplayFast.packedGroup 6 0x18e42cc920c8343068c0d086150026464427b81b3015e225423f41a1834609140d086168347188c30880db0c2630240d181f509ee05648cc904b1bda1ce483080010bd637620d1c6130c4618442b684f702b217ec6f4408b8be6022c64f8cac8343439c1e483c3215a15320c8c0df0a6505360a682c4831f320468a81931aad061e10a89c682c72d7c7b48811049a0f447a7409f8dba0a04147406d82c601b203cc079013d060603c848a82fb01e4767417980f24a7a0bac0791d9905c603c8ed282d701e4407416980f205c20b3c0792195058e03c86f482bb01e438d415b80f21c720aac0791dc9053e66681b5119d031606280768273070409c9030828f488c604414591324ada09bc42115d504ce09b81330015050e3068bd8826746e4099413797c2464409b81330b2e22bc8c2860d118504de5f0818b026620e40a18fd5026d050e0c585d7017d04de548860d02ee22541938bd88267188c5f0896b17bd04b630980be811717cc81482f11ad5021e51a8086811314a41c140878c0e3022042c1b904da0df41ac85970047008c47b40798c4604dc04380790fb604b40428089002e1f948a2814e810f021c03c87de810f021c096808501120bd48a28146810f005c09682f502a901e60a28133010e164c011881f1086022c042849f084601e2043c08700d104ce426812d011602248159151026504b60968142810f021c04483ae82af41441ba83d700bd02c605892b482ab18543f6414f8c2620120a3c6150c2621820a1c143107504de09b8145906e050e2848087011615ea09bc087010a04b40098017026e01dc3e285630016165481d87d0826f005c2ca8087010a01dc35587d08267212c3028842825b005c09685950fad04b63f78087010a164481d88308253172403b412781c218da08ac18b0c2a15b430586150316001c0948611078241141de8355025a092472d920d024e03f42cb81151fc247b4979818100ba059466241158c2a1f8c2c89167090e20fc5a28114825b185430885990b3603ee21880fa82530f041df9045021609246b385990c2213d42b38431002603ee4ff8dd10167188c1d54007831618542fd818b01f604b4094812d0316185400380050ada054c7b54007831603ec0598615025a036c093818b000a054c003412d831602cc30a80fb06aa049c1fa827d02164354757412782d2157428b40fb8c2a411411d930901660d5407d923f0a9a29d4274868b125e084431a40fba08a02cc2cc81dd0c320d541f4818b0ace27fc0fe8db919763bb46d38091000902ce1aa83e90cf2062c30a86110166411409380fb0722001c4ff856f198a36e4637839f00020b047928da704b63722003c18b000a15b40ab80d1000e331207dd23f031602cc8228127025a331410980fa825b062c45141278c16184409381fb06aa09ac0b492f31b92165c08786408253001400c931a824f0f2410a860b06aa07ec7cd81690d162eac13e40b3a08a062c0818f03057a062c8a18e070206020400e82e7003e0e4c72c81290c2a18440938b7f056e0d5424480b30c4604b40998989135a272c372841f19bd04ce2f98285026e27da096c97911e6495c48b40b3a286381c1aa83e903ba3dbc05941298316185415e9143056e0d541f490450252077499e859913fe3e22094c0df241902ce2cc933d0165049e0a98004823f190c3704105820a01da08cc0910126034c06a8ffa82231f24088411797d201da08ac623165d044641f88a0821f0d3c3ec8446816735b45a280b31f1103360668f3681af17948514013802e01dc009800b01ae045430a8b570c264cc430a811517fd004e30a8013022a1b6434e8e3716ae16442d387c30b2e043c27b8111022e119c2318c86822f37f42348c7a8223164453140138c2a004c08a861317fd004e08a80131d1a044430a811719b6265208bc0d70b6a175c20a811704da177a08bc117096a46da08bc34720de4c1474684311fc24bcc08185991f960c22060c0c123d904560888e371d1a2a7c3098e8d02222a5453880d70c861b643548530821f0afc087411180264402018c45108a600c45ae410fa6b614f206bc613260a38dc605930517f62d4c4b98bd9237201e62c8800a80eb005c03b40138db21a7c097838900264c1403c8a0700261b6434f812f07124c1403a80791446154c30992cb148901e606b807500264c14087807912b9035e03a8013260a232409e800a80eb004c9828e371816004c9828e370db216444c886a90dc5004e08880750222002c0978e8d1c6e4c1436c869d01ae04443098115021e164429e85a7145e47b4009806b1c7e045c2228a7722da2c9a08bcddb1bba150468341158016164429e8a2f23da061408a84450b4e376c6ee855b118104562d388a114ee1f82088c6d90d3e04bc1c480771c6e04fc09e91b5021e184c45091b9118d035e7468111022a035c09f890a81af035c005411581ae002c08781111d1a04f444840d79d1a165c06b41118c2a044436c869f025e0e2435493051c6e3a344f289e90c8604542c8872b0dbd045674686d90d3e04bc1c489dd1d1a1b6434f838913b246e430989e2822338dc7468a9e821f3a3412092370375004e7468012820b3c8c03440f9842a3c2a076c21523c103ae02e825e81af29fc3098a710c2a2a6c30686d909ce2a5c71688fb153d031678a80688187) (q (ReplayFast.packedGroup 6 0x4292007c0250d2e03f480183d106da0eec0df800f1da20d444898a750c6a11ac241813302be15e2007c0290b2200a4012859701fa400c0528cc706da0eec1e8800f2356005207ec0290d2e165c0018a590bb2166407dc9f506d5026e1ba858280df0db41dd83eb037e089c14881e8805300a430882a0805302ac0128029043216e4037829c80f7076c2ed4029a236002a012c2d9043202ac0128611054216dc88a8268804b02ac2cd80170c22165c150807700160a9409b4015a35e053a007c34b0c22000c10a8029004a0a840078b5f049a0f8c07e810321aa0864872826d0602468c160400f802a16640074015804a0854001801507c6410c69e8b5e802b000c10a8029004a01ec86a859b07b2093407e83091daa0c12007c2a100060854014802500f6005400c800f21aa025c1ec8219140203f404d400f842a0f8c821800f16bd00561508003042a00a4012807b01f635a41f1904314aa09940698b5f060609b48728219002a052410940fb8542000c10a8029004a01ec86a83d90d16086432f890701374394136830880f70f7c1ee86610d15009610a800321de00945af824d1ed201ea012c09b21de08540018025049e2df403dc0fd04163b4413682190c2243941504025a1de0854001823f047201ec44c81e5005243bc7438215047e01ec30882390b3603ec10c8599004a04542ca813302be37942368268822b136c087c47f01550096556802481f7166c10a800323c218440d9859901f500a610a80030216093c126802900f6043c0d9859508720a7a087c2150006042c1268029021e026e0fe809a821f08540858003049a184487784f506a616640858fed015602cc2188dcb1ba617fc945916a80f743bc1ea8599012e2802014c2150006042c12690ef005216640fe8097060a0c84500402980060854085824d03fa0b52001c07b022a02ac30882a122060d3c4c6906f1d46182c10a829d047a00a4345863b065229cc53a89a30432000c1f383a71796296c1a783e90cf20bac161825906264a1c18282c9057a3f2c78082830eda0ce2014c23d0c160a7483782151d46263400391030c222acc01480e309ea133c08780b308621ce44ff85651bf2364c2f58dfe847b184400383c913fe159414f8593016610c46e8400780f602ac881834f0b22166411e83bd0792057c2d3860b000e0f1c14e921d0b2e3a8c08790bb051606bc2228ddc847b16641a782d120de091411e90330b2e3dbc014810f21760b2c01082d909d10b2e17483c3059508f6168906f047a091430882a122060d3c31d8a75224e0862168c07b022b045490e42cf869a3d42166c59102bd0b2e2cb859102be04cc10c85091c4209a20bec6b507d60fb437190f70dc203d4197820902f90b1e303829c854b188c91442a18c4630020a3c623028d021e3118086829f188c0a741178c46045a025c62300950a763118c08852f188c358414b8c46052a0acc62302b10a4e31186fa8523188c4fd428f8c461f52146c62310b10a26311886a850b188c55742818c462c5213fc623150509f631189ac84f3188c50c426b8c462e7a134c6231715099e311896284c3188c4be425f8c4628a212ec62314d1096e31189b684af188c4e242538c46275a128c623182509263118a9c848f188c58f42438c4630da11dc623174108d63118af88467188c60b42318c462aaa117c62317a908b63118a5c8457188c55442278c462482112c623122d088e31189808443188c481421d8c4624420e0c1c103ed08663118c0e836f0edc4aa411f823e06da10bc36d0d4d084e169865b18f108463538fb1256a370495a82d91271083684285048417085448c880683ff107405541fb8aa602aa0a8c3c90b3205347518097079a0f2c0a891ac83f3165409941f78b2204ca04fd00306da027c51041f59ba637342b98d2083e731d405541f18c1a22520f7c36d0045007600e801f0ba905f6265817c83db164c09941bd8e1e06f20f5c555015507960528ed083b7108400541d7883e02aa0a3c63b0c86051a0e9c4e70155050e21080aa8267074c30a81d717ae074c5ee813322c2050a0ebc61303a507562b3801283a7188c5ef41578ba600b416f815708fa28c20e6c2a91919041e0838e348397002c43980768393041c94c41c788c602aa0e1c1f3263106f6248917683770424126411f823e192c31e8c28836f30645948c1a823f1edc6104005802e0012055c0ab16a6047c0db8b5a823f2bec3598615023e2d5a0dbc96b15f502ae3068afa814b0294055836d1d3e41447d881cd1ea106be3af8ab50b964c3a03cd16100f1068e187806c82af0dcc995405f85b2068c1838ed106920a1c02f837b0126055a02fc2d903460c1c1438ed10692023c02f41a3811a0294055815700bf07340e5805e815f01dc7f58068812f02bc04b902c815f02bc2c986bf1716002c5238b5883431a6c0d040af815e1afc509809700162e2c291841d16b102be005859b0d7e01d436380af153906863749036815f46a44b140978d7e27fa010c0af0c1a02bc04b82450c4600844674097a6920f2c04b4021815e198c89b83f326920f2c47a83c90c46005c010824300ee43540d08aa921fe25f20d0c18b1ec2253495e40218cc644dc9a4802113b502be31181a1015e068c00b88cf022a185a057c6bf07de068c0578215002618540d084f70ace) (ReplayFast.packedGroup 6 0xa84303829d0c7a021200ac06d002a008415080890cc6488c1618e1700dd022614e81f702950086010807b025101b600a801700ee0d74010807b00da0a7435c850920e604a4150408582b219f2036c0150cc64bfc911850305864cb470b82a704910086036802120dd01b600a807504ae070403a806d03f207dc12b826904ce0264152808480db01b403a828d002a0e9c284813904ce166400590f702a24872036c06d00e901be289824880db02bc00a83a704d2095c1338f2301320a9403681f6802b01bc00a807b04a20a048508256810b025c00b85c526ae0732037c3c300d101b60e9910f093a10540eb846b08da0a8410c8645253a34648254015802a01a41e1821900de02141e9801700ee01b403d82f680db005c03b910104fe07dc236806d1eda3ecc31d859f223a0a72042c06f0432017c134808503ee142470e81df04cd02161f6828080df0f4c02f8017022d01b62368017137201da00ac069002a005c03b81a1002e0f4c03b82a1151209b41b5805d854a44041244059858e220c670405584960442029c2e700930ed416380479bba348c2b98dd6807f18342f282b103d200fc023805d002e1b0c1c680eb0b3a071405e8e37248d011e01f801704da15ac062403f807e17941b786c30d4a03ac1b68dc9060900fe2f2805d0d8620b47d3403389ee1244991810d01c20d5c17581e6804b1684605402385e2337a007c00f00be00fc011836d20a200949668047023a01640194047807e00947688023079e4b3415c836d0232011c0a7810906c60ab48964047807e0094966802306da414402f8123050e00ca012c03f00460b6402f8095004a3a4c02380ad014603ec7c6832b00dd011e02f803f004600941b6905105b20f3c08c80330256048c1068a7b225a011c054804902c6053a024c2b3055e1a12023ccc70192053a019c36d20a20b641e783d102323d440588a7b008e0832012c36d20a20b641e78119023a0c6402980331ea2055c53d86c90421008e357806d14b2017c011803f05b2046415080490d0a3e34136805508aa25bc1098024809301b444c805f007e012416c801705f601dc35186330c760874370822b045d01b602f803f00920b649668ed1030e271c43d821f057202dc0a7404994b215ac2cb80fa807f08cc12887510431008e03a8023007e08ca011c05f0046086402481bf04450126308802304320214044809f072204fc87a838308760d841af86950d2209b4024841520ce25441238289053a0a4c7d985ef261a0fec036409f80be098412183830876250c136841512a20a72044c023043206fc117408586f21844044800a80470de430880a703de008a01fc61106f200fc10c8023013e0c42011c08900be01dc10e8023045e08c41ad808504320c8c7c8826d0b2e08ec0fb830d0a1211b42d98e1d0bce078c82d4023811201dc12e80a700461a7c0dc425d8432002c17f81f6845704fc191408980be01dc10e813f22020dfc115825d060e022410c4323a20208c210ec21d04c10c464a1829c843b088c10e8079044d0c1e348835b20ce08c20cbcd0b1bd2065c0ca8c6d1cb2352a172cdcf18da0b246ec41c1a1f60a820a3ce1707620b0c0a34129802e01dc0e0812900d20f4c1244129815e04a41338f9104da4a7420a815905ca09a20e0c35d015e099c87a800b0da607da094c0af060e0d748788129058640c413390f50382002a183c069034306840dcc5c504221f3c0dc4129a53a0c1c1818349203902ce0598068815f005c05980af050204a403440af850202bc0628d9b04ad052e0a5911085ff16b48e4822a85db08e435340b3802a07e44b98232802b07e41e1805f026a0bb4235801500f602cc14e801720960a8412b916300ed0bb62cc805f0a1215d42cf8097078601ec37780b38c760944140862504ad005602f8599002e04d403d860725fe166c150846b02b202cc00a85e080bf0c441e9805f002e01dc17f81f9054216dc2848ad70491017e188805f043108ee11d82ed076209fa188c1f90466003c128859b04d23bec10c82d9028e23fa186c6af149d0bfe50e859b0c220bfc0fc82330432181c14e8293130a3aa411d42ff87a618440fc8a1d002e086403b859b0c0e0a742dd82ff23a209fa173c2e71bc10bfe3ee863d04a10be6825821883f707ec74b42f7a20208aa17acdd50592377a178cc3d05923382177c1431ce90bb6135863f04750ba6685818d1a950b9e6f585731a4d005624d801485cb443c12b42e394b2226427f42e189a2357a16fc5a1046509f600b827903ae176a13cc279151609f216ed111053902ae21f80aa85ab110405542d388ae02aa168c4e501550b2e22e80aa8593116c05542c788be02aa14fc46101550a2e23280aa8507119c0554263883202aa12cc4170155091622c80aa847f11a4055423d888a02aa11cc5710a3108b62b88ea48267163c0994229890a04ca112c5a50265084e9a78514832349540c8420b80f608a20c3c3f3030d07a63618c9a83cb38e415040a7a49e029a0edd32f054106fe4a182c6822f045c152807682bf005c11641499fca0a7209bc5c9044904568c280aa80f71854308860b01560a7415085b5230a01ec2cb826881fb0a841398256814b0fac48e402984c64bc2012d0710539005613c827304f9003e0128029001e0864308859704d22fe4150826d03ae)))) (q (q (ReplayFast.packedGroup 6 0x2a62a18d0a814f000c6f4829f18da38dc30a82bf197236dc15e8d75056e0004187825504ee459406c8ded065200141c888990ce9026600180991c6e37a402a80a71bb20a7c1228c6d1b9e450c1c982bf1972185415b82bd131e36dc0008d7503a237b2053c055014e05bc63640a780aa02646f480a3850628bc6e7404180061d4c63681dd009a184c218849103fa010465c409f800603bc01c861300e610c40de87028133159c02a80991bb2013411e88c88133000c0268719112a2cf46f5406f85b64bec00186d70241013600b806f1a96026402692c523a6065a04cc00500de352c0268c6d031643f4672819d1bd2217c2cc824a80df005c0268c6d0316067c0cc8e331bd23394027811b03d63cd43af8eff0d420b9c06f81f7121e1132026c003031601bc04f82e919ca01345998db7228632e483480e51a1602642b385391b9e010c30682b7057a05bc0008d751bb2095414d830f04ee0fe422481690531027e001818b02a604b48ef4099802e01bc6a5818b1bd206540cd8d0b19ca046c00a91e2812f0adc000406f800a062c076401f9a8e31341648d448027005c009859900f2002c6018143000618348888c0a802701dc4b2801300de002a009c965002600141258077003e025c605800310ba43fc54f86050171025e001860d11b9007e00291db0bd2007c3af8453145e114498780d5019e037c3f18ab5091902560018895003f08f46a340138006158c00a4005800a002c0fd8013003e01d4002800b027e46d2034c5e30551017e2a882ee8027000c309860d013201d400283c300d2007c00580130aa2005c04b895d12b6458c02f814320e20f248378347012a14ac13692f30366072a04bc005012d026600f809f0132257a04fc09900060014005801f0c26256c0a19118813300141e18069012f01d44f7800a80bf000c002800b0c1a27040a19110803f000c00f8241012d007e1fa82bb07ea0d1c1fa82bf0006184c0018099029a062c04f859b09ee18341fa801f03ba00141f4843103d641845a280a300be32cc6a28dd318a2492202fc28b00bd028e6388c4f189a30e410485c680bf31b46f580a31a95007e00180ff016a434c00f860d09ee017a051c2090fa5027e4c680998006025e00281d4811330f41638ce0800b000c00985350009021e8fd8052810301dc54d8a0917fd01e63098002800b000c0098563000a0afc2cc888b07e900160018615102a000c3068005112a07aa002c0030c2a01e430680130b32158c0f5875f2552114c228930f0c62035406f8e5b005e00140c18ccd010102160ec80028103234446688cb0d6e224203cc0030a6e004a036cdd51bda0b4c6ef4021804207d2035ce350e3207aa02fc45103d5012e2d088d0808f1fdc0f5402590b6252c4994021876a0b240234015800600543098020802b000c01286d90d3a005429d882d0b32165c30991ed009601aa012c00313a620b430a860d2322184c36c869d0d36017c001801313a620b40fb859711323ee4012841503ae14f409789731436336c4d7405f8006004c0f28077161e2a5403c8bfe804b07dc32b85db222218c434980251305008600185990b2e004c0108e370db21a7434f86c10d8614f409780170c2a1f8c27b845103e601340408165019604742e0810480ab1834001402180061b643608a2f0c2a000c2cb86d900261b0c71b91ed004229641c940218006004c2cb84f70db21b0c0c2859900a900562cc853d0b2e008400180170db2183436180150097331c11b40218006185427b40158006004c0f9845108a61774513400f9c0a383414f8c86800f08f42d0818e8007001c308806d00be000c0fb800f0b5a23fc0108760801f0054003824304d614242d086b50dbe15d4710863b08d60be2003c00f002e022403b80030b32001a007c01700be021c04482df039e0a8413c81d7022a178414e80851d12012c30582a709ee056414b8d9709420a6c3404007800e021c0078099012e36644b982348133021c0038227048e15dc1424097800e003c09b4085810e094c150827302bd001e0018085000d02561a382d704f60c0a010c46b00420862003c00700be056400181f7000e017c27b82df039e37aa003c60b00f6021c003408983ee000a003c003059a08cc00382930a3a0a72043c003010b165c00a406d8006165c00a8232800f001c02fc5970005001e003815909ee017c228829d047a3762003c61105420a742da8003000e09f202fc05f0ba2000c2888c2b000610ac150841505b9017e114847b08d6005416f8e1280bb037474740218c76190c0a4400380ea008403683bd00060172010c06906ba0dfc1528003800601b402f8097004205341628cfb0ddd017e042805f00d243c4042806d068e0c0c1618fea810b022410c80b3000602140438256811302cc001808500da036c11981470491021607e8084800709443058089053a076c00140898c220942001c06d04a2184415080170112097c001825b04e627fc2b28d76811327fc128861105de0a82036c07b00da0942042ca89054101b600b8077002e02bc03680af010a005c1e98116810b002c0428017015e0a440fd4085801602bc00b808504460a3c0be8220810b005c005807700df04fc0fd406d854a0412010d21d001604f41f88ac8802b005403d8250802b09a400a821900f600840eb91188043) (ReplayFast.packedGroup 6 0x1be0048059008206cc009805501fa012c11e8c69042a014403d80170922166c08a80ef01f6048c0f589070fee32d497881e705820bac8e640598012159c02680518026015407e804b047a002400b818b0ace341c031817302ee014404a818d0326338403b8a9518d201bc83882b7057e372c13a8271000236cc13181a280a3062c00480ed01f231a401481eb0a720162026c07b0151012e02a804d00f602a45fd804b0012154473a800a809b004c026805500ea014402a8bfa80a303f403d8847180e2a5c0bb835b1a0e0dfc54483eb01560b54098813b04e20cbc19a80a102e10136026807b00a202a62cb80ae80a3002c02880a880bf01ec0f684f680a3017c004404d80a201540bb804d01fa341c11e80b0815f002402084f718c200a2040c0130186190c7644009818a002202ec2ef17f50026004802900f6036c09440159bbe029c6e5400f80ba418a004c0c5001e01e402a807b01b6005c0578a2f025a0024165823f18d20afc15b8db30002019408b8ddd041200540828fb91bbd005633d808102d5002602a80af145e0314270807900f6036c6ed8015057a0adc00480c11f72037c26f81891fae37ba057c0c500aa036c0578dd105a6026c6ed40af818a015406d81c70596372c04dc10508a5003e062800e810f07fc005404b8286002a007c0db020a003a00ac2cb058e31ba007c07b238a00a402a807b01b63ee402a8015057a0afc007807d0206031406d80af125e001404d8303038a04d200ac01518de0a2c1638dd1089e376a00ac1c7047e0b2c633844f18d1003e02a80db08a604dc00a8f2b042a021c03c80db002e026407280c703e6003c04192db1ec2331402581f88077035c01d413780f64712096cd4d0596351a095cc4d058e351a007c00f025632041658c88825708fc1638e0880d313fc991889c80b74c6403484a4807f016c0d6874102d900160029016804b00140124003807e000a094c00505c500ce0028032814b00140524123800a06ea090c1f1000504769af8002823700141324119800a06da08bc005028903e600280f881db001407640838106000a08ac005129504461058002821b00141924109800a3052082c005113103f644a800281f700147b440ef800a2d7a075c0051571039600291e081b738dc00140d9800a245206bc00514b1032e4d9800281931bac00140c59d1a000a05bc0051d2102d636b800281671b0c00140b1800a2c42057c00507bd02b6002824c8153001458740a3800a0f7204cc005049d021e002824a80a30014533404d800a2c5a020c563000500f6002857c807700147e240298006026402885630052028c01d8615015200f4172842d096a00fa01ec2bd005100ee014850d000602a46db8041007600041878029013201442b1804d0c1a4a1422987191b9e12e46f5803d02ea014404c820f0412021a051c029057a000c05480a3005202640288563009a005c636860d0c26114c0f5842d0fee473424882eb03ce12d465c40a9857600a2051c0050006037c0708029013201442b1801711320f7435f86130c1a0af41f781eb085a1fdc8fb80d707662982043cd0b0352352a020c0510132158407a81b31a9500ee158802980061854001809900a2158c043860d0c2600a49548453145e37b406a80cf015900a6001800500520a5405486130c1a01446ba8c6d00760b0405182550132158c02081ea81530afc05440ad81be373c0d780a68153000c02880990356342c0d88ce5022635d402281b31a96081c0518de1005209540328db7061e03d430688451bb242d438c84511bda382c1fb8170810f000c0518de11aea00a412a809900a21afc30683ef1bb2021c0d581b103660afc6858ce51a9636dc1038045022603d41878844810f000c00286bf0132014430683ef0c26028c6ba802904aa0a542b18c6d058207ac01d8041886206b40438d4b02120854020824c810f12446368de11bb20ffc261804d01de01cc3808ed70f16036440584711bda18645aa80df09be166c04340a3800635d40148255052a02640288563009a024c3af80a30c2626cc0548c6d058207ac48c90950806352c65c9253013e3392054c09900a21d7c6ec8093035606cc03f82bf1a16352c6db820701ea06046f688e50a8e37aa051c09900a21d7c6ec8d750052095414a8055014636dc16081ab0366342c6a5820701ea06049238dec8147000c002809900a21d7c6ec8563009a184c15f8c6d03d642542188cb90922079c80682eb0e020c7476b80d91bd900a600082b7000635d404c80510ac6013463686d7056a18343098db7242e1c0c38780a303d610c424891071972015c05e8fa7073200a2051c38100610146001860d1bd2014405480a318d902a6001800500a238dc15b8001057a35d405483911132114a054c00300a2005471b8615015202bc6f6831722ca114c06f8a2f1b9e184c15f80a71b6e02b413b8cb8815f137433a40ad811a026403f81ae8153038422940a7823e050c23c4051800637a46ec829f048a31b46e782bf1b6e029c30982b7057a42540008d751bc2014419483211bda369444385eb0f5901460018051072237a471b80a9000a19ba028c005000637a414f8c6d048a373c15f8db700020c3c0288e3701320f943ab80ad1a9603d42a1840d1a16080c104866f07c637ac361836d039e07dc7d340ad834e)) (q (ReplayFast.packedGroup 6 0x50427b849100c201c4019803701ce40343818f0d0e1e02740ee8115003e00b46838ddd1b66083c0bc402d859245ac6e9402799660b2465a401b8012010462f40158012001c03c80410036317c00a402399c2351c04f8cb4802b006c009807b0012001c066838709ee12440bf8d5d241e06a40d2802500e201e4020801f004602ec38087030f161c3c8bb8027005a00546e58cb50c3248e493d8dd6805b0b242598cb2804f12e40a084ff020232fa00dc02500e2004c059801b03d62d2c96e401b804a00240038029058e06a40d2801300e201e4020818b016628bc218812b0112124405d809f0e0232d43c58057095610dc05e8fa71bae0fdc1b684bb08de073c00d402580f600240038041004a073c137802700d601e40f68430804f00940038009002602cc0d5803d016d009603d8009000e009c0168c7100f200c40d28c3d001206a485a8041002602cc7dc8b4b09a607ac2188fa70922015c0124031a16a1fd2016c013016601ec003800903560adc8968c77042e046c7dc4027804e0af4013800718e231cc03c82b105763174016801300020c3c03280b3193631cc63884cb00120e440bf81a9189a03d4104815d02aa1e34006875f145e114496e920f18d6319c1fb836d0052124c237822d0739009e009807b0012001c0c58391004e0afc6278c7118e60ad4265800100ca095418b82990eb21d5c72b803103523134104815b01ee03a40148c39096613da018c01301660e44621912d18ee39ec10b831b01b2312a013c0130012001c0c58391004e31cc6de8df31af606ac0d88d1119d616fc39b8ec307ca025a013c0790026009c63882c1073e00b603d8009000e0104621803118ce029c50a802c806328bc016c54718d1009e03c80130166002400381ab004e00b4018803d05d602340038009035601ec021803b056e0112023c06300ce341a022c013000244b40328631023248e484a8569005205ac6d882d31b65010e00980b3063e47541d24031800e00240d5801300f60adc8968633010100b66b6859b11dd009e0038009036606c40d5807900f6009c175808b006200a4016804502320802016c09100fe01f400481ab002602cc0214027800e01e40138309005901163fd8119083500b6048807f001206cc0d8807d0356004c0598041005a00c4021c0431c364b4464d86028087004c059800900820db41e88fa7074a12dc1e7882308ee1402018c013016601ec066885b006200f61b682b7074900c600980b3021a4802013c007001206cc0d881ab00f201041808027005b10c401680871351009e00b8301000e00240d981ab00f2004c03d802701c20a8c0668453000244b401492610c66010c32b811e804f001c03f8009036606c403e81ab00f6010401388d5005a029c53d8635059e11dc70c402d80260e446828cdf1966404c6a24027800e01ec00480410b9a11540404025805204ac0c58025058e31c49198c38804b37749198cb4803701342cd8fd2800f01ec0168029000e175c00980b3002e180400d80b9004a023c00c80270056024c0a9913b009100be009801702a602e2016c009102a159a003c079000e1f1c05f8012800f004c00b800710ca02e2003cbfb002602cc00b86010036009405c8019004e00ac06380d101a603540a9913b1de202640034025801207dc2b3401b8026005c7c780b8802701ec00480b50026012c02a8045034a41ec03c801b005a166c017885b019a00943ba81250d4e39f482880a2805f004c004804b00f201540178045008207ac0d69280805b004c004804b00aa00bc020804500e9006e03c803100f2004c004804b00aa00bc0168041008a005c02882c10312006c42d862703d500c600480130096015401780450082042401e8189264606b40f5402d80aa004c004804b006201040228079005a062406e885b008e0aaa016c0790012012c0188041008a00b40d682ab019a07aa028c01700f203c4160404d80a604ca025cfd5002501160098045001100be2288453005e037c0c4403b8076114a022c1ab23bd00ee06780df035d004e03c801300f600ec02a80090aa20174177916117fd00ee005804d0012010400986db0076004c36d804500f604a2022c02900aa0024020804502de450c00986db00f60adc15f82bd00024984021804b00b201446a08d45193234c41c981d1131e354202cc0090082450c6828c8f1a0633f41c981d1131e3442028c009008205bc8a1818d00a236c46598cdf1ade0744952898f00d90146004804101ae0e4a025c0091a0e372c6a38539031a3382021c06505a6341c6a38cb51b6635c4103849900860c3c1798eeb05a23be2022c0170012010400986db00aa333497d8045013607aa022c07b00261b6c094403f8ace0022009c07b007e216c00982e100bd004e009804b00aa01bc07e823d007e01ec27b801700b201140da812f18d2124402880c909a613fc0808cb500ee238c8b181e6808b01ec08381c9019100fe025823d0026015407e8d07001201bc04a820700b20104031807b002e00a407b803f00fa0adc15f82bd036200046d98d7119c209541878045022602846e580a904b2002a054c30f04aa059c0b8876b05a201dc5ff8a8b067502863fb81ad0b9a26641fb89571bad00fe0048041002e06d401f81ea80df002402c80410026015407e807b036601bc03ac4f7021d) (q (ReplayFast.packedGroup 5 0x5400681ed1abe014c2588085000601a2006c00f000200540028007002605840058011035a1fdc5089129058224640da4005800e004c1ed8001001600442188005072a0322002c0070dda002c0088431002601540f680b30732222420382b7145e06b40048567047206d435384110002006403d80090366471402640018022002400380210ace062c268802909be002c7db801307a6033c00c81ad0862003c059801700aa000409381910fe63d442cd894f00b6173402b8005036a0c2420d839f0656029400682c700450006003801300aa004400480210ace062c268802909be002c1e984b901be033c00c87f70862372400e83991696000400f801b0b3602b200fc0f7003d00760038021044a002c00881ad002602cc7d38407003a0bb200fc06500260e44012801f040a081c67a402580260e446808d1f1b560c5c1c740218026001c1e98019001600443fb84310192047490881ed000e0324269802901be033c53980cb0972002c00983910012014c1c981ab03660adc0c580470ad2000400d80f7003e368c6d485731a3d007e1898f108037004c1c88cf71a761cd468d4019801600440d6843103da086c2cd91fa802b001c009807f02c1004600780130012005c02080b8801f002c03d8009011e00640158093018e035427f8079017a10dc0209175005e1134026400b80f6002c0468093018e035446a84ff168a2082005c0070242004c008807b002a07ac00780cf0216006c00f8069073e06d40978009008200242a890d70015007e00a805f03d5006e009801503d6003c067800700f613dc1ed8395002600540f5800f0166004402a80070562326c08580cf00f613dc1e983db00120104064811100be08b4010847b0822006c11c8afc801f0154009801503d6001c03d816100d6003a00dc013001201040da8e01047207b200ac011001206ac0038013016601f403f82b702c244b463b83a50196104c0754011802200fc047802b012603548ba815303ee113401040118026005c041400f89a60322003c05500260e4400480070316010403d802500f2005400d8029058e03cc00f8a2f0862341c248802d1bbe003c3368ddd004e186425f820f00e605d4380830b0e621e2c33a817b09b200442388dd6805b0024003802500f2010400a801b003e10c451781e1005213040098009058e341c079804103160e446ee820f004e3e540ba8d23062a04646d04027835a1fdc01482c700e2002400b8035007200dc21b80bd1332022465a81c30099007e0098071016607ac22992dd06da046a00dc015000e009403c807b0316483c27b80cd10b635741c3801b05ea007c2598026803f) (ReplayFast.packedGroup 2 0x79000e0014001801300020e7c1604007802602cc001800b002206b43fb800f07362892002c00300220bf400440018006087c00580170012013c0008019001e105448c831b16ce038c07f8201083601dc4ad87c111d5000e0098005000e0f6c0058055145e000400c80110862003c03d80090ace)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34450 : (runProg 6 (evenMask 217) (s34450,get4 s34450 0) p34450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h64 h84 h92 h94 h95 h100 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4440,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z699 u94 94),(R Z5355 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5841 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7818,Z2665,Z2665⟩⟩,⟨⟨(R Z189 u100 100),Z4779,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z897,Z5458,Z897,Z897⟩,⟨Z1909,Z6866,Z1909,Z1909⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z364 71),Z4949,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),Z5606,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2082 u100 100) u112 112),(R (R Z7228 u28 28) u92 92),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3351⟩,⟨⟨Z540,Z5056,Z540,Z540⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5715,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u110 Z2325 110),(R (R Z7568 u28 28) u92 92),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4528 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),Z5376,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z5857,Z1726,Z1726⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z271,(R (R (R Z4842 u48 48) u100 100) u112 112),Z271,Z271⟩,⟨(R u84 Z945 84),Z5494,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6955,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5653 u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2151,(R (R Z7354 u28 28) u92 92),Z2151,Z2151⟩,Z3388⟩,⟨⟨Z573,(R (R (R Z5251 u48 48) u100 100) u112 112),Z573,Z573⟩,⟨(R u95 Z1386 95),Z5752,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u43 Z2413 43),(R (R Z7645 u28 28) u92 92),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4650 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z796,(R (R Z5401 u48 48) u112 112),Z796,Z796⟩,⟨(R u43 Z1770 43),Z6741,(R u43 Z1770 43),(R u43 Z1770 43)⟩,Z2829⟩,⟨⟨(R u7 Z314 7),(R (R Z4876 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5535 u48 48) u112 112),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1987 7),Z7012,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z460,Z5010,Z460,Z460⟩,⟨(R u84 Z1209 84),(R Z5671 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2196 43),(R (R Z7434 u28 28) u92 92),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3447⟩,⟨⟨Z609,(R (R Z5293 u48 48) u112 112),Z609,Z609⟩,⟨(R u95 Z1582 95),Z5778,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u57 Z2525 57),Z7707,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4683,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),Z5426,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z6832,Z1827,Z1827⟩,Z2860⟩,⟨⟨(R u71 Z332 71),Z4901,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1070,(R (R Z5570 u48 48) u112 112),Z1070,Z1070⟩,⟨Z2030,(R (R Z7130 u28 28) u92 92),Z2030,Z2030⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z485,(R (R Z5039 u48 48) u112 112),Z485,Z485⟩,⟨(R u57 Z1245 57),(R Z5695 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,Z7479,Z2258,Z2258⟩,Z3519⟩,⟨⟨Z654,(R (R Z5320 u48 48) u112 112),Z654,Z654⟩,⟨(R u95 Z1602 95),(R (R Z5822 u48 48) u112 112),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7754 u28 28) u92 92),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4464,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R Z5359 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z5845 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2697 116),Z7827,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4794,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z903 84),Z5468,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1920,Z6878,Z1920,Z1920⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z368 71),Z4955,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5615,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z7251 u28 28) u92 92),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3357⟩,⟨⟨(R Z545 u107 107),Z5206,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5734 u48 48) u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2334,(R (R Z7591 u28 28) u92 92),Z2334,Z2334⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4562 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z770,Z5380,Z770,Z770⟩,⟨Z1737,Z5861,Z1737,Z1737⟩,Z2757⟩,⟨⟨Z289,(R Z4847 u100 100),Z289,Z289⟩,⟨Z958,Z5506,Z958,Z958⟩,⟨(R u110 Z1955 110),Z6976,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3018⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5658 u100 100),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7358 u28 28) u92 92),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3415⟩,⟨⟨Z579,(R (R Z5261 u48 48) u112 112),Z579,Z579⟩,⟨Z1464,Z5766,Z1464,Z1464⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7649 u28 28) u92 92),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4654 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z806 u112 112),Z5406,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u43 Z1782 43),Z6761,(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z2834⟩,⟨⟨(R u71 Z319 71),(R (R Z4884 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z5547,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z7058 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z467,Z5016,Z467,Z467⟩,⟨(R u84 Z1220 84),(R Z5683 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2209 43),(R (R Z7447 u28 28) u92 92),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3471⟩,⟨⟨Z625,Z5299,Z625,Z625⟩,⟨(R u95 Z1586 95),Z5782,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u121 Z2542 121),Z7727,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),Z5441,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R (R Z6841 u28 28) u92 92),Z1836,Z1836⟩,Z2865⟩,⟨⟨(R u7 Z336 7),Z4927,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1075,Z5575,Z1075,Z1075⟩,⟨Z2049,(R (R Z7134 u28 28) u92 92),Z2049,Z2049⟩,(R u95 Z3255 95)⟩,⟨⟨Z489,Z5043,Z489,Z489⟩,⟨(R u121 Z1270 121),(R Z5699 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u107 107) u112 112),Z7508,(R (R Z2291 u107 107) u112 112),(R (R Z2291 u107 107) u112 112)⟩,Z3525⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5324,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z5827,Z1606,Z1606⟩,⟨Z2613,(R (R Z7759 u28 28) u92 92),Z2613,Z2613⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z733 71),Z5367,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z5849 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4806 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z909,(R (R Z5481 u48 48) u112 112),Z909,Z909⟩,⟨Z1924,Z6909,Z1924,Z1924⟩,(R u57 Z2941 57)⟩,⟨⟨Z387,Z4964,Z387,Z387⟩,⟨(R u7 Z1139 7),(R (R Z5633 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R (R Z7256 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨Z550,Z5217,Z550,Z550⟩,⟨Z1341,Z5739,Z1341,Z1341⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7596 u28 28) u92 92),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4583,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z781 u48 48),Z5392,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R Z1759 u100 100),Z5868,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z294,(R (R Z4852 u48 48) u112 112),Z294,Z294⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5521 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1963,Z6988,Z1963,Z1963⟩,(R u57 Z3022 57)⟩,⟨⟨Z443,(R Z4999 u100 100),Z443,Z443⟩,⟨Z1197,(R Z5662 u100 100),Z1197,Z1197⟩,⟨Z2166,(R (R Z7401 u28 28) u92 92),Z2166,Z2166⟩,Z3422⟩,⟨⟨Z587,(R (R Z5270 u48 48) u112 112),Z587,Z587⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5770 u48 48) u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2453 u107 107),(R (R Z7689 u28 28) u92 92),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4661 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z810 u112 112),Z5410,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6798,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2850⟩,⟨⟨(R u71 Z324 71),(R (R Z4888 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1051,(R (R Z5559 u48 48) u112 112),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z7083,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z476,Z5020,Z476,Z476⟩,⟨Z1224,(R (R (R Z5687 u48 48) u100 100) u112 112),Z1224,Z1224⟩,⟨Z2242,(R (R Z7452 u28 28) u92 92),Z2242,Z2242⟩,Z3491⟩,⟨⟨Z644,Z5305,Z644,Z644⟩,⟨(R u95 Z1591 95),Z5786,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u121 Z2550 121),(R (R Z7744 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4739 u100 100),Z141,Z141⟩,⟨Z873,(R (R (R Z5447 u48 48) u100 100) u112 112),Z873,Z873⟩,⟨Z1894,(R (R Z6845 u28 28) u92 92),Z1894,Z1894⟩,Z2874⟩,⟨⟨(R u7 Z340 7),Z4933,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,Z5582,Z1082,Z1082⟩,⟨(R Z2055 u48 48),Z7151,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3317⟩,⟨⟨Z496,Z5047,Z496,Z496⟩,⟨(R u121 Z1277 121),(R Z5704 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R (R Z7524 u28 28) u92 92),Z2295,Z2295⟩,Z3550⟩,⟨⟨(R u110 Z682 110),(R (R Z5333 u48 48) u112 112),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z5833,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R (R Z2637 u52 52) u179 179),(R (R Z7765 u28 28) u92 92),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4494 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z742 71),Z5371,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1715,Z5853,Z1715,Z1715⟩,Z2719⟩,⟨⟨Z267,(R (R Z4831 u48 48) u112 112),Z267,Z267⟩,⟨(R Z938 u20 20),(R (R Z5490 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,(R (R Z6936 u28 28) u92 92),Z1937,Z1937⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u1 Z398 1),(R Z4979 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5641,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),Z7287,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3382⟩,⟨⟨Z557,(R Z5223 u100 100),Z557,Z557⟩,⟨(R u95 Z1378 95),Z5746,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7627,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4624 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z785,(R (R Z5397 u48 48) u112 112),Z785,Z785⟩,⟨Z1763,(R (R Z6721 u28 28) u92 92),Z1763,Z1763⟩,(R Z2771 u125 125)⟩,⟨⟨Z298,Z4864,Z298,Z298⟩,⟨(R u84 Z1008 84),(R Z5526 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R (R Z6996 u28 28) u92 92),Z1977,Z1977⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨Z453,Z5006,Z453,Z453⟩,⟨(R Z1204 u20 20),(R Z5667 u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2177,Z7418,Z2177,Z2177⟩,Z3441⟩,⟨⟨(R Z596 u92 92),Z5276,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1490,Z5774,Z1490,Z1490⟩,⟨(R u57 Z2515 57),(R (R Z7693 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4668 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z5415,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R (R Z6819 u28 28) u92 92),Z1820,Z1820⟩,Z2854⟩,⟨⟨(R u71 Z328 71),Z4895,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,(R (R Z5566 u48 48) u112 112),Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z7107,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z481,Z5034,Z481,Z481⟩,⟨Z1235,(R (R (R Z5691 u48 48) u100 100) u112 112),Z1235,Z1235⟩,⟨(R u43 Z2250 43),Z7474,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3503⟩,⟨⟨Z650,(R Z5315 u100 100),Z650,Z650⟩,⟨(R u95 Z1597 95),(R (R Z5818 u48 48) u112 112),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2570,(R (R Z7749 u28 28) u92 92),Z2570,Z2570⟩,Z4116⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4749,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z887 u20 20),(R Z5451 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,Z6859,Z1902,Z1902⟩,Z2878⟩,⟨⟨(R u7 Z344 7),Z4942,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,Z5586,Z1103,Z1103⟩,⟨(R (R Z2078 u100 100) u112 112),Z7196,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3323⟩,⟨⟨(R u43 Z512 43),Z5052,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1288,(R (R Z5710 u48 48) u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7528 u28 28) u92 92),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3635⟩,⟨⟨Z689,(R Z5340 u100 100),Z689,Z689⟩,⟨(R u1 Z1663 1),Z5837,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z7799,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4396 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4442 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z705,(R (R (R Z5356 u48 48) u100 100) u112 112),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5842 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2693 116),Z7823,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z194,Z4781,Z194,Z194⟩,⟨Z899,Z5462,Z899,Z899⟩,⟨Z1911,Z6870,Z1911,Z1911⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z365 71),Z4950,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5610 u48 48) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2083,(R (R Z7238 u28 28) u92 92),Z2083,Z2083⟩,Z3352⟩,⟨⟨(R Z541 u107 107),(R (R Z5201 u48 48) u112 112),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5725 u48 48) u112 112),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2326 110),(R (R Z7578 u28 28) u92 92),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u95 (R u71 Z751 71) 95),Z5377,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1729,Z5858,Z1729,Z1729⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z285,(R Z4843 u100 100),Z285,Z285⟩,⟨(R u84 Z948 84),Z5497,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1951,(R (R Z6961 u28 28) u92 92),Z1951,Z1951⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z424 65),Z4990,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5655 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7355 u28 28) u92 92),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3390⟩,⟨⟨Z574,(R Z5252 u100 100),Z574,Z574⟩,⟨Z1387,(R (R Z5761 u48 48) u112 112),Z1387,Z1387⟩,⟨(R Z2425 u48 48),(R (R Z7646 u28 28) u92 92),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4651 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z798,(R (R Z5402 u48 48) u112 112),Z798,Z798⟩,⟨Z1771,(R (R Z6754 u28 28) u92 92),Z1771,Z1771⟩,Z2830⟩,⟨⟨(R u7 Z315 7),Z4878,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5539,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z7031,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z461,Z5011,Z461,Z461⟩,⟨Z1212,(R (R (R Z5680 u48 48) u100 100) u112 112),Z1212,Z1212⟩,⟨(R u43 Z2198 43),Z7440,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3449⟩,⟨⟨Z611,(R (R Z5294 u48 48) u112 112),Z611,Z611⟩,⟨(R u95 Z1583 95),Z5779,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u121 Z2535 121),Z7708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4688,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),Z5428,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z6834,Z1829,Z1829⟩,Z2862⟩,⟨⟨(R u71 Z333 71),Z4921,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1072,(R (R Z5571 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2033,(R (R Z7131 u28 28) u92 92),Z2033,Z2033⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z486,(R (R Z5040 u48 48) u112 112),Z486,Z486⟩,⟨(R u57 Z1248 57),(R Z5696 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2284,Z7480,Z2284,Z2284⟩,Z3521⟩,⟨⟨Z657,Z5321,Z657,Z657⟩,⟨(R u95 Z1603 95),Z5823,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u116 Z2589 116),(R (R Z7755 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4470 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z716 7),(R Z5361 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5846 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7834,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4796,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z904 84),Z5469,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1921,Z6880,Z1921,Z1921⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z369 71),(R (R Z4959 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,Z5616,Z1129,Z1129⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z7252 u28 28) u92 92),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3359⟩,⟨⟨Z546,(R Z5210 u100 100),Z546,Z546⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5736 u48 48) u112 112),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2336,(R (R Z7592 u28 28) u92 92),Z2336,Z2336⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4563 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z772,Z5381,Z772,Z772⟩,⟨Z1746,Z5862,Z1746,Z1746⟩,Z2758⟩,⟨⟨Z290,(R Z4848 u100 100),Z290,Z290⟩,⟨Z969,Z5508,Z969,Z969⟩,⟨Z1957,Z6978,Z1957,Z1957⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z431 65),(R Z4996 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5659 u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7359 u28 28) u92 92),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨Z581,Z5264,Z581,Z581⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5767,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z7651 u28 28) u92 92),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4655 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z807 u112 112),Z5407,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1788,(R (R Z6769 u28 28) u92 92),Z1788,Z1788⟩,Z2836⟩,⟨⟨(R u71 Z320 71),(R (R Z4885 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z5548,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z7060,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3069 u107 107)⟩,⟨⟨Z469,Z5017,Z469,Z469⟩,⟨(R u84 Z1221 84),(R Z5684 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u43 Z2210 43) u171 171),(R (R Z7448 u28 28) u92 92),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3472⟩,⟨⟨Z628,Z5301,Z628,Z628⟩,⟨(R u95 Z1588 95),Z5783,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2544 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4729,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z5443 u100 100),Z859,Z859⟩,⟨Z1871,(R (R Z6842 u28 28) u92 92),Z1871,Z1871⟩,Z2866⟩,⟨⟨(R u7 Z337 7),(R (R Z4930 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z5576,Z1076,Z1076⟩,⟨(R Z2052 u48 48),(R (R Z7136 u28 28) u92 92),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u95 Z3256 95)⟩,⟨⟨Z490,Z5044,Z490,Z490⟩,⟨(R u121 Z1271 121),(R Z5700 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z7512 u28 28) u92 92),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3545⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5325,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5829,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2632,(R (R Z7760 u28 28) u92 92),Z2632,Z2632⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4487 u48 48) u100 100) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z736 71),Z5368,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R (R Z5850 u48 48) u112 112),Z1706,Z1706⟩,(R u116 (R u84 Z2707 84) 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4819 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z915,Z5486,Z915,Z915⟩,⟨Z1925,Z6912,Z1925,Z1925⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z389 1),(R Z4967 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R (R Z5634 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z7267,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨Z551,Z5218,Z551,Z551⟩,⟨Z1361,Z5741,Z1361,Z1361⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7608,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4584,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z782 u48 48),Z5393,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1760 u100 100),Z5869,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z295,Z4857,Z295,Z295⟩,⟨(R u84 Z1002 84),(R Z5522 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u110 Z1965 110),(R (R Z6993 u28 28) u92 92),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z3029 57)⟩,⟨⟨Z446,(R Z5000 u100 100),Z446,Z446⟩,⟨Z1198,(R Z5664 u100 100),Z1198,Z1198⟩,⟨(R u110 Z2169 110),Z7407,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3425⟩,⟨⟨Z590,Z5272,Z590,Z590⟩,⟨(R u95 Z1484 95),(R (R Z5771 u48 48) u112 112),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2507,(R (R Z7690 u28 28) u92 92),Z2507,Z2507⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4665 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z811,Z5411,Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),Z6802,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2851⟩,⟨⟨(R u71 Z325 71),Z4889,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1053,Z5562,Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z7084,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z478,(R (R Z5029 u48 48) u112 112),Z478,Z478⟩,⟨(R u84 Z1225 84),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2244 43),Z7464,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3498⟩,⟨⟨Z646,Z5308,Z646,Z646⟩,⟨(R u95 Z1592 95),Z5787,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u121 Z2551 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4744 u48 48) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,(R Z5448 u100 100),Z882,Z882⟩,⟨Z1895,(R (R Z6847 u28 28) u92 92),Z1895,Z1895⟩,Z2875⟩,⟨⟨(R u7 Z341 7),Z4935,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z5583,Z1088,Z1088⟩,⟨Z2059,Z7164,Z2059,Z2059⟩,Z3318⟩,⟨⟨(R u43 Z497 43),Z5048,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R u121 Z1279 121),(R Z5705 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R (R Z7525 u28 28) u92 92),Z2310,Z2310⟩,Z3551⟩,⟨⟨Z683,Z5334,Z683,Z683⟩,⟨(R u95 Z1640 95),Z5834,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u116 Z2640 116),(R (R Z7767 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4342 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4508 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u95 (R u71 Z745 71) 95),Z5372,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1718,Z5854,Z1718,Z1718⟩,Z2731⟩,⟨⟨Z268,Z4836,Z268,Z268⟩,⟨(R Z940 u20 20),(R (R Z5491 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6940,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z415 65),Z4980,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5645,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2136,(R (R Z7297 u28 28) u92 92),Z2136,Z2136⟩,Z3384⟩,⟨⟨Z559,Z5233,Z559,Z559⟩,⟨(R u95 Z1379 95),Z5748,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z7633 u28 28) u92 92),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4643,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z787,(R (R Z5398 u48 48) u112 112),Z787,Z787⟩,⟨(R Z1764 u100 100),Z6727,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2825⟩,⟨⟨(R u7 Z302 7),Z4865,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5529 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1981 7),(R (R Z6997 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z454,Z5007,Z454,Z454⟩,⟨(R Z1205 u20 20),(R Z5668 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u110 Z2180 110),(R (R Z7424 u28 28) u92 92),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3443⟩,⟨⟨(R Z597 u92 92),(R (R Z5285 u48 48) u112 112),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5775,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R (R Z7694 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4670 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z843 65),Z5416,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6825,Z1822,Z1822⟩,Z2855⟩,⟨⟨(R u71 Z329 71),Z4896,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,(R (R Z5567 u48 48) u112 112),Z1062,Z1062⟩,⟨(R u71 Z2021 71),Z7110,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3211⟩,⟨⟨Z482,(R (R Z5036 u48 48) u112 112),Z482,Z482⟩,⟨(R u57 Z1239 57),(R (R (R Z5692 u48 48) u100 100) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2251 43),Z7475,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3505⟩,⟨⟨Z651,Z5316,Z651,Z651⟩,⟨(R u95 Z1598 95),(R (R Z5819 u48 48) u112 112),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7750 u28 28) u92 92),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4203⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4750,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z891 84),(R Z5452 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1903,Z6860,Z1903,Z1903⟩,Z2888⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R (R (R Z5591 u48 48) u100 100) u112 112),Z1105,Z1105⟩,⟨(R Z2079 u100 100),Z7199,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3325⟩,⟨⟨Z514,Z5053,Z514,Z514⟩,⟨Z1296,Z5712,Z1296,Z1296⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7530 u28 28) u92 92),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3639⟩,⟨⟨(R u110 Z691 110),Z5350,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1666 1),(R (R Z5838 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z7808,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),(R Z5357 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5843 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2694 116),Z7824,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5466 u48 48) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1914,Z6874,Z1914,Z1914⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z366 71),Z4951,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5611,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z7249 u28 28) u92 92),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3353⟩,⟨⟨(R Z543 u107 107),Z5202,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1322,Z5730,Z1322,Z1322⟩,⟨(R u110 Z2330 110),(R (R Z7589 u28 28) u92 92),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,Z5378,Z758,Z758⟩,⟨Z1734,Z5859,Z1734,Z1734⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z287,(R Z4844 u100 100),Z287,Z287⟩,⟨(R u84 Z950 84),Z5500,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u110 Z1952 110),(R (R Z6972 u28 28) u92 92),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z427 65),(R Z4991 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z5656 u48 48) u100 100) u112 112),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7356 u28 28) u92 92),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3412⟩,⟨⟨Z576,(R Z5256 u100 100),Z576,Z576⟩,⟨(R Z1391 u92 92),Z5764,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2441,(R (R Z7647 u28 28) u92 92),Z2441,Z2441⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4652 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z801,Z5403,Z801,Z801⟩,⟨(R u43 Z1773 43),Z6757,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2831⟩,⟨⟨(R u7 Z317 7),Z4881,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z5540,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R (R Z7043 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z462,(R (R Z5014 u48 48) u112 112),Z462,Z462⟩,⟨(R u84 Z1213 84),(R Z5681 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2204 43),(R (R Z7445 u28 28) u92 92),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3469⟩,⟨⟨Z620,(R (R Z5296 u48 48) u112 112),Z620,Z620⟩,⟨(R u95 Z1584 95),Z5780,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u121 Z2538 121),Z7713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4023 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4692,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z5429,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z6835,Z1831,Z1831⟩,Z2863⟩,⟨⟨Z334,(R Z4925 u100 100),Z334,Z334⟩,⟨Z1073,Z5572,Z1073,Z1073⟩,⟨Z2036,(R (R Z7132 u28 28) u92 92),Z2036,Z2036⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z487,(R (R Z5041 u48 48) u112 112),Z487,Z487⟩,⟨(R u121 Z1265 121),(R Z5697 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R Z7491 u28 28) u92 92),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3522⟩,⟨⟨Z663,Z5322,Z663,Z663⟩,⟨(R u95 Z1604 95),Z5825,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u116 Z2602 116),(R (R Z7756 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4474 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z5363,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R Z5847 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7843,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4797,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z905 84),Z5470,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1922,(R (R Z6891 u28 28) u92 92),Z1922,Z1922⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z370 71),Z4960,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5630,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R (R Z7253 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3372⟩,⟨⟨Z547,(R (R Z5215 u48 48) u112 112),Z547,Z547⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5737 u48 48) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2339,(R (R Z7593 u28 28) u92 92),Z2339,Z2339⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4564 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z779,(R (R Z5390 u48 48) u112 112),Z779,Z779⟩,⟨Z1757,Z5864,Z1757,Z1757⟩,Z2761⟩,⟨⟨Z292,Z4849,Z292,Z292⟩,⟨(R u84 Z997 84),(R Z5509 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u110 Z1959 110),(R (R Z6982 u28 28) u92 92),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,(R Z4997 u100 100),Z436,Z436⟩,⟨Z1184,(R Z5660 u100 100),Z1184,Z1184⟩,⟨(R u110 Z2163 110),Z7389,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3418⟩,⟨⟨Z583,Z5266,Z583,Z583⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R Z5768 u48 48) u112 112),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2451 u112 112),Z7663,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4659 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z808 u112 112),Z5408,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6783 u28 28) u92 92),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2840⟩,⟨⟨(R u71 Z321 71),(R (R Z4886 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,Z5549,Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R (R Z7072 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071⟩,⟨⟨Z470,Z5018,Z470,Z470⟩,⟨Z1222,(R Z5685 u100 100),Z1222,Z1222⟩,⟨(R (R u43 Z2212 43) u171 171),(R (R Z7449 u28 28) u92 92),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,Z3475⟩,⟨⟨Z631,Z5303,Z631,Z631⟩,⟨(R u95 Z1589 95),Z5784,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u121 Z2547 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4072⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4734,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z5444 u100 100),Z864,Z864⟩,⟨Z1879,(R (R Z6843 u28 28) u92 92),Z1879,Z1879⟩,Z2872⟩,⟨⟨(R u7 Z338 7),Z4931,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,Z5578,Z1077,Z1077⟩,⟨Z2053,Z7145,Z2053,Z2053⟩,(R u95 Z3257 95)⟩,⟨⟨Z491,Z5045,Z491,Z491⟩,⟨(R u121 Z1274 121),(R Z5701 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),Z7518,(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,Z3546⟩,⟨⟨Z679,(R Z5328 u100 100),Z679,Z679⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5830,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z7762 u28 28) u92 92),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u95 (R u71 Z739 71) 95),Z5369,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1712,(R (R Z5851 u48 48) u112 112),Z1712,Z1712⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨Z247,Z4823,Z247,Z247⟩,⟨Z917,(R (R Z5488 u48 48) u112 112),Z917,Z917⟩,⟨Z1928,Z6920,Z1928,Z1928⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z392 1),Z4975,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z5636 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z7275,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨Z553,Z5219,Z553,Z553⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z5743,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7614,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3670⟩⟩,⟨⟨⟨Z35,(R (R Z4622 u48 48) u112 112),Z35,Z35⟩,⟨(R Z783 u48 48),Z5394,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1761 u100 100),Z5871,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z296,(R (R Z4861 u48 48) u112 112),Z296,Z296⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5524 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u110 Z1968 110),(R (R Z6994 u28 28) u92 92),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨Z450,(R Z5001 u100 100),Z450,Z450⟩,⟨Z1202,(R (R (R Z5665 u48 48) u100 100) u112 112),Z1202,Z1202⟩,⟨(R u110 Z2173 110),(R (R Z7413 u28 28) u92 92),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3427⟩,⟨⟨(R Z593 u92 92),Z5273,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u95 Z1485 95),(R (R Z5772 u48 48) u112 112),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u57 Z2509 57),(R (R Z7691 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4666 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z5413,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R (R Z6808 u28 28) u92 92),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2852⟩,⟨⟨(R u71 Z326 71),Z4891,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1054,Z5563,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R (R Z7097 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z479,Z5032,Z479,Z479⟩,⟨(R u84 Z1226 84),(R (R (R Z5689 u48 48) u100 100) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2245 43),Z7468,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3500⟩,⟨⟨Z647,Z5310,Z647,Z647⟩,⟨(R u95 Z1594 95),Z5788,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2556,(R (R Z7747 u28 28) u92 92),Z2556,Z2556⟩,Z4113⟩⟩,⟨⟨⟨Z163,Z4746,Z163,Z163⟩,⟨Z884,(R Z5449 u100 100),Z884,Z884⟩,⟨Z1897,Z6856,Z1897,Z1897⟩,Z2876⟩,⟨⟨(R u7 Z342 7),(R Z4940 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5584,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2072,(R (R Z7178 u28 28) u92 92),Z2072,Z2072⟩,Z3319⟩,⟨⟨Z499,Z5049,Z499,Z499⟩,⟨(R u121 Z1280 121),(R Z5706 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7526 u28 28) u92 92),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨(R u110 Z685 110),Z5336,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5835,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2642 116),Z7797,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4344 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4510 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z5374,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5855,Z1723,Z1723⟩,Z2735⟩,⟨⟨Z269,(R Z4838 u100 100),Z269,Z269⟩,⟨(R Z942 u20 20),(R (R Z5492 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6942,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),Z4986,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5648,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,(R (R Z7322 u28 28) u92 92),Z2140,Z2140⟩,Z3385⟩,⟨⟨Z561,Z5245,Z561,Z561⟩,⟨Z1381,Z5749,Z1381,Z1381⟩,⟨(R (R u110 Z2396 110) u112 112),Z7639,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z790,(R (R Z5399 u48 48) u112 112),Z790,Z790⟩,⟨Z1765,(R (R Z6738 u28 28) u92 92),Z1765,Z1765⟩,Z2826⟩,⟨⟨(R u7 Z304 7),Z4866,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5530 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1984 7),(R (R Z6998 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨Z456,Z5008,Z456,Z456⟩,⟨(R Z1207 u20 20),(R Z5669 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2186 u122 122),Z7427,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3445⟩,⟨⟨(R Z598 u92 92),Z5290,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u95 Z1580 95),Z5776,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u57 Z2521 57),(R (R Z7696 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4672 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z845 65),Z5417,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R (R Z6829 u28 28) u92 92),Z1823,Z1823⟩,Z2856⟩,⟨⟨(R u71 Z330 71),Z4897,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,(R (R Z5568 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u71 Z2022 71),Z7120,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3228⟩,⟨⟨Z483,(R (R Z5037 u48 48) u112 112),Z483,Z483⟩,⟨(R u57 Z1242 57),(R Z5693 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2252 43),Z7476,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3506⟩,⟨⟨Z652,Z5317,Z652,Z652⟩,⟨(R u95 Z1600 95),(R (R Z5820 u48 48) u112 112),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7751 u28 28) u92 92),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4204⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4772 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z892 84),(R Z5453 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1905,Z6864,Z1905,Z1905⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),Z4947,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R Z5592 u100 100),Z1108,Z1108⟩,⟨(R Z2080 u112 112),(R (R Z7205 u28 28) u92 92),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3326⟩,⟨⟨Z522,Z5054,Z522,Z522⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5713,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2322 110),Z7548,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3641⟩,⟨⟨(R u110 Z693 110),(R Z5352 u100 100),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1668 1),(R (R Z5839 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2647 116),Z7809,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4456,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z710 7),(R Z5358 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5844 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7826,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z902 84),Z5467,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,Z6875,Z1919,Z1919⟩,Z2914⟩,⟨⟨(R u71 Z367 71),(R Z4954 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5612,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z7250 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨(R Z544 u107 107),Z5204,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5732 u48 48) u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2332,(R (R Z7590 u28 28) u92 92),Z2332,Z2332⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4561 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z761,Z5379,Z761,Z761⟩,⟨Z1735,Z5860,Z1735,Z1735⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨Z288,(R Z4845 u100 100),Z288,Z288⟩,⟨(R u84 Z952 84),Z5504,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,Z6974,Z1954,Z1954⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z428 65),(R Z4994 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5657 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z7357 u28 28) u92 92),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3413⟩,⟨⟨Z577,(R Z5257 u100 100),Z577,Z577⟩,⟨Z1447,Z5765,Z1447,Z1447⟩,⟨(R (R Z2448 u107 107) u112 112),(R (R Z7648 u28 28) u92 92),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4653 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z805,Z5404,Z805,Z805⟩,⟨(R u43 Z1779 43),Z6760,(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z2832⟩,⟨⟨(R u71 Z318 71),(R (R Z4883 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1038,(R (R Z5544 u48 48) u112 112),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z7045,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3057 121)⟩,⟨⟨Z464,Z5015,Z464,Z464⟩,⟨(R u84 Z1219 84),(R Z5682 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2207 43),(R (R Z7446 u28 28) u92 92),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3470⟩,⟨⟨Z621,(R (R Z5297 u48 48) u112 112),Z621,Z621⟩,⟨(R u95 Z1585 95),Z5781,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u121 Z2541 121),Z7714,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4704,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5436 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R (R Z6840 u28 28) u92 92),Z1833,Z1833⟩,Z2864⟩,⟨⟨(R u7 Z335 7),Z4926,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1074,Z5574,Z1074,Z1074⟩,⟨Z2042,(R (R Z7133 u28 28) u92 92),Z2042,Z2042⟩,Z3254⟩,⟨⟨Z488,Z5042,Z488,Z488⟩,⟨(R u121 Z1268 121),(R Z5698 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R Z7502 u28 28) u92 92),(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩,Z3524⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5323,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1605 95),Z5826,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7758 u28 28) u92 92),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4265 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4485 u48 48) u100 100) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),(R (R Z5366 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z5848 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2703 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4798,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z908,Z5471,Z908,Z908⟩,⟨Z1923,(R (R Z6907 u28 28) u92 92),Z1923,Z1923⟩,(R u57 Z2940 57)⟩,⟨⟨Z386,Z4963,Z386,Z386⟩,⟨(R u7 Z1135 7),(R (R Z5632 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R (R Z7254 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨Z548,Z5216,Z548,Z548⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5738,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),(R (R Z7594 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z780 u48 48),Z5391,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1758,Z5866,Z1758,Z1758⟩,Z2764⟩,⟨⟨Z293,Z4851,Z293,Z293⟩,⟨(R u84 Z999 84),Z5519,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u110 Z1961 110),Z6987,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨Z440,(R Z4998 u100 100),Z440,Z440⟩,⟨Z1191,(R Z5661 u100 100),Z1191,Z1191⟩,⟨Z2164,Z7392,Z2164,Z2164⟩,Z3420⟩,⟨⟨Z585,Z5267,Z585,Z585⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R Z5769 u48 48) u112 112),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7682,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4660 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z809 u112 112),Z5409,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R Z1814 u100 100),(R (R Z6796 u28 28) u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2848⟩,⟨⟨(R u71 Z322 71),(R (R Z4887 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,Z5550,Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z7078,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z472,Z5019,Z472,Z472⟩,⟨Z1223,(R Z5686 u100 100),Z1223,Z1223⟩,⟨(R (R u43 Z2213 43) u171 171),(R (R Z7450 u28 28) u92 92),(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩,Z3489⟩,⟨⟨Z632,Z5304,Z632,Z632⟩,⟨(R u95 Z1590 95),Z5785,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u121 Z2548 121),(R (R Z7743 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,(R Z5446 u100 100),Z869,Z869⟩,⟨Z1893,(R (R Z6844 u28 28) u92 92),Z1893,Z1893⟩,Z2873⟩,⟨⟨(R u7 Z339 7),Z4932,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5579,Z1079,Z1079⟩,⟨(R Z2054 u48 48),Z7146,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z492,Z5046,Z492,Z492⟩,⟨(R u121 Z1276 121),(R Z5703 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u100 100) u112 112),(R (R Z7523 u28 28) u92 92),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3547⟩,⟨⟨Z680,Z5330,Z680,Z680⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5831,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7763 u28 28) u92 92),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4490 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z740 71),Z5370,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1714,(R (R Z5852 u48 48) u112 112),Z1714,Z1714⟩,(R u116 (R Z2713 u100 100) 116)⟩,⟨⟨Z265,Z4824,Z265,Z265⟩,⟨Z932,(R (R Z5489 u48 48) u112 112),Z932,Z932⟩,⟨Z1931,(R (R Z6922 u28 28) u92 92),Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z396 1),Z4977,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R (R Z5637 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z7283,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨Z555,Z5220,Z555,Z555⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5745,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7624,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4623 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z784 u48 48),Z5395,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R Z1762 u100 100),Z5872,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z297,Z4863,Z297,Z297⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5525 u48 48) u100 100) u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1973 u118 118),(R (R Z6995 u28 28) u92 92),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3031 57)⟩,⟨⟨Z452,(R (R Z5005 u48 48) u112 112),Z452,Z452⟩,⟨(R Z1203 u20 20),(R Z5666 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u110 Z2175 110),Z7416,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3428⟩,⟨⟨(R Z595 u92 92),Z5275,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u95 Z1487 95),(R (R Z5773 u48 48) u112 112),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u57 Z2512 57),(R (R Z7692 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4667 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z5414,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6814,Z1819,Z1819⟩,Z2853⟩,⟨⟨(R u71 Z327 71),Z4892,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,Z5564,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z7099,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z3105 116)⟩,⟨⟨Z480,Z5033,Z480,Z480⟩,⟨Z1232,(R (R (R Z5690 u48 48) u100 100) u112 112),Z1232,Z1232⟩,⟨(R u43 Z2246 43),Z7471,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3501⟩,⟨⟨Z649,Z5312,Z649,Z649⟩,⟨(R u95 Z1595 95),(R (R Z5817 u48 48) u112 112),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2560,(R (R Z7748 u28 28) u92 92),Z2560,Z2560⟩,Z4115⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4748,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z885 u20 20),(R Z5450 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1900,Z6858,Z1900,Z1900⟩,Z2877⟩,⟨⟨(R u7 Z343 7),Z4941,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5585,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2077 u100 100) u112 112),(R (R Z7192 u28 28) u92 92),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3321⟩,⟨⟨(R u43 Z503 43),Z5050,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1282,(R Z5707 u100 100),Z1282,Z1282⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7527 u28 28) u92 92),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨(R u110 Z687 110),Z5338,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1659,Z5836,Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z7798,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4527 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u95 (R u71 Z748 71) 95),(R (R Z5375 u48 48) u112 112),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1724,Z5856,Z1724,Z1724⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z270,(R Z4839 u100 100),Z270,Z270⟩,⟨Z943,(R (R Z5493 u48 48) u112 112),Z943,Z943⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6949 u28 28) u92 92),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),Z4988,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5652,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R (R Z7333 u28 28) u92 92),Z2145,Z2145⟩,Z3386⟩,⟨⟨Z564,(R Z5250 u100 100),Z564,Z564⟩,⟨(R u95 Z1384 95),Z5750,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2401,(R (R Z7644 u28 28) u92 92),Z2401,Z2401⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4649 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,(R (R Z5400 u48 48) u112 112),Z795,Z795⟩,⟨(R u43 Z1767 43),Z6740,(R u43 Z1767 43),(R u43 Z1767 43)⟩,Z2827⟩,⟨⟨(R u7 Z305 7),Z4867,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5531 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z7000 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z459,Z5009,Z459,Z459⟩,⟨(R Z1208 u20 20),(R Z5670 u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2194 43),Z7430,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3446⟩,⟨⟨Z599,(R (R Z5292 u48 48) u112 112),Z599,Z599⟩,⟨(R u95 Z1581 95),Z5777,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u57 Z2524 57),Z7705,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3973⟩⟩,⟨⟨⟨Z88,Z4674,Z88,Z88⟩,⟨(R u65 Z847 65),(R (R Z5424 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z6831,Z1825,Z1825⟩,Z2859⟩,⟨⟨(R u71 Z331 71),Z4899,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,(R (R Z5569 u48 48) u112 112),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R (R Z7129 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z484,(R (R Z5038 u48 48) u112 112),Z484,Z484⟩,⟨(R u57 Z1244 57),(R Z5694 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2256,Z7478,Z2256,Z2256⟩,Z3517⟩,⟨⟨Z653,Z5319,Z653,Z653⟩,⟨(R u95 Z1601 95),(R (R Z5821 u48 48) u112 112),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7753 u28 28) u92 92),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4773,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z894 84),(R (R Z5457 u48 48) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1908,Z6865,Z1908,Z1908⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z363 71),Z4948,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R Z5596 u100 100),Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z7217 u28 28) u92 92),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3328⟩,⟨⟨Z525,Z5055,Z525,Z525⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5714,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2323 110),Z7557,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3642⟩,⟨⟨(R u110 Z696 110),(R Z5353 u100 100),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u1 Z1672 1),(R (R Z5840 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),Z7814,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34450 ok34450)
