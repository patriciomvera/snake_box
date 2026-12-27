import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33107 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309929) (lf 122056126218266) (lf 155653)) (node (lf 15235063971) (lf 1035951068926492768) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 954863182198292534) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 16442900502) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 900814492534374444) (lf 111062486171696) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 9150449835259330035736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 109958276907066) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040730801) (lf 7305631303900850290696) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013756563) (lf 981884783385329718) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 94565114003500) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 1026926275271098432) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973728446) (lf 104463000387596) (lf 15973728446) (lf 15973728446))) (node (node (lf 101715631349897) (lf 954873081494143048) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 819754095341912116) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 1008922871877861460) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 8191048005539336503318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3539321) (lf 882793494874718240) (lf 1204363)) (node (lf 12148056227) (lf 126450951569419) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 8412616117599299239990) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1103512761730449446) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 1035922481624170540) (lf 13960151120) (lf 918813498284261508)) (node (lf 3020201997) (lf 8412670144302153367576) (lf 3020201997) (lf 3020201997)) (node (lf 113813212455107) (lf 1008923970718318650) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 114358336749576) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 105562176487482) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 8412616112101741101100) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 9150539933640156676168) (lf 14027399313) (lf 14027399313)) (node (lf 3293449) (lf 6272568606372032331796) (lf 3293449) (lf 3293449))) (node (node (lf 119857170497674) (lf 954875280248963148) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565801316524) (lf 7896071253637961613364) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305051) (lf 9150611998930776129622) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 107762206408726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 83572212318232) (lf 122056797306916) (lf 9463472261)) (node (lf 1368103) (lf 8412490000317058220056) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9150539923744552026166) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 1103496271069052996) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1140957193) (lf 918833289090400308) (lf 8191264204709729747014) (lf 1140957193)) (node (lf 3288719403) (lf 8486529178191163850776) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 7527172407557188288576) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 136347495383047) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 8486457131592242069548) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1035937872572366920) (lf 14430134467) (lf 14430134467)) (node (lf 3326231) (lf 7010483405318030360596) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1035944471588290644) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 8043699249423435006004) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913148743045081579550) (lf 1117015860944126048) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244369) (lf 6493974574551758274586) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 1026904287253135384) (lf 96768432144426) (lf 1122439)) (node (lf 11879620745) (lf 7822239225953552613400) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 9150611981338590085174) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 76974940848136) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940553) (lf 1116991672695062580) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 7084369473998944649260) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 8412670166292385923136) (lf 5302214727) (lf 5302214727)) (node (lf 25233924200) (lf 7231862344203410636812) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143619768341) (lf 1008911878707740736) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 8486529189186280128556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 8486511192379956658252) (lf 1761367) (lf 1761367)) (node (lf 3195173) (lf 104463537258516) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454617) (lf 1117010364392734806) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305118368) (lf 8265123228703135580212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025212113) (lf 1103512759717183496) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539291) (lf 7453250302382673575962) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 738678306798600224) (lf 286731)) (node (lf 12013887651) (lf 1117015860944044043) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1035927976698921014) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 1103475378200330276) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 614411) (lf 918828891043889196) (lf 12752191550) (lf 614411)) (node (lf 783720904639398026) (lf 8043681219631762702360) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936859236700815496) (lf 981896874993221690) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 91268592222216) (lf 15973613744) (lf 15973613744))) (node (node (lf 3556941843) (lf 1026920777309929479) (lf 3556941843) (lf 3556941843)) (node (lf 1466419) (lf 7822284272944942678060) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 7822338331533634011208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227907) (lf 7453376395475658784780) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 1008916276754251848) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 918833285130829876) (lf 16711688377) (lf 16711688377)) (node (lf 1558295504352788506) (lf 9150611997831264501844) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 720658410730946582) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3383707) (lf 111061412429856) (lf 1597587)) (node (lf 125906229436579) (lf 1117019160754192486) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 7822338321638029361206) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 16443113520) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 130854232637544) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 8043744270026546003992) (lf 103915460059301) (lf 103915460059301)) (node (lf 927853687049044106) (lf 1008926169741606970) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 8781650052977196253192) (lf 1859763) (lf 1859763))) (node (node (lf 954846693886673028) (lf 112155286781959) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328347742228) (lf 7822338316140471222316) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839167571) (lf 9150548940839411433544) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 675621314945531924) (lf 3244301) (lf 3244301))) (node (node (lf 2214764557) (lf 1026932871938015239) (lf 2214764557) (lf 2214764557)) (node (lf 35738356244511) (lf 8486367063997741006900) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 8412724223781565628506) (lf 15101305037) (lf 15101305037)) (node (lf 3506497) (lf 891795196571336726) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 918817896196046872) (lf 12349390886) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 810731499703140376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497987) (lf 8486466144289054965814) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108016365720617126) (lf 16443293766) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2214731785) (lf 981883683873701940) (lf 122059079008326) (lf 2214731785)) (node (lf 4228243499) (lf 1116976278525526040) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 900825485704495168) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130775) (lf 6272586616372495335436) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 900825487650652224) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 8265105209906579554348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 954875278302806092) (lf 1744981) (lf 1744981)) (node (lf 3522841) (lf 720657311219318804) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 1117009264881107028) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 9150503893848021368884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321423) (lf 1117019159479009382) (lf 15101321423) (lf 15101321423)) (node (lf 3424597) (lf 7453205266386399789082) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 1116976279532273688) (lf 101166479114282) (lf 1122313)) (node (lf 101166882275492) (lf 9150404799263056248856) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 900825483422728250) (lf 44535120453641) (lf 44535120453641)) (node (lf 827469) (lf 6124985639985762959368) (lf 827469) (lf 827469))) (node (node (lf 1543675923) (lf 100059450884107) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 7896026213243641315372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 8043744292016778559552) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 91268860657676) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1261025489527685140) (lf 1026926277485690944) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653868811560468630) (lf 9150620983040286703660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 1026932872340865100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211559) (lf 108861583835156) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531864) (lf 1008926172627337306) (lf 123158188531864) (lf 123158188531864)) (node (lf 1597507) (lf 9150566944242804670516) (lf 1597507) (lf 1597507)) (node (lf 123709958095056) (lf 1103489670241091596) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342687) (lf 855785094605422618) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 792721502327144480) (lf 1106053)) (node (lf 55528894275619) (lf 1035953265466703883) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 7822284278442500816950) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 16443015204) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 954857688331354156) (lf 107764488405060) (lf 1663115)) (node (lf 1417261) (lf 9150485864056349065240) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 112157300195386) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 936849886690279432) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 1035927978913873974) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 8412580083304722071596) (lf 3557187603) (lf 3557187603)) (node (lf 14027448521) (lf 8412634141893413404744) (lf 14027448521) (lf 14027448521)) (node (lf 3449251) (lf 909804097522712588) (lf 3449251) (lf 3449251))) (node (node (lf 3959676955) (lf 1035937874518523976) (lf 3959676955) (lf 3959676955)) (node (lf 34638576050203) (lf 1008905279020417076) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 8412697199984778100822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 747680008495218710) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 126452897726475) (lf 10738270240) (lf 1409359877)) (node (lf 12148056197) (lf 6715389545532692463640) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 918834386655871030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 134704134553680) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 819754097556504628) (lf 122058542137406) (lf 1695889)) (node (lf 103915728511117) (lf 8265123213309972791320) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1026943867054456890) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 828743704692031500) (lf 2007269) (lf 2007269))) (node (node (lf 954862087250813060) (lf 123154631229498) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447573) (lf 8412634126500250615852) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 9150566955237920948296) (lf 5839151123) (lf 5839151123)) (node (lf 3260687) (lf 828747003763834900) (lf 3260687) (lf 3260687))) (node (node (lf 156132396138508) (lf 112159515033676) (lf 156132396138508) (lf 156132396138508)) (node (lf 11732417495893667069982) (lf 7822320306140008218676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034775) (lf 8486529214475047567450) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 909809595080851478) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 981868287690473479) (lf 107763280150566) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8043591147639215128600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 8412697182392592056374) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 16443375696) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 1026919680147488820) (lf 936859780147445834) (lf 5436088337)) (node (lf 11879702695) (lf 7527082324569524437036) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 8043699256020504772672) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023607) (lf 7453178237092054122508) (lf 2023607) (lf 2023607))) (node (node (lf 118209782161559) (lf 918839886428602432) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8265123224305089069100) (lf 101717107957911) (lf 101717107957911)) (node (lf 186922681532436) (lf 8486466156383682871372) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293467) (lf 91269397528596) (lf 3293467) (lf 3293467))) (node (node (lf 6509830169) (lf 981902375839809622) (lf 6509830169) (lf 6509830169)) (node (lf 106115691421857) (lf 8486457135990288580660) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926708973774) (lf 1103475376321282056) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424599) (lf 7305649328194964455450) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 810742500255236140) (lf 111062083518506) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 1008889885857628184) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259970569) (lf 1026926274868150330) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833839) (lf 666607518621007880) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 900819990092513334) (lf 5570224147) (lf 5570224147)) (node (lf 1450159) (lf 9150404810258172526636) (lf 1450159) (lf 1450159)) (node (lf 16040730831) (lf 9150548936441364922432) (lf 16040730831) (lf 16040730831)) (node (lf 16376365244) (lf 93467883945996) (lf 16376365244) (lf 16376365244))) (node (node (lf 84122774184073) (lf 105562445267008) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297269) (lf 7379517383576880857140) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 963886875604074580) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244331) (lf 122055723565076) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 1035947770391609434) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 9150593965840568942644) (lf 6644359235) (lf 6644359235)) (node (lf 123709823778976) (lf 134699570495500) (lf 123709823778976) (lf 123709823778976)) (node (lf 3490145) (lf 101165405372442) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 909828290536620064) (lf 1597573)) (node (lf 10773348927599370608674) (lf 125353654567012) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747289283) (lf 864791191127326774) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788370116) (lf 1103492970520854566) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112709673787525) (lf 1026915279751708679) (lf 108864000032838) (lf 112709673787525)) (node (lf 24741897609229) (lf 8486421091800106762264) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 1026937269984591930) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 107761266884616) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 100062672109579) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 7822320301741961707564) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 8265096218100487585864) (lf 15101206733) (lf 15101206733)) (node (lf 3178761) (lf 130851279847436) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 109958276907019) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1116991671687921716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867162) (lf 1008923971389489238) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522875) (lf 12349259798) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 810731505138958360) (lf 792723701350400036) (lf 2483134469)) (node (lf 125906229502117) (lf 7527046284777389129752) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 1103490773108179006) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695879) (lf 864790093561856052) (lf 122058944790596) (lf 1695879)) (node (lf 846773498580123788) (lf 8412724187497681911832) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 42336231399437) (lf 125351439925306) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 126450682773515) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 7896161321232462676012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 9150593976835685220424) (lf 14698586323) (lf 14698586323)) (node (lf 3211543) (lf 84672327663636) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 1008922871206674439) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 8486403092794760036404) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001951) (lf 1117012562409242714) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457353) (lf 999881587628425238) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 1008889888475185176) (lf 909818391173873702) (lf 73735)) (node (lf 12416589991) (lf 810731502924365848) (lf 12416589991) (lf 12416589991)) (node (lf 8486466154191170060422) (lf 1008906379203444790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181459499) (lf 134706147213416) (lf 7181459499) (lf 7181459499))) (node (node (lf 11879456909) (lf 1035926877187244043) (lf 13959495760) (lf 11879456909)) (node (lf 12819226795) (lf 8412526040109193527340) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 9150503900445091135552) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 954868683447631936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 8412724198492798189612) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364884) (lf 8412697194487219961932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3490077) (lf 7010555462912068419604) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293649) (lf 1035945568885194763) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 8265105214304626065460) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556818464) (lf 1103492968507588616) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391835) (lf 6494019610548032061466) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268844169) (lf 94567328596012) (lf 12349472816) (lf 10268844169)) (node (lf 58827831877675) (lf 7822284261949826400280) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101532530700077023240) (lf 918844280247222330) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1958095) (lf 7453178234893030866952) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 954863185621057590) (lf 14161191059) (lf 14161191059)) (node (lf 1450157) (lf 981879282807029804) (lf 1450157) (lf 1450157)) (node (lf 14966972615) (lf 8412724209487914467392) (lf 14966972615) (lf 14966972615)) (node (lf 16040845503) (lf 855785093665898508) (lf 16040845503) (lf 16040845503))) (node (node (lf 101715094462601) (lf 918844284206678088) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 8043600170231632674868) (lf 16711622839) (lf 16711622839)) (node (lf 1108003719927611542) (lf 8486484175180238897236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260721) (lf 7010456384819777716246) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 1117012563684425818) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1035926877456089140) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 134702523645972) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 7453376403172240179226) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 10335617050) (lf 286725)) (node (lf 11476983971) (lf 123154362876000) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 963870381587251254) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 16442982432) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 900814488306286603) (lf 122057602613296) (lf 106507)) (node (lf 90068884532267570048622602) (lf 7527172385566955733016) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 1117002666804314170) (lf 114912455598217) (lf 114912455598217)) (node (lf 1949904) (lf 87970057289736) (lf 1949904) (lf 1949904))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 1581233) (lf 1116987273641410604) (lf 1581233) (lf 1581233)) (node (lf 53331750412361) (lf 9150611986836148224064) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 8191210129628363997196) (lf 3162371) (lf 3162371))) (node (node (lf 6789122479188201341064) (lf 963880280480464968) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 9150404814656219037748) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 9150593983432754987092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424565) (lf 693636812966674454) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7674737335355692335136) (lf 1335435)) (node (lf 15369281699) (lf 126453166194790) (lf 15369281699) (lf 15369281699)) (node (lf 125908377215173) (lf 8486403093894271664182) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482311) (lf 1103478677137915946) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7527046280383705464964) (lf 94567328989228) (lf 114361558171728) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 8486457120597125791768) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 1026938369496236090) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 122054918258696) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 105557411708939) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856932) (lf 8486403088396713525292) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101206673) (lf 8043744296414825070664) (lf 15101206673) (lf 15101206673)) (node (lf 3326217) (lf 7010438369321756573716) (lf 3326217) (lf 3326217))) (node (node (lf 2214813717) (lf 963882476215304203) (lf 2214813717) (lf 2214813717)) (node (lf 1564735) (lf 8043645206227906461748) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1035945569153761366) (lf 14832853205) (lf 14832853205)) (node (lf 3375425) (lf 7453376400973216923670) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 864774700399067160) (lf 11006705700) (lf 10000343173)) (node (lf 56628540137507) (lf 8486276976612030644248) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 8043744286519220420662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 16443277380) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731789) (lf 954862086109429812) (lf 909835983359918150) (lf 2214731789)) (node (lf 3288719399) (lf 1026904285038542872) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 7822320312737077985344) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 82472767504396) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 136348502523962) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 954857686116761644) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134419) (lf 1117002666804592712) (lf 14430134419) (lf 14430134419)) (node (lf 3408153) (lf 7305631310497920057364) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 1035944469373550603) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 8265060178308352278580) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195735) (lf 1035953265735155812) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342673) (lf 828750302701420570) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 1035911486239457304) (lf 792726999885283370) (lf 1237127)) (node (lf 12416491657) (lf 8264961083723387158552) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 1035927976967716918) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 5534689829625983565832) (lf 876645) (lf 876645))) (node (node (lf 11879587985) (lf 1116991671687872523) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 7379517379178834346028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 8486457142587358347328) (lf 6375989323) (lf 6375989323)) (node (lf 16712122612) (lf 90169349013516) (lf 16712122612) (lf 16712122612))) (node (node (lf 13745439023113) (lf 1008911878976176192) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1026915280154820652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 1008918473831350348) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227941) (lf 7453367392674450538516) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454609) (lf 1117010363385823243) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 8412697181293080428596) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025212065) (lf 1103472078054785036) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244383) (lf 93468823470106) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 828753601639006240) (lf 286739)) (node (lf 15235113123) (lf 1117015862219309152) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 100062672142390) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806341) (lf 1103478676735262756) (lf 6778806341) (lf 6778806341))) (node (node (lf 1155211) (lf 918828887084204043) (lf 999903583229689918) (lf 1155211)) (node (lf 95669055742090) (lf 8265042148516679974936) (lf 95669055742090) (lf 95669055742090)) (node (lf 110514207752328) (lf 1008918473160097850) (lf 110514207752328) (lf 110514207752328)) (node (lf 1704112) (lf 96766150443016) (lf 1704112) (lf 1704112))) (node (node (lf 5704425491) (lf 1026920779659116598) (lf 5704425491) (lf 5704425491)) (node (lf 3691421747) (lf 7896071249239915102252) (lf 3691421747) (lf 3691421747)) (node (lf 12396576851988690042896) (lf 7896125307828606435400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3252619) (lf 108861046964236) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278472) (lf 1008916277022687304) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136902151184537) (lf 954862082686664756) (lf 136902151184537) (lf 136902151184537)) (node (lf 12765570287405265141786) (lf 1035944469642133588) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 90170020102166) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 83571943604235) (lf 909815092638990368) (lf 1597603)) (node (lf 12148121765) (lf 136347495776267) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 7896125297933001785398) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 134703329247300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 819754091852234759) (lf 107764890763326) (lf 1187979)) (node (lf 103915460059277) (lf 8412679151501408124952) (lf 103915460059277) (lf 103915460059277)) (node (lf 981897982156300426) (lf 1026940568519524410) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250813074) (lf 112155286781963) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740197) (lf 7896125292435443646508) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 8412697192288196706376) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 6051225691885624573972) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888104259596) (lf 1026932871938015243) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 35738356211759) (lf 864790091615698996) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 8486511200076538052698) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 8781541974282720559126) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 954846692946640920) (lf 999900283486847014) (lf 11074117765)) (node (lf 12282290339) (lf 7084360455804573614104) (lf 12282290339) (lf 12282290339)) (node (lf 118211393167559) (lf 963870382929657910) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 1103503967784779846) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 981883684142137396) (lf 13288407110) (lf 3288473609)) (node (lf 4228243495) (lf 6715425585324827770924) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301325) (lf 9150485886046581620800) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 900825487919087680) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 8412679162496524402732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 186922681647172) (lf 9150539935839179931724) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162395) (lf 6272631656766815633428) (lf 3162395) (lf 3162395))) (node (node (lf 2214846489) (lf 1117009263874179083) (lf 2214846489) (lf 2214846489)) (node (lf 175926222913568) (lf 8043735278220454035508) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070935) (lf 1103458883646619656) (lf 14967070935) (lf 14967070935)) (node (lf 3490133) (lf 87971265249306) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133852209157) (lf 1116976278524854283) (lf 104465013653546) (lf 40133852209157)) (node (lf 96768164659336) (lf 864774695634288664) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259986953) (lf 918839882200645690) (lf 57729259986953) (lf 57729259986953)) (node (lf 827437) (lf 7453151213295266594824) (lf 827437) (lf 827437))) (node (node (lf 1812111379) (lf 100064886734902) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381414416) (lf 8412535047308448284716) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027448523) (lf 8412679173491640680512) (lf 14027448523) (lf 14027448523)) (node (lf 2007261) (lf 6494019602851450667020) (lf 2007261) (lf 2007261))) (node (node (lf 1261025489527685128) (lf 1035933476472012864) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115288719541) (lf 1116987273641803820) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672278) (lf 9150611993433217990732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227943) (lf 7674755343157132083220) (lf 3227943) (lf 3227943))) (node (node (lf 123158188531856) (lf 1026940571136852058) (lf 123158188531856) (lf 123158188531856)) (node (lf 5033730115) (lf 8412724202890844700724) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095008) (lf 1103490769752735756) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375457) (lf 891813891624452122) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 855785095008075808) (lf 1138821)) (node (lf 55528894341157) (lf 1035953267949748324) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 7896071254737473241142) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 134701181108260) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 981879286095626284) (lf 936857586492899398) (lf 1155085)) (node (lf 26941055131685) (lf 7822338305145354944536) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 1117004865827602490) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 12349145096) (lf 811059) (lf 811059))) (node (node (lf 3556941829) (lf 1035927976698888203) (lf 3556941829) (lf 3556941829)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 15101206735) (lf 918844282260521032) (lf 15101206735) (lf 15101206735)) (node (lf 3514795) (lf 114358605185036) (lf 3514795) (lf 3514795))) (node (node (lf 6107160603) (lf 1035937874786959432) (lf 6107160603) (lf 6107160603)) (node (lf 1414164371814629418) (lf 1026919677798334516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 8486484176279750525014) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 93468555034646) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 136348502523915) (lf 93469494558756) (lf 2483101701)) (node (lf 15369412773) (lf 774702702684110872) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 9150503894947532996662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 65427854647335) (lf 2007224) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433739) (lf 98965106671668) (lf 12751536190) (lf 1433739)) (node (lf 103915460010125) (lf 8412697165899917639704) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 1035951066443415610) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 125351036928011) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8486421102795223040044) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 8412724213885960978504) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 7010456383720266088468) (lf 3293455) (lf 3293455))) (node (node (lf 156132798791692) (lf 1117004867103031372) (lf 156132798791692) (lf 156132798791692)) (node (lf 11732412989545260630046) (lf 8043681235024925491252) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034767) (lf 1026940568922259546) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227975) (lf 114359276273686) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 981868290710913048) (lf 7453376409769309945894) (lf 13221798021)) (node (lf 11879637157) (lf 8264952076524132401176) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 981884781439172662) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598311524) (lf 134704133898320) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5436219409) (lf 1026919677798285323) (lf 13556842570) (lf 5436219409)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989769868) (lf 8412634137495366893632) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577781975) (lf 84671790792716) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 954868679756480519) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 8486484153190006341676) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 963882477557563468) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375389) (lf 6494019607249497178132) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 1008923973335646294) (lf 6509830161) (lf 6509830161)) (node (lf 106115691389105) (lf 954862084163272756) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 134702523547656) (lf 1843297) (lf 1843297)) (node (lf 3473751) (lf 6272640667264605274138) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740205143286557491204) (lf 819749699509993516) (lf 909820590197129258) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1026904284635545624) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1035933474257109050) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 82472499068936) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 864785690750566444) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 16577847519) (lf 765688909446594572) (lf 16577847519) (lf 16577847519))) (node (node (lf 101715094462613) (lf 1116998269764829248) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 7527091336166825705524) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 9150548947436481200212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178801) (lf 9932963860) (lf 3178801) (lf 3178801))) (node (node (lf 6644080675) (lf 119856096428122) (lf 6644080675) (lf 6644080675)) (node (lf 6644392003) (lf 8486529193584326639668) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 1103472078591655956) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 104463939911706) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 12349341728) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1117018060974129252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 7527172402059630149686) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370084) (lf 1103496269055787046) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 112711552868493) (lf 1026915279751708683) (lf 1071965575314260038) (lf 112711552868493)) (node (lf 3020251173) (lf 918817893981454360) (lf 3020251173) (lf 3020251173)) (node (lf 50033081278531) (lf 1035944469373550650) (lf 50033081278531) (lf 50033081278531)) (node (lf 2007267) (lf 108860778528776) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 100064887128118) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 7896107278036934131756) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 8412670170690432434248) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 5682272796012252938260) (lf 3211529) (lf 3211529))) (node (node (lf 10403070090) (lf 109960491778120) (lf 10403070090) (lf 10403070090)) (node (lf 12953559221) (lf 7379562419573154644020) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253801626) (lf 9150593984532266614870) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244351) (lf 104463671476246) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 819738704125280280) (lf 855774096133701668) (lf 4630618117)) (node (lf 125905692565637) (lf 7822194189957278826520) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 8412670160794827784246) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 16443228222) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 864790088797028363) (lf 13154189380) (lf 1695919)) (node (lf 846771849111306380) (lf 8486511163792654336024) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996941) (lf 1117018059967332410) (lf 5167996941) (lf 5167996941)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 7114014727) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 8043735273822407524396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 8486529204579442917448) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 6125039689778361270292) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1008922873824018516) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 900818888634728500) (lf 12819292335) (lf 12819292335)) (node (lf 52232909938767) (lf 8486529217773582450784) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490121) (lf 1071939182069088278) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 1008889885857349643) (lf 8781559997477323096102) (lf 188423)) (node (lf 11879637129) (lf 9150395792063801491480) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489772093574) (lf 9150593966940080570422) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181262891) (lf 5460866824533992112136) (lf 7181262891) (lf 7181262891))) (node (node (lf 14026940557) (lf 98963160465415) (lf 14899019870) (lf 14026940557)) (node (lf 16040452267) (lf 8486313016404165951532) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 7896161332227578953792) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 7305631306099873546252) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 963870386017198214) (lf 963875882433953856) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 100617327796375) (lf 8486511174787770613804) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 981896876067078220) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522845) (lf 96766955749396) (lf 3522845) (lf 3522845))) (node (node (lf 87046201075363972919787536) (lf 117654858416135) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557105825) (lf 8412679166894570913844) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457250336) (lf 1103496267042521096) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440987) (lf 828755800259641370) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13490069641) (lf 864785695515344940) (lf 101166881767472) (lf 13490069641)) (node (lf 58827831894059) (lf 7896071238244798824472) (lf 58827831894059) (lf 58827831894059)) (node (lf 12101532530700077006856) (lf 954873077803057210) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1958063) (lf 84671522357256) (lf 1958063) (lf 1958063))) (node (node (lf 10403111059) (lf 954863182198259723) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1008900880973905964) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 1008911876761583680) (lf 16040714439) (lf 16040714439)) (node (lf 16510730462) (lf 891813890684928012) (lf 16510730462) (lf 16510730462))) (node (node (lf 88520954912905) (lf 954873077803057159) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 8264961099116549947444) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568553853078) (lf 9150566961834990714964) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309873) (lf 7305604289999667413014) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1026943869403299936) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1116991671688314932) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1103489670777962516) (lf 15504023779) (lf 15504023779)) (node (lf 3424615) (lf 108861986488346) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 828752502127362080) (lf 548869)) (node (lf 12013854883) (lf 123152416636939) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1008906378532044854) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 134700912672800) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 221195) (lf 900814492802809900) (lf 11812012080) (lf 221195)) (node (lf 96218878664867) (lf 7822320290746845429784) (lf 96218878664867) (lf 96218878664867)) (node (lf 114362699792580) (lf 954875276826345530) (lf 114362699792580) (lf 114362699792580)) (node (lf 1949872) (lf 720650714149552136) (lf 1949872) (lf 1949872))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 7379562415175108132908) (lf 1450129) (lf 1450129)) (node (lf 53331750395977) (lf 1035933474525855808) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 855760901994168332) (lf 3187075) (lf 3187075))) (node (node (lf 720660063086346376) (lf 981894678989979720) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614280857) (lf 864790088797077556) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558297154224275482) (lf 8486529211176512684116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 828750302432985110) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3219847) (lf 108862389141536) (lf 1597579)) (node (lf 99517413499043) (lf 1117019160485757030) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 900819988146356278) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273482279) (lf 16443064362) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 918828891648401546) (lf 1116987274648551468) (lf 14899675230) (lf 918828891648401546)) (node (lf 103915728511147) (lf 954846691000483864) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410282221763) (lf 117654858416186) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 9127657480) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 105562444922938) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856916) (lf 900814490588217388) (lf 169328347856916) (lf 169328347856916)) (node (lf 8265082710607389065360) (lf 8412679177889687191624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178765) (lf 7305586274501646270484) (lf 3178765) (lf 3178765))) (node (node (lf 2214813709) (lf 981896878281670732) (lf 2214813709) (lf 2214813709)) (node (lf 35738356244535) (lf 8265006135112823734324) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 9150621006130030886998) (lf 14832853197) (lf 14832853197)) (node (lf 3408193) (lf 108861718052886) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 900803497418096664) (lf 855785095410728998) (lf 11074084997)) (node (lf 56628540203047) (lf 774702705905336344) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 134703328591940) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473613) (lf 954862086377865268) (lf 8781560015069509140550) (lf 3288473613)) (node (lf 4228259887) (lf 9150611964845915668504) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 8412616123096857378880) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 5903651734897633214476) (lf 2040055) (lf 2040055))) (node (node (lf 84023517438318590189256710) (lf 136347495383051) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 9150539918246993887276) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 8265096220299510841420) (lf 14698569923) (lf 14698569923)) (node (lf 3424537) (lf 7453205263087864905748) (lf 3424537) (lf 3424537))) (node (node (lf 6375596055) (lf 1035944471856726100) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 8412634130898297126964) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321435) (lf 9150621013826612281444) (lf 15101321435) (lf 15101321435)) (node (lf 3375445) (lf 7010483408616565243930) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 1035911484024225803) (lf 909828291207708714) (lf 1368199)) (node (lf 12416589961) (lf 8412535036313332006936) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 876621) (lf 5682263782215928414216) (lf 876621) (lf 876621))) (node (node (lf 14027071633) (lf 1116991672963498036) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430828) (lf 7527091331768779194412) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731147) (lf 954868681233039424) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 738667311682322444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619768329) (lf 1026926277217255488) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 9150611975841031946284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 9150593979034708475980) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309861) (lf 7674728321559367811092) (lf 3309861) (lf 3309861))) (node (node (lf 105563922038928) (lf 1117010364661170262) (lf 105563922038928) (lf 105563922038928)) (node (lf 869299194036617376) (lf 8486484157588052852788) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025113761) (lf 1103475376589717516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277151) (lf 828759098794573850) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 91270202834976) (lf 548883)) (node (lf 8338730055520019054755) (lf 1035953265466703879) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1116992771199549494) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 134702523777060) (lf 6778806309) (lf 6778806309))) (node (node (lf 1269899) (lf 918828891312324652) (lf 104465953521726) (lf 1269899)) (node (lf 94569476931722) (lf 8412616101106624823320) (lf 94569476931722) (lf 94569476931722)) (node (lf 114362699792520) (lf 1026932871938015290) (lf 114362699792520) (lf 114362699792520)) (node (lf 974931) (lf 855785093397463048) (lf 974931) (lf 974931))) (node (node (lf 3556974613) (lf 1026920777309929483) (lf 3556974613) (lf 3556974613)) (node (lf 3959857203) (lf 8043645201829859950636) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502259728) (lf 8043699260418551283784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293443) (lf 891789699013197836) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635262088) (lf 1026930675263766600) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 963869282075623476) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350219) (lf 1117009263874359380) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573195) (lf 114359947362336) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 136348770959466) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 8412634131997808754742) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 134703463465030) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 819754097288069172) (lf 108864402407486) (lf 1187975)) (node (lf 103915728511141) (lf 8486466127796380549144) (lf 103915728511141) (lf 103915728511141)) (node (lf 981896882577490058) (lf 119853881704506) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1108019663920054450) (lf 5682263784414951669772) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7822230218758660702340) (lf 117656804573242) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 8043699245025388494892) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 8486484168583169130568) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 6272586620770541846548) (lf 3211535) (lf 3211535))) (node (node (lf 156132798840852) (lf 1026932874555457612) (lf 156132798840852) (lf 156132798840852)) (node (lf 35738356211743) (lf 9150449850652492824628) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008927827197329612) (lf 1008926170412744794) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3547567) (lf 111060741341206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 954846693215076376) (lf 101166210678822) (lf 13221601413)) (node (lf 12282355879) (lf 7379508360984463310872) (lf 12282355879) (lf 12282355879)) (node (lf 127007486189767) (lf 9150548930943806783542) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 134703462809670) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 1008905281637974068) (lf 130855172161606) (lf 5435957257)) (node (lf 7449468967) (lf 7084360466799689891884) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 7010456379322219577356) (lf 2023655) (lf 2023655))) (node (node (lf 100615582834835) (lf 918839886160166976) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 963864885371519020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 186922681647124) (lf 8265105227498765598796) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244315) (lf 90169885884436) (lf 3244315) (lf 3244315))) (node (node (lf 6509830175) (lf 1117009265149542484) (lf 6509830175) (lf 6509830175)) (node (lf 106115691421881) (lf 8265096207105371308084) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070927) (lf 1103472077786349576) (lf 14967070927) (lf 14967070927)) (node (lf 3539285) (lf 6272631660065350516762) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852274697) (lf 1116976279800709144) (lf 855777394668585002) (lf 40133852274697)) (node (lf 101166211170440) (lf 918817891968040984) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874309) (lf 954868679756480570) (lf 57729796874309) (lf 57729796874309)) (node (lf 630829) (lf 81372987424776) (lf 630829) (lf 630829))) (node (node (lf 1812127763) (lf 864791193073483830) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 8486322023603420708908) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 8486466149786613104704) (lf 14027448519) (lf 14027448519)) (node (lf 2007229) (lf 7305676342096147333132) (lf 2007229) (lf 2007229))) (node (node (lf 1261025489527668744) (lf 1035933474257109003) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12416639157) (lf 819754092120686644) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419007622332438) (lf 1035940071595622476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309863) (lf 111060607123476) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453030032) (lf 1035947770123173978) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5033746499) (lf 8486511179185817124916) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714698912) (lf 1103496267310956556) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408225) (lf 909828290133966874) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 882806692772347936) (lf 1204357)) (node (lf 55528894275589) (lf 125351439925255) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853827) (lf 8265006136212335362102) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 1103512761596231716) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5167751181) (lf 1008900883591462956) (lf 13289062470) (lf 5167751181)) (node (lf 26941055131661) (lf 7896125281440327368728) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 981901273039798330) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 101164197412872) (lf 679987) (lf 679987))) (node (node (lf 5704425477) (lf 100062672109575) (lf 5704425477) (lf 5704425477)) (node (lf 12282405043) (lf 864785693569187884) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 9150503904843137646664) (lf 123709085556937) (lf 123709085556937)) (node (lf 3547567) (lf 122055186694156) (lf 3547567) (lf 3547567))) (node (node (lf 3959644179) (lf 109958276907015) (lf 3959644179) (lf 3959644179)) (node (lf 1414164371814629402) (lf 1035926877187293236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 9150566962934502342742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 96767089967126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 774702708119928856) (lf 765702103586127908) (lf 4630585349)) (node (lf 15369281669) (lf 7084324427007554584600) (lf 15369281669) (lf 15369281669)) (node (lf 8412634141899923931268) (lf 7896161326730020814902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 16443179112) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695883) (lf 98959939239947) (lf 108864805060676) (lf 1695883)) (node (lf 846773498580123812) (lf 981868288764755992) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448843) (lf 123152416636986) (lf 5436448843) (lf 5436448843)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221))) (node (node (lf 30238247673875) (lf 125353654517818) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 918828889097732140) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586579) (lf 8486511190180933402696) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 7305604288900155785236) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 963886877550231636) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 8265042163909842763828) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034719) (lf 9150612001129799385178) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260743) (lf 122055857782806) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 981868290979348504) (lf 108862791794726) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 8412526029114077249560) (lf 12416508069) (lf 12416508069)) (node (lf 7896134315035445444742) (lf 9150566945342316298294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353597059760200) (lf 2007144) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731940489) (lf 1026919680415924276) (lf 999910174930747466) (lf 9731940489)) (node (lf 16040468655) (lf 7896017206044386557996) (lf 16040468655) (lf 16040468655)) (node (lf 990904631520952460) (lf 8486421113790339317824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 6272613637970259607564) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 954868683179196480) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 981879283881033772) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 9150548943038434689100) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391773) (lf 7010528441314304147476) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 1026938369496236039) (lf 6510092321) (lf 6510092321)) (node (lf 106115691389089) (lf 9150539922645040398388) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 1103489669972656136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 7305658335394219212826) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143287027277830) (lf 94561892663303) (lf 122057199960106) (lf 9740205143287027277830)) (node (lf 32438747504683) (lf 83569997725720) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532530700077023300) (lf 105560230330426) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911055) (lf 675614717875765256) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 918828887084318764) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 981890278997311552) (lf 14966972619) (lf 14966972619)) (node (lf 16577847487) (lf 96766418878476) (lf 16577847487) (lf 16577847487))) (node (node (lf 88520954929289) (lf 1116998268757737483) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719513) (lf 7822239241346715402292) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 8265123246295321624660) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211569) (lf 6272586621870053474326) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 1117012563415990362) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1026919678201331764) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1103475377126588436) (lf 6913040483) (lf 6913040483)) (node (lf 3539297) (lf 8191210137324945391642) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 101165808025632) (lf 1335431)) (node (lf 10773348927599370608644) (lf 1117018059967332363) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125908377182403) (lf 7822320307239519846454) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 16443031590) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552835717) (lf 1026915282369413164) (lf 13557497930) (lf 112711552835717)) (node (lf 26941055082509) (lf 9150503878454858579992) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979639883) (lf 116555346772026) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 8191246156226359771144) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 1116992772206690358) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 8043681230626878980140) (lf 12282388627) (lf 12282388627)) (node (lf 14027432081) (lf 8486457146985404858440) (lf 14027432081) (lf 14027432081)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913))) (node (node (lf 119857170497674) (lf 1117002667811340360) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953559213) (lf 7527136372163099492404) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 8486529212276024311894) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277119) (lf 8191210135125922136086) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 819738704393715736) (lf 108862657576996) (lf 2483200005)) (node (lf 125906229436549) (lf 7895981166252251250712) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8486457137089800208438) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 134702925938750) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 927837190414745734) (lf 864790093830291508) (lf 7674755370644922777670) (lf 927837190414745734)) (node (lf 846773498580074636) (lf 1008889886529028120) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388872717) (lf 126450951569466) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 7114014731) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 8265096202707324796972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1026930673317609544) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 6272613642368306118676) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 1008922871206674443) (lf 2080595991) (lf 2080595991)) (node (lf 105565935550638) (lf 9150485879449511854132) (lf 105565935550638) (lf 105565935550638)) (node (lf 105784551419033653416149022) (lf 1026943867457142880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 6051252716781923729434) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 1008889888743620632) (lf 122056931524646) (lf 319495)) (node (lf 12416508041) (lf 7084369463003828371480) (lf 12416508041) (lf 12416508041)) (node (lf 8486466157489704943750) (lf 8486529194683838267446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 5682227753418909384712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 98965107064884) (lf 130856782774366) (lf 10805715081)) (node (lf 16040452263) (lf 810742498040643628) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 8043735284817523802176) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 7453205258689818394636) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 963870385950048390) (lf 981890280943468608) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 1008900881645305900) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 9150566957436944203852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 12349243412) (lf 3277089) (lf 3277089))) (node (node (lf 106113677861009) (lf 117654858416139) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 963869283418030132) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 16442785800) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473755) (lf 7010528444612839030810) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13490135177) (lf 864785695783780396) (lf 107763951239216) (lf 13490135177)) (node (lf 58827831861283) (lf 8412580072309605793816) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 1008916274136809530) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 828750301493461000) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 954863185889493046) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 1026915279751823404) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 16510730430) (lf 12349177868) (lf 16510730430) (lf 16510730430))) (node (node (lf 101715631349909) (lf 954873081225707592) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 8412535051706494795828) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 8412724220483030745172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326257) (lf 7453178242589612261398) (lf 3326257) (lf 3326257))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 864791188308705334) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 16442884116) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 7674755346455666966554) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 90170691190816) (lf 286727)) (node (lf 15235080355) (lf 1117015861950873696) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1026920777309962294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1103473179177041956) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 918828887084204039) (lf 891817192172601406) (lf 352267)) (node (lf 783720904639398026) (lf 7896107267041817853976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936859236700815496) (lf 963882476215304250) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 7453232278088559411208) (lf 15973613744) (lf 15973613744))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 7527136367765052981292) (lf 12953460881) (lf 12953460881)) (node (lf 53331750363153) (lf 1116998268758081600) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195139) (lf 7305793435686459179020) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278484) (lf 981894679258415176) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 900818886352912436) (lf 12953526425) (lf 12953526425)) (node (lf 1558297154224209946) (lf 1026937270387376212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 87970996813846) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3416479) (lf 891800694129475616) (lf 1335443)) (node (lf 125905692565667) (lf 1117019159478976523) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 9150485880549023481910) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 134701583761450) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918828891447050372) (lf 1116987273641295883) (lf 1507432) (lf 918828891447050372)) (node (lf 97318390292621) (lf 9150539907251877609496) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 1117010363385823290) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 130851011411976) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 109960223064122) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1387137825643986964) (lf 9150485875051465343020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 963880278534307912) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 82473304375316) (lf 3195149) (lf 3195149))) (node (node (lf 1812111373) (lf 1008918475777507404) (lf 1812111373) (lf 1812111373)) (node (lf 35738356244527) (lf 8412580087702768582708) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 1117010363385987158) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 8191246163922941165590) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 918817895927611416) (lf 891813892429758502) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 9150359763266782461976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 8412679167994082541622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 1103496271203270726) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5435957261) (lf 963869285364187188) (lf 114362497499206) (lf 5435957261)) (node (lf 3154468903) (lf 1035911484293300248) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301381) (lf 8486403099391829803072) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 136348770959418) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 8043744281021662281772) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 8412670172889455689804) (lf 14698569875) (lf 14698569875)) (node (lf 3490073) (lf 87970862596116) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 116557561544788) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 918833287144243252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321431) (lf 1117018059967381604) (lf 15101321431) (lf 15101321431)) (node (lf 3391829) (lf 7305631313796454940698) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 83572212711448) (lf 12349423658) (lf 1630343)) (node (lf 828759099600830600) (lf 819738702179123224) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874311) (lf 1116992771199942710) (lf 57729796874311) (lf 57729796874311)) (node (lf 876589) (lf 5903624711100845686792) (lf 876589) (lf 876589))) (node (node (lf 14027202705) (lf 100064618299446) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842879504) (lf 7822239236948668891180) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 9150539929242110165056) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437688) (lf 7305658327697637818380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619751945) (lf 1026926274868150283) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 1035922479409578028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 8486529206778466173004) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 107762072190996) (lf 3162407) (lf 3162407))) (node (node (lf 123156108083344) (lf 1008926172358901850) (lf 123156108083344) (lf 123156108083344)) (node (lf 869298094524989600) (lf 981883681927544884) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709890896033) (lf 1103478675124649996) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 96767358402586) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 828755800662294560) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 7527136373262611120182) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 1103490771363348516) (lf 7047258149) (lf 7047258149))) (node (node (lf 1400971) (lf 954857688062918700) (lf 13154844740) (lf 1400971)) (node (lf 95668988559498) (lf 900803495471939608) (lf 95668988559498) (lf 95668988559498)) (node (lf 114362699776136) (lf 1035940071326974010) (lf 114362699776136) (lf 114362699776136)) (node (lf 974899) (lf 891813890416492552) (lf 974899) (lf 974899))) (node (node (lf 5704458261) (lf 1026920779927552054) (lf 5704458261) (lf 5704458261)) (node (lf 3557187619) (lf 8265006130714777223212) (lf 3557187619) (lf 3557187619)) (node (lf 14027448525) (lf 8265060189303468556360) (lf 14027448525) (lf 14027448525)) (node (lf 3318163) (lf 111060070252556) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1026930675532202056) (lf 1269787) (lf 1269787)) (node (lf 9150449853405433594008) (lf 981883680853540916) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610379350171) (lf 8265123247394833252438) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522871) (lf 91269531746326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 122056528871456) (lf 872488965)) (node (lf 15369347237) (lf 6641602569237720039448) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 8486421108292781178934) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 134703731900490) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 819754091852234763) (lf 111063425695806) (lf 1433745)) (node (lf 97318390243469) (lf 963853890255241240) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982089117834) (lf 1117012562409111610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 6272559594774731063308) (lf 2040053) (lf 2040053))) (node (node (lf 954862087049461892) (lf 119855827861562) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447589) (lf 8265060173910305767468) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151171) (lf 981894677043822664) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 6493947549655459119124) (lf 3244303) (lf 3244303))) (node (node (lf 156132798840844) (lf 1035940071326973963) (lf 156132798840844) (lf 156132798840844)) (node (lf 11732417495893935505438) (lf 7527172400960118521908) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 8191264178321450680342) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 963853892201398296) (lf 104464745218086) (lf 11074183301)) (node (lf 15503646887) (lf 7822230218754297856024) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 8265123229802647207990) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 1103512763877933126) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288604689) (lf 1008905281906409524) (lf 8191291228506517274698) (lf 3288604689)) (node (lf 11879702699) (lf 7379508371979579588652) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989769924) (lf 7896125303430559924288) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023639) (lf 7305604284502109274124) (lf 2023639) (lf 2023639))) (node (node (lf 118207768879251) (lf 918839882200645643) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091763) (lf 9150548925446248644652) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531270608053633044) (lf 8412679180088710447180) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277083) (lf 6272640663966070390804) (lf 3277083) (lf 3277083))) (node (node (lf 4362346521) (lf 981902375571374166) (lf 4362346521) (lf 4362346521)) (node (lf 106115691421873) (lf 8412670159695316156468) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967038159) (lf 1103473177297993736) (lf 14967038159) (lf 14967038159)) (node (lf 3359063) (lf 828752501724708890) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 810742494416699403) (lf 891806191687614506) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 954846689523875864) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120437257) (lf 981890277923356730) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 8191020976244990836744) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 864791193341919286) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 819749697295401004) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 963875880487796800) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 7453250294686092181516) (lf 1810621) (lf 1810621))) (node (node (lf 88520954929301) (lf 105560230330379) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107974297) (lf 7084369478396991160372) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248573974) (lf 1117004865827848268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195179) (lf 114359142055956) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 1035947767908483083) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 1008905279691817012) (lf 5570617411) (lf 5570617411)) (node (lf 123709957996704) (lf 16442818572) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440993) (lf 12349292570) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 891813892027105312) (lf 1335429)) (node (lf 10773132750418740527108) (lf 125351439925259) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 8412580088802280210486) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 1103490771497566246) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 999907981276201030) (lf 81000834017446539126980612)) (node (lf 3288703019) (lf 8412634115505134338072) (lf 3288703019) (lf 3288703019)) (node (lf 58829040083011) (lf 1008922871206674490) (lf 58829040083011) (lf 58829040083011)) (node (lf 1666396739890462770) (lf 104462731952136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5704687637) (lf 100064618692662) (lf 5704687637) (lf 5704687637)) (node (lf 12148170915) (lf 7527172396562072010796) (lf 12148170915) (lf 12148170915)) (node (lf 14027432137) (lf 8043735289215570313288) (lf 14027432137) (lf 14027432137)) (node (lf 3383707) (lf 9396092940) (lf 3383707) (lf 3383707))) (node (node (lf 6107389979) (lf 109960223342664) (lf 6107389979) (lf 6107389979)) (node (lf 1414164371814563866) (lf 98963160514612) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999920078253867210) (lf 8412724221582542372950) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506491) (lf 855785094336987158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 810731504870522904) (lf 96768029491236) (lf 1409392645)) (node (lf 99517413499013) (lf 7379472332187444281368) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8043735279319965663286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 134706147819630) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433735) (lf 98965375107124) (lf 114362363281476) (lf 1433735)) (node (lf 792728653582860428) (lf 9150566928849641881624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921869) (lf 1117015860944044090) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718291) (lf 126452897726522) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857885867424759972) (lf 9150503889449974857772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1008916274808094792) (lf 14430150867) (lf 14430150867)) (node (lf 3162391) (lf 7453178241490100633620) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 981901276328181844) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 8412616116499787612212) (lf 12953575607) (lf 12953575607)) (node (lf 53332690001999) (lf 1035947768177016922) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293511) (lf 10067181590) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 1008889885857349639) (lf 111061815083046) (lf 1105927)) (node (lf 11208532105) (lf 8486313005409049673752) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 8412724203990356328502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181459531) (lf 134705073422430) (lf 7181459531) (lf 7181459531))) (node (node (lf 10805715085) (lf 1035926879402246196) (lf 1071967769371410506) (lf 10805715085)) (node (lf 11745452199) (lf 8264952087519248678956) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989720716) (lf 918839884214009920) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577650871) (lf 828750301761896460) (lf 16577650871) (lf 16577650871))) (node (node (lf 963853893275631750) (lf 954868679756480523) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107859607) (lf 9150566939844758159404) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 8265123241897275113548) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3440925) (lf 93468420816916) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 1035945571099918422) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 8043744285419708792884) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 1103490769484300296) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359067) (lf 91269800181786) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10268778629) (lf 94561892663307) (lf 11409358890) (lf 10268778629)) (node (lf 32438613270563) (lf 1116976278525132824) (lf 32438613270563) (lf 32438613270563)) (node (lf 12101532526851584983048) (lf 1116998268757737530) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911023) (lf 5903651732698609958920) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 954863182198259719) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 954857684640153644) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 16577716415) (lf 792710507210866700) (lf 16577716415) (lf 16577716415))) (node (node (lf 101715631349911) (lf 1116998270033264704) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 7896026217641687826484) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 8412697198885266473044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244337) (lf 828747003898052630) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 1117012562409111563) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 9150611980239078457396) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1103478675661520916) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 7305793443383040573466) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 7305793446681575456800) (lf 1597575)) (node (lf 11611185315) (lf 1117018061242564708) (lf 11611185315) (lf 11611185315)) (node (lf 117111747322053) (lf 8043681236124437119030) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788124324) (lf 134701315325990) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 774698310208405636) (lf 1035922479140667403) (lf 111063023288394) (lf 774698310208405636)) (node (lf 3288703013) (lf 8043735262827291246616) (lf 3288703013) (lf 3288703013)) (node (lf 99739700883462732043010058) (lf 1117009263874179130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 111059801817096) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190661) (lf 1116992772475125814) (lf 99516071190661) (lf 99516071190661)) (node (lf 819754100241744018) (lf 8265042159511796252716) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101206729) (lf 954873079279550536) (lf 15101206729) (lf 15101206729)) (node (lf 3260681) (lf 6124994653782087483412) (lf 3260681) (lf 3260681))) (node (node (lf 14631002250) (lf 1117002668079775816) (lf 14631002250) (lf 14631002250)) (node (lf 12685058221) (lf 7822284277342989189172) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 1026938369899003990) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309887) (lf 855766399552307222) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 83571943882776) (lf 111061680865316) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8043555118842196099096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655337027) (lf 954863183674900534) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 1103490773510832196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 900818890580885556) (lf 111063962566726) (lf 1187857)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 136347495776314) (lf 5436448781) (lf 5436448781)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 9329000506) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 8412670155297269645356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (node (lf 3293463) (lf 828750302298767380) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 1026937272333533268) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 7896125296833490157620) (lf 1581121) (lf 1581121)) (node (lf 12913153249393488019486) (lf 9150612004428334268512) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178833) (lf 6272613645666841002010) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 1026904286984699928) (lf 11140923430) (lf 581639)) (node (lf 12416589989) (lf 7527091320773662916632) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 1026920777712959542) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 5903588682303826657288) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456905) (lf 98965375500340) (lf 15972810856) (lf 11879456905)) (node (lf 16040583343) (lf 9150395803058917769260) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 8265096213702441074752) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 87970325725196) (lf 25233924214) (lf 25233924214))) (node (node (lf 1253401) (lf 981890281211904064) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 8412724216084984234060) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178789) (lf 101165002719252) (lf 3178789) (lf 3178789))) (node (node (lf 123705863905425) (lf 117657073172566) (lf 123705863905425) (lf 123705863905425)) (node (lf 869299194305118384) (lf 9150548929844295155764) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556703776) (lf 134699302060040) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490139) (lf 7305676349792728727578) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7379382255801213173892) (lf 900814488306286599) (lf 108863462883376) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 864774698452910104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 1026930672914726970) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 7231844327605877866504) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 963870384875814966) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1035922479140782124) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 8486529200181396406336) (lf 1712209) (lf 1712209)) (node (lf 16510599358) (lf 101164465848332) (lf 16510599358) (lf 16510599358))) (node (node (lf 101715094446217) (lf 954873077803057163) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 8486322028001467220020) (lf 106115288703129) (lf 106115288703129)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 84672461881366) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 1035951066443415563) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 918834384642457654) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 134700107366420) (lf 15369789603) (lf 15369789603)) (node (lf 3178857) (lf 111061009776666) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p33107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a22054c7310151491607384ed0179490e073924189de02f23d9c7b3012d48fe28f868aa30f1ebc38c472b8152461c395523d85e202f238ec1e50bd50bae38e88130eee0baa8d6c2c723591ef641287bc89570244255523b81c602f291bc0e3246d48e617f80bca46f0f740f251cd815247340a244af812212ba91ac4fd09de1a0a919c4ff0d1548c628c868a80070d1c001522f805e025a916c35d04dd48ae17f868a800b032c273862b000948a606c868a8e6b1cd4054522781521cac411871900e1489602c81650289001623580590009488e39580a8a36346c4124522182fa04a290fd21f01512036413880d0d2d474e02c91d280eb016403a51d3806601ba8ddc16501920b0c001c05923a61f9c3b682470016000c8dd51d380b21c8439f91d2a43f1cc43cec8070f39470600780a923821c1a8e1c08f238548660fe92188f671ecc054472d8e5a02a290ec2d50d05080e0478202a43748441e55219811e0a8c1465217a3e61ca213fc39104fd485629685b10b0936c66d884991acd484e043827e8f27209c3c951bf8116036415791bea42320643d3420384060b5c1474a59a41e29640878bd2a41f043408b8aa48e1b1f9c386520d8a564672389c7130f9545b689a85d88fb3209c3ec4791a2da1e4240cc81b10311cce39980a88f8f209c3e3520b861a0c92904c0d703c9481e1298360a40b463419152038a321a22900c30d064547fe18183e2a3fb0c0c1ef51a781ae469a8fdc3950f2220a440a86dca3f313c405e51f785c209ba385c0d50e1547d6031835502a947be18691ee8edf0a0405491c10edd1dae409876aa3e7204c38e51e780ba479a8f8c05b015247340a551ef864645841ca51ed90521e428f5c3230eeb463436e47278eea1c9a8f4c76f0eeb1dd4173417b808605ea8f3c03100dd463e8c786dca3cb209439351e3904a1dba8ecc05d23b1478604580db013d1ece39588230e491cbe062829d05cd1c2e0458041013d1c1639780a8800b02a4395872f0e0a1c2c38c87b3000a01c28efc8130f6547763b687e70f6d476e38782e6a3b307d412451d787da159c22351d581521cac38287738ee60b9a8e9c06f0002050a8e8c7270eeb20943ba51cfa39a02a23bdc77b01511cee409873aa39b1cec409872e8ef71cc410081428e1f1c3c3bd4005800a11128d3c08b234d1cde4118736a397016c01980c902ca46a603780a923521c623a7c8070e9d46de23e84348ecf46dc3b351c9837a050a8e3c8230ecd471615c82bd011e0b648e1c1fd051d1ebe41187aea383209439651bf8096027a8dec0f302a946ee0a1806f23731cdc8dbc8230e3146d618183e6a35f023c8d7511f8122447a8d9c70f0ed9200e4138802a3631db4054870f0e6546be16c828a833f02340cf41a1811a06828d6c1f5048d068607d81a0a3570b8c05487732353208c39551a78092027a897c233225d469604681a0a34719cc37e478f8d66107c2d585568e2b1c543c75161a2c21e428d0c205040e1ab28cfc6c50dcd46762a687cb0dbe1c4e389881ea3370c0c34547d780f2062a3d1c1d10bb11c5e3d187170f221f5c1ca86950b0946660a88364a32f1ae432786daa32b065c0d651938f960c343898785064946460838184a297452c3c8518f864a463640b8781904e1e028c5c8170dbd45fe35a917ea313148405e471190321c443d383c2a30f1c143df850aa30b03940f551838a5215328c0c6bf088215a28bfc315067145f63659148a2f7041c19251798e261fc42ec46e58d5e1b928bbc6d7229145d634a8324a2e707fc01651718a5616128b7c1d7078945b638b87a38f460f128b5c3c5069645a63d1878990521e228b3c5d70f8e209c3f6516583aa0f128b1c52d0b091e0e3c183c50e221e9a8b0c8290efd457e27f8682a2bb0c2c192515b80fa12328acc5a50de1455e09e834a8dcf1abc1c486e6901f203c34b51558a3a1a228a9c7570f93206c3e451518fae20a43a947478e261d1a8a7c7c5229b20a43eb514b905220528a4c6af0dc51e36388878d0695451e3e287cf90521f3a8a2d13f0d59450e3ab914190361e0a179c30705e602f289fc0270052181289ec6c3027a15aa89dc5ab0852133a89cc6a10d361b8a89bc5d7226b206440d87ee8c331ac430c51338a52152a154c015005210ca143c1fd05520a1a196c32d01ee049a2bdc3fd0af544c604884f307fa12ba897c6b506fa0e6c19b512d82de44ae0798126a2533a842338e9aa24f0b9c3b388230ee5449627c85710ba1448e1ce86f08e7b02c40f3417b80c203740bd807e8403201c39e41ff83fe0804356512180ce13cc22a511f89ea12ba88ec333024d446e06e817503c94466341868b05aa445e27e80bca22b16a426951138d421a9c2bb46e98d8e1ba2888c5a909ad443e05681eaa21b1abc36286e68af7024427984a68aeb15ec3518574a217179c37851098bc21bc2883c6b50466187a882c5770aea1b4c88150fd81220fdc87e510389da019c23e83f508ad440603084ed0902115a87fc06101c2120c03f50fd898213ac25350fb85b60a2a87cc203050d1fde41387f6a1ef16a437850f58d561a8c1bb824f06c943ce24c8588a1e31aec36f419d82060672877c6bd0dbd43b629d853d005943ae36f868f064543a618983a50725439e10182d704a143962d890e38a5a160a870c44108e9) (ReplayFast.packedGroup 6 0x1a4c1cc893893b319ec05e49c38d7625b636f8831a4220f122c5c58d13fe20c42c5889f135e244e28c85e8913f1994510458b810a02242d785c50b8e27bc4ec852d0b15219608b81b09063021404485a10b4e20c22c6ca110b1a1e5c0418759010a06bc0e8886503924b3c4b686ef25be227c17e838707cd20c64f792c7138516362c6896d259e1d643d48753229a075441888d987460f12418ca111226021404486ff0b5e161c51089ef0cca4b5a2c6ca110dde244c41880850112020c04392db0dfe1bf42d784fd11b21d4c8a6858713de16942c7858d135e3f84768866d05b64b1444f92dd85fa0f8a46cc6ef010a020c0d881af039207441f183e110ca0dfc46c8117138616ac4d7866d05fa227a508d2e325ba2842971c939010a021c35886f125be227c1cf912311b225b418692cf07324b868f68752a5bf199c51052dd8cc6288296dc085010e0e8c1cb8938a5b30bf434452d78b4a26ba96ac30d07314b4e0fe8288a5a30bd41ef52cf810a020c513c1d5035d244e3628a270da21adc4898939010a021c1898399259b1e54965c8190dbd4b26277852301794b1e2958588801301743db91df23661c140048248a58b022c06b80bca5871bbc26752c18b4a16727cec04d01413e0625584af07ee44427bccf79037a3e727bccf811ef207147fa4f81838606fc0e38f80a4b7039492d4f9d838206fc7ce52bf87da11ac2229187a30e01c2920c0e524814af639b8724a0fb41fc232907ca577010405052b9803646922c9c0fb033506762c9819ca56f0ddc0ae414383860d1c0a152b58a7e16842e18596a56703d40cd52b187ea15c4942403b818e00ec25e80968207066c0cf81030b2d433e88581e8a18318bc40650bda182137c27390bca183433c26e90c0a55f181435652ad81c60792955c5c70bd14aa620083ff0d591d9e235862b00e61d9c124481b903609223b2c2170eca1cfa953d1cb08654a962768456a54714dc2ab52a18ff61f6c2c1529f8b924a7633c86faa53707bc8e98767048d4a6618a8336a52f13e422e52958d9e171c37f450d8e461f0c2865293809e03cc199929182e6049a947c06301794a36060802f00dd4a2e05d8524a4870b4c921482983e20a04414821aa51314dc3c7528780a610ca929c06324a5445e16f9116a50b13e422a5283861a0e4a940c5ab0ab149fe2768454a4fb13b4292527b81b649e626580a0a4ef0fd42195275805610d2939c6f90d09497692e83bca4e30fd422e526f86820ef2936c5ab0de149ae0ff823ea4d31d9c8d65267a3e601c2932c4fb07ea115a931c6b50d5e0e3a930c7090efd497e1de86cf24bb0b7c37d525b8bca07aa92cc4ed08b9493e36786faa48b145c345522f8096035c912c2b3013d488e16f80bca3630b048d847d58faa1a5a8f4c0db0992028a8eec3f5086d476e8ed8720a3af16a40f551cb87f60fe435651bb8d9e171c37d51b1a3d20a02414c7630ee1209e3f885d6904b039429248238a5610342a543678ee21dac8d6435f86be1a941b3481ba3ba11122ddc1c70b751ece04187b2902701748d8400585860012408c1b7239509fe043827e901f138c8eb480b836e493a404c0672489201e0db9224900b06dc8dd4801810648ba038c05900e101be02c806e80e70164039424780ba091a04bc083012d0a060438280833302140cc444580be1112221c05f0885111e02f84468297016c0a5414580b605120a3c05b028d052602d81488287016c0a1449f8112127a141c08705051b8e35786e28ff7206c40747f390361fea3e8c81b0fa11d1640d87448eab209c3aa400f9026003a3b1c8130ec51eb641192228e07208c38147ab8f5a1eaa3ccc7ad0f311e1e3d687868eb71eb43ad47498f5a1d223f8c7f30fe11f7e3f987de8fab1fcc3ea47cb8fe61f2a3ddc7f30f751d663f987588ffb202440247f990121ff23dcc8090f711c2641487088fd320a43fc47a18f421fa23e1c7a10f851f9e3f388008ecb1f9c3b247e5900e1f923aec8070eb91c1e41287068ec320943b0469790221a5a384c80b0d2d003e384800e8e0f1c1c00747038e06003a8d6c05d23594726076805b2391495e199804f02fa049a374c6af0dd10cb6027832c850f023c14344a78122129a053c08b014d028e04580a28c371ac430d433b8d6a0cea19ec6b5067912a604884a8895b0244256425180ca0942147c08f051d0a2604782888517023c14550f9811e43e2146c08f05191566359855888af019c22b415b80c6056a0aec06302b901fe030807e8143022c050409f8116027a052c08b01490566031815882af018c0ab461f8d62187a30ec6b10c39157e359855e8ab71acc2ad45578d66155a2aec6b30ab90ce635a8338867f1ad419f43378d6a0cda0cec08d0339066e046819a88b3019c22c445b80ce116a22ac06708a949563639148a2430ff489050e780ca439a929c2df23f10556031817702a946f6031816f2379487e0318154a3cf032c8f346e38d921b8a76ecedd034a068c75c4edd9dba069c7a242e9858a033c1e082e88b7716ec0a5873f0f3f1e7c1d945bb8b76487c1d9445d80ce11723cfc7e70f3d494637783de8edb145c267474b90461d2a386c00f0e1a1db2927c0e902c2050a926c0290871492e0a68104a493113c2bc50fb811e43ea87fc04721fd491e06991d484930174124473189de)) (q (ReplayFast.packedGroup 6 0x199c4d84f1b8a561532755c091011a168c7f448c59e423aac1ea8f22909b231441c811710992316087810d11893aae78d8eab034a3c72790cf2107223c6a3c5c6c322ad0e2e4a3891f0f16065c4fc937f0b4627341c58313022e0c943c287cb23064d9c4f2537f928e1e2c0cb89f9123e0c4c048808d12c6166c2ce89e50b5e149c29c89cd228e21b41bf88e5022e0c949bdc7850f96460a8a3c6c3027a043c2b591470a994da62a69361864a4ad63c387cca1e7022c04782b89fd314e42ce4fc58116023c15d478b8f163f1404580210026023c046838706fa21b409388e5021a3ab479582991e593f1604580210026023c046838704be0df4436812711ca04347568f2f052a3cb27a0c52d21e51e2e454808b011e3f14454839d0116023c12f82b887170df447241558042487c3c5838726c205541c5802102ba4d9c3679369123e27e41898197072a1e5c3ef8f410d1a1b042c28a290b5e19cc37d4f41a6c20e2c0aa802102ba4da448f831326ce3d044fc4fc585ea0ada7dfc5af0b091e2e1c5815526c2008490f815d01660ef43c59369011a4d9c4fc81971fd13b661cf92b48f1705dc0b98ed8871705549b08021243e05741c5878b1e670e349b4478b923e0e944bb438b8042057490f815507161e2a483c39d1f891e2e045808f145a0c0c33388a9073a0ae21c5c38b26d1055601081551e660e8c90f878b06061bbc928817707c523be045808f011a3b247df81a91e591e2e9bd93610042057479983a301564d9c94a878b03d6241c0cb88ef074a25c4333887c91df023c046887311de246c0ea82791f7d4dee04581550dde023c9bcc2f905714afe27092be9f8b022c0478fc4a6e727cc9b7c66711251e3618986bd0f194db60cb89f2a6cf024404693638a7e172c2cf4a2390e2199c46f48a19446199c450535f8cd62862799c15526c23ccc9af813326fd4d7e377808b011e4dd44398fc585ea0ae2799c15526c23ccc7e288eea56b08ac15d4fc58dde022c047937510e60ae415d82e1041e0f0c3d28781240208ac4584f3381660ef49b08021243e0574055809101163f143c592b503d63b640b99363011a3fa276cc08b011a3b64799478ba6be1e2a7e2c6bd06263d06099937a82ab00840ae896326c204cc9b9815512060c4c7a083a326f93d067a08fc526de4de27e2c08b011e0e4477881a71ead3d060458fc51ec2069c7804ed9a6ce3d040d38ed89f8b02347f9478ba6c2240c35e8313026602cc04583bd12be0e949b6834b26ce0e543c9878a9e673ccc7e2415580424dcc045808d270205549ad536f804205549b75381a6e64d840cb9379811602349bc8f38a6ff0c4c9bec6bd06961c5636f871510414dee0cb878d872a1e343ca52e78d6a4b9a9bccfcb03523b4a9b9c021243e05cc8de9372a6ef171c2f553758cce246a9afd1bd0042487c0b9815d12064d7c4af49638122023429f859c920f258c1d28906a6db1af418983a522d54d869b0936d26e54c861ce9320a6e7022c04693719fde3bf40d2901aa6df022c046935aa6db4d84045808d26d746f49ad53698d921b929b0c021243e0e1c9b04f339e6606a47665367834606947595365834e3b7a9b0c92501660ef4010815d252a24c40ea9361243e05cc0bb808d1f96022c76f81a71e8d4d8649288eb0042057405983bd26be00840ae80b3077a02ac94a81eaa6bf022c9af9363074a4d829b1cef9034a404a9b0d2951262075480d535f811a3f0c7f481d5074a4a54498535d8d9e1bfa9adcf5d1fde069c77e5359809a028a150c78105420ca2104c20904161ab29abc5b126ab1f643f685d88e0701740f78702a6a703b48e65351895212bc9a7c5a502614d3604484e30f594d2e27d845aa6930b4c1eb83bca1d70f143d287a70f0220648755347808a01fa9a2c64f21be417c31890ca9f57018c7d54eb5896e12cc75a5343906243ba7d5c0670ae93ea627d86fa9f1b3ea47d586291f194d062378fa0a67f013c096533d815e079299dc08f05b202f299cc0cb00dd4cde07480ed1d594cd6383871aa6671e941e251cd80b64732998c0530059484e0f8829924254cbe300932d8daa1ab217dc2fb073a026c15c47278e4e025a995c4f908b510ee279843aa39f06dc8e78148a6530b641de53278bae1fb43f787c7103215442a684630d1a1b6a992c0d901454c8e8a087a6a6430bd41f3531f84560cda98ec12306fe0ce298dc5a70de14c662d38556a62f1b2c37241318a7e1662095c131002a04aa98ac4210c314c4e3538618a62314e43c7443b87fa115a218c431003210ea987c0db01454c368a4930b8d42186a984c78706454c1e354861ca60b44e430c53038b4614e42ac53018a72157297fc23906794bf6214855ca5f7054497cc6d70af94bde36b8362a5eb0c0c34252f386060f92978c42325df14dc2ad52ed8a3e17c21fcc6a70c36186402983f908654bae2d392e98a6e1562973c39b0de14b96214861ca5c71e548a0920aa5bf1b5c0a88362a5b716bc2cc52d78bfa186291cc6d702a215da7f0c4230c3128862ff802c942301f424749ff8fda1fbc3e388190a9a1a3436f49ef92720c924d7c5ff0bfa00b249cc68f0dbd227e29c85968b1b1ac4378458b8b1a162c510458d8b1a27fc44f89af0ffb146434147dd85de48e22c5c58b0fba1ff43f08799010a0224043866f0cc2) (q (ReplayFast.packedGroup 6 0x4a209cc7bb103d03c60ea897281df0b0c02b872d0e66204c38391b30c6618bc07780f1048e1c2409c88150db621a2408c08910213b6e1658002914b39949d993ab1cee019c76d93a9114a473c81248a5819211c422f9399017202b403380631f4a42d486381650a4a12c42648f0b005e01bc38d91e51002075445288690c9e218a452c01b002222949dac381025d22961488067002200742148123047e40f4452864f070e25aa76dc46508d642ec23593b327563b6c81891cf82fa4e5276dd39908be11ac05c80ad1cee436429284c91e2e030426090d309c20224032905f21b6018c7db805702ca3b6c2208631239e437c37c90b29db73b6c51253b38c924ec62358f72a75f1e04194464980ce3da2322c6490d4219129d6c5ab25d14eae0338fc7a12a11ac8534edba26e1b82767cecf1f8e069c76d4ecf8352068c767538f82ca3c9a97ec5370b564bf273bd38f08e639dc9d451cf868e0b2c8e753a980ce432a9c7ce7726a701840338e9a9cef11a42338e6780c23a92732c6cd271d397e0de935294371b3c9ce48a5914a23841098a1a9cbb1e04191438b87161b8272dce5d1cce396c0d28e649cbb397472f81a71ced39760d481a31cb94e9e3c1920a827304e409a91c0a74b04442a853a380ce018c2348fa5274305948124ea780ce018475386311d354e7e032806300c23a247c7816520194e7603380630a6e15e29cdc0611d454e663629148a72f02e405691590a494e5605681e6a12f019c84b53938f020c929c8c989108a075c4a4538f80ce01943398648a28f20dc900883ea0f741ec8a3538d8fe217728b3d1670a954e2e0328063062a0d929c4c38d22194e1e0338065270b17ec32347d58d7e1f548c0538380ca018c1db835ea70304448c1537f8dae4aa2004c2c30011204e1618812a2d706f40df916aa2d345a41e252678d4e1aac10647c183de0b3412445098a12499c3e053778082035403f53758032007c012802b21da156a9b6c4fb08ad4da61fb84a6a6cf1b4437e535f801e1dc4140414b837a03b40a5533781ae027a92cc54121f3101435642a785a20a9c87c524d83ae492641886e0a3470f142a687c90f4d3ac627b840509510d662e391bb252a4bac9bb8eb10bd246f41ac85370d6615cc2ab91030c761ab28a8d15122af043408b8aa0a2a329540878bcea28f212c08b8836a0f7043c08688c2a0cb018c0ab8021017940ee2c29151035d3d3e04a8f4e9fd319cc7eec6cd0df53f6635c86da9fa714dc36b86ac9f9b122c92c848e9f831b5c2bb4fbd8d1a1a3c9b44f758da20edc37f443b8a7e165c21d857c9eb314e42f2859925664c0a7aac5fb0c313d4e36b8572884f0c6408e833c882f105c213802c9e9f06cc8a9854e9e9700549264f31809a029a796cf2d05413cbe045808f04720aea796c08b011e0bd411582b6867f08ac19f4f2b8846122a791c07d04e120f68348eff052a41ea150c2a1107a21e2762c10f23050a861508ec51dd73bac4544f2187463c1636691a29dd7199c5164ed587da4702762c1d322193ace2d48f229d6314dc2e386cf0aed3abe0f083e69d5b1a5c3e5854a90ab126487248358cda3c82150c2a1106a19ac048808b0cda199c7908a19138e16ac21484d4854320d40e982a10cce4d7a150c8550f961524045802100263ab41908117025e153434686df1d620a8440b4ead8d6219b45118f2106060e6c88386f1098e1a2a42ac81f21de4dd241ac1d310e620d442a4df58466186a42ac89106261af442a48939e7e3cc40d28eb090e3168476a48558122023c36f881710ce223442a880d1146195c32c906490ab024404685270a564b04449483583a63aac449808d032e3fba1c5c8170f02482a13bc8671119074e1c4838b03a62154483887306fa21c41c38835062609da4b1c11712070c94475c78710421b7a462c9ff0bb1219e33288a290ab074c4838878909308bc15b48398616043419241d387120e2c0e9883911d521063699248907b199c49f4839870e0df442088b7092b0c2c13bc10d04eb0c943c3882121dd074e1be838702aa02ac0108013024e074c1ee83d507b2079c13a82771d5a2134249c6b3263509de0108013024e022c0cb839109263acc14a8f5884eb02ac0f383d907aa0f740108013024e023c0468275116220f40868df51e5a065c48185a10de109d60108013024e022c047808d04ea065c77584931d5e0a7413b4493909a3aac42a810d119509de4628f551e960d1c12a8f4e84eb3b247ba8fd91fba0d1c14e8fd304aa3f320e9c021070e004c1be812702aa022c04688ef04f2074c7568f051d7e3b140b0886683a70e1c1be81d30042004c09388ef04f209d4048808d12c616742cd8eab13be149c2d789c71236451c43342758042004c09388ef04f24db20e9c0210026049c477827704ea09e40aa8f530042004c09388ef0122022c040808d1d5a21342d385ab1e0a3b4475f8ec5266e016c0db816110ba212441c81d30226124c75588548927124c24a91c09e0b0a5414c81a91f82097c7de4ead81160234756829505323cbc12f8f2a9d9b3c1414c903a9d8f3afc76383471d993d4e9b685a50cda26c2775c08b011e3bac0d38f529e7b205c3c092009e470244045851909a53b56048808d0b8a166a477c08f11de3b540d281a71e793b56477808b011e3abc0d18ed49e43) (ReplayFast.packedGroup 6 0xa1c0db81b503363dea143c00308be02e4056806700363f44292828709961c6c37885a5234a3b3a38dc067035237aa265c0b9015a117c29280670996392437842879faa4d4c0018067050e11c40d48f0c850f3f54001806700ca0a1c0d48ee6850f3f5422f80b9015a3f4429293530006019c0d482871e0e130438d4287816e0194030801d05120a1c152826a8e37059c064803100ce018c02b806f0e321c6c39b91c703523b047848eed01d2201c40582c7239a47641a2934d0a5e0fcc3ea4fd5815a004491280ad00221ccc17c809e9fa3000c9a98fd10352019c7854fd18346059c03380ad0036004405084c909863f447ea91a5216a019c72480ad0022028426184c90b52027c083806300c244242cb81850abe1aac83d884b067a104411c885e9fab019c7fd4fd1815a004404f81a302ce0324018806700ca018c02b801b05560acc0cd8ff91fa23f7c7fb8fd51ef60fac8e980e90e36473604381f50e0d447636b8368a1bf3eac4f050a18036066a81ec01f0022169c9e84fc78c3211de353855c82731b6c09c84769f4316ac29b855c9d170d1c4024813853a025a408c5bd0f421d02077c2c3019611ac02b80010e0a057c03591df01de111c005824323e1175613c90e8870b1c4c37042cd8f9a00263c383288007000c166800908be019c0308f5d1d2642549dc8465211d000e004845f003e006c00880030b52169c2198385025e0e040944003859a002422f80b9015a14942638003070b019c0308e6d1ed211947b340038012117c16680b9015a149437586ef272e4ae426585ab098e13fc00185af1f56018c030801b0022473c319812f070a0dfc2ea88110ace39cc2328fa09023274c4da89e112b627fc0ea85de8bab019c8128f0b034a3fea166c009000616bc033801b0022428440882cd239e4efc9a990c7204a11bc9d185d5216a21642aa93b4859b006c00885ef0b4e4882004c7c100c600247e3846b1f6e117c00182cd00123a2c81e8fc708ca11ac86f93dd0b5e3eac7b990851026433488581652061437e032905e9f8f002400182cd1d1640f42d780671ed239247e350cd89ce015c0e28567105a000606582c30f5a473438c800100dd40f622f80b9015a1494032806300c2015c00d8011207a11ac9e18f73210a417c7db84c10992032c16181c521a63c5c9a6802f04d61c64199806f02be049a81ec45f017202b4292806700ca018c02b801b00223da483f8fa520aa4f0406581c50586130426490bf1e160224271934d005e475438c829d00de40f40af911c9d174eac004c0611d260b3400190cd08be02e4056852500ce0194031806100ae3a2c74d8e731d12139c0e28ea508c618ac74c84c109923a7c730880f018a0022866c00300c237742d793a91f8f204c3784ea78d4e1872409d3d50bd50b3603082cd1cda0b349d9481180ce4ea49db8f68859b000c40987c100ce3a9c7e385af1f56117c05c80ad00ce0194031825f27aa17ac29286810c8a0b34235905f1f6e437c2b3863113ad0b36033806500c64f04260903d204a3e9482a90cd217e13a416688109d4f019c03086811d36019403386450b5e3eac03180611ce63a24753856713ad428603393cd212a11a485053bf8bc21922409c45f00ce1bc49df93cb278639223e0c6490bc24f6a324c06700c244a475245e188d211ac86c400388be192440993c927ae11a4232846b0bc2000c86c845f08d211942f093dd08d6019c37893e31f8e0194031825f208640c482f8fb7006603240b2806f0e32471c34090df0c621f022f0d3d32172178485b4003a7924f5c234864910264f8400190a127aa17c2001c64910264f249eb93e127c611ac05b806700ca018c7e3903120be3edc84280c902ca06dc40282c300060d0485983cd07794f8e2f293d521494f8622f84650de24f769df8e42a7af192440993c927ba019c22f9095218e392423793d721694f7640993c927ba019c03280630bca42547d29055204a03240b281b721964f8483f82c3000649cc85653e180ce097c81e803300ce019482a806f0e32471c34090cd0c521f029efc2c723b14f7603390c8a7b7019c9dd53d98386000a9e4c8130c92019c03093c91d364f34030845f1bba3a842308e9927af4f4c2f886f127ab05f400d80110662049a9e9c01f002215549e8c5a908654f360308e92a793204c324939b27924f32399c0650e654f3e14e91d4a79b01849e68e610bca018474192b3034a39ea9e6c0ad002202829e5c0611bb94f2628c8812a78f1af43ba915ca77f007c00886b30d6210da9dcc01f0022131c2aa843291d723ac9054813a77e204c9dc93c51cca27f29e2c4411436274a9dcc81327724efc03280611d123a94732862b13f94ee64099399140e4efc232846b13764ee437053c388d6119485d53c1a16a11c486553bf90264e6450380672196399432789fca77b205c3c0915ca777431c23990caa773205c3e38550a763132405046498c924ec49d453b788d23dba9d4c0611cd907e60fc81f70e114c9e38488149cef1c4c36d48a593f6198c50148138ba62294033806110263a6a733c01b00224b9c0934813914a39dc22f9399017202b403280611d423a24733852508c618ac74c8e65144a4c9c40984291381399e4528e66941f17ec30d48138c9e194450747bb8d4e1a842bc473380c209aa319c01b0022)))) (q (q (ReplayFast.packedGroup 6 0x3522a2cc66919ad515e3348d6ea81b3ef4a0654558cca35aaa29d44d17ea19a45e3545187fa13cc254544f822e1532a26c6650cc62f12a25c22f056951268df861ea88f14ac143544580062622a21c30b2409510616f8688a87f0bf4345543d880a18627a9cf530ae950ee36786aca873482c192830b180d50de0ea81cf15714f8e1ce93e2a86b501c36f5433a31a1b82a12c5ab284950c608d802ca85f12bc28784d6a26b176489a86daa6ab07549aa542d86e60d7aa15c0f5024d50a60ea9427874a4d0aa12c4290aad508e001899c9293000c4a449978006265aa10c19725a9507ea0f8d8ca437486c36f541f8cc63622a0ec6631b69506e17c82bc850f17e435c8286922716a4489541789ee0b6ca0b5419895e4fa620283f70c31082e10593e8a82f0a3c01584aea82b05442ba5261861649848ae54138d4e1a842b9541188423d52a07c4090c31503636f9353902e1e043e39352a8174ad42a65409a40a1b8292cd259095d4f2617a93c8854709bc151826ca80f4ebc40b51298a861ab287ed12921f95016166854ea8071f343d583c2a803150c0a992f8a7ff45749fed32307954fee3318c16a4230f2c90886dca7c314a49f053f98cc633829fbc66319f11fae8a687eaa7eb043c90653f38d321bc29f8c4f70d114676294919ca7df113c8eb53eda26a1b829f5d2d522c248029f4c1fd0c354f9e2fc8708a7cb104489953e385ea0af29f0c11723394f7628e868aa33b1aec8ce53bda77a43ba9edc42d047618729ecc517084212229ebc2f924894f563278dba9ecf10447b353d3845e18729e8c003117d4f36117861ea79708bc30d53c9845e0af29e2c1d114f94f0e08b82cd0aa125f6001897ca78307540d653bf99c2198c67253bb8cc6349a9dcc6810c854ede03e8184a76b02bc147802703354ece36286fea76303d409753ab85f21a2a9d4c2f705794e8e6be86631b014e5e5f5866317dd4d965638441155d4d4e8ba854ca69b0b1492353458006265c331898ca6732fdc3318bfaa64f198c5d34509819a14228e6c6bb2399204e01c8812a63b4f0c9e04f598b4e3d627e9c6b31fa54aee169923a84ff0b2413f480f80be203a1acc6cf06b14ae61cd931ca4f7036c050527981ae49e2405c05b1015200606088009e5f0e7c79748678cda219a937c04924f524ce4999225810a021c96a47138e2643c27a9cf53237948861db9366a3eb1b3c37e51df8d560d928ecc0db0149475e367853f0b9615ca098c5cb0261473e027812ea39b14a42b645bf8b7e4d947e551c98b4e15628e3c0e701c617ba894c5e1225143f62f08ea4a1932edc08b8d1a8bc317849dd45718dae15c41b250ad83de0b2c12350ab81aa4aea83fc5390b3141f6301802ca0a30fd493f503d84120a3a7fdc0fb23e93f7e018933883f707ec1284f7b809a027a776c08501da06f48e04ee7a2460792143d3270db9000e031828700063b9c2358fb69dcf018c0308e729d131ca43b1821a905f16ac2ae47c18d3a1a642be46498a56152a077c8c70882235a001c287277e1924143846b08ca42ec14380030c9203bc2358f07206242842dfc1a903463b4a077c00301de17942e982870c92058c07487c1038a139c2b383dd0e821e842df47c1850e11ac86d40ef850e03bc324800302c63bb4083806300c24e6443481850f824efc9cc845f08ca4f7405c80ad0a4a1bc40328ee7098e0f541ba905121560d1c48e47c1815a0f640f540ef850e3a240308003020e018c324816310b206140e4845f017202b43e085252786131c7ef882f0db211ac776806700ca007c008905f21a613841f68e6513fa11049e293450d7210dc34086db0b1a421441083d901de1eac4b081c307893a263e082870c92000c23584690dc2207c3f893c31e0e3c5c0d485de8c9301840018e891d060a1c3248ea508c63a6478381a91cc13a2614393bf1ef601846ee80651d123bb4143800308be02e40568ffb0a4a40f41ea83d91d2e4e54378834706ea0dfc2d588f9022e22b281ec0ad00060a1c7bd81eb1ff703a40568061003600442e985e51d460714273856707ba1d043d085bd0afe469473d81a70b02398474f84c301413dee0308eed050e000c056815f02c23a0c7fd8e9908c23a840f28107272a179c2af8f7a9ff7018400181611d06057c05681e708be000c776806102c23a0c6ee903d1ff60f643784ffb80c2000c0af81611d063fde05681e49fab018c7cc4f0d8e760512776c06127563a4a1eec1c50ace0512143c067212a0a1c9a9800300ce0f7483f8eed050e000c9a98fd1020e117c03393bb1fbe058c065806700ca015c82a8f0d217e0b0c8f383d50e32496c7ea90c89fbf007c00884c121fa4c0c2194fd5838a4d327e8c06700c63e92783c0ad00224ec2776c28726a6000c0338f071dd93dee0f0837d20f53c1e0338e4907ba3c1c1ea83d900ce02b488581e702be41f4786c0cb00ce01940318fa520aa42b4784c2c327b13c1e1ee8067016e0194031907d1f4a41540b180e923ce1c6439b8143215a42847fd926f23910f76033810708be02e4056801f00220f749dd93c10a4a10cc21a85e70ab21a9c12f861a9ddb42d423790c687bb0f7403380ad277614640f54ee7815a475a760c4711c7d0a1e14380672049201e0e18eda8e3711cc8134287850e1f02265c5a509a50a1e03380630036) (ReplayFast.packedGroup 6 0x40da771cee305260a747784ee39dc60a5481955ff80a61862adbc1fd0519487e07d921e9b2b3654adb8da6abfb0fdc016538fabf23d1c9c78e6cabf703a40a255f9abf239cc0b38f86abf305840b18e82a17b138c85e55f782ae0d923c1c783064557d67f383c11f9557ce27c8456abe340c475290851f6e201482f55ef88c63a6aaf6d2a526da1a1aaf5c14f030956a6aae859ca9db56a4a768d7aabc71a2caf18684abd3350c3328d14abcf1b54af086ac81ff03fc3564e8f88ce11cc74751298dae44a2af2c317063200b2af0c31b2bc147a602691e8abc713c429255e1863a00b2aefc4ef0a49577683b90b30722400a000c05d0001576e28285deabb3109c19e83170059575e36b8543063a1ab28ccc6d7233157560a8835eaba70c7c35655d180a210cc09683152395573e07b80f90d595736186830b1809572e07e8578ab9318bc38455c78cca2a4a250d1151f02128488f55c5a43e15e2ae1cc1914fe04f467755c180062202adfc24b06c956f61fa8458ab7709bc9a38268ab73147c24655b789323552adac37d236956ce09e8f98ab63567c19b5309a6121f32ad7c41308223452ad6c5c90e0156ae3358adeab5314ac2968d72ab4f19a45e05537895654daad2c6d30d5a41f6300907c8edb107c3b655a3883215728ffc1c923fd568628b919a956b198c55a559f844208c4016559d870e46d2aacc6d72ab1566e3338d00ab332d943338dc6ab2f19cc7f4868524861a0aacac66b0cc62daaa70c6bd29c1564e3318b54ab230c142908686ab1f19e42e8558d8f9e2052ac5c1d71d06058c7c35567aace1dfaac4c6c306161a5aac3c0a90fca16f2ac2c30b02220c92ac1c30b0d861fea1bdc37b0dc956062088648aaff45bc991d32306491f463c087428ad704f4361852d0b6248543e8856aaafb472c21a557b87064432abcc5b10bb11226345826109114d860889360aaef098430d55758882432aab9c0bb05b655c68fa85d10e0112ae27a84aaaadf1504356556d89d612aaab5c6671b0155a656786671775559e8a68584aacb075c2ec55638a5a16c489e5561882e1862a5bc111296d557e204861eaabb13d425453e78f8a1ae49f3555b8cf21444341555986ee4662aabc5852aab16bc37f55538b5e3fa2aa8d5510cda199457755519862553e3338ae4a26f44dc36f5499a93219b43328b42a93335243338b28a9175264a45511d82a24472a97c017005610ca996c6b10bf64cb2a86d52f2a19553611a861eaa97106c30e55498d7a1ae461e54dfa9be36e2aa3c30b0d7a0d22a77d4ef1b1955166d7852b1b05550e0018844aa830184031818aaa7f0f8412f83e2aa7b14dca1d553b81621742a9cc6bd0d76304aa9bd131243e15f2a9acaaf09322a52a99c66518cd50bea1784d4a93b0fdc254548fa93a523aa98c6d5049e17ec321517b8a4e1a548bd552f8cce1994597552d8c8e190ca95c4fb08a954a62118f54a2f745ec2ae55278e161222a92c6b90d7a318aa91c10d065154861fb84ac8fa31f443ed5433a8660ca2a8fcc5f2a3b19a4618551b83aa1762a8ccd9f0cd62d32a89c8170f02544c335951795de545641c8a44aa27317c41c8ac2aa2307440d6550f99ae19b458a550d9ac619b45ae550b88521862a84c66b1629541e36a86030d59541603e8488a42307549085503a2da1b7aa80c051086953fe083915ca9fb17fc111861aa9f714e42d18556a80f1b7c1079406a9f317fc113861aa9ef19bca7ac5f929a553ce188800ea9e3199461647118e221b72a77c667168953b62948d94a9d704442a654e98822152aa73c6651791539617c923ea9c7014c21b50eb839243aaa70c30b101a462aa6fc66716ad5376088940ca9b700ac144547f8db251faa6cc6990d361902a6bc51f0d0d1f9e9b085508f6f1f9c3db54d38882193ca6954d584be1a2aa69d4d30dbd1fa63f48814a9a720743fc8634a977198ca5d54d18bf2533e18586c10e1153363358adca9970c1434554c9a5761a22a4ac6671611288630f861b085a288259fcb3f292a19ac6c34b3f967e198c5a1521da43a1a2aa63cbfb0cce2b7aa62c6d506c9502e294940b22b9530e345826121f953063358b6aa887510c87754bf8616481436f54bd860a02f2a5dc667162152e604981b2a96f4d849c054b58a3217b2a59d45d295d52c63338b58a95f2b6456e866b17e91d2609e87cd0e9205a291ec305247952b60ea81cf14a552ae28b868295b3198c3338ad8a9531b1437d54a795a6199c5e954a589fe528e3378688a943012c053549f86160c8a87cc40321f152763328667166d526e1078a0ea933199c3328ad0a92f147c34142178ec6085aa4ac6630cce2cfaa49c2e12465524627b80bc9ad352346b4866b0cd22cd26b4cb630cda35a2a47cb6b0cda35baa46c6650cc6199c598548b95ba19b45e3548980960282a38c30b28e1521e3328ccca90b19943318d46a9070b8415a54818c963f62a3fc117281a51eaa25c2f9289551f633286631abd515ea2b8dc6a8b35164680547b8cca198c6b55479856a0ae4345822d24f551de332866319a551d62028604a8e7045c7de9434a8e3083c191546f8d421862a36c27128d742ac15e5469a7e212a2a33d3e909514fc627593f0a8cb13ac25454638cca351aa30c6d10dfd517e5e2866517e945d68ba854ea8bb045ca06545b8cd2)) (q (ReplayFast.packedGroup 6 0x22524b0c76702c2241409e88592732281c03280610c9627ec4b088cd04660e04136496182c224149cc8a070c9e262432589fb0e22158435d830b0dbe205c40a87c72b6a17cc38447118a5214b44dd90ad13cd05863b39399140e1aec2b0806500c601849ca837706e60db4001885912c223344c490f1102e20843e387ab0e22192c4fd95b50d521a841b483a307860f141708161280e09aa388d3952732281c1bb885921e220843d588170f8e1e041b9896106da23340018989015a07b43b386bb0ac2019403180610e22500c1d19433064a083c184826b06d20be435088952b6a084c4fd540382c60584742471180ca018438883c505c20584135820f28654e569ca8fb900ca018c1af83a300c209bc170856105f22254a01866b13f5500e4b09445280656d29cac06500c63eee35486a106c93ee60328061060609ba7cfc30d0e110d0e7dd86f50de63e7c7dc83430ac620323b3c06700c63e947ea9395070223341bb890506160e1c4b0939902be595c50386bb00c6018473994bf26fa07bc01983ab0ece3eda9cacfd500c621649ca8f872cba0df40e78960acbb21640308063272a4e3cb2cc0110036049ab2bc06300ca3e3ab2ac5a30de14cd699a8070ac7b0c4c1d28348ac270bf434255b593a618642048423226626eaac6c06700ca018c36a96130d520da2856c42329f50dbe1cf831506de0ce2386c1ef0e1a42b29e4c39d279142f62d790bca92f0e6cada476d8b561db2409c0c510250d662d38358a2d71b2c1bd45bb80b616ea3bdc05b0ef506d60da916a9cbf021472f53fda7fa482a9b0c5a70be143862d0963c92db4e04186936088f311e4a4b48238c02115223cc91b0a2611e494a83a30d9e171c41189170a463fa4b208c192292319c0e7896c88f3144c625851f184a11e43398c6308b611049cc8c2518ce595486547d3808601fa23ccc2521c2208c28991bb18964e6463396550d7613fc0af815b2b1a1c0478285af0b8a318c22d8c53088214b48128fa50ad205943e987b908f1563629188230a26246c48b83a32c82306487888210f56073c1e2531f873e4c7a411d65914ce208cb2e467f8d9a19fc37e4823a92e595c41185af252a312c2e28c530a5a4a54625851f1e0a30946319655230256347ec4823acae4a5462586bb292e43842f585a918621b7c40b87c70a3e208c6125657acbe319ca4b90e11236245c28f8519184a30c4b2a86e1102e1f1c41185eb0df2595a411c5a10b4e314c4118c3eacbf59641c68a66acbb0e34633565b841e09cc15b5659a21a319ca4b851f184a59548535657a4861a12b2ac91b122e193c6319653ab2e3c12b28c61929fa105ab24c117241554961cf86f0a993014421954978d06525c9cc8c66a92f525c94a8c4b21c217c42f785a10b4e16a42d78c53187e30c429694c90f8e1f64324854d0b0a160c0d184b32059532635d918aa92f438437c85eea3f303948fc53f5a32a468e8a1920aa1c3438448d8917292e30fc8d185c50b8e314c62594c90dfa3c144ec8c6303be1afc53393f52c9153268d185e50b92246c48b86f92991468e87091a31236245cb28496daa4a25b2a4bd0e12346246c48b94972ca31bec37f929d05be02f407285e8a92f4384a4b9648ac97078cb205497a3460d6462585c518a614b42d790f1102e1f642c2819718154386a4b86c518ce592c60c86cf18961adc0e490e1187e14a490d86df05c2205c3e396510e02179434456519236245c2a6810f14ce077c4ec50e1ac96306435b86c518ce072436f881d10421ee43d583cb05c21a8c3628c670d9e312c3668c632346155c20496510bd213fc28f90e118495946b25925b0de61a22b27c1072391525e3628c672c9630643668c6303920e8c37a9496ac9b20c436e54979062465ca4b8c24ac971b1463381e10d6e468c53392e718162e04b22c30d2883043448149d98cf227628d1c5e30bce51048d1929d0dea1a0aa20c5e70bc616842d38c3f2882314c48d89170dfe1c049d986b718ce4fd453381df0cf202f28d1c5e70bc6591460c94411236245c05e81df14ce169c61f810f07461684629852b0392468ab24d14918cd5106b2382d32881591e33d8700ac8b169c61f85a118a607240f08a6722a6302a251c4a30b2d454e295810f0a9a454c8ca564385aa48eab20c3b9017958fe0f183e2ac7b17142f64df58bf637d2b1dc07d02a206227ebcf5d1d26058c7cc4edb9cf63fcc7eb8edb1efd58e6045809109a957be04680910b394c7698e8e992bde3a92b1bc1530af257cc2bb563586c609541b45633a14a159c84a5129abc244a2b18c14d06c94bde0a892390d564bdab17c6a30d4a0412b16c42d2a9958ae36a824f2a59028e06a80a2ac5317f420e8618ac4f3bc42ce56258c3e186c2fe8432a1c3193c8705623885e5532b04d0372c1158863338996ac3f1aa43508362abfb5804afe561d8a56153ab0dc5af0bd55866008801f0865585e36b81510af1585650785fb049e584c11a9276ac271b54323561180f209ba105c20b051d583e33b828ea433486414780af01760b6c2928686ac1b17fc30d556f8dae55bab05c2bb057a0bbc1475609962a581e3328b06ac0b0a4c1e15603883a14ec2ae56018cda199c64855fd960241863328af4a06f19b43338cd6a067419c83c82951df93bc604895fc9dc73b8c8308ef50532) (q (ReplayFast.packedGroup 6 0xe269d983a30c5a0e241bc88ec8c5b0c340b080ad00c601841df957f03da562a2eec16101e216c441b8853107e15949cc88688acb0c3435d90f111d6205c08387810f8e4c0c900884b041e14a4899880d0c2610242f9861d10bd07e620f862c81e30584056939901e221a441b883b21e23dd440b882103da210c41f87810f561774900806500c64e6c82e8fb5205e201494d83a7078503c607780ad00c642949cd8fb502ca40bc0f683d50dfd03be07781f912224e64470891712164e6435b86cd144a1b4448e830b27320584032806301e2443c7c385d9201a159486087ec921707e49cc80ef1215245e0fc93990d9e2782488c1f90b5e244436290de92231b140fc86cd1222159c4dd491181de07e4485c16100ce03c488790249203019c03190950ace3e62460d39912e507e607788c1117207e42d786b70d4224047d5895b0da223b4a21820f0dbe205c3e3830b2886240c083890b26062552485d1330812184c30e8964920316bc0b0806700c625742d8857512b5235e2d78faa9183058435b86df10421eac40f87f103aa20b61e5881ba926177a3dac3a5075d1ec603380630aea23fa388c20f04d507e636881f88bbb20843d5881f0fe207642ee80d3079507e60b086b70dbe207c3f8951b03f10fbe122863683f307e407786b700c6018445c88ed0616443c8c8890283f30fbc35b816103f21b7a1f7c16101de1adc42186df103e1fc4a8d4343a1e207e640f87f10f4506de3c983ae81df0d0c4b0816101de1bcc35b86df103e1fc48af85d681df25840b080ef0d9e0d0c0db86b70dbe207c3f886a30036066c2cc85a30bb2072435b86d103f21c444b188f883f30c2c00d8011025e018c0308903134e41ea0dbc6b70da21b7c40b87d9015a00440fc839d013e06dc47f890111ce0d260cb9214836f1adc36f881f0fe2176400d91a50616240c0db83a300ca018c0d181a91d8d06de18586b70d9a1b7c40a89030036469440f87f1102e1e4c3c087b10bae03440db86f51e06069c7fa41f98d6e1b3436886df103e1fc440a88170f261e041f783a30dea175c2ec80d10f6206dc3ec87930d6e23fc473852d21ca0c34941880d0cbe245a0dbc0030f9e1e243ec87930f02015c1858349069606dc4eb89370a5a439490a920b24024a0c2b481f907da138401e82c71dd906de3da8165036e1f643c080750e321cdc8ae81a3242a57ea3dac06700c23a743188ea88f6324bc90581a3075d0fbe35b86df103e1fc48ff85d8868703bc0b089610d9e0d0c4e983ee8c5f045c8ae43ef8da21adc35186df102e1e041f786230c5e20ec38894408c5f004400d8127027a000c422915d20f6168c3c7855d0c5b211c211866910bd188e47f884f0a6b0c2ca2043ef8da21adc1f7830d0a6a510442745358b6224041f8c5b1027a214a1f7c92d0b6224ba1d7c30d07290d0e07789610d9e0d0c36888ff06161b344eb83bf0d6e1b7c9be8817102a1e043c4834d048a090c1d7862f1fa10ebe0e38003105a015c7e884e707de110c3d887b50f3a1f941d785c12416480429a803d0e0d0d0e36886cd0b5e03bc0b089610d6e16c42db8623122227b418590f126fa20543c4834d07e214a41a189c087e30b2c3e780030ada07e438483f11035188e4b080ef0d6e18b436f88150f121f3c2b6862306160d34317c62f29c1188e35b86df102a1f3c2b687110c461adcae4462380ca018c38486231f211c46368830d11cd18b603380630ac63e921a1c6a3121503be0b086cf0d46231c07785af0b6223241a185291216230a1a1c6cf118e03bc4b086b700ca018c36f8817102a18b47c787cf0d6e15b436888ad0d9a235c03186310c5e18ac1a1462d8d6e1b3446b86d1115a1b7c40a85af00ce159c09e88370e220d141c389fd0dea1c24316909a8e2304f441b83870e2103be4b086cf00ce01944fd80ef20a92256294856881df1b3c4b089fb0da222b446386b70dbe20543c480ef0d2a15941a640ef8d6e25840b086cf118e1b3436888ad01de22fc36f881f0fe220543e788170f8e018c030913d106e225446191830bb2041c0e489a6912b1b3c4b089fb0d4602e4032905d0f1e174446094fb084622524fdc6d1115a1b3446b88c70d6e018c4fd86310c5e18ac36d8817102a0d0c2b283450e1127ee36888ad0d9a235c033806500c627ec37986f71f1a27f6033813d068e20dc1c3908693f7019c0318fa7212e04f41c3883692c325849cc88e093cf27844e4806300360044434812d027a044479349d3870e3ee24ddca2500ca018c7c7862b1f6d269e1c38182931313fc2434961a33e1b3c4f08fb906e60e1c48e8869027a21a40b080ad00c6006c008812703ce07440868f1c9217168c8508598920b16ac2ab48f391e619a448548d1a2da465a466c423114b230444ac66911a121660e495028ecf045c2a844398a7e21620b0c06700ca01840018989091a122c3b3851704d6269c0b089d3003e004450d8439045e19b444a48598b9615f23b3c2f9112a000c4c4806700c2123428b866d134d0586452816113fa1b349c3471180ce01948238567209505869cc8a0702c224144b08767119a0c2c001898910b227ec3888287140521669cc8a070d7625840b089050ece2334185806500c247ac107821304d60be444a47678ece0584482813d10b20194030838104da08cc11589fb0cd6) (ReplayFast.packedGroup 6 0x211606591db00e118261b887c30a621a9c30c860f166114c69cc8b3701ee2cac51c833715a21aec086943484930cdc5689399166e1f0c07b8b2b04922cc430f820f21e2205c3c0872284930c0c19b8ad127322cdc1b88a3901ee2cac3258b3321e2205c3c0824915ca0dcc12788e704d109269cc8b370c960cdc5688845042a084430480f7165604f419b8ad106164e6459b86bb1116221c878937d102a1e241a682cb04921da4a70852f0a621c1a422c33715a24e64a218b3686e31f0c9cc8b37066e2b44444888d00fa0dc45838303070e09bc138820f10b22cc4325884516652166181807d070e09c41378f5525ea2164466c2dd03f50dc69cc8b370f860cdc56888cd15ca510c10783710c3e2cc21b8d399166e2224446864b06e1233619b8ad101ee2cac9cc8b370f8601f487888170f021aec444888d06ee2334598864b1666093c13688e7841e1c8a466c37700fa1864aa694fd0c3e1aa435085fd005a083c0a6943506c6041c1d190eb0305216603e837706064bd4345826f05ba14448c447c3a7322cdc3e18b330c962cc42118b29081203dc59587138e2644ca429c6730c811f0e444888d2ca51c8e9008af481ef4e6459b80f70da62ccc3258b310d42186c10786d715ca1adc19b94bf15a103de07b9399166e2c5c44688890c9e0dc6b298b3281ef4e6459b8889111a214c599864b0d722cc4a7e837108961124391807d0f862cbc07b88cd082e150c42c48cd80fa1864aa686a7005a21660a78577030a16bc42c40f78e460dc42249399166e214c599864b166253f4444888d01ee2ca4b1194308f87147c91f921d297903de9cc8b3710a62ccc3258b31066e2b4407b861f041e51ca07bc72327322cdc4298b330c962cc4083837129fa0cdc5688889111a102420b91030a86053c07b85770aa21f343c3915d15ca0ddc34186f925bd1c8e1b8844b27322cdc4298b330d72192c598833715a228e44668b290222239c095847f22063d747368f6f0e4653547a64723819a117c019807128ce1c8c7b687c309b6142a473c33715a228e44668b2902224e6459b94070c3d233619b8ad127322cdc29b84230c3e156c107810728690dc69cc8b3710a62ccc3258b3129fa0cdc444888d06e228e44668b290a6e108cb1185792256156a1b8c07d0916105c2a18370919b0cdc56881112732503459b4853889e214c6b448ad80a608fa429d399166e0cdc56885fb141e191c1078845849e510c5724337866e55ec59b46018d52186a19bc33715ca1804599864b0c9e2cc458b8233220e186c20484230d52211459443fb87020fea422d0ef102e1f1c2a88107021e211419d4339abca00b408c8338908b0e0451c483f8b4e147c2f446e5821e15421b8c14f0af10cde19b8b370d960dc219bc31506da180419b8b328c0337d46b4437186e21b92228c60108a2191a19bc889111a1ae4325864f16622c5c11983370676186c30f94fd0dde041c20b842301ea2ca4202920d165920ce091855a87f708cca7e91070c360cec1fd8051023200b2202c6a70b321674202955c905b1fb4416477d8b56135a388c273250518b637785588bbb0e6c2ee46238a8615e22eec36b253115a61ce92dc8acb18c43149098888751eca2b43f3a48213b42b943f18336006c96243ed80b2489a1e9c0d305ce142c3e1877c85af023c16b80bc87a313841f6844283e711f495841b787a21bc20a0c0db09d6130c0508019094d03c60db87a48173168c83f4057aaaa1762002c057000a213c03180612cb23f5a02bc005109e4e644f088c701de01940318057017203c41b4958d0612275c35c944081e300149cc89e1118e23fc35e862281732784463806500c20f4c1db88ff0d7a1c44a5f405782c20014427939913c2231c4ad838f125a0c3405c810711d655fc35c80568173213c05681ed00c601849c74057874656344eb4005a73203c40a0830b0d86000c002942328822112002c0f1000a04f4434856500ad0016078834100c63e641c780651f1e018473980671f4a050418580ef02c23edc05c86ff1f6a0e8c1e985b91f2a4df441980048173019c030848d09fe03c41a080631f320e3c0a081610172006c00885af0ba207cc09689e71e4e0fc408b884a87e34e3c87881c9271a207a0f9d3030b46399a0a0c0f10d8603bc05c93d1106e04f49cc88e121e220543c487cf115a16bc2e8913d0a4e14a446185dd29f504fe9bd920a80af03c409f814102c243c440f87f1102a1f3c3c488170fb21e4c3c08837061620ac36180ef0172015c2e883f110a61bfc29690e5074620fc8a385d70bb220342b484e107e6551c941862d03e60344163803d238122b637f83a311660c4c1a54389874655521a1c5af0bb103c60b080b9015a03c42d785d127320d0c0f6856500c6018400d80112bf24e3c09694fb0a720e249e885dd8f1e23321c4c38912e6250c0eb920b22f21e121c4d0f10c5a207c3f8956512410d0e07885af273205841c4883b068624722b2c83710d2159441f438986e64e0a078c0f10bba058405688e7071222b47ba88b903da075c1ea48e792023dd44734901815a018c030801b002207b4402c127271d0f56033806310090e260b0890101de02b4033806300c20e241ea81ed2bf218b44b981d7100b3e1c2b390248c5b1aec47543d580c601847ba86ff123a0f5435d95f911d5))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec33986cd25a219020f9c5fb0ce63fa436681f30c81132e2658ed1252221244339387110a193c4508a0f041e08cc511898128e622424c0c66728e6271a442c8850cce266a424c4cb126e260442488669303132c49b937a92a314ac7a744cb89962544331866b1145254694884cb0ca22544331899a92a3132c9d585170cd2198c4d844cb8996022c047899311aa254417c82b7041e24d40cb91ef07463c144298981248a26b24c9ced912a322743338a1891df063495b818490fb254443e44cb91de3b6443392910996264c4f58651130e145c9d593729327132c4779291126e261c3278df513e126069488993131e193c50948ef80260084477812f1d563cdc4d248ef91de27cc265898110ce262e055890703d526062658091011a16842cd85e52756219a429c6690cca2862265c08d012216942cd85af258214fc2938eab2522022c0128eb30996145c93f8853138a193c4c091671315214e35386a310a527164e29167140127ce4779291134a3f244f589f3126e261c32789f10bf64f2c9b74fc99d664a440558651130e56840f54f37a52202449c3876d13d619444c348ef91de3cdc4f948ef91de3cdc46f4ed185f22122477ceab11de3b447e4865b138d3f26a2e92909e6f23bc32d8ed09dbb14ac087854c92bf43bc8a590e892a325c44af8951124a3b2613c8ec89db3022c0478ed89d930244045808f011a02547778ec90932065c49f49378a2e24da501c5bf14053b46048808b011a3b7479b8fc903523b429c6c0210026049a79bc0910116023476e8f36a70f16ac2149638934b269433289f2a707108c951537d8026008c96f537b85f2219e41a886701ed1206240868a93274a44328864b13254bce4368a0b1d5627340558021002625dc0f681d70252043c7a352df85f208fa93ec0910116134a49bc0910116108426841f38d9a17ec32186b101563c147aa8a0f0d061a1412a847d24fa07cc2638261126e07ac0c551678122022c269963909fe10248b352dd84aa0ada968c0b5004a19cc8dd86830a3e11527f6c1971fd94a6e4d9866514594a66181923ea5234e6494882f91092287c342868b0ce628a4326899f0a2e19a44d95291a7323baa76ac4e11da93b3eadc81ea93fb3b3c4fe528384d6283c12848498116023c42440b381660a841de527585f20ada913c6d5244d493e1ce92d0a44f093c32386a906c1074e1b981d2a42f28b43318a1ea41b14fc2cf51ff805600a418f51eb849e0be4134826b06ee4ddc15b868b0d0a0384b07801700fd11de2d5842908ee4b922a2c0290a8a066c96051dd8576036405051db8bfe089c97251c1873e08ac15a51918b96493a8c4c31102120c928bcc25b030544ae6ef912b1ca5457e90b8800a28f023405e513d920e0a82895c4691c9939763fb8e5d0d261852225c44b0af107de0f781f7064544a635e8775293d446616f91f89a33045c68c4ff5891612347fa90eb89923e7286fc6b10d5e1ad408b8bf68a13070cafd44b7896e142286bc3771c6943164ec91baa1871af4b2650538b9e4a721f9d0530d321a741f980bc9faf148c7eb50c181ca1a2a2b9c683243a414c34c869d223202f427d857297632a140868bb0a15b1ac435991dca14313ec341484d8d661ad4426509b8cd230ca84bc669179141fe33d8684a0b70ddcb1d50598a42532a829c6990d3a018c0338578a0970bc4126826ea08f3cd4341502f8a421a2a33bc67723f13fd606d80d509193f5e0ef85f09fa31bac34e80b52bde17422c8c3a521d20f0c13994828807100c2c884ae9f730e741db92d09f23005c93a4f8f8196474a7c6c049014d217642e81612ca53d3608392e89e8744a40164f3589fa590a78ec26904d601f41c74f03861e0c92776c05901960b040544ed7876e4d9c1f281dd13b13b2e29b96169d8f1accb2a40a38dde0ae2020c04101453ade29b92e90aae014448b4ea98a6e48e2744d2eb0b4e27ee028855693cf3a244f389fa9d3b0db494c4e89835227ea733c0c100e12cde16d828e966313b422d4b2fac821bfa596c5ab0abd2ca634a856c95cb17a407285ea940f281c82c90c30c62435a503ca0720a6189c82d4a078c5618a486249fd93fa3ada501cebd1e7206947a349fd9e86069479a49fb9dae068c76549e7834e3f0a4e9ca1f1152084c472477980720a7474488128ebb1d743bc49bb9d2605947cc49a7804e049a0a2c025086903b6076814492c7573c0934911898224424b0c37325e525762d385ea926f0f3c378492f88fa414248bc0f325212446275949c92170254523488b802a222a480c3130729239e029802d083a22b2446c087010a3b22445c0290869221e06f868a89e700ac014831f239503ee07d8156880b010c89543fd89e60ff422e434d880a16742cc861d07ee557202ec05b00ba0d3242cc39d05ea0ad23e1c64b0c7118261ce838723f914c62d085c50b310dc60798158866f168c098424982a2062a07bd399166e03dc59586bb066e2b441248b170ca2193c5988b331eaa17ec507820f297e2b94b1596292c2909269cc8b3701ee2cac1b88a3904922c1c87888210f5614c417081cf079514c6298923f165d14c63e18371049214c49cc8b3701ee2cac51c8b0721e220843d5881f0fe21d1c40b87c7066e2b4422f81d7270245bc1e58b29058a1824abc8b2d0b461574083816d0066) (ReplayFast.packedGroup 6 0x1c645f7919f17f606445f38bdc83235334367905311ba237c12282f3073a06440e483e32c821be43b7d2d90cd214745e342458d9e414c8cf8bfb11ba237c7ba8fe90dfe2cbc5c08bf9172e0e8ca40866b0626205c56e86690f262f1c1c9827305f506461489613233e2fecada8b810d7a1b3c38c8bef11b6237446f866f0ce627645fc80bf0bea192ca408817103a207c3c987f90fe218dc31a85d9048a090c27385af0dfe2e5c1d18901062606443b78392ab6b1c645f7919f17f63dd491085af0ce617645fc87ef103252028dad613236a50fa5e9c52917a545b6339922097cf45b48784bd397a614b46c88be6a53b173494e558daca62fe2ac5c48f24e21232ab2c121084a156aab0c421142145ae189878a82bb055c8b5815caa5f10849e6542d849e50b2a92c3a328c153561d2890103464d0a5ddd295244646ea38cc71927322fea38cc7191fd22fe4a6a8bbb11ba237ca92864f15ca17a48628bdd166255d238ecae50e3952d6a5a851903be276437d87010d121b4416983bcaa4b53545dd87190b4e16a42d08bd3178e2f9c20686490f96207c8cb8fe917f15426087919ca9ab147c38c88dd11be17bc91f868301c62762a5ac5a929691c6638c88df0a262374a6a87dd0a46276434254d58e321464a4554cba566167238cc6830e3213f42d488dd11be532c345471991ba237c38c54cb8fba522a95bc4291ea946a62048f548c9b17d43268634a18f026c2504719a08e17c2223d2b7218d0f76355831b0336589a037c11703590036060802f00de1c6439b87af010601640e284e707ba159c8d4800d0292091422354bf8cc65422a5ec2f929fa08bc34289d901b647f659b82b6a36b13c41ce91fd236a03949115047a08e1a2a3b7c0870edd52761bb836d025552468ff92a8a90715e407995c48fa304f43e8547b861a0c9a970c197039e0e948ca92e1120151ce3318b2486d70edc1b543e187c21bfaa2bc3a312015116189880ca8631834406541780b601640b554078d520c7418d9560a7374b44302913f002e049a33ec6cd0b9219f437d53958842187a1f0c3e107be3cd437e4db789ea36da7a8cf611eb63c9c7368f471d163d429bdd2a908a94dce00b802702514dbe013802b2a5e288421b4887910e01fa998d331021e045c52b5331954604345e8530781ae0292268c4d70b4a12bc26852e382ea0d7a92ed25d0dfd461e23283d1a30e0f4276ac0891da949ee05783bca2cf02ac0f5507f849646623ebc1dd0fad219e1c085a702461564355853b0a7a219a6d5c6190bfa50ba6c8c39d1d8d363e0e895da9ab726bc11c861c9a47012493d4ce9809202823e8c10d02d21f448ae4c4fa5521162621c2390dde459c3f5d3070679160e2ec87eb0b052f5e33486631ab52d46116941a968f0e940e790c293d30bc483f49d1aca253f44d784172a99273e1cf95e5067920be215882e8bbb273c35c8dab1e0a273c35c8dab0bba1af462795311b521af44e78c4f077627a435d8d8f02c2177435b866b0cd22d446ab90530fba455439849cf8d7617748dd89cf17ae1af462186b91b263a74a988d910cd62d1a4e7c5dd23761aec35c8d930d7a310ca988d910d6e1bf41db8ce90df627444e785c9077602f41d192e315524cc4ac88d22a663194497fc1cf24914b8e2ee91bb0d761af462186b70dfa1bec4e889cf0b920eec05e81df00f20ddc971810703194b8e35e86bb0bba46ec62183770d6e1bec4e889cf0b921bf41dd80bd00f20edc67486b91b26093c1d1868f064a1e043d291f70785423637081690e8e207a834d08d20d20e447f85207873e4bfa74ec39f04563a724f6c2b7057a1bbca0b84d28bbb19cc4f6436b87360c542ee836b240e0f7a915c4d709a636de1fb84ae96a7077c2f749f1876e4a524f6c6b91b5636dc35c86bb1b2627b44f890c50a46199c9158b52a5a300a400c8126a583043c0868bca9def024403282dd29213b9604884f501793aee75d8ef71dca0a4c7794f2580b6017c79252b7947611bc74d529181060b0414a91d49faf4a7c7eb80bc937726ec80d51d38a6e50928e0c117232615428b3c41d085e1554aec514b8b4a42b635a9524a0c7107c5965039884640d6989855a9f931a847f04f6b8cd2322a7b2c66919613d3e3318cb4846f08dc092833c9e6f08bc5074ed189be071c3d64ebb9d76418c14c90389d770a7414a90348987130c987801928c918fe1fa8454840b08141ad82508c7b18f431f86ac9d731c648e94eb5803201fa1f6c473019a137c1f6445d819a0fb207fc4fb08b903f607e80fe8f6f018406f80bc8cab472c9984071806601c2005c00b048d01c60668070888b11143db8654880713d42014e21a5c60eba398c0bd13b21cc494e4ad3860a1a2c0708270947728ec74c8469216d28ee23084651d41288e29b85768fd30be48e047c3a9021fa43e1489393ce224a50cc1fb04e11f0e2fa87c29427339c08b8bac94032804086810f15a5280651d8117145d12f64f38f3e89733ad47b244b389663dac25c8eba896712f42598eb8938f271c08b88de93e71ce48f1827e938b014409742bba6fa0aea313c6270c5218ac72746279c42189c70b499b85921caa4c9c04d21592606895846708e6375a080c101033522863358669162d2246973812a90cf567c19d464188da431a0f9c64103e521260ea91948c83)) (q (ReplayFast.packedGroup 6 0x57240cf80ed1fde3b9c1bb95c91dce067c07680cf05623b4c0af839d02823fcc02d8fcb0372030c501817302fe096476d405b81da3b9cae4819f019e0a947f18ff305920ac44468ed302be15841ce925b02fa05dc0c090011e723dfc2ba8f791cf6142402d913101821cec0ba8ffe83b704bc0c440cfab923b9c0cf80ed019e0ddc7f740cf9dce57240cf80ed1fce057c2e98561073a05047f982c51fde033cafa925b02fa05dc0c090010aea3de479c8f7f1cf644c4afd805b01963ffc39d808902eb138c38240cf8ac20a44162815f019e3f2c0be817703023ce47bf8e7b1fbe46e428440cf8372033a0a0c5c724bd03b677386ef0b8e17ac076814102ee41e477386ef0b8e17ac0a0817702a246f40c782b126b505060ba80ed1dce1bbc2e38ae5031e0d640af85d32b9215841cf85751ef244c40a082ed0aea13b47d5815f0ba6158405e80130042132c09790db1ee63edc869858109c62fd20bac0ed1dce1bbc2e38ae502be174cae4856103b615d489881410d0246ea0a0d083210205d47ca40ed9dce1bbc2e38fab0bd62b941ac85d32b9205040ed857501da44c42768bbb0996434a0edc15102aa494c8dd40ed9f56057c2b0857509da4cec0ed80ed1f6a070427182e30fca3bb43ae40ed8ac2057c7d5857509da4cec0ed82c12b920e7c14881bd01da1ce43a0820123c61e84171827f05063bb4751818121490a0e24e8197050509fe13f84e521ba44640098021136e232c09781171ee109fe07687390f7a08040de82c11cbe3bb40628ea31e2a42ac87584b121720fac24f41dba0ea3e4c0bac1c1100d050677386ef0b8e17ac0af85d32b9215841ce829103b6050415582b305ae06fc0ba871f102209fc83a88071f2520468208f8b100f1604271881101d909fe0af856103e209fc3b891f30e763e3c076875d9ce606047cc471fa0e240fc7d681f113e603b20bac56102ee05d484e82c5037e3a4c02c80cb214a02142c084e32b0d0b5e85890af20d607042c084e30b7a1f8c3f2873b1dda03b474b911b1f35076e77386ef0b8e17ac0af85d32b9215840ed90b103820b5c7cd857501da44c43a090af0f420b8e2c084e30b790b5e0bb908883b73b9c37785c70bd62b940c7815f0ac2076c06282d725ee0b8c38f936b1f311c7e1628e5f09c64292171c2d70dde171c2f5818f26d60b8a274c21f045a00b2171c5c72b9215d4898909c85af031416281bf1dce1bbc2e385eb15ca057c2e995c90ac205dc0c0857509da0b5c27482e322623eb474f880720ad13a67da8ea31e12417216bc2e105ae4b72171c0850b02138cac38e5f00b239ca0edc2c502be158478a8efd02fa05dc0c08ebd1d86398407680cb0402397c38f84e309d2479c7878f191dee3ba2067c0cf05c61d740ed52c18552271254fd2c1153e045c5285661acc229bc5245661821a043c5c5565f8a6e4c62b2ec4bf09b61ecab2cc197021a595e8d181acacab17744814ee78b8e3b9ab0dc1c92c3527be1e287a50f4e1e0440c89ee92733c6c0cb87c50f9647b440f89390729464e8c98f1aaca316bc9ae4ee78dde1bb45728ee70bd5296e52d810f021a2f5252dcaa7022e296ab26c10720b5590e8d0911cac770b8415b52bda57a025ab15c3a512013d267a494031f11589e08091450335585e5468663151d58563318d1eac1f2fac0ea8ba6abb3468c03753f7a7ee33eaae8c409279929be08b810d14dd57263778130ab6b565c0c855a38b86244aacbc1171939563660b866318314b6e638866318e904c629f85cb25b604c2ab9c09d024d541e14782b6a99b198c64854938cc606429ced3b5056d2e06077939c957b2e0467d81cf157950761608828a7db3ac42cb53cfa56a0c9a9e4d45d1b0d18ee31d8684a5b71b3c2c98576a433063c96d51df97263264a2e8cba9f531a9434f86ab2079173e2e78fa8a3af50746dc51b78236048401647d79b52198c6d64545870e1f5a252c4a50a893bb60438eec9ff73fec782407188e601c25d5c69b175508de1cf8236a2e716acad1440582e210127dcc3731f71399e0178e6688a31b4c22842d780ca0b5a44fc5a3113d414e3679052911b020c4464e898a6e3a22875c0db21d5423615495d083fb07f490c50518d76534a7fdce652b2d2fee1dc957297f30c6ca8343ff87ea0ffc2ae4bf5902257ea5f7d12120a2134a50cca1904dd2f7606b8f9c97a7035c050476b809e45ca0a1c12702560144a7d40ed837a03b2005c73b0ed6002c0a14bc7818a4f3a2cac595223d28ee35191de888f28ec22390b497571a843548c4e972f0fd48db4b8183a2075453f4add9586237e3358a4491bb048c9744719a7da1e8a0c8cadd27322fec38c8bef03222eac46e8bdd0d7643c440f87f11036486a46ed39917f61c645f78add11ba237c5c085af0bb21fbc40c86df0d7256325c0c71917de1b3c0c88bab27322fec56e8fe90dfe2fe41d186b90dbe207c41087f10f56177ca4983c895bb06445d5871903aa2fba46dc5cb0b46475ca28889e8edf0e948b5443b8d92172c09893b31ff610ea37bc13d211906460c892f4848b0c1c817419191be23744ec819117ea0c1c345851d01b64f24a454191a33e2fec1228fe917f2520440b85f51eea2e040c88bdd0d7653345e99445172d091646e88df0cd62b7417e8245039215a41dc86f90dee1dbc39842458b5e) (q (ReplayFast.packedGroup 6 0x4b3432d839881a30e74063810d022e29e43de8c1102a21b5c07695c919ba065c02d8cdf05b60c34376875f2bae18648d2882d0fda03443ca87970fbe1624672895912aa195c3fd9653100d03460cb895312ae0c341d7839907460b24aaa85d70bb203440e681a907621e6c3ce873b0152202c28084db1d7e33342628f7c905b1e4c3ec83af10530e242c2475f8be633943af85fb100f1ae4671475f8ff61e543ed83990cb6162216dc11713e60e749df80c7820e1ef437792e9022e031c16d8c3b0cc630fa16dc10705b61bbc9748117021a031c82d91570cd24f5c54940c7845e045c377810705b64ba407687bd00b657243af8c3911fa23e461b80c703aa065c3d280f107960e8c17086cf0dfa40bc4ec475f85b6043408b86ef020e4ba43af40c78f261d5408981172b92016c377810725d203b418687bd073a0a4461c8c3711ee07540cb80f1035e0e641d383a9012609cc36782b724ba0b842d780c707951d7e083952f20b6571c907470d8fda1e940eb870d22dd0b6e08b82da870b19441c294e88e4f1d7c10d470d8712176216dc2db2b921bbc08392e90f7a07543868c371a2e1b5c39380578dc2492440f83a30fe2015a393c9b70c9e3fec6bc470d81da0b6c0ea810902261bbc08392e90f7a0a440cb80f107460e9c1d4870d0e4e30744bf897b0dae1bfc2d780c710b60f2c4038a268e4f07540cb80f1074e194441492010f0a1e043ac87f10f4a289caed83cb018a1c9a414c1d5032e03c41d3830d10ae1b7c34688290f4a20b2414c7930fb20e64414858890af07541868817103e20843aa87930fe21eac51383992bb60f2c0f887788e1b075418686e12812205c410820f0eaa1e4c3d58a2707320f2c049849e85b71bbc08392e901da016cae482db022e065c6ba42db822e03b4ae4805b0e1a1bbc08392e91a32215c1d383a30f7a30e408981090dae4d9c0cf82db03920f040a883772baa45e47f24857a3de0ebc07887950f2e20643ac86e1232e183c0d488651afe3cdc6be42db8522572402d8d75137226f40cb86ff0b5e216c18681af01260b6c1e587a50f021e4c3ec885685b70b8437f85af00b657246ba81970dda218496a93eb0f2e083c3ef82b70b0a0b6c293903c90c30b8413982b7041e48043bf914d0b0e196c6c0485b861a1d5c3a99141229a47b442bd2010b0a161c1cc85330cb607c49af48298cb620a2403c2e10b5e572468b8197061a024c40385db0fda1e043c992012cb60e62403c0930dde13fc25f8d0909ae36dc26940c783aa1e943d487550fb21fc451385870bb6031cb2e40f181e20f12386c70d01da1ef408395c90522045c08681d5100e215c42d8a650dae218432788d114c70e24924486190c23fec560485b820e1ef4076870d022e043414895c9100e215c0ea839f10b63cdc083933125fa297e54c8665158d216e083864f232e2344924881f0b5e0e8c3f895db14be4bf442d8a6094bf297c42dc6d70dfd215e5468a8525fa21465418665151d201e303961703aa0c3432886e12812492440b881f1042084433183a707521d543c987f10f564b3c2ef83cb0a06141c8d891d525aa065c428470d81da0c343de805b2b920434531885710b62ac454586d7032e044c084885d15761ae432791972812205c40e87930fb21fe41d783a30dfe4d9c2d7866f0b0a1a44299870d0c6d03b608386ef25d203b23f2c10d14e11d761cf805b17222db452486d7073e22dc3ae8ffb17291d761cf81d5170e1d744688389249903b6377839d073e1f94ae4805b0f7a03b436b880717222e3c5c581d50a5629bc204854b0f9a1f1c3d58ae58fda546c2d788d991b21bfa537c39f0db229bc1cf8807171657245c7852b00b62e44377839d0fca2b945c394e90f961f1c40f87ed232e546caa98b9495cb0e7cb3087bd2c9a03b2403c117100d29be9e691de900f1bbc1ce839f0fca016c64b81d50f7a03b45378151020e1b6482d8c7b100e193c3288c9b1e6e477a403ca6f06ee1b641cf92490746565cb0f86632796477a3decae50dde0e741cf87bd0fca016c08b880717212b96377839d073e1ef43f2810700b64ba464b8807868243bc40f87f10d9e546c2d7925c8fcb041c5c2811725d231b23ded5c9073a201c1cf87e5022e2e8c0cb852b06261af436f88170f2651143de83988fcb016cae4839d100e1bbc3f249f38dde3d323f2c1070fca4ba467247e5820e1af436f881f0fe2205c3c986630cca1f944f9819719ba334497e8cf293e724041d192e919be59442ec47e5820e1af436f88170fb21e4c18987e503460e8c1cc865b25d23374446c6cf10231bfc2d785868fcb1af43f286de900f0e9487793430fcb205c3c981a312011ef632c81908ebb0e7c325864f176e1d0611782f90c3e1a1438fd4f90d161c1687591fc8b031b3c2e3925c8a130e9486144e5832e35ec08b8be882fb05f430c449f84e658ea24ed19517d10fae0cb8a9e85db008409342e38052006409742d79976198c65f42c182a604120edc011003601840ed42a586120c2c1868fd317f90806aeb8fd3024e0804af04283998a198c664427fabe61eea11dc7dd0d1508061fa8eca8373065c08b95d882fb26bc11d861e82eb065c0ba41778cb633920bad567241505ce033848d1291016e377805b255505065cc8117193d03b65b681171801033e08b919280b7) (ReplayFast.packedGroup 6 0xe740df839f1242249429b92e90aae014410085fb25b508ee29b92e91d9646dc1fa8556837f572402b80c7000f075400383cb24361e943479392800f0754170823b000e0ca43c287f12466177a003c1d513de0b1430782db0dbe1a3c19287850eb21fc40d681b3259e546c2ef81bf09be12fc5e380070ef10b6e40b881f0eaa1e043f881b31e06177c25f8778847707544f782c505c20a443709433102e207c10787550fe206b40d9951b0bbe06fc0498039018a13fc26f84bf0f6624a44f68688828f046c1cf86ed09e61dac8db8209056d04ce64686651971015e063805b2b920e7c1ce86ef0dda0b6c02b8b91170a2e3c0998b8b0a6e4ba42ab81d5028e0f149a187a916da1fc41c88ea8828f22dc45983a3039a2db4877881f0d9e1bfc3f883908267075478d89ff2a361f342d787ab0d9e236202bc05b2b920e7c063805717c204cc5e681470f8a3c6a0a3c6ef073e572402d80c7073a0b6c02b8ba50266051c5f08bcd0a56065c8a691ed258e1614b1584910b5e2dec11d88170eaa06c404984bb09aa2f0a11dc4bd247250542a1823a897b2ed48cb8fe917d908ee4678161089e2fb4a4089d117d5051e5f08bcd0a56065c204854f0f8a1f348a6875b258e16140d88491097616bc0498bc309a6051c11d91a51e7108ee2a1814f2209051e4e2854301e64412099c05b2b920e7c02b8be1032e233c1ce8ba502c20b6c37786ed0a6e4ba408d8557024204cc0a38817047608048778b7a8477233c0b089af20fa2faca408bec828f1e4c3ec8901072a2dec34a8fbf247104ce467816107460e940e68b7a80af57241cf839d0dde04cc5d181d504761b3c25e814700ad12f69449383178219a45f1423bab920e7c1ce81331746075446588c9018e2f2c4ff823b0bbd04ce16d839f073a031c0cb84bd03aa14cc0998b9f1e36453c8b84133873a0e7c06382db2b9212f429981d5032e1bbc29b92e90236469409986cf0a0215e475b8fee8a031bb429b86cf073a0e7c45e82db0dde4ba445c85570746073427991b70dfe1bf45b795c90236469402d843d224a53e45d385010ce62ea2280c6bd0c961f0c1a38f82839b048429b86d71d9608041fa86a92c8646da099c5370dde0b6c2ab92e902420e741cf88bd1172065c37686cf026615e41fa91b7234207345b795e12ab107361ce839f032e031c35e89010f2a1e5c40c87590fbe1b740d88587039a12ec2804133826605443c68b6e8a6707542d786cf0dfe0e8c49c8b9f1d52497a25ec197232a1d5c3a9875b0eb21f248f687f50f523c6c25e8b9f0bb216bc7548b6f0d9e515c37f4501a5122e7226dc3a326ba16bc17084c5a466176a16dc05b2b920e7c1ce80c705b629245288a531496065c0ea93c10eb61d643fa87a9097b0f141d184b58d9e0fae37f83918b5e546a16dc39f073a016c16d8b91170a073c1c887a70fde0f143d183b1874659421c8c39f05b60e745c281cf2b922e3c06388190e8a1f2487786df02d23c6c3ae86b902662e2c5ca853710810b6e02d95c9073e0e7406382db174a2f840e792e1032e46545bd87530eb21b5c8a691ed0f520f141d186ff0b5e16142c3869507320e1632d819085b7031c0e8821d2b920e7c46582db0bbe1fbc40c8ffb0dbe1ae45f242db873e572446588c9047713fc829823a84fb0fdc9a8421d83a2065c8ca87570ea61d6c40c8745229a47b43fa86df0dc2505c0b687a30bbe1a343478473019a16d42d98589072a0e6404484b51335081e29b92e92546559420a8201236e57841039198839b0e7c1ce8b9b0ca2193c5d38f37175103a69aa9170818f073436b805b073e031c1ce80e90996233c45e80ed83aa015a074c9f300b657241cf80c701da0e740cf80e903d20b6c1f58fcb03a2075452540e984fa08740e480e8843b0734ae4819f073e031c1ce80ed020e0ddc7f7935b032e0aac5d1814720ce0e449244147976619443278be31e6e2f92074d5c9039a0ddc0cf815102be031c13e87bd0ac2087414889e703460aac1598f771fb63f3c0748147007a07c43b2421d839a05441bb95c9033e057c1cf89f3018e0e7407687bd0ac20a447c28fc301d2051c39c8761070a0e8c0cb89e717462f2c5d982b324920454328821d20090e167e1810720260e4480782ab097909f64f9810700b60e7c1ce827d00c2018c887818520f509f61d8839f00b6031c4f9827d05b6073436b839d173e293c0eb8057070a3fec5e84385873e0e745cf86b90c96486c1c28bce87630e7c02d80c713e609f416d81cd0dae0e740878a4b03aa015c1cf83b11ff6295a1d8c39f073a292c35c864b243629541c2c2e1297a1a2a16dcbcd021e294a13ed64d039b016c1cf80c7073a1ef45bd88b116de075436781cd16fa015c3258ffb16fd073606387bd073e07345b8839d00b62dbc5bd81d511623cdc5bf86b92436540c17085af2796414c81789e9251e444a0e6c7bd073e031cae48b79073a016c5b78b7b03aa27cc5ba86cf039a2df402b864f1e6e2dfa0e6c52b070905de3328bc4828b004c0a240c7820e1bbc97480c681a30ebc1cc83a302ee2042063c39d018e045c67280ed018e016cae4839d022e337c66e80d105b614cc34687bd18221b5c96681970212044c4a98957061a0ebc1cc83a3059209f4aaa800f0b0e1e6c3ec87ed0bb207341d842db8d1a0e740cb830d19ca)))) (q (q (ReplayFast.packedGroup 6 0x158414880f11f863ddc1d483a703d6052405f82f70e6e1dcc7f240c5818e310201cc4c5000e572437180d100ae1bbc01c80c50362064c9c192e92512041c16d819709ca426c63042db9b6a081e3348d5c83630c3408684db2afe0e9462a419383aa064c0cb8c5525d20e9408393a6832714dc0ea92e9020e139453486cf0236155c8d282750af246f47e540c58072131402d80072b921b8c0688057073e0e7437786ed0dae03140c98ab71e9a14020c9c10d028f14cc90540c586ee081a01cd5c90dc6001c65784c501a215843778291028e29dc0d8869506160c3c1888c0d0dae0434299832900720b6c3d44039821a07542998329128225148b783cb07460b141f587ed0fde1d543a281ad036605a40c980c50072052c8f885bb0e72160c24d870685b71d1c3ac87f105b506c6086894103aa0c94abf87850f021d1c3ac87f10f4a06b40d983cb0326031416281b11906363ca8d816d0b6601ac3d941b1a7064a2465d86691925051e3718007128e14dc068805700b60e7c37786ed25d2155c0a3830b181a06c410041478dde4ba408385370aae1b8c0038947128613140ea805b01a2015c1cf86ed0b120c94606878527fe1d6417081b30d9e024c0a345898a6e080497481b10aad081e10382008a671e0438644db821a14021bcc3791e7d13163a080070dc60e7468186631a0d127695a8f1a878f07448a9439583aa065c0634385832e58aa068c6e300b657241cf8007073a1bbc5f88bad17d22e640ea819701a20e143aa87d9093a45c408392e917a90e16003839f2b92016c1ce8bad17e20754068819111ca23843f685db09fe1b3c829838507461bf44ec86651792026c16b4385800e0e7c1ce95c900b603445d68bf103aa064482986cf0fda176c27f87a511ca23841e382e10d1219ec3328bc905ae026c39842d78dde48aa068c39f073a016c2d780072b922fa45f886cf0dfe0e8c5d681d501a24cca0a0c71f279903461cf8b99032e1e4c3ec8395072e1a541c2858880af554c1cf80070dc6015c5cc95c917d2065c1ce8bad00b62fc40ea8f210e2d015e00395c90dc61b4c1cf839d00ae31dc67b830d032e03445098ce70a5605041ca83a32aaa45c43ed91410f9251ec2a7820f141e184c68141418f2a1f2478d40d1873a001c37180571a0e198c3328d03256e336202bc05b000e1b8c36986ef0282131429b80d1196e250c4a381d500ae30348ae93ff0f0a0b8426d875914ee06cc9748093028e155a02bc6e3000e03442628943128e015c53b853700b632dc0a084db064a0c2499682d689b71e043d28f2122dd0346262814100b6001cae486e309b60342280d1a3109103460b08a0b1b5e065c2728c5b00ae0342272d15d22c258aa262c14100b6001cae486e30da6139465b8caf193e14043d284c48a0314ac3c087c70652153c20486131eaa32ea262c1d509891396905877f0f0a45348f687590476065c6d784db83aa482c3c087a5098b3c841e2423b875e4f041d18daf2a8a555a0a0c05b000e5724371839f0dde041c08b81cd03aa27cc0a084e51e4203c20e6d2e91b05034690587850eb246540e7885c818f0e943c8962a80af1bbc376853717f208ea003c1cd01a2015c00380c7098a0e2a100c537040113163278651097e0e743a08cfe897f132c7fd44bb8eea482a13ac6cf07ea173c22b42018aae3b2c1008ea8839b57240638057000e0734905877f23da453418688eb0d1a1adc2ee819710520e520e6d20b0f0a1fc40ea881b27f906c65c085371d9648e40e6847d0df21a0a068c057018e001c06881b124161e043d287850fe207548b284db27f908762d784c481a306c402b80c7073a0344a068283277e015c063800724161dfc8f6805b2b920e74186839f0dde1bb495192e925122e0413a84bb097e33cc4b4821d032e29f41ca83a3039909d61868274897f19a43318cd68977305c3348c0e840f2e0495182071d96459c23f8248854b01f412440d1ab920e7402b8007018e1bbc068853727065094660866519910346a06920b0efe47b48a6830d19ba0a940cb86d701a10a9690587850f960c3478d8275182106c602b8007061a031cae481b1032e59520d8c1b100ae031c003830d2b9259520d8c057018e001c905877f23da0c341ca83a325aa1e143ac914d054a016c0d880930a0212fc25d888c8a031b3c37f85af0b0e196c69b44bf80ae031c003920b0efe47b418683950746453402d95c90dde4e0c25f8d450a561b3caab44bf8dde10846d542a580ae001c18680c700b657241ce82a519f234cc6d4819724161dfc3c2914d23da1d641ca962b03620e8c62b86d70dfe16bc2c285870a5612ec6be92891abd0a963348057000e031c02d920b0f0e2084a4082a51ac24f5c69a42a580ae031c003920b0efe47b4331805b2b920a940cb8dac854b0c347908394800f016c00382a5097b3d3c65844919026474439742a5854a14dc02d8007284a06fe0df8c8a854b016c0638057000e503464b41bf8cca32d2003d5c900ae031c00381bf00ae031c1ce940d18d908061fa95f2837f015c063839d037e08049de8bfc8403031c02b86ef073a06fc49289210ac20a441a0820118e61ae4a1a86df1206205c40f82a50eaa1d1c3f882db14d64ba408d8121135e4b6a16dc1d102da05a40d681b30bbe0334019814b097e4af2100c6ed0dde) (ReplayFast.packedGroup 6 0x4d1400f822f05f24a0a00fc00d2c425702006c0010702121c00e800d03f2131412f838d041e019c030801f003648fc0778e650c0a1534359848b05b6154cae9454d937e272446189c10c9644a2262c06700c208bc262888f27b219b44d044c580ce0184795448780020e040b9806700c21ccc24682e109fe147c340816101de1bf437d83a30b5e0f0c41387a887ab0be439942db815a019c031806105b507e62a480ad00ce018c030801b002207e409782db9d9e06120fcc3810001076e1c49342801b00340c1c06700c256e2006c00d221e0584000817303aa0e3448e83d517cd0036887817302c2018c03088ff0f6216bc0c29399020e247400688f913fe546a006c123170100063b98067030613143c6800d0ee600040fc884a838b19a442341838f1a0004006884b143644343c6800d10d2058442790f1103e1fc435d817303aa0714a8d400d83b6121c00682db00c2018c0c5871f020e060a16dc7730e3e048c2d388c727064a24452400d890e00044da82db0019121e03080630ee6062c03384872c663f52243c06700c2496c246418382e60724032806303060d7c36883a306ca0f1418493228307060c3b9854d00ce01842438423083e23ca2a6c51f0ee5060e0b981c90ec900063c68773221a05cc033806300c2000443481830a9a1c7c0c581070392153c295852913ea27842e185748a9f0f1403380610f4a1f1c2a784090a3e121a2a6d10d00021e3443481dba21e55020c1c06500c60e8c1af891d074a250a006c06100c6062c0068173030623fc1d2892c83070e8c94a400d8f1a1dcc033806500c601840c18f97210e41147468ff5091a3be492d800d2115060e05b83bc800301843b9800102c2019cadc400183b61e3400081830392550441b86d12715060e2e980ad030607b480d418380c60194000835f0746174c0ed8173030615349c586b7038a540a2a6c9c3118d00062e9854d0002060c39b81c50f350f261d283c4838b1e340b9806700ca018c030910f1f0a405c8058e7d219a486a0c1c06700c615d438f85af020e2312000c54d0306174c0b9878d015a019c032806300c220ac0f6883b1f0a405c8058e7d0d7a43bc1a395031042139c0e287ab00020f222a6c1d502e5060e3c680b700c601848788529102e1f1c2a681070f2e07240c1883b1f320ef43ae4797a1e2205c3e391330812207c3f8877300ce01844c485de83b7018c03081db020e06243cb479b8e6e540a3cbc3210a9241ea0edc3210a92006c00881db025a3d720edc06303b51d9603280610ec91e461d188308f1b018c03089bb02be3fda3b9c773015a079405681eb00c601943c8835f074607240b9910d2846000c16d878c8f2307248869423000605cc478800326860e94493478d9386260a3b9c06300c2062c4dd95428ecb47dc9ff475da11201941a3904885b7018c0328a3b00ce171c97d417392920b6c4b5806500ce19140b9875c85b71dcc0b9806500c209bc17c876500ce019416d476590f62524460806700c2192c4b293d90ec91dce0b980651292019c3aec0610eb91dae2d385e88ecb19b44a6475d84de1a0424641738eca1d744a480ad00ce018c030939907020db40b9848b12e6210c0f688ed0a2e1024afc90ef129a205c33487c712ca154421189548ecb1d740b089491cca25ac033806101de45244b986b902e6122c27f85170812253433489650846255436f9137102e16bc3e38fab2266256a3aec75d12911d7e2d392ec8ebb147c03081728e6f1aec35e88fe89cb0e6c091837f22fe1c7c79684e48e3f0184031818889cb048c95c86ab0ab216ac1bf91c907361c7c27287368eaf34f43338b208e8b0b647d44737860656740ee95e28e5f322c3368afa89cb559419c841509c91c7e18b92b88e2f10a42d58fc68e1b1accae785530ed51c1e36782750af11a3e4ec964123e9080e10182b48d1b3bfc0d4901c8c83001c15e45db88c619022e7d0bb2196118486c45bb8dae15e43dd86ab0b0516d62d3855e8b1343b42ae4583aade3d0a270c4e11f46138c7d344e189ce13847d74565a36e156a299c19f020913968768832899b03e48e744c58a3e121224dc6ff0bd644642f443eb899a3e721d4c44113f90ba6125826680170d1c17482c500161dda140c1f5058e0a0219fc39f067d0e9e79e86da85ef1acc936427f84fe444a16dd0a90aca413213ec2610d1508ee37e8f350dfd07362d485190d16134c06c81b082fb05f4a7c84168363134c7bd84ce83275654acc41498cd619a407b40d189ee4da202dd4250d4e4b9202bc52d0b621f5201cc31d2495001e02d80072b921b8c26280d100ae0e7c01c8cb70dde1bb40a48d830326041c0e641939b5e065c50584e52416316c3c28759232a073c2c48abe829336bc0cb8549022e5924272877f0f0a316c8a691ed0eb21b5c11d40c59b7219946ae40398072001c37195c91b72198c3a08db4807303140c780d10072045c26281d5000e1b8c377819702921f343e3875b0fda06cc049819319061764aed85df0b5e324c27f84d309ae414c13e41938dc6001c9eb8c930cca32fa0a4c03901a2045c78d40c581a200e408b84c503aa001cae486e300de1d5c8a087c91e3659246574039898a075400395c90dc6034401c8d7b193e065c26d95c9000e1b8c553839d098a327c0628377033e05441a080d100b6)) (q (ReplayFast.packedGroup 6 0x16ac24688c782be22e40f48cc5039e231c610836d203522e646880cf1196332c5de8c83039e043445c96569197234446580cf06b222fe3318c81032222fc69348d1819e169c85685751195233e7fd8cc69197033c1ac815f119623064608c7e9197033c2d390ad0ead232636785cb0dfd231e6628d3f1a6631fc0eb94268fa307443e8456b832e15aa45cc18f032e22e469848298a6e20a2462c7370ab1126e24d86fa918714e498192b30a61230669f8d25151a2edc45fc6bb2c8922e629c8530916f02bc0f548b3819a4afa458cb370571229605881e487af0f5c11d488f876e02cc3f6471f8e3e1bfa446c1c723a92226362849b295122061d281d722d245aa43dc26d04d2011c06f807e90c7218cb1f87d490d343040f34867a6e60cf2431c30710c51a3e829868e90c70bcc3ea95ac8e1b2edc864940c814b0364052400180021c322c4c0010b11218600091468b7700042dd449b8002126a2c1c0010b05159600085648477000411d44e9800213a242fc001236d05f6000817c87bb00041ee485d800244621f0c00107c1216e00094b490af0004823484f800246d2425c001247921260008866908f000462148438002501a41dc001139d20de0008d5a90630004772482d80024dba415c00120f920a600095a4904f00047eb468f80021a3a32ac0010ca9206e00092228e63000439848198002579a408c001135d202e0008ed6900f000459748058002239a33bc0010ced1fd600090c48fdb0004b2047df8002592a3eec00123f10fee00083fa8673000419c47d5800227623e4c0011de11f0e00095e48f7b0004af047bb8002567a3d8c0011441105e00084168f4f000491d479b80024cea3cbc00125751e4600087dc8f1b0004962477380024b223b2c00124811d76000911685e7000417940bd800202f2016c00100591cde00090ec8e67345454194dd175d1c7eac786fc8abb00042ae46338cd22a0a2aec5c7237627642918b52859b0b349c0454f822e043c5264547aaf21fbc35d92ca87ab066c2a39626819f4e642a780cf07aa169409880cf07aa18cc2ba914b0ab918ce06783d50c66452c3ab448d8cd21232319cd3f1a4a43248ce438d871a34422a6c35502b5040e081859a878f0e7c582437f80023acc28c87dd0d12431c4ec40cfa732033a074c52b02224f3ca7540cf8b86153c1ea80e90a9a033c3998d2a819f18cc1bf80cf17790dfe1ce86b506fe43dc54883c71a7118ce319871f0cc651740c8471f8e3e0dfc3319617078e34da1bfc37f0e6d1c7e2d492e7019e524a319cd3f0c6634cc1e38a8d0e6e0dfc38f47378002241c17e924f26420774b2089d90a1e1a22319cd3f0a5614642d492d925ce34f43398bb7219234ec18693e71e3503a6074854fac2a346a074c5c30a9e03a42a642d9851e2cdc16c86fc81d318cc07487338cc634ba074c6631a6e350c66481d5032e03a42d785b11fd2349c6a086cf29021e4437f46339a5634fc6628d330c661c7ea2e8bb68c67065c0ea80e90b5e16c469286cf0dfe0e8c9a18e9d1841153e2a785c38aea1d5a04fc1b10b86027a305c5a90a32244c2f884a101ae4cdc0d885c38032447a2bac66b28e5153e1ea85a9215a153c2aec663032251746a1454f87aa16a485685190a9a34ac5db81b9039217c22a6cc7f0cc63202262d4450c1619221b5c6d106d50f561ea8d11091b198c68944878cc6350a1eac669071b199469e433180021b449b392430df507160538f31009215720c1cd212b5e34fa096c0010b8a21c424d80fd8b8a1bea056c0012b6101965d781171a11018e1c383e480c317142f5401b82464c0a008c5cb0aed001620c8904800703f40ab40018002467c0008303000600040328061070e09ba001c003038a060c05681e7000a2e0483d8011003604b47d5806100ca000403192f50df23d42001c06500c209bc001942285b708e415e41c580020194030837d04dd000e0008003070e0dcc1be954311e2125445f40ef81de0cf20b9c5291d5905862d790e281df1aac8e440678b5e1e8a00fc5a3260100768a486a3239100361e284df01a60b140e391d50cda1caa000c001001a000c0b980ad00ce018c0308e65273226444318a25091a060c27f816103da075cafc85df0fde27fc40c89c121e2286c4eb4001a7320004001899d0306003405681ed02c205cc033806510d2075c0e240018d72462c000800d00061e043e3801d01de550c4c686190c3e0b6c88386a7041e4f4498c8329022225f200ec00108121ae4006806700c20074aa1885f091a060c21184ff02c2212c899913711ae213a00ec00d02e602b4033801d0662060c0b081ed03ae007c9cf4331800626344be842912f21d0433695c085b7003400180ad00ce01949c881ed038b403400fd0250c5640c200ec40900061524324801d030658644c285c51225007600680ad00c601840f695f90aa1000600e81c5003e00020fcc3a52c0a43a2000c0ef03f2000c000866912f107e600680ad00c6018431981e5271d071600680ad00c6018400d801103ca2012077c06700c2122a000c0010d6a2cb42d580b786621bc200fc64b0bea520440b87f708121854334866b0cc6083c001806700c2007c2468996803f007c4408f07073e506a00fc3d50a2e222200ec00d00ce0184aa1848d0a2e0712006c00106ee003405b8061003a) (q (ReplayFast.packedGroup 6 0x17f445094c8930b0fe43fa85790c320fd44c249978dae58da4c8c1cf03aa2aea4c7cd1d28ba2ee24c6c4cb062a0fea4c4c6650321261630c92870c3525f60798127009e25f24c1d489057125fe14482cf015e578a4bec4cb0c3e186c217881092f725ec3278aa314ae4f84556497b949a2a1c9f08a8492b7132c4ad49799402199c52c49738d62132c40886550c3125ae7498f5d02ce406a4b2c429262650924adc02d1022106c30c47b18996187c20d87b092b3584ca1f885d249d25561fe868a929b58a421487170c3217fc42f47f58bfa09fa287d10326da1a0a1fec51d0a1e02f20f5c0b103d5018e26583fd0da24a7c03194e5109648c46b447a3a27e573a26bd23109ad018e06786510fea12fc3278d9d0d76018c4a08dc307fa1e8c56081cf2436199417092311acd1e8e0678651097e193c36883fd09960ddc3d18d850b4e239c096849b0956253484e47a3897e033c328864f1b861fd46ce93e117e63a743d147f587fa1b4494f84cb0fea254e42588d092972cc48ec8efa9293147c8ad8a11214249c24a0ccff0c9e331249cc65127a924b62948f9e8f47199c5b044d78cca359a1fec7a3097e24e46dd864f019e36f4496894128fa145c2d5876d083e4f5c1fe952709ad25063d189391281250e3328a9692731e8c49c86d112a6250c4a48d9e9287252c4a180cf0da21ae40ea921b1292199417092451a9d252e36884bf1295254e3d189391286033c434c6d10996414c4258868929b36c46e149438da212fc3278943129736744a4d0f1103e20843f887ab0a89250e48e8d670cca370a49cc0630f4612fc67f864f1272033a496c7a3125a35f46de89431b2e4f845f58e9d2961250e49687a3128336f448e947c925b24b432780cf0d721e8c4a089490996556c4a181911d3a252c6b449439286252e425924492930754a2e921b1b0e0b84922946292871994a468e9d17892506496864f019e1e8c03189399a021994a5d93d719a524b63d184bf0aea3a74494cb610cce370a48ec9e9099623c6829889190964f7405e47a38ca2033c32584bf0f464f5c33486631ad921a6265868b13d21484398484fa27e575a3d1c66b0cc62d9a2a2d51b071245921dacd5f0cca36f2006c6df10421eac40f87f103ae1e8c2ef800d243505263c8868a80c7052403183b50606132c34592f509e223c2031c14909960dcc18186850d160f9403184f101ca147c05e82dd2b75052626592f510d20c0c0a4949710ba1a2a0a4c3030d1612fc97a854510d222442658373109e0c0c1da891d09e221749a580bd0a3a0384569826f06ba092c0a489bb115a4c74546489186e60c0c1da88910d161b5c26584f1017a0384137835d0df2288a448c3030d16132c1b9884f06060ed4278885d017a0f9c06d80e115a61bbc448826f049608fc00a819b140521a62a28373060621a41f24545a5ea0c0c494868b076a0dd426584f1017a1514070922c92530c0c1ba83e51252412c16e92e29253132c34587dd07c913d605c84f51249249e0f09360924b14e42d194ca9243164c906491d876a1442481c3bb0a21240635985390d5923fe476802c8a23144429080bc91fb102489948a1824a228247cc5ab11e615642ab841910bd23ce2d5853b0e6e217c215855e91e3148c05e48238c8a190c27c882291db27ec2ac48eba38e2342473c4cb0a3223864898857078d235e05e88d18a461a2a467d5c71549232e675866319dd231e3318aae91870c3410792048c6752fc31944ed89da4dea460cf7509fa4882180c3b71eea48841f2830109fa0b5405e48bf89be4d3245cc1df1035228608e802c9017078c180c37306020f92096c5a102591d5e18e96308c67566c588458581e6280a2bacd8528ba2fca280c3871d5d136e6a18667164d13161ce82f6891b14ac262406383c2018a1e3c5190b5217c21cac4ff25b10dbe08b918e819f4e640674147860e4552067c36f0aea051c1b780cf073a22e21c6c387109d0dbe3ab80cf028e0e7426d42838da20dd494e82f31015051e243828306de033c1c68147078e0e5445043c78cc6320424682f7000e349c69b90f103aa2084a138be70f5630942d7952522c9051e1c68147019e15d4461848d1d660f1a1eac5272c9d0f1e42d837f8b920dfa1c6c36f019e2edc1c68b210cda34441cac3a105ed0e3663f80cf072a34cc1e38007071a3b1c08385011a550e3606793ad07190f1e69981d518fe033c3598d251182151ca1385af1a5630847f483d501710e560678c7f0b4e0d6469288c31a56065c2968395020e482c3bf8785229a1d642c2961b23290e5606791c90d464a7c69e86651a220dfc4894147828e585a1b7c0cf06de331433583c7117d0dbe31988c71196033c2ba8123215a0dbc2d185ab0cd234346878c79072a306a465c633118e34cc63f81d50eae033c091839f1d8e34ac0cb836f018e3082319c0cf028e2a34319866b146d18ce1cf82f70c65231e06785a7215a15d406785a7215a231c4c78848918f051c2ba8a8c918334cc5f38d24917f19a417b8cc09173198c33482f71a25136e17b838c828f051c243c4871a7d0f5636883d4828f22e406788c7028e136c4a58c691736043447586b9119d136e2ba88bf000e0bdc7638669175e343c63c84db1a19051e0af88b9198a34cc63f8bb7118204343678146918f231c2ba80cf215a) (ReplayFast.packedGroup 6 0x121207fc4bf01fe1c340ec87b511ce03fc42181d9097e1c3426589bb0d7208cc30d86a9225e0fec4808667110621fc58f8a37001a2c12480c999132a34dc664800d151d210e06781d9897e03fc0ec870d80c6192e1cf87e904560be487382bd04d609a41c0937689af1aec35e8c48840b35b426b8c2e83b312fc0ec864f136d076647389010c96193c07f84bf099658b411994fd12b60c641fd912f03d2250c4c881d9200d03fe102874101fe033a102c0ff0f6a1c344b282048e1b170c07fc4bf01fe19443278bf30e82193c42144d7966633540a08c8e81ff1c343a084d7097e1d04148864f0b1619440318a0d18ba24e435e830b2882140c07f49298a3210a4918944922211c36102864b097e193cb1194fd09961cdc4db94250409192e3278651097e24a22bac14f0fe908161028575097e1c3468e864b0e82346a0ddc5a103751c361028575097e263c32587410e19240e08b87e689af193c32884bf1b860be426b40ff958203fc4a04575840a12fc3a08574840b240cab4890328ba0812481c64f097e210c32784bf28ba240a0ddc6a10375240e48186671b15240632784bf00c624024a9cc250cce2b8a0ecc6bd0dbe20843d588170f26250c4a98b6715fe07645ad49538cce07e465e49439a0a199c589490198c6199c57648438322199c56d45758c9e19442ba482981ae0ae229ac5352bc5209e49293028f6b1ed458b866516491ed6333866d1a251c56a1381a30f6919d638a95468a0743bc41087ab103e1fc435e916503aa0eac1d6921b04f7177c283850323a9076687788210f5620543c486bd074a257ca13963d078609ec9ef81d9224d14d606d82b88a671acc4144453a6ee09aa1c6ce8f1d2211ac8494363871e4ddc138435d90be4ba20c4c4cb03110d36080890086631af429a8ac30d7a14d44a143018cce0642102cd1f0cce2c620a6c9830569050613c895e81ff132c1c640fb96fa517461d40f78cea114c322406380c6081407d80f70846132c7fd89d70662187cb1480ff0a22122207bc06301ee08bc19882f9028103de03180fb1336053410286d10d62132cb118363066258a4a7e87bd005a1cdc18086790d5a25941a686170ab6041c4be96350746522ca8680f703aa27ba1a6c9650da2187c1a688270ba21bfc1ae8532904f1554399c3a10b190d362d1930301ea0d32273c9d70da2169c413407b8b92079403d958a81f703ec1b68063046626ba1a7c7d5066103ee1b180fa83771a9c2e293ed01f903ee03184bf029a25fc11a822f040a1b6436886b10996275c19892d30cf2254c07d86f90faa212c05f902f0d16116c42e930f01c206ec1a792a7263a522ca4c94dd0e6619b451b41bba14a41e484a906720363bf427381bb00be4a4207dc06312fe08bc4eb92d3097e053418084cb1086097c34585110996018c368814d12fe08d425f8301045e275c9698953108609544bd825f0d164c3c37f876504c608144f680fb02ad25ee358933f138a573a421c6d1040a018c4a989d7046a08bc35889fb108607a4053897a9087132c421836104a627fe288868a92f725ec7ae896b1402098481949fba67e573c079961e8603132c1b983b71eea0c0418189f58d161d941f2430186e602bc0f3830093e751ac13549ed83d24e3c4bd497f89960cc433c897f0faa212c34580e110d125fe03183310cf2186c35489d7029a081426589af12fe27b4832884b205d27b6368836904b2279e81787d492ff018c30d89af0da21aa419894fd0c3e08140a684bf0d62254cb12908d0552011c026815706d2279c12c91fd12fd279e031861b135e1aa419889d70da2132c1b482590d160adc77187dd271e290c3278a36935f0cc42658ad30fa9254e198867913ae132c44849039632193c5a0414d829a0d8e36884cb13ae4a7c0c4c953017905361bb80630312279c11a822302990d6e07f92970df5053636884cb108626bc0a6875706c6094c481868a8313018c1bb86d109960cc44f38235031220440a687572c3e094c12b868b10ba062a0c4c9e7046a0cc433c94fd06ee1b4435884cb0c3206244ad835b0ca9062618e818886b70d6c33c84cb0faa212cb08435b84a6095c1ad868b104a062a4f3c3310cf2275c1bb84cb15a602f24c2c5fb270a0fd4a96433189961a0c198868481ef40dc07b8665162921a6138835304d50816434820490f7414c4eb8451a0b202f2102c2050a6e018c4f3842f099610743de8fd3102211444cb435d86aa0d7443d491d8a86265a102c9e708a21b4403186b10996414c4eb891d29fa212c05e82a90d1603844c289ed0caa08141a8826e93db2b4c1ab826a93cf018c22886d10996414c30f86192a9a212c35485fd10221a14af6815328021be4b1a49d7877619ec9b3445180c61ac42fd95d7049e11444eb49e18b8e17b24cdc23300b6266a4ecc42300fa4b5c7e649d78996283c4e8d4fd046a00b24e7c737137d12168988484939317f42ff88a0938b1aa4350881101e60da24e1c3cd0de1270645285ec937f217c8e449bd8742124a4dbc9b71ada19b45b349bb9a82199c59149b986a24a9a4dbc6650cce03da382d4f90e0a187a4dac07d06ee09c24ced48b28ba52622c2c99d231503ee07d8584935f132c20b89a1902218624cec7c70aa252620c4c14d06ca095cae78188933753f4265836d062a08cc883861b0676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b64511816b03d22af480e838f046626420b5c4231332187c13190a680f7090403d94bb00f609040a0845f1446105c331816b0cce290444c889b001a2d620b5c241028201ec242948c80f7050422f8a23082e01ec0b58d011586285c50a8331001a36f20b5c2410c66288c20b8141048201ec22f80ff0db620843d5881f0e8e0ce455e83cb078a0eac46f80ff027a1bdc0b580310cd6211219cca23082e0504120807b11be0cc64fd80ff027a3eda03dc45f155e276c4ee8cef001a01ec6cc42418ce21b6407f8a2302820904213838f082e1b6c40b878111060cc40f48a4b20390cc619c899506622952441cbdb10722aaa338c6630481109e1cf822b084e0564338897f0cc629f409e8a8703d2292c7c3467184560e7c20b86db10421eac40b87930ce2198c441859114e5220e2138159027a220c0f48a4b1f11220e0778107039e1bda338c45f082e1b6c40b8755150e198c55589d513e6365a1f7c5f90ce20fba120c8830db20e3c0a094e50481220e1cf822b084e056444195c3150e07a455e8f869107288c0a0822b144a0e7c20b80ff0db620543e78789150e2af4a138883020e2912441c33d14ea24fc50695631106007c6564a4581fe1bdc53a4a2581fe2abc6778b47194927263338b0a92ff198c675461d8322545c5129443277a083c08384770cda18720a0c0ff02821b641c790a684cf205c3c0881522f6533a120c1e9157a406a0a0c24104ce08cc49481412aa11756332954e8adb30c4102c66d15dd05062b68267046624a41208a23082e03fc36d8141040a19946604205846624a451180ff0c3653f45d58665040a31ac1468b07199e09e4220906e828320843d58665046624a407f9623014e53f414685d514da050451c45d5968e073c57a83cb05c23aea2b6c0ff0ada07a42ea456d84ce08cc49482410ada1ed2494d2e5270e2722348c8110c3515b6511841701fe1b6c40a87cf0f1225fc4948cef14fe570c220878b0ade15b41d185af0d22534c33787009253288c20b80ff0db620843d580ff125229241d28b4712be0f0c14b8a449493580458049c9939211da4bfcda3158e34143b78cbc8c6f18dc0f480ff0cc61c5652590308c6f07a407f85d5957a40c2133c24110ce09045118267297603fc20b86db102e1e4c331863714821754539463781fe2d1c3338afc84cf09043198add01fe2d1c580866b197109063a086d9151a0e3c12081e9149a406a120ca8d05f2288c20b80cf0482099c31b86650e2a198c5324715882e5914a208c0917fe300c34985192946414231bcb7d16fe2ddc2fb866920a22a4c5b942678322299cb228c0a84831b640678a8d071e0be4511841701fe1b6c40a878914d60904107866312fe2e4c5ed8ba70ede2952120c6db102e1e4c12093bd092a198c539871514f9090636d866505f2207c3a3881d0ff2295c2fc86370482099c0349377056e09cc993895f1492073c97f834702d518de31c8637088219bc9018bbe94af2ea452b8b47172929ae07f86db103a1fe440b878103222a149de8a6b14de0434220866915361934549c51929452a36511864a9517198c67f4a87873e124a30ec495153508de1cf8427106e18743548236950b2b0c41c819094df04345634a6b821a2aba3fac5fb0fe90dfe2e2837e84eb09d4ade43f380460fca529c519222107ce0f98ffa94a314ec8b9482d80b24cd21eec31d07b9017e02f8ed4806b00d48c343f3802e20b2072c0e507e5211e7978846906f3cbc41b4a4fa936510a526cabd0cc6292ea1b93c527ed290e0e88c14947719945ce4a2581fe544c3704a2386ca288636c838f01fe429a509c10702d9249604d93a88ae3006404e8051285d13d649284a9256613d21b2c57106c9208e35581010a61191635a82372af9121620f85ab0a2a4c642678539090915c676c8ffa86cb37d450983150daa0db41278365233219cc7f48823295635a21b2c31506da1b5412783650ce63fa44eb86450ae213e4411959120c9238628c8eb311c1286e05c8c5294273c140598ffa941b33ec6cc876f19691e2e09e8b290f1522866b8813d154902b61c087c301591b4e212841511421cdc8e4444f889e1b4c29b948325dd0ce64fd95b2815b0ce401380ac9403048c97542af855e4c924fdc15906e214f48e449f3a59e00324f6c0290951271636f921b102e0b843aa94b9057926ee1898398936f041c00f49af89de13c437d499b8d761af462349999f9a14ec98c418d831a03cc0c54995883e16ac3c79063262214ec29e9573285d2646211861e931f0be479b822f279a512c4bd90e7287e120c135497f92fe1e1c41086df13071af435c8c5c92ff4804a4f8c0692fb32ac2d88ca292f73c7487382b492830be41cf89410fd1256e855826a9283439c11589f28407080c135431982fa0e7c11c831902320cf203dc51f06b21dac3af894900f524e61c78a1881ff03fcaad84cb120327a4228457d8c321a9c2be48638faa47d2268c517272a108498a9245237e17f426844d78df2218a20bc6b909ad0c6635483170632105c30c448ba8a2244424548e780fa0e1c137c30304e209bc0fd82dd0d09220e21284150f8521fe3e391332931219e4338aeb0cc62bba433c6670cd6317a42ec31710cd0f9e34292510d1621741f34843870e3c8a386c5110d0d12fea598b3e83b3145c20f876d2622) (ReplayFast.packedGroup 6 0xa4407f881f10421fc43d58663149a24244868a6518ae176497f85df038e22fc1e543218e824fea10bc20f045e198c5be952314c905ae01f858102d6085c07f86bd0db620843d5881f0fe200fc55e9427078a0e8c190433983d240c2190c4b519690b465ae95db1669085e168821701fe1af40b586db102e1f1c53f8b15064233940878551081219ac8838d008643085c0b58b1505a218cc119861f085240da168c21701fe1af40b586db102e1e040c8915d0c3a483a10bc16b007e085c51082d106420cc6115800710ba1fa459b91ba864308ac00382f9057a43cc07f86bd0db620843d58abd078a0e8c04dc6cf215a218c37f809b0b9616b2168c03f0d7a05ac10b8a21150e2af429b87e90d6a03fc36d88210f561b3c10483c507462cdc8fa421781fe1af40b586db102e1f1c3c08a7f107206443a08d01042e33943348edd19ae090e8a58cf4842f00fc00382f902d629fc07f86bd0db6205c3c08839032208ac15e80930eaa2a1c67d8abd0e3216bc0d7818f017233d40cb8c7482d71af4510816b0466187c204861b06ca1d0410b80ff007e090c2fe86670cca0b4410c850f06423acc28c85a924624a54829879713c10c8635086a703d2520c7b987f52062487c0d1900285a352642c2810f1471090e11989290cce199451c8b4715e9085e510816b0466187c20487410d7a07bc07f86db102e199c3e38b090dca28d20f7c741046624a40ebc6672c0d05ae0b5866301fe07bc319416b82d60d9410b864a82d7198c0eb90ef102e1e040b5854901fe45448ae8a55168e2e4a0ebc16b01fe1af433186db102e1f1c0eb8a7d021e154476e8cf304863314206914b19a5090e331816b03ae0d9410bc2f9248a25020ebc0ff0d7a1b6c40b878114fa56145d3416b82d603fc0eb866315422d1c64c41d7a7f205ae51080ff02d6075c33181ef8cce29045a38afc83af18cc0b5c3650c960d9401f9289128101ee17c8363057900fe03d803f02d630fc5339509189505ae5108365082e00fc03d80ff0db6205c3e3816b03ae35c4557810f0aa2102488341d7944205ac11980ff06ca105c01f86db102a1e2403d81d72abe1c4a0ebcaa5048633920b5c03f03ae546401f81d715ba03fc5108365082e1b6c03d881703ae05ac59f41d7944208ac1cf8365082e00fc03d80ff0db6205c41087930f5607bc0eb85911949075e03d803f14420d940eb82d101fe105c36d88170f8e085c54793e51585085e03d803f14420d940eb82d101fe105c10b42d181fe105c36d88150f9e1e2440e87f91b0e2a946b88d1f1b162284220864d0f1615bc33783a30b5e1c020ebc07b007e28841b280ff082e1b6c0f782d101fe105c36d881f0e8e205c115839f05f21fa4a7290e704d6417c034815b1f6e0d141a390b306421d145578d99067a075c50943218a5204f44068ac70bea2b0a168c0ff082e1b6c40a8789154a35c4121c76f193907be40b87c719ca29fc7628cee807f01ec01f824314420d9416881ef01fe105c36d88170f8e441c20495bd2196254c190866722662ba2190cc35088230f2168c0ff14420d9420b86db102e090c03d87c705a2198c5328ec5188d0b463318c3a84cf14a435e82668487090c87788170f8e28840f782d1220e102433391330aa2043c51e42d183de090c87788170f8e198c3338a411d8a2d2a123c4412399090e510836500f600fc07f81ef0486441cade90cb0cce2c6459c84411681090e03d8b3f03df28841b2864b007f03fc1218a2106ca07bc01f8867043308cc9ca403f848600fc3328c2a807f03fc1218a2106ca00fc0f784170db6205c3e3833110cd07be190829104560be43f490e72086417c84281ef0586091c3b487610cc6086201fc03f01fe28841b284170db620843d5824300f629840e78665079630a417088fb11ee117c918800d18710a1e16882508487090c14386650cc6199c54a8aab2a5e28f2143ca2104860a1c3a08233272a199c3328b2a850f00fc12180ff0cc62d1c651424380f628841b2824321de205c3e380ff06720cc429490ef102e1af41f78313288a0a1c2fb8ac087df198c5394339919e556c9eb84d1167d0cc647e910685cb199c51742678bf20a1c2208639068a4732121c0ff027a056c7db403f81fe00fc609807b18222974a9c82178db6205c0b5c7c71d8900fe511803e82831994667403faa7203fc36d88170f8e01ec36c90a7071e00fc88384090e82056c7db89c9027a44cc53c403f81fe01eca9c86db102e1f1c545803f0812198c675913319c100fe36c80ff2176429c1c795390db620743fc83ef0c660c84148822b05f21fa4821908521ce00fc172905f0eee090c10b407b80f6050422f8a23082e03fc133816b0662246448a8a671832003462c43318282099c21193cd0db203fc511816b00f60ce40f483310807073c3338a308673199c570426780f6050422f8a23082e03fc36d881704ce0ce448a8a67080611e462c44038eaa27ca19cc26700f6050422f8a23082e03fc36d88170eaa1acc3318a650cca30b420f8403067243da201c90913e6315a19cc51526324b0c201876a84cf01ecac64241974e33fc2fc826680f7050451180ff00f6108c9e6816b04820ce44e48667220e2c3c51a87d115990ce636c816b03d2108c883861f071e083c80e944329590cc680e9107071d090607f814100f6)) (q (ReplayFast.packedGroup 6 0x1af407f86dd102a1f3c40e87f90cce529c56d8267159d007e006801f00ea0b9c21483c714a62cb40fb91a685cf01d417384278e82522a00fc2e700ea01cc07f800d084e007c5ec81d5284e2e3200fc4291eaa1af436e881f0fe2205c00f84b517da2f842fc852d288a2e4225ad51b03aa16c4a138b8e803f10a49c3801f023604844d04475aa3648649e0442785ce01cc3328bc303aa509c5c442e780ea1af407f86dd102e1e04894915d041e041c17383d5a3921a9c30d42e780e603fc894820f00ea264435e86dd102e1e048ae810708ee20543c4830b00ba199c33282e71a9a268c2818d0a85cf1af4039866501fe44a41078075141e264436e88170f0245740838477102a0b9c1ea8d611aae100e2fc852d299d0f5633286670d7a1b7440a87890616017440f87f1102e1d54a8d92cf0b62140c68642e78d7a01cc07f9129041e01d44c886dd102e1e048ae810708ee168cb018363031e1af436e88170f2658ac40a878906161994333805d18f224ac2818c8a80eb01d400682e707aa198c46a817706322b621eac4bf05863acc18c42e780ea01cc36c82e70cc6583ca1391de85cf01d435e807301fe1b7441087ab0cc6517436c8d7d22ca0e948ef42c3a8fe521203ac075058623846b442c380ea003403986bd01fe1b7440b87810cc60b0c173817717260f1c0e4942685cf45741ea94e085871994331865912be323449a831880eb01cc03a82c30cc6199c2e1889b16b2226428142c380ea01cc33180ff019e0b0cb07942717250b0e35e86dd102a1e2440b87930f021d54185915d00ba198c16194d519610b0e148807da59e140a03ac07301fe00340af845f00fa07646b4829105f21af47529085019601d4390870f05ce0eac161867528990cfe41186ac83ef4e1c8ed88f3284905869c3894c80e70cfc006807302c207dc1fdc365046604244a4861f002600947598432867f07dc0b08073001a006c2d38123046e157c214887d10910cc6a7e96232c52273a0fbc1610d7a03fc36e88170f021d040fb82258cce08920e6c1cd0ffa48c4190c4f710950896566862f161107de07f807302c21af436e88170f0207dc353853b0a7a186c10789d1293e22f20fbc7810cca4724a12810722ba2e7203dc6b5073e0cfc11582f9263e43dc08f82bd00f602820b0c66319d6089467080ff0d7a1b6c40b87c72306041c0b0800d03ee18ca112c16100e6003409185a70ab2157c29d81230cc625a4a3b842b11e618cc112883a82c30584175c0ff05d50c661bf885a85d71af436e88170f02198c5d3862f19c1058603980ff0d7a1b7440b87d905d6041c98191c90a4e198c6758ba719e651dca70865702c2244a175c6bd064107be35e86dd102e1e04198410987f608cc3004073821201cc35e80ff0db6207440a87f90f9e0bac0f783191392199c5848b050e26099c2048f5512850d1e08c8551081220da18cc74105d508de4238f2f047208dc9039603085e1f0a175c97f05d603fc35e81090db620543e7881d0ff2205c3e3866327ee3314670913304ce33fcaa9889508c244da175c0730c660034120c12303ef0e0419f4109821201cc0068139082e075a09ccf2f0631042603986bd001a03fc084866312d233ac670852902723fec67f41398d7a1b7440b85f9288a31c2084c6dd102e1f64091801b20c6198c1a3407380e6003407f813904821af436d88150f9e20743fc88170f8e04245d08b9b173e44cc13384091eaa2ea2084c6070d7a1b6c40a881d0ff2205c3c0915d293e083c01e8667141e18bc0848cc319b6255c67185f9088207dca674241827209043328b9d0cce10a49e68acc8483181c07f86bd0db620743fc88170f0220548ae949f020e083c23b8a0f22ba00f433386651982253c6678cd50bf21104a67810903ef18e4297870303ee1c9a09cc2eb02be4c9c07f86bd28ee1b6c40b878122ba16ac33193f719d63314084824102710fbe40f87f1103a1ee42eb856308e909064b48ffa8273259c35e86db102e1e04a4f915d007a20743fc87b9102a33fc12085f90882533c20486390a5e11d409c87030a0e3ae2039c00d01fe01cc1f78403082f145cab044038d7a1b6c40b8a3b0f0218bca4343efaa522762175c2eb264d01ce00680ff0c660fbc03942eb8cc6517467040738522117c0af807d05f23dcc7529085006201cc06582ea87df041c35e80ff06431b7440b8781064103be2da86d3044a03ba1b1c5392b5202e21a3ccd319f233ac42a8cf2868b198ca784331820e0c86331915d174d0bfe3318a5484f716848564217a8b6361a0b5c6a30dfd01ee05782ff1f520ad201fc7910569003607f816b00f6306453386e110421eac006874115de073c1e582e1144208cc01f92310ad900fe60c8a67039e07a414f9008801b05ac03d8c5f10ce03fc0b5807b1832299c37088210f56207c3f88915123200fc1488007039e4bfc1e582170d6a0d9463186b9001a316487b951c801b0b140e7951b001a071c13d421780f605ac60c8a6701fe073c17c86e1103e1d1c36c838f03220434a19816d041e01a4138407b864201ec10b816b0ba9085e28c8eb3039a48c43fe921d060a13dc05e407b80f600fc1908a87066101ee36c803f000e0c840b580ff0dc2205c3c0821729ca01ea190c16b01fe07a419090310806290c52e432181fe1b840b583210e82) (q (ReplayFast.packedGroup 6 0x203430694d5197101760c8830b0d7a03fc36e88150f12017440b87930eaa463c14880cf29aa01f465a411583220c2c35e80ff1a02045409cc36f19c9045608a830b0d7a03fc36e918f102e041c3c091c9293e149ca1841158b5625c418586bd01fe33ec36e918f102e041c3c0906325d2527c6648cef0c26183417c94e107de13fc7fd86891a0a19bca6940ad80361af407f80ad0dba205c41087930f56076c1cf811504721644648800d00361af405680ff0dba205c3e381db048204543c9839f10421eac11c85910272327413d8427195904e607f86dd103e1fc465a81d50272576c6404115803602b40ed800d022a07bc03d8d6283df0754a138c90822b006c05681db001a19a408a807b1b790456334811480c3168403040118a7e1b3c00841db8036076c3a086bd01fe1b7440b8781032218bc10b41db83b61af405680ff0dba205c3c0801b032245740839129041e0c2c98191c90a4e0f5435e80ff0dba205c3c9880d0c1a32e41c28db283b71d0400d80ad03b607bc00d80ad03b6001c07f81912252083c35e86dd102a1e24185805d10421eac40b875505221b646b1916524220e8c170807d1e0a25ec68941ef8d7a03fc36e88210f56207c3f886691b7a1b3c2a241db80360644056829103b61af407f86dd102a1e24185805d10421eac40f87f1102e1d546b18d5303aa459490885d90bbe0eac03e85b707a5076e00d80ad0cd236f408ac1d5284e32e2056c7410036516204dc115012d006e05680ff0136006c00681ef0452027c33382bb0d9e076c44b810883b71af436e881f0fe2076a15dc0ad0d7a03fc36e88210f56003400d809b03de474c114809f0cce0b6c40f87f1102e1e0436782ba85b72cf457b81d507910aee31781db15ad08a63a081ee82ef1af40bb41ef815a026c00d800d03de1af407f86dd103e1fc404f86630cce2d6436781da83df006c00681ef00f60aea0f7c0ff0036026c05681ef0d7a1b7440f87f1102e1e4c367914b0cc6076c65883851b51076e0ea81db2a3507be00386bd0dba20843d588170f261b640f7866323be0e942c890c3041e44a4b0741ef8d7a1b7441087ab102e1e0429b85ab0ab2041c8ae86631726583c1e440ad801a006c04d81ef05b602b4a4a82290cce2bcc18981f307620baa114c633015b003400d809b03de001c1148f2f067a047c08c8837083602b219ec239067a12d4354954a868f041c08f8346896b08e4797833d10761aa49ed44279e36192408384090fd50ec62d281308453003400d809b03de0ec435e80ff0dba205c3c9914b0cc633cc2958c710626065c114839887634fe416dc5ab11b9089629b890483df026c00d80ff05b607bc8e986bd0db6205c3c0822485d703fc3338943288e2c3204fc5a9078e1464ad1891303be027c25042db8e8207be17580ff0036026c2d5853703de156204dc01b0b02026a15dc0070aba099e047808b05760ae20bbc30b06dd03be00384928137006c07f80ef21de207c3f8809b04ce543204dc0ef21de20843d588170f26006c00680ff000e05dc1d88239003e16443328c8b03aa001c79786bd2492486c1d182e101360b6a1d8c01b01de43bc40f87f101fe51f4133c1d52a360ec492441778e8203bc07f82670cc60b0c0bb42678522199487788210f56207c3f888170d7a099c3318d591abe26ac4d4916524220754a8d83ad0756177c2d9924684cf1e04981810722ba513211bc52b299d075e003898e81df075c3a0947680e7048c38b401f824608da00dc07301de006c213801e80e7099c00d86bd00e603fc36e88170f8e1e4c3318667167e2d2c57e94d52305109e1fd800c84cf007c077800d00f70e0403d40ef8036007c03980ff001a03bc13384b50d7a1b7440f87f1102e1d5433384bf084e0754a8d92cf284e492490d85df09be21d41d683ab248d109e3338b4915f614a421344bf95ee50a459e44b59e5e0422133c4b1096a1af407f86dd103e1fc440a87cf103a1fe43318667167e2d2c5ac889b11320754a8d92492436177c2d785b70b720eac0698fe90e56099c5b044b58d7a03fc36e881f0fe2205c33184b5097e328ca148d96897f14a42138cb12a3642b42d2897c884f1af421344b5993250a49d140ef8036007c03980ef073e12d2077c01b003e01cc00680ef096a1af407f86dd10421eac40a87cf103a1fe440b8793047216443328c87190a04e45078c7904ce323a25ac6bd01fe1b7440b86670cca52645958af50a52109e4af82298cb25112077c0730cc603bca14947c81df1994646401b803e01cc0068229003603bc120860a81df03fc09185a70abe198c8e48527003654840778237084e199c83044278d7a1b7440b895f288a197c86940ef8246472435586a30b4e157c11e8d69073e03bc322423d90a626b2114c01f001a048c21384b512524e1c2d58429045208f42c444b5801a01cc00f8427024608dc33386652a1a50a457a4427803e003403982410cc6199c5ac942915f901d62118ea70ab5007e03a8427003e105e759874103990b9e0cc8a26803f007c03a8073001a109c25a8417097e1af407f86dd102e1f1c33394a715aa0b9c8d49132897f1af407f86dd102a1e2440b875506160174333945d163201f459e44b58e8201d2213c075084e007c03a86bd01fe1b7440b9129041e199c332861f0e82102443f8b2a85cf) (ReplayFast.packedGroup 6 0x954a9640fb871a3a5485184692131034e3318c60813f027c84740ad9a52348469c8a91184e0744762810f0e9102a60d28fea813f3a4c232909481371b44096407d90221ef47e9407b8a320dfc2f64075878e482428c84a112250176997882b103100ee35c86bb19d9007e35d94f480370be412784530579003600d801f08f2006c00f800d0076017448d810880bb00ec03a801b003e306462c81d5001a03fc0c8945d187e474c21480731896083c2a39433136e314a01dc01b10ce006c00f8c59183201d462f803b00ba30fc258829103aa245448c80ff0dc2492440b881f10421d543e387f10f56177c2ec83cb09be071c16280d31da21cd439287bf0f4201f460581970a164f942e0403b80ea12c400d801f18b230640c8866b28ba30fc2d5945d187e075448a891901fe1b849248817103e20843aa87f10f56177ca8d83cb09be034c2d781c7058a1cb48f2803b020e044c97487b31896289c2a3818f143501d600f801b186208143a0801f0036547a00fc00d003e01d400d809b013e175203ac00d003e01d403d83fb003601ec33380ad01371d0403a407b801a007c03a81610036199447a833080eb006c00f83450cc6219c006801b121e0c62039d38708ee4b9401ec11b0242204200fc01b01fe003400f803d00ea01cc3338873021101ce039839f067a08e40838119023e20dc20486e1102e1f1c2a88c11187207544e28a0f2a9101d600d8867052201d400f84b1003600340af80ff0dc2205c40a881f1042198c3aa87c70f9e1fc43d58c171212243462b8c3b03aa546c2ef83cb078a16bc26f80d3058a071c3d6872b0e4a01ec623807d031e4d3c603819718a101f60ea93c1013606ba03dd1832266042c230877b239901d601e801f003601762d590ad10cd00f602e801b007a2deca2e8c38807b017401e801b0cce2b9ca2e8aca807b01f4148805d00ea006c07f86d90dc2207c41087f10f5601ec01e88ab115e0754a8d81d70bbe49241e584df16e2141c162888c807b03fc00d801f00ba01d403e945d00f61b8441087ab103e1fc440b8755052212c436c88f711f6075c0ea91652a3630742ef83cb058a071c2d784df0a0e02a4396879d23ca00ec08987b3144e063c9a7803d186d01f602e8075003e006c00680ff01f601f461c8b7b27c2311207dc66700360174056cae715964f84574407d8dc220843d5881f0fe220543e788170f8e12c40af807b00fa22ac4578b7516ee460c89981d52a36042c20485df24920f2c26f85b91eaa0b140698b7f0ef6091c395407d80fa517461a407d80f61b8441087ab103e1fc440b87c7096201f4ae8913280fb1aec47b88fb03aa4594a8d921103e6177c1d182c5038e16bc26f8c3d01a61c04a7b872a80f72dbca2e8c1080eb017400d866301f5017600f8965003e006c07f86e1102e1e043318667182e315c5be805d188e4eb4083943880bb243448486e110421eac40f87f10d7607548b2951b2422177c16284df0b72491a00fc01b0baa1d0400f403d832e0eca01dc6e1102e1d54a1988130365007e1a2801b801a00ec01e801b00ba3acc084401b801a00ec01e801b106a042200dc03b001a006c00f803d1146042201ec03d0036064418580ff0d7a007c8c78107007644a41078477138e073402e403d8036064401d860701fe01ec01e96010036064418580ff0d7a007c8c781072252083c02e803b022e0f545a1405d803e006c03a803b0d7a003407f807d0dba205c41087930f5602b465a805d16b902b60ea9427127e042203ec03b003601d40068971021101ee00f801b2a1d00f635e86dd102e1e04a4f88210f561e4c0fc803c80eb006c00f803b03221af407f86dd0616463c08388170f02527c107807b103e1fc403a829f00fa11dc31792111b0101f607f92112a1901d65ae945d03aa2d0c23b807505a21ed203dcb1528ba339423b90368077007c00d86bd01fe00ec36e881710421e4c3d5807b16c6017465c407b803e006c03d803b0d7a03fc36e88210f56205c3c9866b1ad22c0428c83a52c560f140cb81c921c22d5203dc6bd007603fc36e88210f56007c00d807b1b7a07541e283a5197101ee07f866b16ba2c040ea850880bb0e948748297078500ee319801f80361af400680ff015a01741cf803b0472007c19e81070232047c41b840900f61b7440b88210f261f1c3d585910aa2327203dc01f01fe339473b83468077003402e807b00ba0a4400d800d02be01f412086bd01fe1b7441087ab102a1e2440b87c70f2600ec6c08cb506260e94b1590e92c7a0d2c1e281b5032a0a040d1877123063c3201dc6bd01fe1b7441087ab103e1fc440b87c70eaa075496783cb21860e8c1d683ab074a327449d85df2a06034c76885af09be1c94054874f00764d74652403b83aa177c38991832af200ec08582e680fb006c02e80ad0d7a03fc6808c7500fa339436d881704861f1c246407d8b5642b202ec0ad0522006c35e800d01fe0644185805d0c0e07dc03e918f2b6a00f635e86dd10421eac40b879322520c2c8c7803d074a43a4a0e83c280fb003400d80ad032201740fb830b0d7a03fc09c405d8036064418580ad0d7a003407f8115231e01744e3831903220c2c35e80ff022a1b7441087ab231e045c6c09165074a327202ec6bd01fe1b7440b879303220c2c8c781072252418c02e91c90a4e)))) (q (q (ReplayFast.packedGroup 6 0x120e07095e288df47fc87c43e1811a02442cd42518d421d5c40841e784a20f8407f86e110421eac40f87f10da2079c3a0846f2c110f861f081e701321ac41cf931a855f0124157446f8a8a543220cc8210f56207c3f88d630a8a335a1cfc741074108062d38201073d05060a08cee881f14b47cf403f825200fa1f0c741013226721eac0ff07030ddc85341e784a20edc1ea838104a20f8412281e712c10f8618189b487ab0c0c91f838087a714dc20e899700fb10bc20e807c870b209c98194fb07ee13d21c0c30304a20e141c08f75076e0f942f2868a873f4bac744853725a2265c093438586e609421c0cad32bc50db62e58f7486cb0edc36883e085172fec145434f8132522a19dc1171f7a4d4c36d4335abd600b2128c00d04a2187c30d960d060627a434585fd2506011c241843284d31bbc2f54251801a187c507830313d22644a7e8251020a0e1c134432ba2be4a3218bc5430d9e572ca1d42db8f221a1a157c2b519d202bc14742879a9602545a2426ba3960732119cc93093232ba118c023004a1812115cab709322a72110d0ab17a6061210ccd6b1b6a12646e341ef99b2341c24c8cf6839b07fc957404b80960aba096cd4b09323632094c20905b104961dc867e8247041c38b40c783aa031a08ec11d189a1afc632411d8d821b0c6d24119969e02546aa41159b7e0754681410981ce149205bd55b09a102661b2809881670134b054099aaf60262056c3fd0d0d02660568099263e1fa4352831705b1026616d8193015a02cc09680b701320b6c08a8eeb0211026611583150da21ad417b8fd3024a0cd40e689290c0a008c04c40b785b6064c05680b30da204b411580b7062a0b6c35a8219189e0454084898d13ca28a4aba899e822b08cc1158ad32c5a04a420c8021069d02de18a822b02460bdc08e83352bee24a4125846e816708ac16d80b70d9e12cc09681150232064c16d8281046604243d8808b0166247c454894707aa25da08ac0ad05b604540c940b7816e04b408c82db0456064c084808d05b608cc08487b1011e02ccaee8946825b02b416d833b032502de14082db015a045405b822b050216a41c2860a822b08ac11982192c5a0a1a056c22b06da02b49eb864a815b0e041b6822b05021ad40568333044208cc118825f0656045409685810d16067c0f491e1140504b6252853f0c0a50ea08ac0ad065e097c119838106da08ac16d82810d6a48c437885a5022902b605682db03250456207866b03dd04161e9826a816f565420740ad816e180405640b7845608641c0836d0d9e186c883905313d21a9c2ff827507a657149418021109502b6115821907020db416d82810c36441c4f486a1175617fc1e99283015a04b497984de815b0a0416d8381043224a4b16836d0c361a840ad910707a627a42ff9283073e1a9c35a8075091a067c056869121fa041408a80b6873f186c35086a7020e0e7c3488105033e137e94e884a873f023404580ab03ca16fa1c2c5c50e390d7e12b835e83070e140c143839b42460c6c4434b89ee1bea115d57b07060b6ca47822b073e0d2a263ca2d128e22a44d98ec913f10e0e1c1836d128112fe4f6819a897327f42358e5a87070e0c25c43d5874a0f5225cc2db291d12d67c891cb0c0912ce87d91af0df9103e2078d02884f109c540448d90da251c48f897725c227e2207c40f1b7d109e53b83a514d110661b690a687773b7c77a8e611dd23b0c7458f0082630b24163904e813316ac36b83150d6a275c8298131109e0bdc92c80bd10960ff426992c30e16026420c802d0f760ba21b7c01307750b6e1b7842705b511be35a8125023a11ba1ddc025012202acb1c81b10a2e10da1b0c6d1077609341b0446f8dde0734302802d0d5a154cb1c41cd883243e40e691e12585118635d86b91b39114e3a58198884f0a041b6800c8263168c098441f839e06b2207cac518c232ec4408da0880f145c20f877c848f350c68a84991a61034e0698c6683f3091c0fc8e7083ef07dc73043fba6962cc4341433b8466186c354833a87cf4d1c13088d087ab3b348364287a9fa2b4c03f828687a7011c87f8886879307942f843c7801a523a198ce7d06624052168c2d116d10ece3318dc887631a8c3508406875b198c6dc43ab806622ca1cdc2530d090e362e785db216e119c85a42b5a3ba0ad21c2c385071a3622143c271050e09b213bc83504ed0e3620684111ad50e1620784111a950dfe4548279128d0df6006819286df0a04006436b83a2073c67e434b85f251b21a3cabf03aa2a0219ec0e10d150cc623290168633037c15e42eba54a4c72087c10f15910b9e564866515390b6e03190a685a3199c6e442bb8cc62b1214fd2a90af1032e0658034852f499487e428186d60df41cd92e706060f9c1cd90f3054107de0fb8f1284f754dc01484ac848f3d240b381651e51090e87e9277032909060d38f16847312cc25c8f62845300a421b4217a0623c5c0d29002840b3ecc9a08e72832b0654102846d08de3a92102cea108e243620fcd4031ce907de2348f0a823f047c99041ef948e2d5c5788b0316be15ac5a741db904a1a2a0ebc447019d07362d584d4836b40c475281651f6d065685d90b708e63a620b0c051086d04e60f187d4823f241c4ac4115898e4a9a089c0af03cd043e3338a46806300c40178ebc8217) (ReplayFast.packedGroup 6 0x244c2f48009007e19fc277827d0b421dac2e9921d11d61a2c1218287017a13ec07f803121b6432c09584cd02de3d4c35286d2850f008426591cf1ee5090e27b8eb1094e1864015801925bd034611c80650bde244c2f48009007e19fc277827d0b421dac2e992c100a6034421983f500633af47b88f6f1cda3db485e8031096d08e62778913001200fc13e876b0472014c12142399226002401f827d03290196489876b09de0194332838c801308e41438008871b064408b8d1e850f1a2c12f910c801308e410784ef0bd216843b589130012181c0c182870a8e35741c68d4a8a8f19a400442878012244c84b40098012244c38b40098ed608e410784ef0bd2168448985470e3608e4107876b122617bc0e4828712261dac2f485a109de154438c823900121f3478d47199af635742068d308aa308e42f485a10ed61c646bd811700121f342a847198ed608e448985ef0e321c6e08b8d4b0cca16da38cc20f039200243e6961d050f0ca43c28759036608bc1434009841e00222a3c1831b6a36241c6c52b022e501211cc4ef0ed6244c11c930d0c3e589450792650a8d08e62f7868b238e0c0c11c938903c908e62f489130bde1a2c17c930709de1dac21885a1071a13ec2bd82391095151e02390fd2bd10e361c6861f177a34fc68a8b270306151a277c9130bd2168438d85ef08121c640ef84ef007e1dac0e494e5247e4e24178915b09f602f44d988e5139a27e4454811712a11c6e50887188473004c01089b311ca2734097811704711c662f7923f060a0c0c0f244ef8bde48fc8e384ef25320792277d23f05aa097c8ad84fb03130624853445b89de02f2102c45f08b656f422c8b3100520564102443b8b4a10ea38bd4e703211c4e04c94928e23005c4d3470f8e1e3a0c234902c8e1f408c38d8e808e0700b43de95be8def069477f46c78b662b7a085c5fb0d8e042a34ac7810f8e1a52372c7c70f020cfa36ac10d03a24fd2369c6d316364eec3a08d248d2b0c9434a94ea8da7199c69346a58ace3eda348d465122250f2343d3e90952557427b87008cff035ca4440b380a602ca33ad36d254a1a0a175c2eb0329196632c846308e23a02338c3872641197e8908b312b7a133a13cca4704f229da276c19509da4c7232cd01f08d639fa32bd53b2bbd08a600a82288c9702bc945445b88b611640588eb48c930ffc22c4645a6564d2c37d4639863a451231ad39503cd18ce02d81e688ef11dc0f3461d86e6170a268d5a109a118563ba83288c27169c2f6460b804e005411f437f86fe28b2304c6651b8118063de8582829b20a40a645f783fe16422edcecb0892217a2eac745057101de18e8076807b3f8401e90388b9f1b547aa824f1309170e4eb8303076e27d47ba407380e6079a216cbab2b7a186220dc41b085a1ef22e0c7c909a516fe28c82d68b73450c0d945b7822e36322d9c11716890d961ce836487ff4b441ff4157832e2fa2001c003227e055a2cdc8c10ba23dd22c2c66f0c6903ce18e80f30b0913568908bef09a9164610482b48b1348841db880b0fa9161612794c48347068c90a4581809e08fa160c31b20fd01de2a182c080ab01dc02a45758dae054487a85c70aed15b60098025086e58e202ac09d024210ac02a456b86563bf22aec53909471734251434b90620d2a23cc66308f10fbe2048614876b003407f80990cc60ed41f784c50dc2205c1f78191076a1e043c9856b22ba44a490795b5041e18242ba885887df0ed42c085ab0c0e06442c2866b16ba2c0457783130d7a44a436e856d0c26183440b8107101a418c974855d0606033c5a68b6707de5294828458583220ed42c08519124e11e435e86db102e1e0433595148b030644335945d168515b633593c715dd15ae1ce945d05ee30fa26fc2f510850ed604c80ff292619a401f820f0cc644a461841bb9f2222b201fc09909a2079c0dd82c319a60ed46af81d509be018c01f8d4f17ce49242d79524807f0b0c0f381bb178a137ca2e8d47135a14dc36886b3007d0ed604c81e703760b0c5e284df0586079c0dd86d100c626b46b489d7253e02f43c883b50a461a241ac84e70ce62a5c230856a876b0cec6a342c38132079c26881bb0586137c031856d0cca34046cf83b50da207545318be68aeb0e8c388456d83ce06ec33284df19720b0c031945f1b3e214c18686bb27c2463c6c3810d09ce2b0a161c09909a2003436b82c30a6e1acc0f38853007f00fc6b442c38376079c161945e8833001c1d042af855e582a0ddc099037615b4359866909be13440f386631ad226c436884191aa614dc01fc00720a600fa20cc41921e106ee2b6866909be134433181911362335c64884e70da206ec54d8bd7039e59622b6c0990cd2524c331945d1a910cfe08b83290c2645d20ddc6b30a7206ec19f44df801a13460f384d10ac635a2268c4df1f7213422b5d6451919137e0f384df1ad115262a48bea812b025424c8f108ac7241c7fd455d8606154e33986848a932ae441c8c568a8f084c04a8ee08a8b19ac3348ad0859b044416642a586ee0a9203dc5a900f50d8e2d183628a5f00a448e45158d6654f2002c53b0009143e7e491488a171b0c3c545099d66216a283c09924d5140e359863c89eb17ec2ba44df90b2439c181895b27c513460f38d6887cb07741f2448d89320642161c2c32791)) (q (ReplayFast.packedGroup 6 0x42c3bf883882173284602813d0d861e243e7850b0ade0e8c2d793b282071ba40858a0e81fb0e7417e8535287d026e8be8cb680c317147f4809b00c102c66ef8e4d08ca391204dc09b10e217142d08889020603f40818099016221c433c82df0faa22e43cb80dd127103f605885c50b4203f435185970a6249ec1de80bb03ca142425f41038b8a168437f870102061a8c33c85970a62066c01492310951040e07185c50b421bfc38086a305aa165c27b88710b8a218440d816b0a6102c643885c5016201843ef81e32c8e02f2058c5c50b4202c487084eb020502c605880bb0b8a168408184f706961c0434c81b682cb03fc121415da04e40842328e8482b3166c89e412d89620b0a054c66314e901165648547045609e477740318d8609f200ecd430882369a004c01d0b4200249768031003a168420b80450b8a165a018d3e90061016630f86190bfa2742022c53907f100c600e85a1082e0024aae94650bd900760c4800900b249544ae805922fa01640c5861b025a00c420b818d02b202a4a90811d02ba10cc1f4801d03de1b8c36c8045031200243038099046a072c0b286530ffe1ebc0fc846b1cd639bc4078e6283f310f44288445184604f427041658c5611041728f3b1cd2059442841cb8da611ac7358e690c56072a0acc0590316186c92a8159031b45f416e415980620164096804501521b8c20b952102ba056492a801d03de1b4c235818d07be2ab43158e86831b00c402c812d082e06340aec2a90dc605720acc1ef082e0164054925502b2110452f818d820e0114004938e82b300c4083841701520114004938f10a100760f7818b023a105c096952100b21b8c05480450062062400486b124aa094400e815903f2095c168818d04d24352168c44114bd09a62b38fb082b30aa43718159262e1b2c4dc425783f22abc3328a9483df0164371803103de49541fd90ca83df016492a8059025a1b8c05480450062062420b800907f6094400e81ef055202642f588eb07d60b448d284b884a302a40c48009013208d20f7c0590dc600c41fd8f688397368c6c984991aa106365448a8f09322a0a0c5d13900b104b69828059801206242f7818d082e062c12880a90456026402280090256296c02c8f4712d64e3c0e781a10a9a07bc501856923b101660048189006202a40c58251082e08ac04c812b14b6095c2e9856104d2072c09680591ee104b609682e309322f248c9823285c706448c98cbe80b3138c02c80891aba36e45f48d310e3235ec2de849700d6240c3f1830f29e509a652d812b1e8d095e054818b0132296c09580451cd9094620b869103160264054804503120024128895d0256296c7354251882e1a440c5809901520624004825112ba04ac52d8f4484a3105c0c480a90132062c34882e70012059c4ae812b1ed908ae1158ac88317105c0f3822f013202a40c48009031608d64ae812a831b0624004895c831703fc0548009031217ac2d381d31ee5061e1bb83c6815302a408e8189006200642fd8675282600242f580150b4e011420b81870c3e53244774187846a02a208ed5ff0c3502a60548619082e062400485eb0b4e00c447580a1008a026496081850342280a054c18911d600242f584170142169c01896250dde01142f986a90d4217f42ff85fb0c2e452433a931d282602a404c825f0a020ddc0068c271a4234c45de811d04f902a60c6818b12e606841ed40458062062420b80090d62011430d861f0d521a84023895d254d01160c4800904d208bc20b8041073e098c0048045030e0684449404580620114130868b01320e7c131910d031200242f585a7045e140420b804104ae473c17192c1276200847aa86190cea13d4128800d048641241ed862b129602a480b43db9fe21bdc80e439f8062062420b800907ce186c30f85fd008e43fc30984328063062428f803083a702644bc4189882e12ac2e493990e8206240e9884b014a097c0f3809483a706243a089e901321ac434591090ee6074c1d041898b9227a40c4432f8e8209da0f0c5c905e5002600481e10bca215c34584cb04be429a04ac4cb115228b44d9809513f1078601881e10aad00c6018868283c30cbc0f08099073d0cbe19786ef0bd2147c4758009268e13341ed86851eea44f433b826e899b23ac0f2432f80120cbc1ec839e80134c34266800903be1a0c3ea8eb303ce4a6a266c00903be17942f3930b0a32079c28986ff0df6126c3cd86810e0a022c26584cc84e3079ca47400980124ab418180098aa2002430f868b21fe09c2004c28107b2155c34480090b19155e358910a8aa323440f2454f8bce178c01886888a8f242c54e40098bc60022286c00511fd0bfe4f48890836348a40d842e59e5218ac78f40ad93ae02b211fc19105fe06443a082e4805700ac00c823e873755ac59e874127450526288814885bb07ec16e839a89fb16a401f44efa4d2399a266cebb115112deabb868a894f033428644a189fa02f21efd5351551056e30e815a81f304ac09380f90aad0ece04c8126871b37fc378432b8ce654c216bd1c507bd0b462a78bb0852f1bbc25089c105ad058e0b1832a850f00346838c67074a32fa13ec52b022e4982121c2d10e820ecc6e24239821a20e40e885b882df0dcc99040d1a2a20ed452d4065852e0652018c0990013034411c80650bde) (q (ReplayFast.packedGroup 6 0xc6c00380b3013a054411283770492069415782b704c21752100c2f9049a080a04ec0b3062a0c7418d8127065a02740a6c03f088502ce977807d81660c6c18e814d011600b420a83f51d964ddc03e853721d61b5c2bc835101f6033a0a6c0b301de0c7418a814d25d6049c15285750401053618d80072c1608bc18d80072c160c5418e814d04ce13a417c841503fa0ae20a6c0070a6e16ac28693872c164df487940b38636001c059409d800e14dc04e882f009e582a077c0070d664c6c16180ef000e0bdc45b81eb1f521e9c0a642c381de0dcc1b240ef81de262a15bc26306bd0126024800716a109f63c882bc849b4ddc18c807e844f4ddc19841b1882a4bba03bcd31046a2ef464186d51a7100a60a9831d0dae188c7e982270c7614ba00ac6d702a600542a18577026201dc014862308fa093435986eb1e96165426993ab036109360a9854310820054427418b88fe188a00ac153002a008401386b1031611fc2dd418b8262062c82d8153084200fc126917d001207a49c782e6831700a400a8021004e1ac40c5424d826201dc1b6819e8317185c3004131831604c404c812b0846089e35986d702a6150c420863883970dac1a3418b80423fec2974131804e0084014885f03160aa41148131141e14ba098c0150042009c098418b863a55640a980210dae150c225824d08a104c6358841b0c2e160a02cc2b70da2414c0988ffb1096062c34281cb0c32187c02c86a902a60b34b1a41cb82623fec0e58227056e04c47fd82c307f21c1a113c6d1056e414c0988ffb0316212c161868b0d220b5413e80db044e18740a9807d05a10b562e589210871089e36880070c82163411382d901450b4604c85ad0e650b3637c857c858704c44eb88f08263132c09842c18996022c047808d20d220f443c42b790f624dc19742ad80c61b8214fc3b706e6489a14bc0d11bf21bc2147c62d07c5010e2af804304ad06760ce88ed2856156211dc4592b7a4dd2102c441040a3e941b88f68846739cc75185671d35069e1ff8454818b1e5c11d407580ea0e740f486ef018a472429d853d034e0f2405584e8834f0e740f486ef0bca1c72062c0c500ea48bc1ce88a503d2069c28f86ef215a013c0938257045e16fc44541a78dde42b403a804f04ae0e7445280c5245e07a4a7286ef215a4b442579115045e5402062c075073a07a47ac82ad0d1501d61ce933d114a1bbc85680751d561e9c3c682b726060a3c013814280eb01d4160839d267a1bbc8568257002e0a3c93a407585820e7499e81e9018a147c004807505f23e44a8340c585820e740f48297007e03142119399088503161ce81a70582229499e829f03d23e0414b803f000e072431f82c3273200fc37790ad073a001c13c95e904660b340624233994e32fc11990bf088247ac12142cd832e0b34168822b021a12345e442d19cf23ff42348ff8859b065c0d693f50ea62f245ef8191229a3d02161c39d052e443407d82c2834f07a437781a68587091c6418fed1a610b061ce9208853f21841f880e32739077e0ef851b26c10906905803c834f03741e4405380a6141a0d2c08b11f242aa098c08d0116400c78b8131034e3dca098d0a70ac206947db808f20ee0d5c1aa8131011a57740458f1706824a4c82f904306ce484a0d2c08b1e2e023c83b808d20060084853834102961ce48f182411ee60a7c1a990b32bba0b2490981a52086495c818429f811a400c0a5873f2366023c83b91ad20bd09060469003011609020d1c1a32af109e604c838e815309e40548a7284fb414c4eb80bc84f31d04519866714e909a629c878f0709095e07c855e84a30be49184235951e199c51b81f98e82033a0aec65902b907be2d2855c83cb169425141e386ee0b020e5c42307a506fe2a0829e82eb045c295819702ea0e2471041b786ea429a0c6c26f00f21f520c4c01505fa0e742b49279116105ae1d3803c827b4e5c3a0830115ad042e358912281d33dcc04dcf17035240c201ec4bd007a02645c895cd01d2026c65b813d02d5026e0748635045e063201ec09b007a0e6c04c8b91021632c40c486e5102d042e08580e9282206fa085c06319661ae436e88170f0200f41cd80991722042c10781170651042e04c8b91007a0e6c074810b272a1b94658410b9916079c7b2403d807a042c25e4189926252047fd8cb2821703a48be8cb700c602645c89529132232cc10786b90c2900f604c8b9101d224c40858cb1007a1f92085c10701d2418c7b54103841e00fa074c0e9020632dc1cd8c7d021632cc32780990311062e22b827525ad042e081818b073612f47aa84092786042a074c0e924aa32ca074c18b02060e6c63e8621013245f45c88c05293e57343c287cb271229c488682cd01d24e946508ca9081a10ec645418d95f6199c65a418b8216040c1cd8117041e062c65b8103073612f430f84090fce45f4ae6418b82060e6c04c80ff03130cec5c84103820632dc25e8c7d01322e440c48c050d7a062c659864f0db6205c3c0947129fe11da0c5c099149e2e420c4c4bd03124adc25e8f370e5d06260818cb700c612f463e8cb3031232842169574831312f40818cb70c6624c4b14852f13a1040e25e86e3020605ae9c48a70827b143c371839b296e3282085c0991721040e650850f18fa45f4b148c05020632cc22080991722) (ReplayFast.packedGroup 6 0x14407f86e080bb02bc02e809d0112020c0438741233653f4051828d1de6130c83940a381fe014204ec051076a027405140af80a2018c04e805d22da3f642c540a3921a1af407f86dd00a1027602e809d102e1e4c04c80a10f26198c03e40a19266234a04ec817013a028c7dc80a08147026405140a98bf21982051c8170f2648943aa80850106021c0d7839703920e8c2b4886f0cce01f2050c8770cce24f204ec7930f0202140438099013a48944dd88ae813b02640288089010e22d4474949f041e187c8cd89e901fe079c10584c120e501f60c892251279017604c88bb010e021402e93eb12450176107805d12ce198c4b7405d80ba026445d805128ba016c4ab4051a732014202ec96f0cca253a028c05112ea01f450492cf0ea647b402e894480a3467c028807d80fa198c515407d80122872028d19f013a0224042807d233e27dc02889cb258e1f843ad808310c90176912809c80a3014403e919f13ee0214044808700ba43942c389e30b5e1b3c00d86ff033e46bc7f1405da33e028443584e511c61f843cc805c81430264028807d233e27dc47186d5128901f68cf807d013b0264471407d80fa229c3338a2a80fb01f46c889ca80fb021404188650ea647b402ed225128901468cf8a08809b047c18183b70582170a024c23f241602a2016c2410279006e9cc8017802a005c016800c802f006c36780070a6e1acc024801724da17da024c01500a2012404586cf0132006400385370d66069447c804d25de1594691809d045e52440eb404d811623e40d286cf01321acc279804d17ba217c19a40518d9e14dc35981288093001c9bc401b803600b600c800705ee0d6436785370d6604a407e401b800e006c763819e80370d640e581e9002a09e436780990a6e0cdc7e1802d00923cfc417827b0036043403e402d86b2005413c86cf01321acc028802d0d52258c04c8359002a09e419b81cb03d23f0c79f889300fa0434213805c80fb055c5cc405d802a001c359901324f649b4050405183d2022c1768892805b1acc29b943b066e0d6400a86cf013200640038ffb24da072c0f48279000e09ec80c82470e8212d49cd80b311264aa4113401980320bd400c89070d1e02bc4ff40198dc6005400c8423251200b200cc09925de14dc00c92d100a2005495186e304f20be422793ab24de028c87382a322021b3ca414051800e0be4879943f0a421a3a00dc27903d2003411581cb20310066003801905f243cc94492ef29f6006c08d85371066559402884df0ce213a48968449076215e2028c0191e664f349448035802a00b200dd56d0af6541200cc4232512006401f801b233e110a00dd2890036006421185372aca001c3598591007e1b24221401ba512006401f84150846005429b86b300364bac4df8a010236055418f8841006a032200dc4150846001c00d88dd04ce0d7200dc019082a155400d814f00a207ac9db4051829e001c7e285372aca4a24110827c805b00342214019802a006420a84230a6e559494486b300a207fc016885f029e188c0c58577172e215c0c2405184d201440a7811b033e58ba028c015003210542744019882a108c29b8023004205544208019006a44f400640198a6e1acc00c40358d92485a00cc1cd01320c7a00ac0150d6601f43a08019005200d436b853703fe09ac42081530caa001c04c8266806b4bbc0278fd300a214dc1018840805300a400c80150e8245dc03e86d70a6e1acc02e8fd303fe073413594750802597c065803504c20cf49a340358ac207a4077901d1d2a426484f80352121032e02e80190d6614dc36b807d0e820054014917704d6597c7e981cd080207fca3a826303d2158412f80ef149a40ac7429021204e032c80840ef83d2018c0e5815d019d01760148281003200543a0807d0dae14dc3598fd304d64e6c00a80071f420172014c015045a001c17b87410032005407783b301e6097c01440ef8a6e01f4359932f0e8210d4977405d82de0dcc17a867f05ad006603e801900ba3b2c29b86b30c7a556202ecea91d9613e4359937f08ad00667658151002a1d0403e86d70a6e1acc4208449039900563a0807d0dae14dc359801902a201740778841002a03240f185da80bb017400c815100fa1b5c00385370d664bbc0908fc5056a06fc104885e81df017400c8ea91d9613e40a8874100fa001c29b8f91111605141fa885f005a57cc281804d008e447415e87970309017600c81510a6e4a24112928108560172064c2310d59006600c801525121b5c00385370d660272028c09927350056944874100fa1b5c00385370d6606c49778fd3084a00547e285330165006e00392ef084a3f1401640198032001c00d401980a214dc00c882f000e080200cc00700fa014497587410dae14dc35980cf1fa602cc06480190c9640f415a40c98e8201f436b80070a6e1acc7e984b501924aa405940c980fa3f4c3a086d7000e14dc3598447049a00640594051819201f47e980070e8203bc028807d1fa60324301827e81df006c30240c980fa014436b86b3037d00d6064803480bb001c7e2807d0dae14dc2bc8fc107ea57cc29b86b302620172028c14d00a203ba04ec09d055d05363a0917729f6080c0a685ab0ae1080e0a983b281df02640988126816718140e6809d802e164203ec6a900fa4f4c8bb807d01de))))) (q (q (q (ReplayFast.packedGroup 6 0x12e07f90a70132013431a825f248a013a022c4cb06fe41da000c099004e012c00084191d8d000601380090096016400689650dc6414ca33805d000202ac265899f13f228b450589b30a4a126428290d0800300240258059000253f44f48095060a1a2c07092828003009c02580451ff6002402c89e92c521b8c4e88095060a1a1434587dd01c2286413c80012bd5025682980bc80bb2594025905328ce009c0048059001a1b8c9788f8d012a2402025c96504ee012c02e89e70d090176013805d1d8e02641d0405d80961a2c4b280092bc60384342867b008a195c37f805d0c3617fc434928280bb0024025868b12ca195caf180e101560114b1480270d62588ca7e873700ba1ab430b806589da1ed202ec7bd24b9013e08c948a80970114004962900fa012ca94842313220d6c244868101ce1bf437d82d308b63aac2e8404b92ca58a4022807d0952026402e804b1d56168c29c859d113e00040ce404b80ba2594004804500fa042434186732c52115402584a9009e1ed40328001012a530c0f34001ac52217c2ff86190002186a032c06501be1f4a025c04b01b24d6430f405d92ca011403e804f2c521154053805d014a02d413b95e912ca011403e8009021248743db80fa816b03fc3468f5e814f2594022807d04ee031202ec009008a01f4013826500ba459c062407d8cf204c202ec25f12ca58a498184ad004e013c03e818503e619d40f3824304b202940d0809500ba281c33c884a80fb58a400482790b9e4c0c11d825f060a0994256861f03ce4d641218081271e072c0d0805d2051013e8a480458d8a009c368800d0d42542ca474027809e10a4211841d004e1a8403e80451d8e047c44f86f325e901f630d800904c2120c25b4045804e0024089804f0d9e0484350861b0da21b1436686a325ea09bc1c3919b06061bd403e87dd051d009e02784290846002404c86b1004e016446d82a102263fec3478275060e1a2c07094fd2506201430b8316804f013c214841d08460024090804506c64a740cd82f30236009c34295e30d16185c33d80e10c3a4a0a022c127076e013c21495210012044c0908ffb016a10bc05386b10516067c0a283070d1603840a486e704de0e1c0ad8217271e03fc0224149860e1a2c07083b70aaa270c1374145817a1f54098c9af0d05049e0278423001210a437f8657233504867558158816b048405580b51d56223c38f412187ae1a14345867b0fb9047ea3483cf0d0d046e214841d069a0d8a027d4fb1eaa002408992f50cf251bca0c811b00b20a843478307023e048430f868b01c2013a090d2ef02374bd433c94190012044ca378f5502b2046c1db888f023e466c070861f0c321a9c2ad804f8dce013c137411f87fa44ea08dd46f00121c7a08cc1e7041e57f40069201231a0ab2089c0bb077219ecab8411186763212087c1bb007d042ea1f87dd2c25014e35981ff00a616042ad40fd845e2d143368d4a81f308bca77405180a2117207ac05107d903ce028882c801f014400740ef80a246aa074c08b01d1032608b849d064d02a605480c92732475a064c0c9273234c2064c0ef019203cc35086c5262a523a079c0ef01924524a6f40ef926e2692064c0b72ab6052205bc67b05de1a12054c0a9016e03bc04c8bb301e618cc06440f381322ecc07789871ff634b435c820f2886307c03180ae816f02a407780b701e609dc05492f5015209143ea40f3aab6091408589072c2650fca7c87ed031205f2077c0cf2b4201341da80f2809b0dcc02640b38ebe20fc09c81e129ad02a60598099015226245e040a981de02a2079c0f31ab103be08180ee81e719946d940ef861a03fca0440cb8132569a059c0990166033c065949317c5032e07f851701964a242d5927d1ff603bc6558461061a463c083906281df0bdc3b6840701fe19ac0778c6f161a0ac407940ef890a19ac17b876d080e03fc07780f30562564a079d3f1095e0e2c0838a5081df0ed436880ed0079032e065866b27ae517459d40cba8ba35da059c74101650326a2e8d16816702dc58e86671a5d02be36e88170f0202cc1948123015d02ce36e88170f024804a2e8c94815f03fc36e88170f024804054ccad0cca3222051c1110d2902860508299053a388a050ce09052a382a04eca5b00c60342044c5cd05e5021e0b5813c810b0c1c1f240838012110a040c10f15921d0415d40779592002415d404f845e013c1c38186809f098c19992d1271a0cb4949804f001201f409589650e221cdc30c94fb01f21bbc03b85fb0d423f34247857704be0204939825506d254fc13c408182261d9203bc5fb0d42098c175823500ee1cf406281da80ef06d407f807680fb0ccc09585550c2e1c44004804f024e03d43599293065a4e3496881072b9e01f42118429045e098c39b81c504be095436686d10b1a192413c868507b20f341b186f3042e0eec07f85470232090c03b844104664e84102407d8c2e145202ecd950752091a028c0510cc6017440b808280bb02643c9807c80a3014402e83bf001a020404280870132020c40b88210f26200c3d5809d0b1602841d1807d011219bc33283c3072e24ac17080ac8143028404e858b0106205c401805100ba0efc00686d101fe00249b3866f011203b450240898112021c05440a18106205c3c98099014102760408ffa8107) (ReplayFast.packedGroup 6 0x1b4436786b70d4253b400f80251ae6313418580491d5a17e46d340499aaa102420986191b41009600f86c50da20094a998c32804b007c0128607004f1b1422140258d8a00946da80a908be009a012c02500320c2c00f86c50d9e53b436682430d6e16c40248219006e4a82024c01f0d8a00b635093cb291d009600f86c50c12359200fc6c50d9e53b400c86cd04861b440128037009200b400f839a809353b46b98c4d299e1f14a27402d8d8a1b341218025006e1b4401680d2806f17d42fc8dc6805b006418580250d8a1b3ca7686cd048656243e5802d00ae35ec9f28db4805b009406786c527ae064a012c6c50d9e53b400c86cd04861b4435b86a10c0e4c540138d211a8600942fc830b281e3ab2013c6c50d9e53b400c86cd04861b44350861b0c3227a41fd80f9081207ec2a587c50f961f3c013802d189a53446d3402d8882460486590550b621894ac48c54804f366c62d8daf08063702012cc61262a309a00fcc5b2b121f2ca2740198d8a02645ea86cf17be1b445c186cd04861adc350801917ee18640c884090bf205cc1898b988033026436295ab0d8a026435093cb267100466338da70b6e502a001c027009a026402980030092009407f801108be02a41da8983006e00642688099041e007c367802c80330ed401289830092000c008845f0152026400c4037876a1b6406886db102e1e043e39439006d00661ce801905ee040c00f4053809a00944738010803f03fc36d8087102e1e043ec80a7003e2e4a024c02501fe000c008845f0152026402683b5130644f4ad0803f041e02cc47383b50db2034436d88170f021f1c19480379e362f3a012cf05076e04940088673227a0c0c386401180220e7404c943f04ce0bf4b0980b709e200942b487ed12aa148c01f81fd28f1009600880b701320e74133810a8023004402682a1004a17240f080850cf61dcc3454025809a0a84008802502721a149a48700804b00942f58010804b004402682a10092009400180990dde169c2d484fd07f6528407f802b0c1656dc18192f5095a46948e7854f09ae233401b40498d1e0c1c46840118606004407f8387214d007e1a48bda80231a2c04c804d076a00944c180ff0db6205c3c088150f9e000c36c801f0d461b3c008810701a2156c940810e803f13fc02683b50132000c01289830db6205c40f87810fe2152489b85af0df61bfc27883a3111e036c78b85df003e06a4a1c40258092014c2c48053009227c433e802508aa0a7a042c2f30d09012602480538ac60a847fd404980063dd41db942d224a0a7a016c53700a5007e5be8be317260c4c0cb91fa80230124a1c802d16fa2f8cab18bda80070264013801100061acc755801f0de61be433987d5010a4c0c3d18142810b0e1c042401f8022000c75580890d09000e00885cb0b5e009c0308099000600fc07f820f003e3ee41da899b010e44d436d81c9103e15a43f886f9072a175a00fc003004e35a2001c0110b9a009c04c85a5016a000c910801e800702ac37680110b4a009c2e680b506de022404c85cb094a0efc37987d50df219cc87d80bf0a3a4a5c0018283003d000e04c812b12f2000c7ab8f271eb63d847b78f251ed20b240e184dd01de0a4c04a40ab8022169401385cd016a0dbc044809922b24fcc05587d50df20f8c0ee812b12f237f205ac099073a099c9f980ab0faa19ec17d91c3124902ae37e81470fd9029e9009443180d0046053801101563dd41da802701fe00fc1079129068a317a055c5a522460f8405540a780223dd41da80270132235405385a5224602ae34e869903ca166437f87ed276a0bea053cf75076a009c04c945e8023009c6b480a7002219bc38086fb028e1a8c0f2888e814f02647ba80270172007e07f94af10ce05dc59f40119fd23dd41da80270132063c2c98011130603fc36d88170f2652bc433912906764f1c1858b3f020e418c067801f0cce0a6c1cc8cb8803f2d8c5a5801f16c1009e07f8741004e06dc15080a5870e3fec0c692f4804f009c0528099025603fc7b940a5804e1d040e9409581320c0407f9432804f1d040134091a7de239a02fc6bf125900de82f90cb1e2e41dc80190db2062434c7b980c3006e0b1c0fa81c101d6017a03ec6652b690196368806301d901763ac87f108e901669df804f2732339a027c741008a0032025c045001a090c0258af10cce319a025c099008a0034358804f0096102430f8619041e17cc02c805d293e1dfc03e94cf0a56523c0328b5680fb102430f820f293e1dfc30c85f3009e199c04c8045001a1ac4a67866d0a5635bc6dc80658832456202ec099298d0166027804b081218642f9861f041e0264022800d298e1b04185949f0efe016433394cf0a522d3a02ccda70a521c22027c001008a0034a77404b809e0c2c3f38001008a0034025404f8132011400694c6809716dc33385b2808b45f436884b30012016402285cf0c8a275c026807d0096004c04880ab099641dc86590d3070241940f6807f110a196c0da936480971b4403e804d0002002402289d7109602f434589550d22209406d83f9009e1aa430c811d05a20f74080804b0b3d013e000804513ae1b4403e884b12aa0fe405e868b01c2002402c86b10d5a17f402782a900c9013e4e882708097163c9b8949d14050116aad89d70da212cc025804508a1)) (q (ReplayFast.packedGroup 6 0x37546e886110cba371a026c04d00921bac009805109aa264c89084cf01260be404840518d620be46b4404d9caa0124016846b1c9100ae024802d00261ac434d86990d661ad4148804d00560984a7182532a5a116404a404d85220134028808b1bba02460248013012224bc01680a79c8602762388e548123022c024802d012247a404ac0b1012a3b046eb409588c611ac6ea40919be237ac2358dca8117096c13280850d321a6c32386af1c6a1a043138164810b096c02480130d361a649dc8b3080a30214028807184ca38c2028c085009a0144024802d00e2376c723846b1ca502160268051052201240168041130201c602489930092065401640418092004c375804100e244844c984ce80e309947168265009200b42338e3480a3012401680130dd61ac43598ded00a237a421884d509a637ac1fb8469086e011c6e54051809200b42368df0809b01340498291009200b400986eb0d621acc0288e5500e201f426a84310116023c0428dd4811f11c42368dda81171ac435980490dd6004c0498291009a014472a807100fa1354218802d04ca38ac2368e5080fb00b437586b10d66391c23684731c7e01f46eb40719c920b3c024801329b649fa028c049005a01c4235846500a23912038c0710113377c043c2651c6901f6218822907e6011c2e04071809200b42318e4300a30b3c02486b307e60a22026ce2505323842024c04d0092132c71a404d8092023c37684cb0116117c35886af04b2099412f8e1f1bbe389c6f88e131f8a0dfc14c84ef113a0d041da40498d621abc35986b500920134719826500a201c4095809d1bf901c637586ed0d661ad47028ddf02ce021a028ce550d5e0204031830324c5013634d8699009a38d442580510c421134716864729b2094c12d84f109ee38346e98e31075638ba028c0e3009a01243578e3501fe212c26c80bb08be090c028904904a6096c7068dd3060614440f68e310ba6129c03840518c5618a471684fb1c6d013691b80498606012400680ff21ad012635786b105f2064a019c60f022900862368e2a80270c0c35886af00260be41be401380661bac34f86ed0d661ad412780f72ab2212c009802109962134097838c80671acc019802500f900ce01980df00921abc1788265015638d471690490c560592019c0490d5e0134181808900fa090c048820f04da498c04a8e1f1bbe00cc6ef82f10d3a212c26c92351cae02cc72692f90c620d5472c8e3d0d020b2c0e3912b00a2394a04ac0490d5e022403e824301220bc404a8dcf0066029c42580b390124282053c5611c2e189c23586811c3603341e883211c310256181804d00921abc044807d04860244107826d24c60c14178862b0c5202541aa884b246a029c01980ab1c9e38e472586810596071c07a8e46815720242b940a79bae13ec6f040958d5e022412186290c5601240268303060a01f4048820f04da498c34c869f06d20254727875d0f810256044807d05e202544048682812b012434f869906060134357808900fa090c048820f04da498c1b483050d3a1d742bb4091812238cc12f8e070c5618a47078e1509f6212a044c049009a0c0c04486b30d5e0be437586b10dda1ad4048806304f209b4305933f052d0246709825f1c690226024804d0606083c136926300c63952043c12b07190136181804d05f21abc358837c810b11cc720407d85f21ac435786b509964df44e98e1280a7373c6eb86311bc10136024869f2ab1012612c8e32805b4e640fc80cf008a007c243874109b5009e0088027005a467c30380cf082202640c88025238232fa016c027002202640c88025005a16dc0248025003232fc22f8099032205d409f80a91b4e0db4048404981320644012802d0b6e370422f80270022020405181d10e8605a40b680490426084410a8b6b1f72319c1858239026a240c060840b01e501269e184132b4235ba016c01100321b9a013c011004a467c6c64011804a00640088d8d004e0dec0138099002201640128d8d073607540958a5903d20de2013c099032200440128d8d073630fc0138aa50fa21b8c6b84027804a4e246c640118032452401380990322181c0128dc11a0e319c0ea862f00221b943bf87a5078a0e8c78288c9048636e401b8236804f02640c88025003245f46e08d0703aa1b943d28ae4804b026400f82ad102e1e043e38027004a00b419f8190805b198c01340258006009400f82ad10421eac02c839b03aa0f2c17083c50746207c3f8821d28c1009e07f8099004e01240168bce80930094013801928ba00c6001809901fe04f40768ba6805b0094001801928ba0e6c0768058804f000c0274025804a002459f801f0012018c04c8025067652ba012c01f013200240138eb30049009e00f89d700324a7c3c888d6804b514c01f820f055a205c3c0806324020ca403e811080331b14368801f0d9a090c01380370032018436794ed004a1adc01681170062498423c403198c236840188db4805b007c04c9338804f002400c402580320024362941f00061b4400640198da2006400fc0030019006600f80190d461694af781e505fd006600c86c50da230cc334802d18c1006636280190d42352c3348d8901fa186a00cc02500320c2c35080270c32186c204820f261244ca012c6cf0d8a35543328da6803f006436286cd0486) (q (ReplayFast.packedGroup 6 0x36242d680c9041e2492029c09917ee0c34015800d1eea3fa49ae8c6104860e8c36085f9075e199c3ca8b650ff6006c2958d888057414c36780990a7e172c1b68fe900564d8c0059350806f00dc04c8bf7061a32ea01bcda10d7e14b401b857f1b7e1fec34b805725421f6c3f787cb005a08640ec81a3070501460cb800c806b287c083810d022e2b146c480351b7e006c8e493030b4e3684351800d1976065c24d85af22c61f843cc962b09ce318201ac1171b12041c1df80510efe1e148a687f12606003401a81a31b4100d69d6803480a3045c6c481072606045c6c481d5001a32ec0cb9201041e006c6d083490b6214b43f0903b0f561e6404983cb093e4b52027c5a90045013690485f080934e640a088cb009a33c400f82ad102e1e0404c8ba1009229ec039820f02460ca2026c099174233c4a2e80588093009400f809900c62e840869433041e18cc465400b801611ba023c00b219d00ee00584ec8067002c094402b8016589a011c00b2245008608a8bf727ea32ea009c00b0de1003e1bb85a90da2077c47c849b063617241b080bc801b004c0109389001e004c006939900ed004e0128099001a004c1da82ad00c6205c011803f041e569c3c087f7275e0c8c083869307de16d2011c00d004600ac75988f88057002c009866b001a169c0078a3f008e1bc2011c0230026003c55a800d0026139c1da4013801a00240068013001e2acc4f584e6801f02a49cc802b006636d4103803b001a003c0af8493008f01d403d403ba732537c015c03b021a00342e985dd008e00ac0e7943513de486c36f84952c8a510410782c5102e207c1878311025a1d543a381690ef2070c0d581990f3e1d42015c00d005600246794047801a174c2ee803b021a00ac1da8651055a12ec40b881f0eaa1e0433593af0e8e46241078215025a011c0e78c6e808f05b40b4806d036606b404b81bd08a61c9201dd399013200342e9802b17462fa40e785dd24360b840198be3019648c4006400fa7320264007802517d1003e012803b0812057c04c8a9f02564e640158cf71af6073c3f380a323821d9c18583110e861f340b4875b083e06f40cc874d0e76052c2b08f47114a003a01dd399001a009401d80091b6900ee9cc80250132057c54f8d7b02563d9a019c0090019003e0518743021a05b40358169282e117c762896d296e04dc09d87cd061e1d6c03781990e9a003c1f4843f08aa3da2006d399005600cc67b802b01322e8ca2e8059001a33d407f86650cce198c6688b0d19e6005495b86330076083c0574033806636bc015804f0fad00ce0198047195a199c3a08af8808f00cc6568663195500ce04c803317d200ac032800c80670c34019820f24021e143f8804703aa1e0c1d183a518aa0d0ca304047a4021e1c410802b055a0032019c033004101063a08000806700cc319802480670194009c02b00260ed462840218042475a015c0030056467c6da919f075900ae001919f00431d04a6f401386820032005c053001601347198049002609742408e1d1caa1a6c34c86af1c92191c010400b80a238cc024804100261bb401582bd070e097406a90f3052205e40af8047009a1bac35886af1c0638a47088e551c0238740058e3b0eba17ac019404184c60122015c0490e160124719805102fe013403e802b010a38440248e3300a205fc023804d008201f435786b504260ddc1c38bad265201c2042c0131be637dc14e8ebc80fb1abc35986b50d8e37f2028c04d1c66012400986af0d661ad4131937714b6014412e810500f9011e0268e3300921abc35986b501ba0604131817b00fe4ddc0238a5b00fb004c37682bd0dd61ac4357838d1be637dc6fd8ebd0c220a745b24071802638ec71483c11c05014602486b30d6a05fc095404d81fe3952024c08500fa013400986eb0d3a1a2c922804909161672024c04d00261a2c29092450dda012435786b3004a01c44314049809a1a6402880490a42147c7e880850faa1bf2042c051002649ca03ec0130d160134029808d0a421f52038d0f3098d01366ee805100261ac4359807100fa38a4721843113260fd495884b11bde0584a718e011bfa0134708407d813a00b2038ce4900fa00b2028cddd00a200b40388e4900fb11ac72a407180a200b46ee80a700e2014402486eb0d621acc21884c907ea24bc258856d02c2538c7088def1bfa12440d482bf01ca380a038c0131c51014e009868480a301240288e5500261a1416f84cb0a21014634c86fe809b0a740b1404980261a2a020c6b10d5e1acc86f8d888057004c0508de71bc60a4c6f240218c56090a009c013009200b4026802b00a2010427d863f00423754340808e8043010404282651c620124009802b0082099427d863f00a20084016404180a200ac026804905f21a040298dd71c8e0984020807c80a700ac02480510d020134016846700e2376a028c04d011100ae026802b04b609646e9402b80a2012400983fb00a200ac024802d0d621abc029862705f2090c3288b6080a7021c029804d01fe377a029c051009a012400986eb0d5e090c045865f00a5014634d86990c860144a6c408b809a012435886af0d66022a028c0130092013437586b10d5e1acc12d82531bc2377c6e680ff00a21354045c43103063752028c0ff009a004c02491211bb21ac43578993054e) (ReplayFast.packedGroup 5 0x940ec9377004500160158025003e008400285ab002649f43de809906ee23e477e8e9304960bdc1559267041a4a042028fba805700942d5801324fa007c0ec802900d20bdc01582b100460ddc17488f8805700b426a81f6804700942d58013000a006c00f81d9005200b4001800f009a292c0f4870f0cbe54ac9428fdc802700840128005003e018c0ec802924fe008c8758f170a320a44258802503b200b400f806300420014014927f0046102427f82ad103a1ee400d800f005611ec40087290ec600bc2608827001a207c3f888170f26000c04c8a4b03d2401c2ef821b03e2004a015c021004a001400f81d9005249fc01190eb081213fc156881d0f72018c01684b10522057c1bb856b08f5008e012800503b200b400f85ab013258e4482855f04ae1a8c29e83770e0605c404f4021804a007c0ec8029005a16ac04c8055085623b402186a30d5600ea00dc96500490056007823c802704f4a10803c801f19a4009800f2999004e389800f076a00fc46182ac801f003c1da80630c0e0054331801318ea1b4403080ed097900561da82ad102e1e04389920b020e003c981802480271694011801a801f1c4c1da82ad102e1e0440a800d00264804007860d0041003e009800d004a0ed438982ad102e1e4c0cb92d504e61c4c1da82ad102e1e04905810d0036005446383b50036005415688170f021c4c900820f10b2012433189df001e01946cc40138cc61c4c1da82ad102e018c0098107275e083c00d881d00660054015802d0ff21e0449f8ca5064a1aec34982f923d632f401a80ac8027006c1da8063055a20740198015005600b43fc8a510026198c49f8ca50d760be48f58cbd015a17d401ac4410b09004e00d83b500c60ab440b8713006616ac1078e5d081250bc159801280670ed415688170f8e00ac016800d2b02198c64e402b8a2e4eac00dc0030035008635d840e803702641d080250cd20bdc1da803f041e0ab440b87810cd61c8c2a240079b8e51540038cbb00c200346e3801b1a0602645fb866716ca01ec0e4803527e9001e6df8021000e14e42d2809917ee006c6818013074232ec01a920b00ba1e12003c5a5003602645fb8d89022e004c1d080071b4204fc65d4021801a006c6df809917ee32ec08a80210372041c6c485ab25d236849ab83488037064c7dc8c6101322fdc65d8023143e371c00d8da11ff6090c2fc80331b12006402f802b0efe51c2019cda10b46169c0068dbf0b6200da015c85904e64f8c18682d900660a1429395830f2a0e4c1d185690dfa1bfc06b84a0803732ec04c8bf70056003450f868f061a065c02985c70cce2d941ce801b0046)))) (q (q (ReplayFast.packedGroup 4 0x3c4221818f032e0ff400681ef01721be416d400580061b4478294610dfa090c2d7866f0006369c35f80070bb2110c3f781d90fe600b400e864c80070094007803f00b6000c1ea801e8007000c0028636801f003c002c099000a000c4de8024801f007c031800f07020082007c025002640d4002801b2942007c15688170f02000c031820f001e0ca400a81e90135005600d800504ee0094211801f0c2e083c15688170f02003c191830900c60ddc7e9832b2b7a001400d94a11dfe004c194802d2c52088cb1180030e6e274401c81a9203a07ac8c288b710c201e407d400f8036003a009c01b003e0ab440b8781041e041c194800f869e001600f86d1000a00fc117801505f2275c00788d10e61003e002803f045e007c1568817001e1b443c0820f006248040994005803e018c8538005004a007c116821f00c60d042d5809904aa097c13180132be2245c07488c48027009400f8063000a076401680290026098c75285ab0006026445281a70bc201d40234021801e000c52583388027009400f8005045e087c1bb800f11f20234755893500a23fba002c0250b56004c00f806303b200a4002809309aa008c1c08020804700940ec90fd0059008601285ab0026008400d801f00c60764001800f00fe03742f88714800b007c03180051e2e) (ReplayFast.packedGroup 3 0xc04c8191061a00246e080051a0e043436a8325001a1e143ac87f12a22063c00580671ee9002e00180091b8202640c88c670fa2369c36791910b964d8c9a784f7001612a2004c0090006001c0028d070326110c008804f004d00460018193098a110a007c003032500160018005001e00246e0400f800632fc04c819103aa003c6c685b7003259240dc813f0f0200346d387a50b962362007c041000b000c00394c1000600146e0800304a2020a002c0050006001c1df85d30022075465f8c67050e031c1e2818f032e1ea400687f1072202e2002c0030132064400383bf0ba6004400b81d5197e28b44eb80050746)) (q (ReplayFast.packedGroup 2 0x6404c801d281605d400885cb0019005e7fd855305f249540028667002d001e3a080038cc6000c003401d80061b1a00dc0031689005e00188a8802b000c581401380062bc2008c003169d002e0018ade8013000ca474005800632fc001800b001202040028d07145a0292005c003000a341c516861c8013) (q (ReplayFast.packedGroup 1 0x69cc80050132001c00086670015000600380110542199c0078009002a004c00092f52336006433c851d001a201a008c007002e012c007400d8036) (ReplayFast.packedGroup 0 0x917d000a000c00087410089)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33107 : (runProg 6 (evenMask 217) (s33107,get4 s33107 0) p33107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h93 h108 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33107 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R (R Z7392 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4656,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5421 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R (R Z6218 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z4206,(R (R Z7719 u44 44) u108 108),Z194⟩,⟨Z1046,Z4836,Z1046,Z1046⟩,⟨Z1851,(R (R Z5528 u93 93) u117 117),Z1851,Z1851⟩,⟨(R u120 Z2914 120),Z6786,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4338,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2032,(R Z5639 u117 117),Z2032,Z2032⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7005 u44 44) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z589,Z4476,Z589,Z589⟩,⟨(R u84 Z1434 84),(R Z5323 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2310,(R Z5770 u117 117),Z2310,Z2310⟩,⟨Z3564,Z7185,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7466 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R Z4695 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1750,Z5448,Z1750,Z1750⟩,⟨Z2613,Z6446,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u78 78),Z4236,(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z295 u78 78)⟩,⟨(R u54 Z1095 54),Z4862,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1898,(R Z5552 u93 93),Z1898,Z1898⟩,⟨(R u121 Z2955 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z481,(R Z4370 u93 93),Z481,Z481⟩,⟨Z1288,Z5252,Z1288,Z1288⟩,⟨(R u120 Z2075 120),Z5670,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3357,Z7041,Z3357,Z3357⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4514,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5343,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u126 Z2377 126),Z5805,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,(R (R Z7268 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u93 93),(R (R Z7561 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z917,Z4778,Z917,Z917⟩,⟨Z1773,Z5471,Z1773,Z1773⟩,⟨(R Z2660 u116 116),Z6610,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4270,Z7820,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z4889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,Z5587,Z1951,Z1951⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,(R Z4413 u93 93),Z512,Z512⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z5698 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3430,Z7073,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4570,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5365,Z1614,Z1614⟩,⟨(R Z2427 u63 63),(R Z5848 u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3691,Z7296,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4028,(R (R Z7639 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z4803,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z5497,Z1819,Z1819⟩,⟨(R Z2745 u61 61),(R (R Z6727 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4306,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5209,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z5611,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6951,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4442,Z547,Z547⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨Z2189,Z5733,Z2189,Z2189⟩,⟨Z3489,(R (R Z7141 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z803,Z4614,Z803,Z803⟩,⟨(R Z1655 u128 128),Z5390,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2482,Z6026,Z2482,Z2482⟩,⟨Z3741,Z7337,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R Z7409 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4667,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5426 u93 93),Z1712,Z1712⟩,⟨Z2564,Z6354,Z2564,Z2564⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4210,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),Z4841,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1867 u116 116),(R Z5534 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z6814 u44 44) u108 108),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z446 14),Z4345,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1235,Z5237,Z1235,Z1235⟩,⟨Z2052,Z5653,Z2052,Z2052⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨(R Z596 u108 108),Z4486,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5329 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5777,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,(R Z7200 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R (R Z7475 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z899,Z4704,Z899,Z899⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨Z2620,(R (R Z6518 u44 44) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R (R Z7768 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1107,Z4868,Z1107,Z1107⟩,⟨(R Z1920 u117 117),(R Z5559 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z6882,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4377 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5258,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,(R Z7051 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z663 14),Z4529,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1556,Z5347,Z1556,Z1556⟩,⟨(R u126 Z2388 126),Z5817,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3618,(R Z7276 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z4785 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1793,Z5476,Z1793,Z1793⟩,⟨(R Z2664 u116 116),(R (R Z6638 u44 44) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4282,(R (R Z7827 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z4899 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,(R Z5594 u117 117),Z1963,Z1963⟩,⟨(R u121 Z3047 121),Z6920,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨(R Z1363 u28 28),Z5278,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,(R Z5713 u117 117),Z2136,Z2136⟩,⟨Z3439,(R Z7080 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z758,Z4582,Z758,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),Z5371,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2435 127),(R Z5864 u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3710,Z7301,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4042,(R (R Z7650 u28 28) u116 116),Z141⟩,⟨(R (R u84 Z1018 84) u116 116),Z4811,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1825,(R Z5509 u93 93),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6735,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4315 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),Z5213,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1997 7),Z5617,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6967 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4448,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨(R Z2210 u44 44),(R Z5739 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3500,(R (R Z7154 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4624,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1659,Z5395,Z1659,Z1659⟩,⟨(R (R Z2501 u108 108) u128 128),Z6070,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3757,(R Z7353 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R Z7442 u116 116),(R u65 Z19 65)⟩,⟨Z873,Z4675,Z873,Z873⟩,⟨Z1726,Z5433,Z1726,Z1726⟩,⟨Z2576,(R (R Z6386 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4216,(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z4847,Z1076,Z1076⟩,⟨Z1871,(R (R Z5538 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z6843 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z456,Z4350,Z456,Z456⟩,⟨(R u57 Z1245 57),Z5241,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2062 120),Z5657,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3333,(R Z7025 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z602 14),Z4494,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1461,(R Z5333 u93 93),Z1461,Z1461⟩,⟨Z2332,Z5790,Z2332,Z2332⟩,⟨Z3589,(R Z7225 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R (R (R Z7484 u44 44) u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4769,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1759,(R Z5460 u117 117),Z1759,Z1759⟩,⟨Z2632,(R Z6550 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z4256,(R (R Z7791 u44 44) u108 108),(R u71 Z322 71)⟩,⟨Z1116,Z4876,Z1116,Z1116⟩,⟨Z1924,(R Z5566 u93 93),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4396 u93 93),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1326,Z5262,Z1326,Z1326⟩,⟨(R u57 Z2099 57),Z5685,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3386,(R Z7058 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4540 u117 117),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z5353,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2402,Z5823,Z2402,Z2402⟩,⟨Z3644,(R Z7281 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R (R Z7608 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z969,Z4791,Z969,Z969⟩,⟨Z1805,Z5482,Z1805,Z1805⟩,⟨Z2680,(R (R Z6674 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z343 7),Z4290,(R Z7835 u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5197,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1973 u118 118),Z5600,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6926,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z529,Z4428,Z529,Z529⟩,⟨Z1370,Z5285,Z1370,Z1370⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5720,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3447,(R (R Z7103 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u14 Z771 14),Z4592,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1635,Z5377,Z1635,Z1635⟩,⟨(R Z2449 u79 79),Z5982,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3719,Z7313,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4192,(R (R Z7674 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4819 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1834,(R Z5515 u93 93),Z1834,Z1834⟩,⟨Z2838,(R Z6746 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),Z4322,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5220,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2013 71),Z5623,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z6978 u44 44) u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z574,(R Z4456 u117 117),Z574,Z574⟩,⟨Z1424,Z5315,Z1424,Z1424⟩,⟨Z2233,(R Z5757 u117 117),Z2233,Z2233⟩,⟨Z3521,(R (R Z7167 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z4632,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z5401,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6094 u116 116),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3762,(R (R Z7360 u28 28) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7447 u28 28),(R u65 Z23 65)⟩,⟨(R Z886 u20 20),(R Z4680 u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1743,(R Z5439 u117 117),Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u118 118),Z6426,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z286,Z4229,(R (R Z7752 u28 28) u116 116),Z286⟩,⟨Z1082,Z4854,Z1082,Z1082⟩,⟨Z1879,(R Z5545 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z469,(R Z4355 u117 117),Z469,Z469⟩,⟨(R u121 Z1271 121),Z5248,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2070 120),Z5665,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3351,(R (R Z7033 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z625,(R Z4499 u117 117),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5338 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),(R Z5798 u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3596,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3988,(R Z7520 u116 116),(R u1 Z41 1)⟩,⟨Z908,Z4773,Z908,Z908⟩,⟨Z1763,Z5466,Z1763,Z1763⟩,⟨Z2637,Z6574,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z329 71),Z4262,(R (R Z7812 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),Z4883,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1931,(R (R Z5573 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,(R Z4403 u93 93),Z499,Z499⟩,⟨Z1337,Z5268,Z1337,Z1337⟩,⟨(R u121 Z2115 121),Z5691,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3424,(R (R Z7064 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4561,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),Z5358,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2408,(R Z5833 u117 117),Z2408,Z2408⟩,⟨Z3656,(R Z7290 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R Z7621 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4795 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1815,(R Z5490 u117 117),Z1815,Z1815⟩,⟨(R u54 Z2726 54),(R Z6710 u116 116),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z363 71),Z4295,(R (R (R Z7844 u44 44) u108 108) u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5202,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5606,Z1977,Z1977⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨Z543,Z4432,Z543,Z543⟩,⟨Z1379,Z5292,Z1379,Z1379⟩,⟨(R Z2185 u108 108),Z5726,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3456,Z7119,Z3456,Z3456⟩⟩,⟨⟨Z778,Z4603,Z778,Z778⟩,⟨Z1644,Z5383,Z1644,Z1644⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6006,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3735,Z7332,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4200 u93 93),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u84 Z184 84)⟩,⟨Z1032,Z4828,Z1032,Z1032⟩,⟨(R Z1843 u44 44),(R Z5521 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6773,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4330,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5227 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2021 71),Z5632,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3257 127),(R Z6992 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z580,Z4470,Z580,Z580⟩,⟨(R u84 Z1429 84),Z5319,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2239 u108 108),Z5763,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3548,Z7179,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),Z4644,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5408 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R Z6130 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,Z7377,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R (R (R Z7393 u44 44) u108 108) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4658 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5422 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R (R Z6334 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4207,(R (R Z7727 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,Z4838,Z1047,Z1047⟩,⟨Z1857,(R Z5530 u93 93),Z1857,Z1857⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z6789 u44 44) u108 108),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5233 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2035,Z5641,Z2035,Z2035⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩,⟨⟨Z593,Z4478,Z593,Z593⟩,⟨(R u84 Z1435 84),Z5325,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5772,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3566,(R Z7186 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7469,(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R Z4696 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1752,Z5449,Z1752,Z1752⟩,⟨Z2616,Z6450,Z2616,Z2616⟩⟩,⟨⟨Z296,(R Z4240 u117 117),(R (R Z7761 u28 28) u116 116),Z296⟩,⟨Z1103,Z4863,Z1103,Z1103⟩,⟨Z1899,(R Z5553 u93 93),Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R (R Z6878 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z482,(R Z4371 u93 93),Z482,Z482⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5253,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2076 120),Z5672,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3359,Z7044,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z653 14),Z4519,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1553,Z5344,Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R Z5807 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3614,Z7272,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R (R (R Z7562 u44 44) u108 108) u116 116),(R u65 Z63 65)⟩,⟨Z932,Z4779,Z932,Z932⟩,⟨Z1787,Z5473,Z1787,Z1787⟩,⟨(R Z2661 u116 116),(R (R Z6614 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4274,(R Z7821 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z4890 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z5588,Z1954,Z1954⟩,⟨(R u57 Z3034 57),(R (R Z6913 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,(R Z4414 u93 93),Z514,Z514⟩,⟨Z1352,(R Z5273 u117 117),Z1352,Z1352⟩,⟨(R u121 Z2125 121),(R Z5703 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3433,Z7075,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),Z4571,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5366,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2428,(R Z5853 u117 117),Z2428,Z2428⟩,⟨Z3696,(R Z7297 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,(R Z7641 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),Z4806,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1821,(R Z5499 u117 117),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6731,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4307,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5210,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),Z5612,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z6955 u44 44) u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z548,Z4444,Z548,Z548⟩,⟨Z1390,(R Z5299 u117 117),Z1390,Z1390⟩,⟨Z2200,(R Z5734 u117 117),Z2200,Z2200⟩,⟨Z3491,Z7146,Z3491,Z3491⟩⟩,⟨⟨Z804,Z4615,Z804,Z804⟩,⟨(R Z1656 u128 128),Z5391,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2484,Z6046,Z2484,Z2484⟩,⟨Z3753,(R (R Z7339 u44 44) u108 108),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7413 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4668,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,(R (R Z5427 u93 93) u117 117),Z1720,Z1720⟩,⟨(R u54 Z2566 54),Z6358,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4211,(R Z7738 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4842,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5535 u93 93),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z6835 u44 44) u108 108),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z447 14),Z4346,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u57 Z1239 57),Z5238,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u56 56),Z5654,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3322,(R (R Z7018 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z597 u108 108),Z4488,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1439,(R Z5330 u93 93),Z1439,Z1439⟩,⟨(R Z2321 u61 61),(R Z5779 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,(R (R Z7211 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3895,(R Z7477 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R Z4715 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨Z2623,(R Z6538 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),Z4253,(R (R Z7772 u44 44) u108 108),(R u71 Z318 71)⟩,⟨Z1110,Z4870,Z1110,Z1110⟩,⟨(R Z1921 u117 117),(R Z5560 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4379 u93 93),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R u57 Z2089 57),Z5681,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7054,Z3382,Z3382⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4531,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1558,(R Z5348 u117 117),Z1558,Z1558⟩,⟨(R u126 Z2391 126),Z5818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3619,Z7277,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z4786,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1796,(R Z5477 u117 117),Z1796,Z1796⟩,⟨Z2668,Z6642,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),Z4284,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5193,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1965,Z5596,Z1965,Z1965⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4424,Z519,Z519⟩,⟨(R Z1364 u28 28),Z5279,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5715,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3441,Z7083,Z3441,Z3441⟩⟩,⟨⟨(R u14 Z759 14),Z4583,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5374,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2439 127),Z5954,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3713,(R (R Z7303 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z156,Z4043,(R (R Z7656 u44 44) u108 108),Z156⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4813 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1828,(R Z5510 u93 93),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6742,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4316 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5216,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2007 71),Z5619,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3205 126),Z6971,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4450,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1421,(R Z5308 u117 117),Z1421,Z1421⟩,⟨(R Z2212 u44 44),Z5741,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3501,Z7158,Z3501,Z3501⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4628,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u1 Z1666 1),Z5397,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6074,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3758,(R Z7355 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7444 u28 28),(R u65 Z20 65)⟩,⟨Z882,Z4676,Z882,Z882⟩,⟨Z1729,Z5434,Z1729,Z1729⟩,⟨(R u54 Z2579 54),(R Z6394 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z247,Z4224,(R Z7749 u28 28),Z247⟩,⟨Z1077,Z4849,Z1077,Z1077⟩,⟨Z1873,(R Z5540 u93 93),Z1873,Z1873⟩,⟨(R u57 Z2946 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z457 14),Z4351,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2064 120),(R Z5659 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3337,(R (R Z7027 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z603 14),Z4496,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5334 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,Z5791,Z2334,Z2334⟩,⟨Z3591,(R (R Z7234 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R (R Z7508 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R Z4770 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1760,Z5462,Z1760,Z1760⟩,⟨Z2633,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z325 71),(R Z4258 u93 93),(R (R (R Z7792 u44 44) u108 108) u116 116),(R u71 Z325 71)⟩,⟨Z1119,Z4877,Z1119,Z1119⟩,⟨Z1925,(R Z5567 u93 93),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R Z4399 u93 93),Z493,Z493⟩,⟨Z1328,Z5263,Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z5687,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,Z7059,Z3388,Z3388⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4548,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R Z1579 u63 63),Z5355,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2403,(R Z5824 u117 117),Z2403,Z2403⟩,⟨Z3645,(R (R Z7283 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,Z7612,(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4792,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,(R Z5484 u117 117),Z1808,Z1808⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z6682 u116 116),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4291,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1974 u118 118),Z5602,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3058 121),(R (R Z6928 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,Z4429,Z535,Z535⟩,⟨Z1372,Z5287,Z1372,Z1372⟩,⟨Z2171,(R Z5721 u117 117),Z2171,Z2171⟩,⟨Z3451,Z7107,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z773 14),Z4594,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1637,(R Z5378 u117 117),Z1637,Z1637⟩,⟨Z2454,(R Z5990 u28 28),Z2454,Z2454⟩,⟨Z3721,Z7320,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4196,(R Z7676 u116 116),(R Z165 u20 20)⟩,⟨Z1023,(R Z4820 u93 93),Z1023,Z1023⟩,⟨Z1837,(R Z5516 u93 93),Z1837,Z1837⟩,⟨(R u127 (R u120 Z2856 120) 127),(R (R Z6760 u44 44) u108 108),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),(R Z5222 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3254 127),(R Z6980 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z575,Z4462,Z575,Z575⟩,⟨(R u84 Z1425 84),Z5316,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2236 u108 108),Z5759,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3545,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z821 1),(R Z4636 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1678 1),Z5403,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,Z6114,Z2507,Z2507⟩,⟨Z3763,(R (R Z7366 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4686,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z5443,Z1744,Z1744⟩,⟨(R (R Z2608 u116 116) u118 118),Z6430,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z289,Z4231,(R Z7753 u28 28),Z289⟩,⟨(R u54 Z1083 54),(R Z4855 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1882,(R Z5546 u93 93),Z1882,Z1882⟩,⟨(R u121 Z2951 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z470,(R Z4356 u117 117),Z470,Z470⟩,⟨(R u121 Z1276 121),Z5249,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z5666,Z2071,Z2071⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4500 u117 117),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u126 Z1539 126),Z5340,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2345 u125 125),Z5800,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3609,(R (R Z7261 u44 44) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R Z7537 u116 116),(R u1 Z42 1)⟩,⟨Z909,Z4774,Z909,Z909⟩,⟨Z1764,Z5467,Z1764,Z1764⟩,⟨Z2651,(R (R Z6586 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z4263,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),Z4884,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1934 54),(R Z5575 u93 93),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3021 57),Z6896,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z500,(R (R Z4405 u93 93) u117 117),Z500,Z500⟩,⟨Z1338,Z5269,Z1338,Z1338⟩,⟨(R u121 Z2117 121),Z5693,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,Z7069,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),Z4562,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),(R Z5359 u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2412,Z5838,Z2412,Z2412⟩,⟨Z3658,(R Z7292 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,Z7622,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z4797,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1816,Z5492,Z1816,Z1816⟩,⟨(R u54 Z2729 54),Z6713,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4297 u117 117),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z5203,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z5608,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6939,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4434,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1381,Z5293,Z1381,Z1381⟩,⟨(R Z2186 u108 108),(R Z5728 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3458,(R (R Z7124 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z783,(R Z4605 u117 117),Z783,Z783⟩,⟨Z1646,Z5384,Z1646,Z1646⟩,⟨(R (R Z2478 u46 46) u64 64),Z6010,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3737,(R Z7333 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4202,(R (R Z7695 u28 28) u116 116),(R u84 Z186 84)⟩,⟨Z1038,Z4829,Z1038,Z1038⟩,⟨(R Z1844 u44 44),(R Z5522 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R (R Z6775 u44 44) u108 108),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4331,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5228 u93 93),Z1222,Z1222⟩,⟨(R u71 Z2022 71),(R Z5634 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6994 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z583,Z4473,Z583,Z583⟩,⟨Z1430,Z5320,Z1430,Z1430⟩,⟨(R Z2240 u108 108),Z5766,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3550,Z7181,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z4650,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5413 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6138,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3787,(R (R Z7379 u44 44) u108 108),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7401 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4659 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5424 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),(R Z6342 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4208,(R (R (R Z7728 u44 44) u108 108) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,Z4839,Z1050,Z1050⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5532 u93 93),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6791 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z436,Z4342,Z436,Z436⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5235,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2041,(R Z5643 u117 117),Z2041,Z2041⟩,⟨Z3318,(R Z7007 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z594 u108 108),Z4482,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1436,(R Z5327 u93 93),Z1436,Z1436⟩,⟨(R (R Z2318 u46 46) u61 61),Z5774,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,(R Z7192 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R (R Z7470 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z895,Z4702,Z895,Z895⟩,⟨Z1753,(R Z5450 u117 117),Z1753,Z1753⟩,⟨Z2617,(R (R Z6478 u44 44) u108 108),Z2617,Z2617⟩⟩,⟨⟨(R Z297 u78 78),Z4246,(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z297 u78 78)⟩,⟨Z1104,(R Z4864 u117 117),Z1104,Z1104⟩,⟨Z1902,(R (R Z5555 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,(R Z4372 u93 93),Z486,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5254 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2078,Z5674,Z2078,Z2078⟩,⟨Z3372,Z7046,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z654 14),Z4524,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1554,Z5345,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z5809,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3615,(R (R Z7274 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R Z7588 u28 28),(R u65 Z64 65)⟩,⟨Z935,(R Z4780 u117 117),Z935,Z935⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨(R Z2662 u116 116),(R Z6622 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4276,Z7822,(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z4892,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,Z5592,Z1957,Z1957⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6917,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z515,(R Z4415 u93 93),Z515,Z515⟩,⟨Z1355,Z5275,Z1355,Z1355⟩,⟨(R u121 Z2126 121),Z5710,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3434,Z7076,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z723 7),Z4572,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5367,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2430 127),Z5855,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3707,Z7298,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4031,(R Z7646 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),Z4807,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6732,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4308,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5211,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1993 7),(R Z5613 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6957 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z551,Z4446,Z551,Z551⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨Z2204,Z5736,Z2204,Z2204⟩,⟨Z3495,Z7147,Z3495,Z3495⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4616,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R Z1657 u128 128),Z5392,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2489,Z6054,Z2489,Z2489⟩,⟨Z3754,(R Z7343 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R (R Z7419 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z859,Z4673,Z859,Z859⟩,⟨Z1723,(R Z5429 u93 93),Z1723,Z1723⟩,⟨(R u54 Z2567 54),(R Z6362 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4212,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4843,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5536 u93 93),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2940 57),(R Z6839 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4347,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u57 Z1242 57),Z5239,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u56 56),Z5655,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3325,(R Z7020 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z598 u108 108),Z4490,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5331 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2323,(R Z5784 u117 117),Z2323,Z2323⟩,⟨Z3575,Z7220,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3939,(R (R Z7479 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R Z4716 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1757,Z5458,Z1757,Z1757⟩,⟨Z2626,(R Z6542 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z4254,(R (R Z7778 u44 44) u108 108),(R u71 Z319 71)⟩,⟨Z1113,Z4871,Z1113,Z1113⟩,⟨(R Z1922 u117 117),(R (R Z5562 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6885,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z490,(R Z4386 u93 93),Z490,Z490⟩,⟨Z1322,Z5260,Z1322,Z1322⟩,⟨(R u57 Z2095 57),Z5682,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7056,Z3384,Z3384⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4532,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1559,Z5350,Z1559,Z1559⟩,⟨(R Z2396 u78 78),(R Z5819 u117 117),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3620,(R (R Z7279 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R (R Z7595 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4787,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1797,Z5479,Z1797,Z1797⟩,⟨Z2669,(R Z6646 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),Z4286,(R (R Z7829 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5195,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z5598,Z1968,Z1968⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6923,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨(R Z1365 u28 28),(R Z5281 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5718,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3445,(R (R Z7091 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u14 Z762 14),Z4584,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1633,Z5375,Z1633,Z1633⟩,⟨(R u127 Z2441 127),Z5974,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3715,Z7308,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z159,Z4044,(R Z7658 u116 116),Z159⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4815 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1830,(R Z5511 u93 93),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6744 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4318,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),Z5217,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),Z5620,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3206 126),Z6975,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4451,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z5313 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2213 u44 44),(R Z5743 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3505,(R (R Z7159 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z809 u79 79),Z4630,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u1 Z1672 1),Z5398,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u128 128),Z6082,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3759,(R Z7356 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7445 u28 28),(R u65 Z21 65)⟩,⟨Z884,(R Z4677 u117 117),Z884,Z884⟩,⟨Z1740,Z5436,Z1740,Z1740⟩,⟨(R Z2584 u58 58),Z6398,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u14 Z267 14),Z4226,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u14 Z267 14)⟩,⟨Z1079,Z4850,Z1079,Z1079⟩,⟨Z1876,(R Z5543 u93 93),Z1876,Z1876⟩,⟨(R u57 Z2947 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4353 u117 117),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u121 Z1265 121),(R Z5243 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2067,Z5661,Z2067,Z2067⟩,⟨Z3339,(R (R Z7031 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z605 14),(R Z4497 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5335 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,Z5794,Z2336,Z2336⟩,⟨Z3593,(R (R Z7244 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R Z7510 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4771,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1761,Z5464,Z1761,Z1761⟩,⟨Z2634,(R (R Z6562 u28 28) u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z326 71),(R Z4259 u93 93),(R (R Z7799 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),(R Z4879 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1927 54),(R (R Z5568 u93 93) u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z496,(R Z4400 u93 93),Z496,Z496⟩,⟨Z1331,(R Z5264 u117 117),Z1331,Z1331⟩,⟨(R u57 Z2102 57),Z5688,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,Z7061,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4554,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,Z5356,Z1584,Z1584⟩,⟨Z2405,Z5826,Z2405,Z2405⟩,⟨Z3647,(R (R Z7287 u44 44) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z4020,(R (R Z7614 u44 44) u108 108),Z87⟩,⟨(R u84 Z998 84),Z4793,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1813,Z5486,Z1813,Z1813⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R (R Z6694 u44 44) u108 108) u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4292,(R Z7840 u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5199,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1975 u118 118),Z5603,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3059 121),Z6934,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4430,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1373,(R Z5288 u117 117),Z1373,Z1373⟩,⟨Z2180,Z5723,Z2180,Z2180⟩,⟨Z3452,Z7109,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z774 14),Z4597,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1638,Z5380,Z1638,Z1638⟩,⟨Z2463,Z5998,Z2463,Z2463⟩,⟨Z3722,Z7325,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4197 u93 93),(R (R Z7682 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z1025,(R (R Z4822 u93 93) u117 117),Z1025,Z1025⟩,⟨(R Z1839 u44 44),(R (R Z5517 u93 93) u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2857 120),(R Z6762 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z5224 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),(R Z5628 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3255 127),(R (R Z6988 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z577,Z4463,Z577,Z577⟩,⟨Z1426,Z5317,Z1426,Z1426⟩,⟨(R Z2237 u108 108),Z5761,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3546,Z7176,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z4642,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5404 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6122,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3764,Z7367,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R (R Z7451 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R Z890 u20 20),Z4687,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1746,Z5444,Z1746,Z1746⟩,⟨(R Z2611 u118 118),(R (R Z6434 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z292,Z4232,(R (R (R Z7755 u28 28) u44 44) u108 108),Z292⟩,⟨Z1088,Z4857,Z1088,Z1088⟩,⟨Z1885,(R (R Z5547 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6866,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z476,Z4362,Z476,Z476⟩,⟨(R u121 Z1277 121),Z5250,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2072 120),Z5667,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4506,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u126 Z1541 126),Z5341,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),Z5802,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3610,Z7262,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R (R Z7548 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z910,Z4775,Z910,Z910⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨Z2655,(R Z6594 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4264,Z7818,(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1128 u118 118),(R Z4885 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1937,(R (R Z5577 u93 93) u117 117),Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R (R Z6897 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,(R (R Z4407 u93 93) u117 117),Z503,Z503⟩,⟨Z1339,Z5270,Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R Z5694 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,Z7070,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),Z4563,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5361,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2423,(R Z5839 u117 117),Z2423,Z2423⟩,⟨Z3663,Z7293,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R (R Z7627 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z4800,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1817,Z5494,Z1817,Z1817⟩,⟨Z2735,Z6715,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R Z4298 u117 117),(R (R Z7850 u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5204 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z5609,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6940,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4438,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1384,(R Z5294 u117 117),Z1384,Z1384⟩,⟨Z2187,Z5730,Z2187,Z2187⟩,⟨Z3472,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z801,(R Z4607 u117 117),Z801,Z801⟩,⟨Z1649,(R Z5386 u117 117),Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6014 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3738,Z7334,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4204,(R (R Z7708 u44 44) u108 108),(R u84 Z187 84)⟩,⟨Z1041,Z4832,Z1041,Z1041⟩,⟨Z1845,(R Z5525 u93 93),Z1845,Z1845⟩,⟨(R u127 Z2868 127),(R Z6783 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4332,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),(R Z5229 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2023 71),Z5636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z584,Z4474,Z584,Z584⟩,⟨(R u84 Z1431 84),Z5321,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2241,Z5768,Z2241,Z2241⟩,⟨Z3551,Z7182,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z843 65),Z4654,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5418 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R (R Z6154 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,Z7383,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R (R Z7407 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),Z4666,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5425 u93 93),Z1706,Z1706⟩,⟨Z2560,Z6350,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4209,(R Z7734 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),Z4840,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1866 u108 108),(R Z5533 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6812,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z440,Z4344,Z440,Z440⟩,⟨(R u120 Z1228 120),Z5236,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2048,(R Z5648 u117 117),Z2048,Z2048⟩,⟨Z3319,Z7009,Z3319,Z3319⟩⟩,⟨⟨(R Z595 u108 108),Z4484,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5328 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5775 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,(R (R Z7198 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7472 u116 116),(R u65 Z31 65)⟩,⟨Z897,Z4703,Z897,Z897⟩,⟨Z1754,Z5452,Z1754,Z1754⟩,⟨Z2619,(R Z6486 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R Z298 u78 78),Z4247,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R Z298 u78 78)⟩,⟨Z1105,Z4866,Z1105,Z1105⟩,⟨Z1919,(R Z5557 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4374 u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5256,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2083,(R Z5676 u117 117),Z2083,Z2083⟩,⟨Z3373,(R (R Z7049 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z657 14),Z4526,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1555,Z5346,Z1555,Z1555⟩,⟨(R u126 Z2386 126),(R Z5812 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,Z7275,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z4782,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z5475,Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z6634,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4278,(R (R Z7823 u44 44) u108 108),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z4894 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1961,Z5593,Z1961,Z1961⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,(R Z4416 u93 93),Z517,Z517⟩,⟨Z1358,Z5277,Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z5711,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3437,(R (R Z7078 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),(R Z4576 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5369 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2433 127),(R Z5858 u117 117),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3708,Z7300,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4036 u117 117),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4809 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,(R Z5504 u117 117),Z1824,Z1824⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6733,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4314 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5212,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z5615,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6964,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z557,Z4447,Z557,Z557⟩,⟨Z1392,(R Z5303 u117 117),Z1392,Z1392⟩,⟨Z2207,Z5738,Z2207,Z2207⟩,⟨Z3498,(R (R Z7148 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4622,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1658 u128 128),(R Z5393 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2495,Z6058,Z2495,Z2495⟩,⟨Z3756,(R (R Z7349 u44 44) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7424 u28 28),(R u1 Z18 1)⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨Z1724,Z5432,Z1724,Z1724⟩,⟨(R u54 Z2573 54),Z6374,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4214,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4845 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5537 u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2941 57),(R Z6841 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4348,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u57 Z1244 57),Z5240,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2059 120),Z5656,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3326,(R (R Z7023 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨Z1443,(R Z5332 u93 93),Z1443,Z1443⟩,⟨Z2325,Z5789,Z2325,Z2325⟩,⟨Z3579,(R (R Z7223 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R (R Z7483 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z4768,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,Z5459,Z1758,Z1758⟩,⟨Z2629,(R Z6546 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z4255,(R (R Z7783 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1114,(R Z4872 u117 117),Z1114,Z1114⟩,⟨(R Z1923 u117 117),(R Z5564 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6889,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4390 u93 93),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1325,Z5261,Z1325,Z1325⟩,⟨(R u57 Z2097 57),(R Z5683 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,Z7057,Z3385,Z3385⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4535,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z5352,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,Z5821,Z2401,Z2401⟩,⟨Z3642,Z7280,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R (R Z7601 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4789,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1799,Z5481,Z1799,Z1799⟩,⟨Z2674,Z6650,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z342 7),Z4288,Z7834,(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5196,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u118 118),Z5599,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6925,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z523,Z4427,Z523,Z523⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨(R (R Z2161 u46 46) u58 58),Z5719,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3446,Z7095,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z770 14),Z4590,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1634,Z5376,Z1634,Z1634⟩,⟨(R u127 Z2444 127),Z5978,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3716,(R Z7310 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4191,(R Z7671 u116 116),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4816 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1831,(R Z5513 u93 93),Z1831,Z1831⟩,⟨Z2825,Z6745,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z401 1),Z4320,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 Z1212 120),(R Z5218 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2012 71),(R Z5621 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),Z6976,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z573,(R Z4455 u117 117),Z573,Z573⟩,⟨Z1423,Z5314,Z1423,Z1423⟩,⟨(R Z2214 u44 44),(R Z5748 u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3519,(R (R Z7163 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4631,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R Z5399 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6086 u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3760,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R Z7446 u28 28),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R Z4679 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,Z5437,Z1741,Z1741⟩,⟨Z2596,Z6422,Z2596,Z2596⟩⟩,⟨⟨Z270,Z4228,(R Z7751 u28 28),Z270⟩,⟨(R u54 Z1080 54),Z4853,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1877,(R Z5544 u93 93),Z1877,Z1877⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6852 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4354 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u121 Z1270 121),Z5247,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2068 120),Z5664,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3341,(R (R (R Z7032 u44 44) u108 108) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z609 14),(R Z4498 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5336 u93 93) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z5796,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3595,(R Z7248 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3986,(R (R Z7518 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z907,Z4772,Z907,Z907⟩,⟨Z1762,Z5465,Z1762,Z1762⟩,⟨Z2635,(R Z6566 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z328 71),(R Z4260 u93 93),(R (R Z7808 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),Z4881,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1928,(R Z5570 u93 93),Z1928,Z1928⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨Z497,(R Z4402 u93 93),Z497,Z497⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨(R u121 Z2112 121),(R Z5689 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3422,Z7062,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4560,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1586 127),Z5357,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2406,(R Z5828 u117 117),Z2406,Z2406⟩,⟨Z3649,(R (R (R Z7288 u44 44) u108 108) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4021,(R (R Z7619 u44 44) u108 108),Z88⟩,⟨(R u84 Z999 84),Z4794,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1814,Z5488,Z1814,Z1814⟩,⟨(R u54 Z2725 54),(R Z6702 u116 116),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z362 71),Z4294,(R Z7842 u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5201,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1976 u118 118),(R Z5604 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3060 121),(R Z6936 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4431,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1375,Z5290,Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z5725,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3454,(R (R Z7114 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z777,Z4602,Z777,Z777⟩,⟨Z1640,Z5382,Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6002,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3733,(R (R Z7328 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4199 u93 93),(R (R (R Z7683 u44 44) u108 108) u116 116),(R u84 Z181 84)⟩,⟨Z1028,(R Z4824 u93 93),Z1028,Z1028⟩,⟨(R Z1842 u44 44),(R Z5519 u93 93),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2858 120),Z6764,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4329,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),(R Z5225 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),Z5630,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3256 127),(R Z6990 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z578,Z4464,Z578,Z578⟩,⟨(R u84 Z1428 84),Z5318,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2238 u108 108),Z5762,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3547,(R Z7178 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z4643,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6126,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,Z7370,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,Z7461,(R u65 Z27 65)⟩,⟨(R u84 Z891 84),Z4688,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1749,Z5446,Z1749,Z1749⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6442 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z294 u78 78),Z4235,(R (R Z7757 u28 28) u116 116),(R Z294 u78 78)⟩,⟨(R u54 Z1089 54),Z4860,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1893,(R Z5549 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z480,Z4364,Z480,Z480⟩,⟨(R Z1282 u93 93),Z5251,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u120 Z2073 120),(R Z5668 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3355,Z7040,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z4508,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u126 Z1544 126),Z5342,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),(R Z5803 u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3611,(R Z7263 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3994 u93 93),(R (R Z7553 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z915,Z4776,Z915,Z915⟩,⟨Z1767,(R Z5469 u117 117),Z1767,Z1767⟩,⟨Z2659,Z6602,Z2659,Z2659⟩⟩,⟨⟨Z334,Z4266,(R (R Z7819 u44 44) u108 108),Z334⟩,⟨Z1129,Z4887,Z1129,Z1129⟩,⟨(R u54 Z1940 54),(R (R Z5582 u93 93) u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z509,(R (R Z4408 u93 93) u117 117),Z509,Z509⟩,⟨Z1340,Z5271,Z1340,Z1340⟩,⟨(R u121 Z2121 121),Z5696,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3428,(R Z7072 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z4566,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5364,Z1606,Z1606⟩,⟨(R Z2426 u63 63),Z5841,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3689,Z7295,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,(R (R (R Z7628 u44 44) u108 108) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z4802,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,(R Z5495 u117 117),Z1818,Z1818⟩,⟨Z2738,Z6716,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z366 71),(R Z4300 u117 117),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5206,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z5610,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6942 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4440,Z546,Z546⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨(R Z2188 u108 108),Z5732,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3488,(R (R Z7135 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z802,(R Z4608 u117 117),Z802,Z802⟩,⟨(R Z1654 u128 128),Z5388,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6022 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3739,Z7336,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z189,Z4205,(R (R Z7714 u44 44) u108 108),Z189⟩,⟨Z1044,(R Z4834 u117 117),Z1044,Z1044⟩,⟨Z1848,(R Z5526 u93 93),Z1848,Z1848⟩,⟨(R u127 Z2869 127),Z6785,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4334,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z5230 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z6999 u28 28) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z586,Z4475,Z586,Z586⟩,⟨Z1432,Z5322,Z1432,Z1432⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3563,(R (R Z7184 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),Z4655,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5420 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z6162 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3793,(R (R Z7384 u44 44) u108 108),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33107 ok33107)
