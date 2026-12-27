import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963856087935844363) (lf 101166210547750) (lf 57349)) (node (lf 99517413499043) (lf 125354527146084) (lf 99517413499043) (lf 99517413499043)) (node (lf 126458200129730) (lf 1008906378532044854) (lf 126458200129730) (lf 126458200129730)) (node (lf 974947) (lf 1026943867054456922) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 125353654517818) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 864776897476165660) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 1116992771602710582) (lf 62127843418185) (lf 62127843418185)) (node (lf 3285391) (lf 1130493675819008012) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 1080989262411497483) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 819749697295401004) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701915) (lf 900825487046672448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 1130534359360454692) (lf 3457325) (lf 3457325))) (node (node (lf 1946378261) (lf 100065759707190) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244535) (lf 819754096684089396) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023655) (lf 8486511190180933402696) (lf 2023655) (lf 2023655)) (node (lf 3408231) (lf 765688905285763084) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204363) (lf 819749693805658123) (lf 111063023157322) (lf 1204363)) (node (lf 1324114368157466630) (lf 774704903854850076) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1646729) (lf 864791192469504054) (lf 1646729) (lf 1646729)) (node (lf 2023543) (lf 8456585306) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 105562445267008) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1026906483658948636) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 1035937872303685690) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3178765) (lf 1130507970007253012) (lf 3178765) (lf 3178765))) (node (node (lf 10268876933) (lf 85772107989020) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 864785692495446060) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609909481630) (lf 1008911876090445888) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391803) (lf 138000118513706) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 1026926278358106176) (lf 2080595991) (lf 2080595991)) (node (lf 105015575691422) (lf 864790091615698996) (lf 105015575691422) (lf 105015575691422)) (node (lf 16712081609) (lf 1008923970718318668) (lf 16712081609) (lf 16712081609)) (node (lf 3391859) (lf 828753600833699860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630683653) (lf 94567329153068) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 9150395794262824747036) (lf 1368201) (lf 1368201)) (node (lf 13826089098) (lf 1080963973643862070) (lf 13826089098) (lf 13826089098)) (node (lf 2039929) (lf 9150666049822886068324) (lf 2039929) (lf 2039929))) (node (node (lf 927837191354318986) (lf 125351037075467) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1369155863667154960) (lf 1116978477548650524) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1761367) (lf 125351037190202) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 1130534358420930582) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 94568201273388) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 1035922479140929580) (lf 106115288719541) (lf 106115288719541)) (node (lf 17181712592) (lf 9150620994035402981440) (lf 17181712592) (lf 17181712592)) (node (lf 3195205) (lf 1130514569895690302) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164884652048) (lf 117657945423948) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1153027620231119024) (lf 98963160662068) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856929895) (lf 123152416637004) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473791) (lf 7453250302382673575962) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1188959098322862084) (lf 100059450884103) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994736873683535806474) (lf 900805692213379100) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449731147) (lf 1008906379203444790) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640382) (lf 137997836353544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940553) (lf 125353654517850) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1116978477951549468) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 1117019159478976570) (lf 6376087579) (lf 6376087579)) (node (lf 3195173) (lf 138000118136864) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 1035926880543096884) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 195719848296484) (lf 963880277460566088) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359063) (lf 6051225685288554807304) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 117657945751638) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 8412724202890844700724) (lf 1613893) (lf 1613893)) (node (lf 131407076245678) (lf 131949851967564) (lf 131407076245678) (lf 131407076245678)) (node (lf 125354526933003) (lf 114361557975072) (lf 125354526933003) (lf 125354526933003))))) (node (node (node (node (lf 548869) (lf 1008892084880637959) (lf 8781587019075087368230) (lf 548869)) (node (lf 11611185285) (lf 126454038773862) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 1116992771199549494) (lf 48933703852101) (lf 48933703852101)) (node (lf 1666396739890462770) (lf 1117015860944044122) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 24740152582149) (lf 131948912001035) (lf 24740152582149) (lf 24740152582149)) (node (lf 130303739125901) (lf 7896107269240841109532) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 105559156588602) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 138001058463756) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 131948912394247) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 900814488306401324) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451407) (lf 1026926274868248640) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 1130507971215212582) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 117657945423930) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 963869282075623476) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711999717) (lf 8855464086054305038408) (lf 16711999717) (lf 16711999717)) (node (lf 3441003) (lf 828755799320117260) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 94567328743468) (lf 882809986475393086) (lf 1597587)) (node (lf 12282355879) (lf 774704904928591900) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 8412616117599299239990) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 1026943867457142880) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 105562445430848) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 1116978477548535836) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 109959619084346) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 1130534358286712852) (lf 3293453) (lf 3293453))) (node (node (lf 12147925125) (lf 963856092365504540) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578646) (lf 864785694911365164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 1080969471202115648) (lf 6510338081) (lf 6510338081)) (node (lf 3522875) (lf 1130507971886301232) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1116998270905679936) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 7896107282434980642868) (lf 175926223028272) (lf 175926223028272)) (node (lf 1117024664420122824) (lf 1080981565829988428) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408249) (lf 855765298966937620) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 900818886352863243) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 7379517370382741323804) (lf 12416491657) (lf 12416491657)) (node (lf 5436448843) (lf 8486466144289054965814) (lf 5436448843) (lf 5436448843)) (node (lf 25233924184) (lf 1117019159479009382) (lf 25233924184) (lf 25233924184))) (node (node (lf 3288473613) (lf 7114162187) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 1008892085552283676) (lf 16174686383) (lf 16174686383)) (node (lf 14967038163) (lf 136347495645242) (lf 14967038163) (lf 14967038163)) (node (lf 3162395) (lf 1130496975293464602) (lf 3162395) (lf 3162395))) (node (node (lf 963870386017198226) (lf 94568201404460) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526455) (lf 963864886713696300) (lf 12953526455) (lf 12953526455)) (node (lf 6778806339) (lf 105561572851776) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 1130534361105285182) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 126454038577228) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 963869282344288308) (lf 5570601027) (lf 5570601027)) (node (lf 62129856897103) (lf 125351439925324) (lf 62129856897103) (lf 62129856897103)) (node (lf 94568200896523) (lf 999900282681540634) (lf 94568200896523) (lf 94568200896523)))) (node (node (node (lf 9731907717) (lf 900819985864507399) (lf 9731907717) (lf 9731907717)) (node (lf 783720904639398026) (lf 1026906483658801180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 1026920777712959542) (lf 14966989007) (lf 14966989007)) (node (lf 17249018049) (lf 1130500272620437512) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 7114276875) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 7896017206044386557996) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 8456585274) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 138002265882656) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 100065759150134) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 1080958476085968940) (lf 32439015923739) (lf 32439015923739)) (node (lf 1062975421309026468) (lf 963880278534307912) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490139) (lf 6494019600652427411464) (lf 3490139) (lf 3490139))) (node (node (lf 55528357404707) (lf 131951596798042) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495683) (lf 1026919679543509044) (lf 13490495683) (lf 13490495683)) (node (lf 202317723713584) (lf 1117010363385856086) (lf 202317723713584) (lf 202317723713584)) (node (lf 136349643374599) (lf 114355115524128) (lf 136349643374599) (lf 136349643374599))))) (node (node (node (node (lf 286739) (lf 1035913685531148316) (lf 8781505956480817807402) (lf 286739)) (node (lf 15369281669) (lf 1117024659184746608) (lf 15369281669) (lf 15369281669)) (node (lf 1477229061658452036) (lf 7896071254737473241142) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2023603) (lf 1117018059967332442) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 9329164346) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 8486403079600620503068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 105560230330426) (lf 123709085573321) (lf 123709085573321)) (node (lf 3547567) (lf 1130525561656688652) (lf 3547567) (lf 3547567))) (node (node (lf 10268876947) (lf 9329164394) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163571364) (lf 1035922479140782124) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105785658228184424664121374) (lf 1116998268757835840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391797) (lf 1130525563401519142) (lf 3391797) (lf 3391797))) (node (node (lf 103364630364300) (lf 10201415738) (lf 103364630364300) (lf 103364630364300)) (node (lf 11732696719070832541726) (lf 1116991671687921716) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 16175128777) (lf 8855473093253559795784) (lf 16175128777) (lf 16175128777)) (node (lf 3309935) (lf 792710506137124876) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 1008900880973791243) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 810733698726395932) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 9150485880549023481910) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 1035951068054077536) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 1008916274136809483) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 8486466129995403804700) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 125351037075514) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 1130494776001740822) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 1035913686403563548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 8265042159511796252716) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288929) (lf 1008911876761583680) (lf 6510288929) (lf 6510288929)) (node (lf 3350935) (lf 1130534360165761072) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 109961364062280) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421873) (lf 8486403092794760036404) (lf 106115691421873) (lf 106115691421873)) (node (lf 1630363545429098538) (lf 125351037190220) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539321) (lf 828759098526138390) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 1008905279020367879) (lf 13221601413) (lf 13221601413)) (node (lf 1515697) (lf 8264961085922410414108) (lf 1515697) (lf 1515697)) (node (lf 5436448837) (lf 1026920777310224438) (lf 5436448837) (lf 5436448837)) (node (lf 2056381) (lf 1117024657037197418) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 136348770959436) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 1026906485403975708) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 1080987063388209210) (lf 16577650839) (lf 16577650839)) (node (lf 3293467) (lf 1130511268944838682) (lf 3293467) (lf 3293467))) (node (node (lf 101715094462601) (lf 98966247522356) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 1080958476085837868) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 109957203198024) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 1130525565817438282) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 10201579596) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 963869284760207412) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324303) (lf 126450951569484) (lf 69826438324303) (lf 69826438324303)) (node (lf 105563317338119) (lf 999883785980543002) (lf 105563317338119) (lf 105563317338119)))) (node (node (node (lf 13490135177) (lf 1080963975456096310) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 85770363158556) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8855473083357955145782) (lf 16040714443) (lf 16040714443)) (node (lf 1157561459784024256) (lf 1130517864806744072) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3422740499) (lf 136347495645195) (lf 3422740499) (lf 3422740499)) (node (lf 12148170915) (lf 8855247897879028072492) (lf 12148170915) (lf 12148170915)) (node (lf 745549) (lf 7896107289032050409536) (lf 745549) (lf 745549)) (node (lf 3162411) (lf 1130494776941264932) (lf 3162411) (lf 3162411))) (node (node (lf 86871888846986) (lf 963870386016665654) (lf 86871888846986) (lf 86871888846986)) (node (lf 1414162721943142426) (lf 7379517383576880857140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1612353545167495266) (lf 1008916274136957000) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3318163) (lf 999900281473581064) (lf 3318163) (lf 3318163))) (node (node (lf 55528894275589) (lf 1035951069798908000) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543813) (lf 1080962874132480052) (lf 15369543813) (lf 15369543813)) (node (lf 132507191877809) (lf 8855446079352376918102) (lf 132507191877809) (lf 132507191877809)) (node (lf 774704907143184412) (lf 101166076330020) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 8781505959779352690736) (lf 1138821)) (node (lf 125906229436549) (lf 774704901707366428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646789) (lf 8486367065097252634678) (lf 1646789) (lf 1646789)) (node (lf 1859795) (lf 1117019159478976602) (lf 1859795) (lf 1859795))) (node (node (lf 702640716170477700) (lf 105562445135936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 900805695837372444) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 109956263641146) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227913) (lf 137998641659924) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 136347898544139) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777897163456660) (lf 94566456180780) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123160269340878) (lf 8486466149786613104704) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359031) (lf 1130507971483648042) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 105563317436480) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550638) (lf 7896071253637961613364) (lf 105565935550638) (lf 105565935550638)) (node (lf 1974501) (lf 9150666034429723279432) (lf 1974501) (lf 1974501)) (node (lf 3457393) (lf 855760900920426508) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 1080958477897957420) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 810733700873879580) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 1008906378532192310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781975) (lf 1035953265735155812) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695883) (lf 9328869452) (lf 1695883) (lf 1695883)) (node (lf 1369129474381414416) (lf 1026906483659063324) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1720516) (lf 136347495530554) (lf 1720516) (lf 1720516)) (node (lf 3178773) (lf 1130507970141470742) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 810742501127651372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 963864884029259820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668560) (lf 9150611986836148224064) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473729) (lf 16845832280) (lf 3473729) (lf 3473729))) (node (node (lf 999903581552459926) (lf 109961364193352) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 869299194305118384) (lf 98962086920244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175177901) (lf 136347495645260) (lf 16175177901) (lf 16175177901)) (node (lf 3359103) (lf 999881586957287446) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 1080962874132037639) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1116992771199811638) (lf 5436465227) (lf 5436465227)) (node (lf 140754267504828) (lf 1130480481410842632) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 9731940489) (lf 123151745499143) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 1116978477548781596) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 1117018059967332410) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 1130525562596212762) (lf 3277089) (lf 3277089))) (node (node (lf 101165338640532) (lf 963869286505037876) (lf 101165338640532) (lf 101165338640532)) (node (lf 136902151184565) (lf 8855446056262632734764) (lf 136902151184565) (lf 136902151184565)) (node (lf 1035953273856082082) (lf 109958276939848) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293521) (lf 138003608223832) (lf 3293521) (lf 3293521))) (node (node (lf 11476967587) (lf 1035945572240769110) (lf 11476967587) (lf 11476967587)) (node (lf 1728707) (lf 98963160776756) (lf 1728707) (lf 1728707)) (node (lf 131957436235982) (lf 131948912394316) (lf 131957436235982) (lf 131957436235982)) (node (lf 117657945858134) (lf 91265370996768) (lf 117657945858134) (lf 117657945858134)))) (node (node (node (lf 221195) (lf 105562444922938) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 864776896402423836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1116992771199942710) (lf 1712209) (lf 1712209)) (node (lf 3219847) (lf 1130484879725854732) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 9329164378) (lf 10403094675) (lf 10403094675)) (node (lf 819754100241744018) (lf 7379517379178834346028) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 630813) (lf 8486403099391829803072) (lf 630813) (lf 630813)) (node (lf 3309867) (lf 1130507971080994852) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 1035927980054724662) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 1892579) (lf 1080973869248626760) (lf 1892579) (lf 1892579)) (node (lf 3424613) (lf 999873890375893000) (lf 3424613) (lf 3424613))) (node (node (lf 10773348927599370608644) (lf 1035953268822163556) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15503909059) (lf 864791188308705334) (lf 15503909059) (lf 15503909059)) (node (lf 17248952529) (lf 1035945570495938646) (lf 17248952529) (lf 17248952529)) (node (lf 864776894657298439) (lf 855785095410728998) (lf 864776894657298439) (lf 864776894657298439)))))) (node (node (node (node (node (lf 90117) (lf 963856091493089308) (lf 999900283486847014) (lf 90117)) (node (lf 125905692565667) (lf 126454038610022) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200178888) (lf 1026920777309962294) (lf 126458200178888) (lf 126458200178888)) (node (lf 974899) (lf 1035951066443415642) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 7114014727) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 8855301932278463594524) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 900825483422728250) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 1130494775330652172) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 125352782102539) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 8855256905078282829868) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 963875879145537600) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522861) (lf 1130496976098770982) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 105563317338170) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 864790088797077556) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892519) (lf 1008916274808094792) (lf 1892519) (lf 1892519)) (node (lf 3424615) (lf 909804095509102604) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 94561892663303) (lf 114361558040656) (lf 1335435)) (node (lf 1324114369164140550) (lf 8264916049926136627228) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14027399365) (lf 900819986133090358) (lf 14027399365) (lf 14027399365)) (node (lf 8523817079) (lf 1117024657037197402) (lf 8523817079) (lf 8523817079))) (node (node (lf 253969) (lf 1080969471201902603) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1035913683047907356) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 109958276907066) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195149) (lf 1130514567077117972) (lf 3195149) (lf 3195149))) (node (node (lf 12147957909) (lf 864776900563173404) (lf 12147957909) (lf 12147957909)) (node (lf 65425170161687) (lf 8486367059599694495788) (lf 65425170161687) (lf 65425170161687)) (node (lf 1843297) (lf 1026926274868363328) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 1130525563669954602) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 1035933477612863552) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 8855301945472603127860) (lf 1581121) (lf 1581121)) (node (lf 2040049) (lf 1026938369496236108) (lf 2040049) (lf 2040049)) (node (lf 3424627) (lf 7453250299084138692628) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630814725) (lf 819754091852234763) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 810733703289798684) (lf 12416589989) (lf 12416589989)) (node (lf 13624688778) (lf 100064014467126) (lf 13624688778) (lf 13624688778)) (node (lf 206716307161176) (lf 1080989263351119972) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 125353654517836) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 85770363420700) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 126450683035706) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 137999044313114) (lf 3227927) (lf 3227927))) (node (node (lf 118209782210711) (lf 1008900884732313644) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 94565114150956) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 1035933475868033088) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 1130517868430622782) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919820304) (lf 10201284684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620096901296) (lf 1080962874132234292) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69826572574827) (lf 1080987063388209228) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539327) (lf 855785094605422618) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205138888510980100) (lf 100064886734902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736881380184383498) (lf 85767007715356) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7449862223) (lf 8855446061760190873654) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 1130493675550572552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027202705) (lf 126450683035659) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 810742494819418156) (lf 3691421747) (lf 3691421747)) (node (lf 6107586635) (lf 126452293746746) (lf 6107586635) (lf 6107586635)) (node (lf 3260709) (lf 138000520839200) (lf 3260709) (lf 3260709))) (node (node (lf 50031738707987) (lf 98966247915572) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 1026915281496997932) (lf 16711622809) (lf 16711622809)) (node (lf 15369789637) (lf 8265105225299742343240) (lf 15369789637) (lf 15369789637)) (node (lf 3178841) (lf 6272586614173472079880) (lf 3178841) (lf 3178841))) (node (node (lf 15235113123) (lf 123155503644762) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150531) (lf 8855446060660679245876) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974385) (lf 136347898544204) (lf 1974385) (lf 1974385)) (node (lf 125354527252580) (lf 12348751904) (lf 125354527252580) (lf 125354527252580))))) (node (node (node (node (lf 286727) (lf 1008892084880637963) (lf 792726998811541546) (lf 286727)) (node (lf 15369347237) (lf 131951596798058) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 100064014319670) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056439) (lf 123153758814298) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 131950724382778) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 900805693421453340) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 1008911876090232890) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3416479) (lf 1130507969470382092) (lf 3416479) (lf 3416479))) (node (node (lf 29139004465171) (lf 131950724382826) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 94563100737580) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364418639) (lf 1035933474257207360) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260721) (lf 1130514568285077542) (lf 3260721) (lf 3260721))) (node (node (lf 103914386137229) (lf 10201284666) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705567) (lf 98962086772788) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023753) (lf 9150611991234194735176) (lf 15504023753) (lf 15504023753)) (node (lf 3457387) (lf 7453250294686092181516) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 94564040146951) (lf 936853182003937342) (lf 1597603)) (node (lf 15503646887) (lf 8855211860285916020764) (lf 15503646887) (lf 15503646887)) (node (lf 50033081294923) (lf 8486403093894271664182) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523800679) (lf 8855464099248444571744) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961593097067841011718) (lf 963880277192015879) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 16040583343) (lf 85770363306012) (lf 16040583343) (lf 16040583343)) (node (lf 12470404365078690807826) (lf 117653516156986) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3326221) (lf 1130488178931875862) (lf 3326221) (lf 3326221))) (node (node (lf 6641530511650192507012) (lf 85772108251164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512780695877238806) (lf 900814488574951468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018385) (lf 1116998268757950528) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 1130514568956166192) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 105563317846080) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 900818887560986676) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 1117010363385823308) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 828747003898052630) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 98961147199499) (lf 13221568645) (lf 13221568645)) (node (lf 1515685) (lf 819740899189112860) (lf 1515685) (lf 1515685)) (node (lf 44535388921869) (lf 8855401025763917086774) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200477880) (lf 126452293779558) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5435957261) (lf 9329000524) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 8855446047466539712540) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 8456454202) (lf 14430134423) (lf 14430134423)) (node (lf 3195163) (lf 1130500273828397082) (lf 3195163) (lf 3195163))) (node (node (lf 963870386419851410) (lf 1116987275789402156) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719513) (lf 1008900880974168108) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181492323) (lf 1080969472141819968) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 1130534361507938372) (lf 3162443) (lf 3162443))) (node (node (lf 2617548835) (lf 10201415756) (lf 2617548835) (lf 2617548835)) (node (lf 5570650179) (lf 8265105214304626065460) (lf 5570650179) (lf 5570650179)) (node (lf 69826572574799) (lf 1080989262411497548) (lf 69826572574799) (lf 69826572574799)) (node (lf 100065759117323) (lf 1071957876719599642) (lf 100065759117323) (lf 100065759117323)))) (node (node (node (lf 10268778629) (lf 900819985864507403) (lf 10268778629) (lf 10268778629)) (node (lf 95669055742090) (lf 1035913683047759900) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040730831) (lf 8855464076158700388406) (lf 16040730831) (lf 16040730831)) (node (lf 17248952545) (lf 138001058430984) (lf 17248952545) (lf 17248952545))) (node (node (lf 1812111379) (lf 9329000538) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 810742496966901804) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 1117024657037197370) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 138002668584992) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 864791194214334518) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 94566456573996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892455) (lf 8855401035659521736776) (lf 1892455) (lf 1892455)) (node (lf 3178845) (lf 7453250292487068925960) (lf 3178845) (lf 3178845))) (node (node (lf 55528894275619) (lf 136349643374682) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 1035926877456089140) (lf 15369543875) (lf 15369543875)) (node (lf 202317723467824) (lf 117656200626262) (lf 202317723467824) (lf 202317723467824)) (node (lf 136349643374603) (lf 828753601907441700) (lf 136349643374603) (lf 136349643374603))))) (node (node (node (node (lf 548883) (lf 85771235967004) (lf 7453367404769078444074) (lf 548883)) (node (lf 99517413499013) (lf 131951596912752) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477224663142137864) (lf 864791190053584950) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056419) (lf 125352782102618) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 900825483422728199) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 900805694495195164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353743) (lf 1080969471201902650) (lf 132506252353743) (lf 132506252353743)) (node (lf 3383707) (lf 1130534357749841932) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626131) (lf 1117024658312331376) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571348) (lf 94565114003500) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 105785658223678075989245982) (lf 105561572606016) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424565) (lf 1130534359494672422) (lf 3424565) (lf 3424565))) (node (node (lf 846763051944411276) (lf 136349643374650) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372719) (lf 98964502691892) (lf 106115691372719) (lf 106115691372719)) (node (lf 1974503) (lf 1035937873914544200) (lf 1974503) (lf 1974503)) (node (lf 3375473) (lf 909828289194442764) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 1026915279751708683) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 7084360458003596869660) (lf 11208532105) (lf 11208532105)) (node (lf 58829979639883) (lf 900819989488533558) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 1080987063388291168) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1026930675532202056) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 963856089278496796) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 126450682921018) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 1130496975025029142) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044682629126) (lf 85772108382236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 8412616112101741101100) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223393) (lf 1008911878103760960) (lf 6510223393) (lf 6510223393)) (node (lf 3375425) (lf 138001461477438) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 1008916277895102536) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 8855337974269622157364) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545428901930) (lf 126450683035724) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3187075) (lf 101165136805910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 1008905279020367883) (lf 11074183301) (lf 11074183301)) (node (lf 1450121) (lf 8412535038512355262492) (lf 1450121) (lf 1450121)) (node (lf 44535388872717) (lf 1035927976699183158) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105581) (lf 131949851967594) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 8456339467) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8855473069064303984668) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 123153758814266) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178785) (lf 1130514567479771162) (lf 3178785) (lf 3178785))) (node (node (lf 101715094446217) (lf 864790094702706740) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297241) (lf 1116987273641672748) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 1008916274136842312) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 1130534361910591562) (lf 3211601) (lf 3211601))) (node (node (lf 3422871587) (lf 117657945456726) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1008905279020679220) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 1080990361923141708) (lf 69826438291535) (lf 69826438291535)) (node (lf 105563317338123) (lf 90165859352608) (lf 105563317338123) (lf 105563317338123)))) (node (node (node (lf 900803498022609028) (lf 100064014286859) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131685) (lf 7379562406379015110684) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 9150620988537844842550) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 137997836812296) (lf 3162371) (lf 3162371))) (node (node (lf 3422773267) (lf 136348770959450) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 810742499382820908) (lf 12148170899) (lf 12148170899)) (node (lf 745501) (lf 900825484630753344) (lf 745501) (lf 745501)) (node (lf 3195179) (lf 1130496975964553252) (lf 3195179) (lf 3195179))) (node (node (lf 85772310036618) (lf 100065759412278) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953559221) (lf 819754093328646196) (lf 12953559221) (lf 12953559221)) (node (lf 13208400242012121219110) (lf 1026930672914874440) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 855758701897170952) (lf 3514795) (lf 3514795))) (node (node (lf 10773132750418740527108) (lf 123155503726688) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026930679425286276) (lf 98964503085108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177937) (lf 1008923972731666518) (lf 16175177937) (lf 16175177937)) (node (lf 810733698323546123) (lf 8781505953182282924068) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1204357) (lf 85770362912779) (lf 936853188446388286) (lf 1204357)) (node (lf 8412526040113556504708) (lf 7379472334386467536924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 864791191127326774) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 126452293746778) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 1008911876090232839) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 963856087936237596) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670280) (lf 963880277192015930) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3260681) (lf 1130493676355878932) (lf 3260681) (lf 3260681))) (node (node (lf 99516339658901) (lf 136348771008632) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 1008928926440472734) (lf 963875880487796800) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 1130511270018580522) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 963875883574804544) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550622) (lf 864790090541957172) (lf 105565935550622) (lf 105565935550622)) (node (lf 16711983305) (lf 1080973870188331080) (lf 16711983305) (lf 16711983305)) (node (lf 3482023) (lf 999876089399148556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 1450151) (lf 8264952078723155656732) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385855918090) (lf 1026920777310109750) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577781943) (lf 9150621013826612281444) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 123151745384455) (lf 1433759) (lf 1433759)) (node (lf 1369155863667154988) (lf 1035913683048022044) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1720468) (lf 8456339514) (lf 1720468) (lf 1720468)) (node (lf 3195157) (lf 1130514567211335702) (lf 3195157) (lf 3195157))) (node (node (lf 100615582834835) (lf 819749700382408748) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 94564040409132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101313232) (lf 1026926276613275712) (lf 15101313232) (lf 15101313232)) (node (lf 3522881) (lf 138003608961118) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749213) (lf 1080973871933161544) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545776) (lf 1008905279020564532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676909) (lf 8456454220) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 765696601867157530) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 1080962874132037643) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 9150404801462079504412) (lf 32438613270563) (lf 32438613270563)) (node (lf 6376005711) (lf 100064014581814) (lf 6376005711) (lf 6376005711)) (node (lf 69826975227967) (lf 1130484879457419272) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456909) (lf 123151745499147) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 85770363551772) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769417) (lf 125352782102586) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 1130534358689366042) (lf 3293473) (lf 3293473))) (node (node (lf 101165338640520) (lf 98966247784500) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622745) (lf 1008900882987483180) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 1080973869248512072) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 138004682096728) (lf 3342673) (lf 3342673))) (node (node (lf 12013838499) (lf 117657945587798) (lf 12013838499) (lf 12013838499)) (node (lf 1859779) (lf 1080962874132348980) (lf 1859779) (lf 1859779)) (node (lf 131957436235950) (lf 136347495776332) (lf 131957436235950) (lf 131957436235950)) (node (lf 10201284615) (lf 909820588183601184) (lf 10201284615) (lf 10201284615)))) (node (node (node (lf 352267) (lf 109955995090955) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 8265006121918684200988) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434573) (lf 100064014712886) (lf 62127843434573) (lf 62127843434573)) (node (lf 3227907) (lf 1130485979237498892) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1080987063388209163) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 819749695282135084) (lf 1482805) (lf 1482805)) (node (lf 1567305452923486236) (lf 900825485704495168) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3375405) (lf 1130514568150859812) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 100065759543350) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 8412535051706494795828) (lf 12685058205) (lf 12685058205)) (node (lf 16577847527) (lf 1117002666804461640) (lf 16577847527) (lf 16577847527)) (node (lf 3457381) (lf 6272559594774731063308) (lf 3457381) (lf 3457381))) (node (node (lf 11611185315) (lf 125354526982244) (lf 11611185315) (lf 11611185315)) (node (lf 15503909071) (lf 900819985864540214) (lf 15503909071) (lf 15503909071)) (node (lf 16174948529) (lf 1080981565830152278) (lf 16174948529) (lf 16174948529)) (node (lf 864776894657298443) (lf 882806693175001126) (lf 864776894657298443) (lf 864776894657298443)))))) (node (node (node (node (node (lf 155653) (lf 85767946993675) (lf 1071957877524906022) (lf 155653)) (node (lf 125906229436579) (lf 1080990364607578214) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200178882) (lf 1035927976698921014) (lf 126458200178882) (lf 126458200178882)) (node (lf 811059) (lf 123152416637018) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 7114014731) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 864776898818342940) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418129) (lf 105558217064506) (lf 62127843418129) (lf 62127843418129)) (node (lf 3318163) (lf 1130496974353940492) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 125353654730852) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 819749698637578284) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701903) (lf 105559156686912) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 1130500274633703462) (lf 3178801) (lf 3178801))) (node (node (lf 2214830101) (lf 109961363914810) (lf 2214830101) (lf 2214830101)) (node (lf 69823350956087) (lf 900818886352912436) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911015) (lf 9150593976835685220424) (lf 16040911015) (lf 16040911015)) (node (lf 3457383) (lf 738667310608580620) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 94561892663307) (lf 122058139484248) (lf 1597579)) (node (lf 10847144912192639614982) (lf 8412490002516081475612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 131949851967578) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1080969473014235200) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 85769021128732) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898621072) (lf 1080973869248479290) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3244301) (lf 1130517865612050452) (lf 3244301) (lf 3244301))) (node (node (lf 10537312389) (lf 900805697582202908) (lf 10537312389) (lf 10537312389)) (node (lf 65424633159703) (lf 864785693569187884) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338137) (lf 1035933474257322048) (lf 6510338137) (lf 6510338137)) (node (lf 3473723) (lf 1130534359763107882) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 105563317682240) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 864790092957876276) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974473) (lf 1035945568885194828) (lf 1974473) (lf 1974473)) (node (lf 3252619) (lf 101165002588180) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 864790088797028363) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 819740897981153308) (lf 11879620745) (lf 11879620745)) (node (lf 113263322349706) (lf 963870381855916086) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924214) (lf 1117018060370149476) (lf 25233924214) (lf 25233924214))) (node (node (lf 1140957193) (lf 126450682920971) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 8412724189696705167388) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856315822162) (lf 7114276922) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3277079) (lf 1130493676758532122) (lf 3277079) (lf 3277079))) (node (node (lf 819742003801809042) (lf 1026915283241828396) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101717107974297) (lf 94566456328236) (lf 101717107974297) (lf 101717107974297)) (node (lf 6913040483) (lf 1080969471202246720) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 138001460691006) (lf 3342661) (lf 3342661))) (node (node (lf 10625756967207516225552) (lf 123155503644748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1597507) (lf 1116991671688069172) (lf 1597507) (lf 1597507)) (node (lf 62129856929871) (lf 1117015860944044108) (lf 62129856929871) (lf 62129856929871)) (node (lf 9328754695) (lf 909828290133966874) (lf 9328754695) (lf 9328754695)))) (node (node (node (lf 9740205138888510980100) (lf 864791188308672523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736881380117200906) (lf 85767947239452) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027448523) (lf 1008906380545622070) (lf 14027448523) (lf 14027448523)) (node (lf 17249018097) (lf 1130494775062216712) (lf 17249018097) (lf 17249018097))) (node (node (lf 936845489248239752) (lf 126453166162010) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959857203) (lf 7379508371979579588652) (lf 3959857203) (lf 3959857203)) (node (lf 6107586587) (lf 131948912394298) (lf 6107586587) (lf 6107586587)) (node (lf 3309861) (lf 16845832224) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 1080962876816883764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9150449853405433594008) (lf 1035922479409578028) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 125909316706469) (lf 8412679177889687191624) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227993) (lf 74772696530952) (lf 3227993) (lf 3227993))) (node (node (lf 8338730055520019054755) (lf 125354526933082) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1008905281033994292) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856716849) (lf 1035945568885227606) (lf 62129856716849) (lf 62129856716849)) (node (lf 10201686122) (lf 122058139484192) (lf 10201686122) (lf 10201686122))))) (node (node (node (node (lf 155659) (lf 1026906483658555403) (lf 855785095679164458) (lf 155659)) (node (lf 12148056197) (lf 136349643374698) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 125351439925338) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 136348770959418) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 8265042150715703230492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298487312) (lf 1026926274868150330) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3449251) (lf 1130514566540247052) (lf 3449251) (lf 3449251))) (node (node (lf 10182836931262867980292) (lf 136348770959466) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 94564040261676) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 105560230428736) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309873) (lf 1130517866820010022) (lf 3309873) (lf 3309873))) (node (node (lf 86321998758028) (lf 123155503644730) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732417495893935570974) (lf 1008905279020417076) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892581) (lf 1026930674659786824) (lf 1892581) (lf 1892581)) (node (lf 3244399) (lf 765688908372852748) (lf 3244399) (lf 3244399)))) (node (node (node (lf 873787397950750852) (lf 94567328858156) (lf 8781587032269226901566) (lf 873787397950750852)) (node (lf 1035927981531652258) (lf 774704906270769180) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829174317131) (lf 900819988146356278) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523800663) (lf 1026943868799320160) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 963880277192015883) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 963856088204754972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 6040420410) (lf 1761491) (lf 1761491)) (node (lf 3162383) (lf 137998775877654) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1008892088639291420) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7896107278036934131756) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 105561572720704) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 1130517867491098672) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 109961363947592) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 8265042163909842763828) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 58830516477995) (lf 117656200593484) (lf 58830516477995) (lf 58830516477995)) (node (lf 3449251) (lf 82469277925398) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 98965375254580) (lf 10000375941) (lf 10000375941)) (node (lf 1351817) (lf 7896026204447548293148) (lf 1351817) (lf 1351817)) (node (lf 5167996997) (lf 963870384271835190) (lf 5167996997) (lf 5167996997)) (node (lf 2105595) (lf 9150666050922397696102) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 131950724382796) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 9150593952646429409308) (lf 12953460909) (lf 12953460909)) (node (lf 16577716439) (lf 1026943867054456890) (lf 16577716439) (lf 16577716439)) (node (lf 3244315) (lf 138001058578458) (lf 3244315) (lf 3244315))) (node (node (lf 84122774184073) (lf 94568201568300) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184567) (lf 1026915279752085548) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459523) (lf 1116998269160849472) (lf 7181459523) (lf 7181459523)) (node (lf 3195211) (lf 1130517869235929162) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 131951596798028) (lf 2885984291) (lf 2885984291)) (node (lf 6644392003) (lf 8412679166894570913844) (lf 6644392003) (lf 6644392003)) (node (lf 69826438324327) (lf 1117018059967332428) (lf 69826438324327) (lf 69826438324327)) (node (lf 10201022475) (lf 855768597501820954) (lf 10201022475) (lf 10201022475)))) (node (node (node (lf 110511187435657) (lf 100064887128118) (lf 110511187435657) (lf 110511187435657)) (node (lf 94569476931722) (lf 85769020981276) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695947) (lf 1026920779055136822) (lf 1695947) (lf 1695947)) (node (lf 17248952513) (lf 1130507969201946632) (lf 17248952513) (lf 17248952513))) (node (node (lf 5570207763) (lf 131948912263175) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 8412526040109193527340) (lf 3959840787) (lf 3959840787)) (node (lf 12765570287405265141786) (lf 136347898544186) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 138003608223776) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 900819991233364022) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 1080958477025542188) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808365607) (lf 9150548940839411433544) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211615) (lf 855785093397463048) (lf 3211615) (lf 3211615))) (node (node (lf 55528894341157) (lf 10201579610) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 8855473082258443518004) (lf 15369576645) (lf 15369576645)) (node (lf 16175194321) (lf 8486511197877514797142) (lf 16175194321) (lf 16175194321)) (node (lf 10201579531) (lf 765702102512386084) (lf 10201579531) (lf 10201579531))))) (node (node (node (node (lf 548899) (lf 1080949679992307723) (lf 936849889374634032) (lf 548899)) (node (lf 125906229502117) (lf 136349643423864) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477229061658451976) (lf 8265006136212335362102) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2056403) (lf 126450951569498) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 105558217064459) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8855337961075482624028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353737) (lf 1116998268757737530) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178761) (lf 1130485979774369812) (lf 3178761) (lf 3178761))) (node (node (lf 10537312403) (lf 131949851967499) (lf 10537312403) (lf 10537312403)) (node (lf 828761849185206420) (lf 1080958476085575724) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025162959) (lf 8265105220901695832128) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473717) (lf 1130500274902138922) (lf 3473717) (lf 3473717))) (node (node (lf 103364630315148) (lf 10201579578) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115691372703) (lf 7379562419573154644020) (lf 106115691372703) (lf 106115691372703)) (node (lf 2040039) (lf 1080973869248757832) (lf 2040039) (lf 2040039)) (node (lf 3408241) (lf 101164465717260) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 2483101701) (lf 2483101701)) (node (lf 1368229) (lf 7379508363183486566428) (lf 1368229) (lf 1368229)) (node (lf 58829979607107) (lf 963870381587398710) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130775) (lf 9150666047623862812768) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302667) (lf 6040420359) (lf 1302667) (lf 1302667)) (node (lf 62125695672337) (lf 963856090620674076) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 7114162234) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 1130500273559961622) (lf 3293455) (lf 3293455))) (node (node (lf 10256777044238822162438) (lf 1116978479696379932) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 900814490588217388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287299617) (lf 1026926275271098432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 138002266783818) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 1026930676404617288) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 900818889976905780) (lf 141300197744817) (lf 141300197744817)) (node (lf 1630361895557480490) (lf 7114276940) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3219847) (lf 999900282413105174) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 1026919677798285323) (lf 13221666949) (lf 13221666949)) (node (lf 1515657) (lf 8486322014807327686684) (lf 1515657) (lf 1515657)) (node (lf 5436448781) (lf 100062672404534) (lf 5436448781) (lf 5436448781)) (node (lf 2105533) (lf 136347898544234) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 117656200593419) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 1035913684658733084) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 125351439925306) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 1130517866014703642) (lf 3211553) (lf 3211553))) (node (node (lf 828746454143238280) (lf 900818891721736244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 94566456442924) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 1026930672914759752) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 1130525566220091472) (lf 3244369) (lf 3244369))) (node (node (lf 6644129827) (lf 1008923974476496982) (lf 6644129827) (lf 6644129827)) (node (lf 15235326147) (lf 1026919677798596660) (lf 15235326147) (lf 15235326147)) (node (lf 13503521126143666995278) (lf 1117019159478976588) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 109961364463688) (lf 101166210138144) (lf 109961364463688) (lf 109961364463688)))) (node (node (node (lf 1138699) (lf 100064887291958) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 864776895462899740) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1035927978309894198) (lf 1958095) (lf 1958095)) (node (lf 3187075) (lf 1130525561388253192) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 8456454151) (lf 5570256915) (lf 5570256915)) (node (lf 12282388643) (lf 819749694074175532) (lf 12282388643) (lf 12282388643)) (node (lf 794701) (lf 8265042170506912530496) (lf 794701) (lf 794701)) (node (lf 3244331) (lf 1130500274499485732) (lf 3244331) (lf 3244331))) (node (node (lf 86871821664394) (lf 1008906382290452534) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 1612353544697692198) (lf 1035937872303833160) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3375461) (lf 8781505937789120135176) (lf 3375461) (lf 3375461))) (node (node (lf 10773348927599370608674) (lf 1117015863091724384) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503843529) (lf 1080962875072053300) (lf 15503843529) (lf 15503843529)) (node (lf 16175177905) (lf 8855464093750886432854) (lf 16175177905) (lf 16175177905)) (node (lf 819740903416971292) (lf 828755801064947750) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335429) (lf 85771236130844) (lf 104465953390654) (lf 1335429)) (node (lf 1368103) (lf 774704902915325980) (lf 1368103) (lf 1368103)) (node (lf 1712329) (lf 8855301946572114755638) (lf 1712329) (lf 1712329)) (node (lf 1728691) (lf 131948912394330) (lf 1728691) (lf 1728691))) (node (node (lf 774704907479523466) (lf 105560230330375) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 85767947386908) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 1008916274136809530) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293449) (lf 1130494775867523092) (lf 3293449) (lf 3293449))) (node (node (lf 10537345173) (lf 774704908015599644) (lf 10537345173) (lf 10537345173)) (node (lf 34638307680279) (lf 864785691555921964) (lf 34638307680279) (lf 34638307680279)) (node (lf 123160269340830) (lf 8855401031261475225664) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522871) (lf 1130514568553513002) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 105563317551168) (lf 4228128799) (lf 4228128799)) (node (lf 105565935485086) (lf 8412580087702768582708) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040037) (lf 1117002667207360584) (lf 2040037) (lf 2040037)) (node (lf 3539313) (lf 6272586620770541846548) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630618117) (lf 94566456066055) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 8412526031313100505116) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 1035927976699068470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577650871) (lf 1080989262411546724) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695903) (lf 123151745384459) (lf 1695903) (lf 1695903)) (node (lf 1369155862660481040) (lf 85769021243420) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14094467220) (lf 1080981565829988410) (lf 14094467220) (lf 14094467220)) (node (lf 3227925) (lf 1130517865746268182) (lf 3227925) (lf 3227925))) (node (node (lf 100615985504407) (lf 900814493675225132) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 1008900880974053420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181712606) (lf 1035933474525855808) (lf 17181712606) (lf 17181712606)) (node (lf 3547567) (lf 138004682702958) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 1117002668952191048) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231151800) (lf 1026919677798481972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957302001836) (lf 1026943867054456908) (lf 131957302001836) (lf 131957302001836)) (node (lf 3408255) (lf 828753601236353050) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 98964502642695) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 819740902544556060) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8412724203990356328502) (lf 7449747535) (lf 7449747535)) (node (lf 69826438225983) (lf 1130485978969063432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940557) (lf 123154631229530) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 9150666010240467468316) (lf 132504104607889) (lf 132504104607889)) (node (lf 1549291054346977352) (lf 126450951569466) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326241) (lf 137999715434528) (lf 3326241) (lf 3326241))) (node (node (lf 101165338624136) (lf 1008905282778824756) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711622837) (lf 1026915280154820652) (lf 16711622837) (lf 16711622837)) (node (lf 195719848542276) (lf 1117002666804346952) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162451) (lf 1130534363252768862) (lf 3162451) (lf 3162451))) (node (node (lf 15235063971) (lf 1080981568514555990) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1116991671688183860) (lf 14161633475) (lf 14161633475)) (node (lf 131957436039342) (lf 8456585292) (lf 131957436039342) (lf 131957436039342)) (node (lf 10201686106) (lf 936845484885409824) (lf 10201686106) (lf 10201686106)))) (node (node (node (lf 614411) (lf 9328869434) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 8412580074508629049372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434569) (lf 9150666024534118629430) (lf 62127843434569) (lf 62127843434569)) (node (lf 3252619) (lf 1130488178260787212) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 123153758814219) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 7896026213243641315372) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 8855337980866691924032) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 1130517866685792292) (lf 3391789) (lf 3391789))) (node (node (lf 2214830107) (lf 1080963976328511542) (lf 2214830107) (lf 2214830107)) (node (lf 12684992669) (lf 819754095341912116) (lf 12684992669) (lf 12684992669)) (node (lf 1958119) (lf 109959619231816) (lf 1958119) (lf 1958119)) (node (lf 3539301) (lf 6272586616372495335436) (lf 3539301) (lf 3539301))) (node (node (lf 12148056227) (lf 1080989265095950436) (lf 12148056227) (lf 12148056227)) (node (lf 117661570236610) (lf 100060658876470) (lf 117661570236610) (lf 117661570236610)) (node (lf 141303419117745) (lf 117656200757334) (lf 141303419117745) (lf 141303419117745)) (node (lf 864776899690758172) (lf 909828290939273254) (lf 864776899690758172) (lf 864776899690758172)))))) (node (node (node (node (node (lf 286725) (lf 85771235835932) (lf 8781505954281794551846) (lf 286725)) (node (lf 12148121765) (lf 1117019161626607718) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 100062672142390) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 1080987063388209242) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 9329000506) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 900805692481929244) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 963875879145439290) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326211) (lf 1130500272888872972) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 126450951569415) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 864785690750566444) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451415) (lf 1008911876090331200) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 138001058676774) (lf 3211569) (lf 3211569))) (node (node (lf 2214830093) (lf 10201169978) (lf 2214830093) (lf 2214830093)) (node (lf 69823350956063) (lf 98961147248692) (lf 69823350956063) (lf 69823350956063)) (node (lf 16175128805) (lf 1008916276150272072) (lf 16175128805) (lf 16175128805)) (node (lf 3391851) (lf 828753600296828940) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 864785695783780396) (lf 130854232637528) (lf 1335443)) (node (lf 12282290339) (lf 8486276978811053899804) (lf 12282290339) (lf 12282290339)) (node (lf 13490495625) (lf 8265042165009354391606) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 136347898544218) (lf 8121147479) (lf 8121147479))) (node (node (lf 647175) (lf 105561572507659) (lf 647175) (lf 647175)) (node (lf 12819226791) (lf 1080949679992700956) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1117002666804314170) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 1130525562193559572) (lf 3260685) (lf 3260685))) (node (node (lf 12147990677) (lf 85772108136476) (lf 12147990677) (lf 12147990677)) (node (lf 11437512784544503578662) (lf 9150449846254446313516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338129) (lf 105560230543424) (lf 6510338129) (lf 6510338129)) (node (lf 3506491) (lf 138001058758704) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 1080969473886650432) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 900818886621462580) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2040009) (lf 117654858416204) (lf 2040009) (lf 2040009)) (node (lf 3375481) (lf 999900282278887444) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 900818886352863239) (lf 10000343173) (lf 10000343173)) (node (lf 1450149) (lf 7084369465202851627036) (lf 1450149) (lf 1450149)) (node (lf 44535388921925) (lf 8412679167994082541622) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161176) (lf 1080990361923174502) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731789) (lf 7114162183) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 8486511165991677591580) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419557713788950) (lf 131948912263226) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293463) (lf 1130494776270176282) (lf 3293463) (lf 3293463))) (node (node (lf 963857191877664914) (lf 1035922482496585772) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 136901614297269) (lf 8412679162496524402732) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181475939) (lf 1116998268758081600) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 1130525565012131902) (lf 3408201) (lf 3408201))) (node (node (lf 10625756967207516209168) (lf 125354526933068) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 98964502839348) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574823) (lf 123153758814284) (lf 69826572574823) (lf 69826572574823)) (node (lf 85772108652572) (lf 101165405241370) (lf 85772108652572) (lf 85772108652572)))) (node (node (node (lf 1188989885118226438) (lf 864791193341919286) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 783720904639398026) (lf 1008892084880883740) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712335) (lf 8486529194683838267446) (lf 1712335) (lf 1712335)) (node (lf 17249018081) (lf 1130496974085505032) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 7114276871) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 810742496027377708) (lf 3557187619) (lf 3557187619)) (node (lf 6107521051) (lf 136347495776314) (lf 6107521051) (lf 6107521051)) (node (lf 3162407) (lf 138001460477984) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 98966248079412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 9150620983040286703660) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369543845) (lf 8486466154184659615816) (lf 15369543845) (lf 15369543845)) (node (lf 3277145) (lf 828753600028393480) (lf 3277145) (lf 3277145))) (node (node (lf 1351717) (lf 10201415770) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 8855464075059188760628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 202317723713616) (lf 1080981565830021206) (lf 202317723713616) (lf 202317723713616)) (node (lf 131951596797963) (lf 107758045659168) (lf 131951596797963) (lf 131951596797963))))) (node (node (node (node (lf 286731) (lf 1026906486276390940) (lf 101166478983210) (lf 286731)) (node (lf 15369412773) (lf 10201579626) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 864791189114060854) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 1080989262411497562) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 8456192011) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 8412616103305648078876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 1035933474257109050) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 1130517865075179532) (lf 3482023) (lf 3482023))) (node (node (lf 1243008891726479364) (lf 8456585227) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 103915996881045) (lf 1008900880973905964) (lf 103915996881045) (lf 103915996881045)) (node (lf 105784551419033653416149022) (lf 1080969471202000960) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 137999850078246) (lf 3375413) (lf 3375413))) (node (node (lf 103364630364308) (lf 125354526933050) (lf 103364630364308) (lf 103364630364308)) (node (lf 11732696719620923932702) (lf 1026919677798334516) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 16712081639) (lf 1035937872572366920) (lf 16712081639) (lf 16712081639)) (node (lf 3285391) (lf 7453277316283856453644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 1008900880973791239) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 6715425576528734748700) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 8855337975369133785142) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800631) (lf 1035951066711900256) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 1008916274136809479) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8412679153700431380508) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 123151745384506) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 1130493676490096662) (lf 3211535) (lf 3211535))) (node (node (lf 47832446984211) (lf 1026906487148806172) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 900814489514475564) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332689952801) (lf 8486511185782886891584) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 1130525564072607792) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 963880281621315656) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 8412616116499787612212) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545429098570) (lf 123151745499212) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 828753600967917590) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 98965375369268) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 819740900128636956) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 1008906378532306998) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 1117019159881777254) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 136347495530507) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 1008892086894460956) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 123152416636986) (lf 14967038103) (lf 14967038103)) (node (lf 3277083) (lf 1130507970409906202) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462613) (lf 819754098428919860) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 94565114265644) (lf 12416639129) (lf 12416639129)) (node (lf 15504023779) (lf 963880277192048712) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 138002265997386) (lf 3244363) (lf 3244363))) (node (node (lf 3422855203) (lf 136349643374668) (lf 3422855203) (lf 3422855203)) (node (lf 1614019) (lf 8855401024664405458996) (lf 1614019) (lf 1614019)) (node (lf 61030076833871) (lf 125352782102604) (lf 61030076833871) (lf 61030076833871)) (node (lf 10201686074) (lf 8781587012478017601562) (lf 10201686074) (lf 10201686074)))) (node (node (node (lf 13490069641) (lf 1080963973643681803) (lf 13490069641) (lf 13490069641)) (node (lf 95668988559498) (lf 1080949679992553500) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 1035927976967716918) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 1130514566271811592) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 131950724382810) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8486313016404165951532) (lf 12282405043) (lf 12282405043)) (node (lf 794715) (lf 900825483691229248) (lf 794715) (lf 794715)) (node (lf 3309863) (lf 138004682096672) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 100065759297590) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814563866) (lf 1116987274044571692) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65428391780391) (lf 963880279876485192) (lf 65428391780391) (lf 65428391780391)) (node (lf 3277151) (lf 101164197281800) (lf 3277151) (lf 3277151))) (node (node (lf 55528357404677) (lf 1026943870544150624) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495621) (lf 1035926878798266420) (lf 13490495621) (lf 13490495621)) (node (lf 16175194289) (lf 1008923971389489238) (lf 16175194289) (lf 16175194289)) (node (lf 774704900767711243) (lf 792723700276658212) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949681804935196) (lf 101166881636400) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 6715389547731715719196) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 8412580088802280210486) (lf 14027399365) (lf 14027399365)) (node (lf 2056371) (lf 1080990361923141722) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 105562445021248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 9150485866255372320796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085524113) (lf 105561572507706) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 1130488178797658132) (lf 3211529) (lf 3211529))) (node (node (lf 12147925139) (lf 136347898544135) (lf 12147925139) (lf 12147925139)) (node (lf 846776247694688404) (lf 1116987273641410604) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123710025162911) (lf 8412679173491640680512) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 138001058709546) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 900825488791502912) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 864790089602433076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892553) (lf 109959619362888) (lf 1892553) (lf 1892553)) (node (lf 3441009) (lf 7453340366678639755276) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 1080958476085461003) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 810733699934355484) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 100061598548022) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 1080987064327864416) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 6040420363) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 1008892084881145884) (lf 62126769446929) (lf 62126769446929)) (node (lf 14161584277) (lf 131948912148538) (lf 14161584277) (lf 14161584277)) (node (lf 3326223) (lf 138001058545686) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044239291965446) (lf 85772108546076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 900814491930394668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490641) (lf 8855464081656258527296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 138002669437008) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 1035937875659374664) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 963869282075770932) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175177957) (lf 131948912263244) (lf 16175177957) (lf 16175177957)) (node (lf 3416479) (lf 8781587010278994346006) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 1026919680415924276) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 819740901202378780) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 1080963973643976758) (lf 1695823) (lf 1695823)) (node (lf 1941693) (lf 1117024657439916144) (lf 1941693) (lf 1941693))) (node (node (lf 5436219409) (lf 117657073336406) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1080949679992946716) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 1080989262411497530) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 137999044771866) (lf 3244321) (lf 3244321))) (node (node (lf 84122707067016) (lf 98966247669812) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288703129) (lf 8412724198492798189612) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007331) (lf 1035937872303718472) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 1130534362313244752) (lf 3260753) (lf 3260753))) (node (node (lf 11208532131) (lf 1026938372986011734) (lf 11208532131) (lf 11208532131)) (node (lf 1663171) (lf 1035926877187555380) (lf 1663171) (lf 1663171)) (node (lf 13503584177088541540430) (lf 126452293746764) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 10201686092) (lf 936839987327189024) (lf 10201686092) (lf 10201686092)))) (node (node (node (lf 106507) (lf 105557411708939) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 7896071240443822080028) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1080963973644107830) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 1130534357481406472) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 8456454155) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 794653) (lf 8412616123096857378880) (lf 794653) (lf 794653)) (node (lf 3260715) (lf 138001058660388) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 1026920780799967286) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 819754094268170292) (lf 12953559197) (lf 12953559197)) (node (lf 16040911075) (lf 109958277054536) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 8781587002582412951560) (lf 3391845) (lf 3391845))) (node (node (lf 10773348923200854310916) (lf 123155503890528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909065) (lf 1116991672091082804) (lf 15503909065) (lf 15503909065)) (node (lf 132507057660081) (lf 1026938371241181270) (lf 132507057660081) (lf 132507057660081)) (node (lf 85765799510027) (lf 828759099599880230) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1597573) (lf 810742494416699403) (lf 1071961177267748926) (lf 1597573)) (node (lf 1324087979878400006) (lf 7895981168451274506268) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 14027399305) (lf 9150449851752004452406) (lf 14027399305) (lf 14027399305)) (node (lf 1126035161941164210) (lf 136347495776346) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 774704907278172292) (lf 105560230330379) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 1008892084881031196) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360086160) (lf 1026930672914726970) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3326217) (lf 1130496974890811412) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190661) (lf 810733705034629148) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 7896071249239915102252) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269275294) (lf 963875881829974080) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 1130517867088445482) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 1008911879848591424) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 8486367063997741006900) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876169) (lf 117653784674380) (lf 1876169) (lf 1876169)) (node (lf 3359091) (lf 765693303332274196) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483200005) (lf 94566456066059) (lf 2483200005) (lf 2483200005)) (node (lf 1515687) (lf 8855247889082935050268) (lf 1515687) (lf 1515687)) (node (lf 113263322349706) (lf 100062672289846) (lf 113263322349706) (lf 113263322349706)) (node (lf 1117028512710705334) (lf 125352782151780) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695919) (lf 123154631229516) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333661712) (lf 1080949679992815644) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1605780) (lf 123151745499194) (lf 1605780) (lf 1605780)) (node (lf 3277077) (lf 1130525562327777302) (lf 3277077) (lf 3277077))) (node (node (lf 118209782161559) (lf 963864888458526764) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1026915279751970860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668560) (lf 8855473088855513284672) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178821) (lf 1130511271360757822) (lf 3178821) (lf 3178821))) (node (node (lf 10625612834976808796176) (lf 109961364357192) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1153027620231151792) (lf 1035926877187440692) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1957999) (lf 1035951066443415628) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 828755800259641370) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122313) (lf 98964502642699) (lf 1122313) (lf 1122313)) (node (lf 10994520700901422022666) (lf 864776894657544220) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6375989323) (lf 8486511180285328752694) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563640414) (lf 1130488177992351752) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456905) (lf 125351037190155) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 1080949680932519964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087627) (lf 1080990361923141690) (lf 6376087627) (lf 6376087627)) (node (lf 3178789) (lf 137999849668640) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 1026919681288339508) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 8855464070661142249516) (lf 12953526425) (lf 12953526425)) (node (lf 195719848542244) (lf 109959619117128) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277139) (lf 6051207670890045292552) (lf 3277139) (lf 3277139))) (node (node (lf 11476983971) (lf 1117010365533585494) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 98964502954036) (lf 15235375299) (lf 15235375299)) (node (lf 1080995317645164718) (lf 1117024657037197388) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 123155503997024) (lf 96762929217568) (lf 123155503997024) (lf 123155503997024)))) (node (node (node (lf 1155211) (lf 125351036928011) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8486367050803601473564) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 1080963974583681078) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260675) (lf 137998104789004) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 125351439925259) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 8264961094718503436332) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034775) (lf 9150485886046581620800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 1130525563267301412) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 1116992773347541046) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8855256909476329340980) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 8412724213885960978504) (lf 16040911015) (lf 16040911015)) (node (lf 3359079) (lf 7453178237092054122508) (lf 3359079) (lf 3359079))) (node (node (lf 15369281699) (lf 1117018062114979940) (lf 15369281699) (lf 15369281699)) (node (lf 126457663258818) (lf 100061598400566) (lf 126457663258818) (lf 126457663258818)) (node (lf 9445818464107209818288) (lf 1080981566769725526) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 85771235721244) (lf 936849888703545382) (lf 85771235721244) (lf 85771235721244)))))))
set_option maxRecDepth 524288 in
private def p34469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc41d180b3015a09c406e80d908823d5c7778e771ea6437402c807d219944163da86ae87370e6c79e51038da6070287bc0ef00b643da85ec6510c9a42f2880c39d01820e8c22b81bf21ff02ac87ed0cf0da543ee0408170a18f431c0bd807f1d2543d6328864d07320e8414e83c2873742dc7928eef07363cc41d9839906360cbc1968ec11e26016c0e88243049e087c7808e770dce00d406686818cea1a54030439ba16e3c941cd82731e0209d4749804f00fe1a0477790dd049239dc87a8177012e02bc85f817106360cbc1968edb1d823c4c07781d1215943d602c80d321ba01ec87a81b7036606bc7ae8ec11db6430c87cc0ef015643de35686af0d6219d433c867d0da61b2c36181c102ce13fc09950f580f60e841ce832d07463c4c0e8847ca1c706bc85a4681873642dc792807b016202dc153829d1e263cc40e8827304ea3c04749804f012e05dc871839907463bbc23e82491ced11f606990dd00ba06fc36986d70db219d433e86810d5a1b9c34c870b015608840338061058215ac23e80371eae14747a550e3a16e3c941cd829d1e6209cc78082a71e26074418d832f1d82092473b8eef2193017410f86e70cea1a5406790dd215a001403050ad80ba04c4420c21f107b1b143c786ec905b04c403087f18d821ecc34a439b8fe220b441e839907361fc4416883d073a0a9c1cc86170c160cec1a78940905b20b405781b7035e3d7486490c0907b0e8c85b8f250fe220b441590df00f643d487c47f1a1be42dc792807b0fe220f442090ad21ee0e8c87a90e2a1ef0e641cd90b71e4a1fc4856839d054e0e6430b860b06760d3c4a650f38f761e7a871d0b71e4a1fc487190eb87663cf2871c3a3216e3c9441e90df00f63cc487181b71eba3bbc86180d321a5438e328864d21c30e84865c349078542de04190e08fe3438c1d190b7215a437c03d90eb1eba1fc405880b7017e0a9c14e8f131e62017486547f180f60e8c1d0831b06663c4c02e81d1043e1b9c37586750cfa1c1435887f11e6243cc15c47f1a1be0b6477787f10182115c23480ab01aa3d5a3f8ceef0ca201fc0408e9303223b6c0bd87f0a1d701ec85b90ad21be430c87583a106360ccc789805d03a2087c375867d0d6202ac0618eef018e03547498f5700fe43540608edb08ca13a47a950f381863cc406480cf1d2639dc03f8045013543ae05b80bf21aa43aa871d0e3216f42b486f8ec121ee3d7487d839d017e0a8c2908f25098243cc07380ef216d43ee760805b215a437c1d190fb016202dc05f829d05463cc4792807b219543ee85690f8a1ef3b0402d90ad21be141c860807d09d23b6c040817521c2039c79290f3074643dc87cc3a106923cf287bc08121be43d605880bf053a432c79850f380b60e641ce831b054e04e478990f18d8e074410f90ef8d0a1bba876c4650a7d43ae76d90e989d211047a950e78f7a1e1e3db8786a1cb1bbc05586850d69438e1cd8398a1c30a8c13550df9dde43760cb819903363b6c76090db8102435286cc1d1043d435e1cd8ec0a1ab03fc0ba50cba1963bba869c2b921a302ac38290cf8f661ab2866c0d705721c1433a86ad0156116486050cb81a60ae4382870b0cea1a0435686d90156430c7ae851f0a46070c0bb90c702e23b6a864cedb1dde431c32884e9144206440c7804d0135431e0bb817902f63aa474990c5809a025a861c45f218341ec7a950bf815e1e6605883a08d1f1a3c3cc50bd8162037c85dc3c3073942e631186930cc142de76d90b5810205d2859c4730a4141163119044a163185430583ff080211cc26950af865a3cf21cdc32f1e790e661cd80bb073142b60db81af1eba138476d471d8556178405e839c8d231a4438e5085a10a1c7a855d0930d271a4c3dc50a9827e0cea853c6230cc51d863b0871ea14b191c851c30121431ea4388c7b70e211a363d5868d0e6e0ea2349c6930f4e191a262c6310989427e1778312a13b0424180434d8c6e19a41a6864aa137188c3235099a0d200b284bc6930e6542562569090a12718bc3315091824e12ea847c3ab06521ccc38cc7bb0e31423608e818ea11712b4844c11d0975421e3dc90858f761c3a841c2e306012cfe5ab84f5167d289627b8a248f471e8c30447618f761e9a24cc4990a811c4e3dd876085bb1eb438942cb85ba0b2c0605081804e00a42ac507f87ce005c39f87b30ce541f632f85e7094b1ee43dd87928937126c05984a4a0f7021423683d7088941e61aa907786e60c4283ac6e70f661c1228dc473036a133c28d507386ea1962838c3ff0c720ff2837c78f0d8941b61ff85790b02187a835c0b9005941a60ed81dd0c3d419e23683fca0cb11dc06050638c1a1864269506188d2128a82fc64d0a8114de29b8658a0bb39bc2748e74a0b7134c31c851c887f02141e8843e8a3b119c20b83cf07fd146628e80bd0a314166070842500e510fe232843ea0af119c20f83fca0ab0864102802ca0a70df432c505186ee1962133c1df04cd413e322855f209b1ea4825c7b70eed412630e860f035a06bc19c50478922125c06050458c8a1984821c7a720831eec3dc503f8cce40f61a9864a82df041c0b7503b8c52191a81cc4af096200b281bc5c5015540d615985eaa0670bac1c0836aa063077c150822c9a2b345426b84d919e9345667884db1a2940be24084871b89) (ReplayFast.packedGroup 6 0x119c8a98f5108c606948b580aaa2df013c04d516da19245ae0698ee8a2d302142205167833205ec055808f22cb1ab43d986a0a1eb020c151826b21ea44328b1c07f008a025a8afc65122be01cc0a6818ea2bf1944022804703254576232915c8d6f034c0678e608d1302ac34486b6a2af1ac405550f580fe06cc151826b07420a141978256a1bb109c25c50d5839209ba053c1d10441028e005839b1e0a029c86a80a10186028c0d9915f1e2a455c86e90f51e5a453e06a8ee2a1eb01140e8807f21ea1ba433c9162a1eb06cc8a7831b21e9458e03f86f308ce457479585ab04c209c404d515d80fe11028abce6922ab033477150dd808a01fc328864f215f092486e40a3a1aa028c050839b224a002c85791518ca2193430b860b067645361e18398a1bb0a3c04d50d58736449486a8197036606bc765807922a14356053807f00163c141cd915d22be3c5486e80bf21aa45348ab50d583a2449402e90db1d964354110856b20f6455479580ab0b561abc33c874d22a63cbc2748e21087a171c1e28e1d22c316941ff50d5a24a0174375867d0d62435405550dd80163c141cd80a722be3c540e8807f22ba449402e86170c160e741d083490636437419d821f0182436c3758ecb0cfa1ac405581a508e63cba8afc6510c9a0a8c888515d80f201ec7658f1522b742d41519159804e09ba8abd12522a33c9c857c24b04aa42ba8a7c05d043e43640e48f15054609ba8a6c07f21a9029e1cd912500163c1402e910d1d0e42dc03b8f15014e45348a8914f01560e8405b90d59dc606640cd8ecb21aa3ad28aad0db1d9606947979153899e14828a8c1d100ee1abc33c86f320f63cac2d5826104ee3bd41258f26a29b453474340a780163c1488690b71e2a0744743839b224a017418d821f0dd619f435880a7229f01dc0cb914e814f3c1488690b71e2a074402e831b043e1bac33e86b11d0e01dc89280a7229f02ac8a6c0c71dc54496230911da0f63caa053c0a721b63b2c0cc8ee2814f3ad40cd8ee280170a9c00581972225002e1cd914d223a0a9c328864d00160f0c1cc839d06360ccc0db81af1e4e01ec75b82412249002e03d910d216e0a9c118832d047a0e641d083a3036e06cc05390af001639fc73d8e8122563962857cee31dea39a48958eb4801701ec13a80c90015029e053846120f642ba8a6d11d221a42dc890514b8d8604c28a4d07b1da5451e030800502610afe15f80aa8e1b1c3422e8e70a28b023415c86a322871ed43835141a27a02aa89ad135015544fe3d286c29a7f352c6a285cd1a7d44f6361913b8f4a1ac2892ce6b00b6033c766912501de44d6359906f0261447611a911c8e1b44d473880ab0bca0afe35a82bf0d0b1a143865139a2723b640d48eaaa27306840d28ebe80170ae486987050016016c33a8eb30de241ec13085ab1d7544de03c807b1d9144d606b80cf1ce144ce03f809aa23b0a9c328864d223a0e741d0832d078544c62e68aeea25f3bdc1398f16a25b1ecc360511d8ca2193c153807f223e0a3c1cd80af032e06dc0d981af224201ec88e8ef51d5e3b1476e8eff01a6118c87c8e9b80fe05dc0bc8097009a3a6a88ec39b054e01fc88f912100f606cc0db8197223a3b8c75a8f2f08c644ac8968e68a1f3016c87c512d847a3c9a895c05b006a0334894c061224f02ac867d0cf0d2944761cd82a700fe447c89081cd035e06cc0db8197017a1944327828f04e608fc88e51259d6e3cec02d84630155447603f8eb700b64474891c4411e69448611f8f16a23b01ec23085ab169e098437986790d5e02ac0698ec309d23bb286ec6510c9a02bc85d50af80f63cac77d8ee91ea209cc069846321a50e6e328864f0736437403f90af21be0a9c88e828f223f077c137511da1be43ac79e511b882e0fca875c3b3065a0e6286fd0df21d5441e83a82b8a1d742bc7808f130396017486e807f220e0e6c88d8f31053a0a04792807b223a43ac1d0831b043e1bac3d286b10182115c05550eb873643741408f2500f601740db8f5d218602ac358867d0dd6436418d90eaa23b0e6c88d8f311dde033473b911d0366447c875d0eb0731447e30b860b049e0cea88ec29d059a0e7288dd0af1e023c4c0e590dd00fe0e6c13886510c9e0abc14782a304de009c8718edb00f2446c86480d31ddd446e15190dd00fe441c22b90c3018206dc7ae50c980ba02ac86986b1074619f41cc86eb0636087a857d0dd073609c4142828b1e4a3cc403d90c9032e06dc0d98f5d1d823bbc861805b01a602ac358867d0dd642bc78990d3223343641d1831b073142be864819721ba0e6c1428f2500f60a2c79881b71eba430c0d98ec100b63bbc06980ab0d5a19d4382827105720e8c8578398a19343748648177009e441c88ac07f0131435e0d08130a1933bbc86491191ced432686e839b050a3c9488a82a71e2607441458f3100f643241cc83a308f9432686e839b05163cc41428f2503a20c6c86490d6a233092479e51178f661b9a88ad0dd07360a2c889c6510c9a44461d090cb073943767498eef018e01dc88881b7036606bc7ae8ec11db605ec02d90c321ba43e2888c39b221a0a74875839ca21f1ed4365510d8ca2193c149829701060a8c88451078736194432780ad015e02c41ce82d3220e0a4c885c297221307641375107873602bc058839d05a6)) (q (ReplayFast.packedGroup 6 0x6647565193832e3b840cc819b1d92436c759519184c2441605591050de51bc63d986f0a31f41ec78e50c981060a8c135826f04e20724864518d8f4a1baa8c5c1311d65462636b91878f4a1a628c0d07b1cdd456e02e90d0a2a301d403c807b1d8e3c0c0d7915a8ceb1184483456f80b602ac89e813885770aec005856f120d0aee15d800b22a2092c33a51638f761c7a879c39d06920e8233ac05d0cea15bc1cd80a304aa41ec77d8e6f0396033c01a90f322c60af42e082210d021b9a8b1c05d22331c2433ec67d0d320182879c27104e642dc78e4909806a018233ac00b0c16028c2b789090732185c15d833b0cea0e6c83d8f1d1e16020c151826b04de0e7413881c91dd2065c0db81af01a63d44769846300f24322484c56f0576002c48490f31d763acc0429118a1e724242b782bb0146002c1cd907b21e54466151826f005645442228349221b02f41d050f39e3a3c2c04182a304d609bc13880270392454477490e30692034c0cd8ed3074201e40db90c908c63d42484c00b0576454433ac56f0016241c05182550d6e092c03d856f0cea09cc33cd07b1df515be05190f323020e6c88685ab22c643cc484846100fa028c2b7819b0cea09cc33c4d3f9a7a34fc2e38d488cf3092c76e467583a2017413086f10de619d433c87050dd2446415c518586be0d3c1cc456f83a2017486480ab04e61ab435886750cfa1c1437580a721b215bc18d831f07320e8c1b083550582171c5f98e5505fe460e8508644a21b458c879839b08c201f488690b71dc2460c12a8e66a307066c895824b1de5443687986510c9e4434125828ea21b443403f827122c643cc484839b08c201f405182a304de009c0e490e322fa43248c0c0d3019e45fe12a8e60a2fb066c0d08ec2a2c743cc484839b08c201f415d80a322c63acc04182a304d609bc138802703923ab487180d31d560664864516380fa194432782590b56074412a824b1cba3abc14780cf04e645cc1308b6b0b8e457e37990f5a2860af2879c00b05764542484c00b12123c1a868c03300c1242600589091dbd428e851864492130e6c00582bb1d62118403e819b04aa092c732912b1de10aee00590f50575241e83d8f0a91cf1ed4351478da1a20af2209d15d0bfd0aee1cd800b0576457c051907b121209cc77d824b1e690da618d90d88577457c0d990db226e1e34051800b0736193c32685ab06d23b1c8b88ed9057609c413982751d8a39f4125804f082615b42ff8e1d1ca6140429c8e328adb01fc48344138ca219342e382b30786352215dc1b321b6074402e82610de21bcc33a86790e0a1ba486c831b07320e8c15d82b90b8e033c5b588e71cbd0da61cd915f03661e3400583690b56104c8b88f10882715ac327864d0c2a13a471085c71c3a17fc28e84b886d30e6c8af85ab0366436c89b878d01460dfc2b6841306d209cc2738e210b8e38742d185991c3e38342af90a70eef41043ba4747a2e23d52275d1711d210da62b6856f03a201742d586510c9e098437886f30cea19e438286e921b20c6c1cc83a30576171c5b58e2119d20a3c10584eb06d2079c71f855f0d171824879877488271e341cd856d0ade457c2d584610366436c89b80a30ca2193c32681a509d238842e38e1d0bfe168c2cc85a508f2387c7068d7722c6033c2098b4f051e239c1258e6a88271854139855f0eee1a2c3a3841322f30f8425c516383a24324139904ea2bf06cc86d91370f1a0e6c051800b1e063b2402e907b22e2458c78e8f2308c2069427480ab0d5a1abc35886750cf219f438286cb0e9a1bac8af9179043e0c6c1cc83a3058245ee2e385c11c4145e6138907b1e3a1184327864d002200540e58167087a10dc77981770b8217340458e2511f23a142ff917781ba45d60278096a2bf017423080ab0d5e19e43a686ad0cea1c1486482bd002a170421e478d8366436c1cd80a3001641ec8b8878d21ea3c0c7918ec91e3a118c03e916300ba06cc8b88f23034a457c05590d30d620e8c33e83990dd60c6c111516381a63b828afc1b322e23c8c27481a500fa017486d827122ea02ac06180d7019e032478f8e671d0a458c20f915ea2eb09c403e805d0d5e1ac433c867d0d961d34375822304420c6c0088015217e0e840b38437016e05dc045809d1d0943d604182a304d643d4473c1b30ca2193c326824d04aa0a3c15190ba8f1b06cc8b890db0736028c005878d121216ac8b98ec711ce3c428b9c07b00ba0744053916d84c245ae37487b50de5239e1cd800b014606cc3c689090b56118412c807b0ca2193c0d284e911ce2d3c147824b049a45ac05586b10cfa3c1c37580a6a2d7033c735490980f606cc8b8907b21b63b4c7858f51034a0744231916c8f1b01ec8b8907b21b609c413982750f1a179415982b512123b4c7858f51034a0174053846321c944ee89d86ea921316ac484916b00ba45cc473516b88c216ac484807b0ca219348b5867d0dd6029c7638ef109d2092c1e18d26a2d71ac405581a5033e3b0a484ce911dfe3d5403f804f120f037404d478da2e2436c8b584610b5617543c6867d0dd6241c788805d014d241e4848593120e45d470a4909921238748bac0a722e713a4763516b80f645c483d90db1da63c2c7a8805d014e118c0d286eb0cfa1ac405580d722d63d328b8c47322a545ae83d90db1da6) (ReplayFast.packedGroup 6 0x258e33e8ecf0146185c3058b6b07060e245928b0106924722488cb6b07122c0238fc71f07020e246a4471f98f60e0c60d467d84a219f235dc3a9212e1c7a33ed0db0146185c30583390cfa0b345b586bb160119f630b860b0672028c33e8c1b1a921aee1c48f328cfb185c305833901463ccc1c1838118f5028e30b860b19d22c4c16682c31922028c8e090db04a20ce45be40a3873a06bc35d409b8c2e182c0518ce9013619f45f8891121b6470c0d790f3073a0cec16d822b19ca33742ed90e0922319f405186ba8cfb026c051867d2381220e1c28c068cfb33a430b860b21b6094419c8c07238a258c648409b814633a430b860b1222026c86d91110cfa3ca48d188831921468e328864d077d19f6328864d0cfa0efc6484bf3a1420bfa33ed11121b633a430b860b0cfa220e1c28bf3180d19f61588271238e22144418f19239a09cc7848ef903a209241328e6d0dea46f433e5111a1b633a432886170c1619341dd833919222df66038963870a3cca04dcecd1d96028c443827112c602c45be8ec504e609e47648e7d04da007404d4b7d814624447658963110e09c411882491cbe033c8d58ec7017e3b3c7658885110633a476482ad03a2099437a86f30f4a1ed4375870721b2029c1c2856b13230b042f185d892c7028c443827104d63b24139824b1d89244608686bb9d9a46144c8410d97e206bc88890f31e4d028e30b860b0d762fc4086891121b6470c0d7911106760e7411d80a29223043476645098c5a140c331410d8d762fc413890b7021a2df438f87bb0e1e43cc8c291a3032e06bc0db8ec31d563b2489b8ed9237e397c507897b13ce0d0c2848963225631e235dc9110d763ca412889111e651aee08689111d9e436c75c8271238e3c648db8b7d0e3e1eec387827304ea3a2c8dd8ea101d21aec63cc2e505fd04364888b7d0e3e1eec387827106360bac63c91c3238e3c640868f0923a33ccc8e6c231046e3be41398f28821b0c6c8e18271238e3c6403d90db1d723ccc086827304ee3ca4745824f1cda473405e819703623d1c773912b08be473e8b48f40a39b036c86d8eb9010205d40148ee7033644ac22b80c1088a0a7c8e5cf4108c23d228e3c081238d0436799808104e23be417f8249048639b4794810d1d1609d478c91ab83b209b2086c0cf237a436c75c91bb1d4203a48ad91ab0219470e5f891b9835e0e8263cc2eb063624445be871f0f761c3c1388ecf216e0e647648ecd230a0d541d98ecb04e60bfc4b1491184e21944326837f237231e418d8389070224446a491c31d9209b4135802703be02ec14c8ec707760c841af81451d55470e488827121b6470c8e3c26d04d6009c05d90b4a3873acc19091211e0531e68dc837f16fa1c7c3dd87a704e2194430b860b0c9a470c1c18c79238e020486d833918360eec163826b1e2d470e8dc837f236e436c8e351b5839209b263ccc7906920d446a48beb1a8d31e663d8c1b06c231e45f5c6230c892df630b860b17d60dfc8dc837105d60b948e390db236e0e0c5be91c3046246d419f8c1a96fb185c30591cb236a41e419c8b7ca397194430b8ba118360d0c18851c784e23b24041826d04d600740ec80b105323b147658279013639f28dcd1b9238e092c76651c984760cda8e3cec504e63b2c8e0c2511d9946e61bf91b907120e046a491c50ca219348e051c58ca219341de51b9a1b60dfc8db83832371470e86d86510c2e182c32691c2a373436c32886170c1619348dc91c386720ef460d51b9a1b6194432691b91836470612883bea373185c3058bf2a36f185c3058c7b06722fce11f833e97d7194430b860b06da0dbc17682eb05ca1aec63d8bf306860c4c1888beb2342436c19c4beb8c2e182c7678bf1236e0e740d9833b0e3a08bc00546bb8d7646e45f58e5f1d9a46fe12782491d9609cc76251b984e23b3c73691b91d16436c75c8ee7033646ec750805b02621b0436287b30f1e1ae4376810d21b200fc78482331df146e613b82751df2091479446bba3723b3c77380cd0d75436e0d690da8d7746f402c827100c21a5434b87b30f6a1b9c35d90d91e120434745827704ea3be41178f28821b02048dd8ea1021a05dc0b88173015e006c04b51bb810246ea8dec081006200cc7458ea1237703e40c48172a373016403d8bf117d646dc1ce80bd032e06cc0db8eab1db23b0c06681310d8a1e3c35980ab08be45a476951b79d9a46d61a4835516f92fae5f881af22222fac1ce4bf185560a7415d4beb835e436c8d086510c2e182c05182db058e0ecc1d08313067608ac5f885db17d643862e3839a814706bc328864d01460aac8705111835e194432682af05760aac88851b385d60e241b651b1855646be23591ad8bda17723dcc7bb0f72429a8d5c6bb0f6a1a5a8d2c2e506da467e38f87bb0f4e19128a6cec90b563b4a85ec0af2179417682e8e5ea177467c15786510c9a45348cf91a5055e0aec15586510c2e182c326833b036642ea8d4c4752335469e23580c0a34b0abc15d86510c9a0f0c38ec39904561c72483c45f120d468e0d9832f0741468607c90e2a18b02bc05a90c49cf346848d18e7902f239f28d1c18302f63a5a8d0ce991d8605fc73f519fa3320aac879919d817a466e2f085930bb946560d99194a3330abc15d51979dd2066c75d5195865e05128bed17d1d56))) (q (q (ReplayFast.packedGroup 6 0x1f474a8197017a02ec2bf912b1ddd3a56007815f0136436c75891dd1d6641ec75d85ab1d82219605e80bb0aff15fc2f0400f8362436c0cb80bb00b23a540078ead1d7e03349018865240e02ac35887a50dd6435605d80b521b2087c86a8eb290cb436c0d7800f1d723ab40668e950c2e182c10e833f02be026c02c86510c9a0efc75a83a510ca447a007c05f001e485c90cc0cd0d6e3b8a90bce95242b065c416520b817602d486c821f107b4354770482d80b2451c3b886ef043e0044003882c801f3a540d88197017602d402c883d001e451c3b886ef21b2087c86a8f22a28f016434e86c7228d20f674a81970176016406680c51cfe46ec8f78e991dc203a486c883d0261003e74a8197017a02ec02c920b0f1e1acc376821f0446003c2b580ab0bc2484e23190c2a417482c74a90db035e185c305821d067e057c04d8197017a02ec02c9213241a4854439921705a2177463f8eef0b8240dc89dd13b0445485e60591c7160a09747705215817a02ec32e91e91ddd484e36c86c524163a5486d81af0c2e182c10e833f017a02ec62d92110cba304c8ff82db0bba3bba905ce9521b606bc30b860b043a0cfc0d88197016a01648de8ee71e8e033403086950d321a6c3d987a50f1e1b0436b920d026204dc62d80e70a06482a908cc5b07062ffa907d07b1dd1483636c86c5032e02d402c8131026e039c27f920b82e605dc0e0472d8f1e1cb2900cee104fe3b728ffc197016a016409881bf01ce480274ad1ff1d2943f605590fd03893a560af809b035e436c02c86510c9a3ab475c80cd1d2a0efc8fd83a5223e21dc1c488a6a23f436c75681af1d720e940d88ebf2406065c05d80ab21a61ab413887b3238e1c1475982c104ba178c88f8c96a4133af441a8ec09d2b436c74a8e7b006206c475f92031d5a03340cb80590176481c89446818d021ab274ad0db03623afc9018ead019a065c02c80bb240e02ac35687b30d2a46ec8688e94a40f01ec03b8eb3240b47bc73d520388be41ec75d51ff835e016419091bd1dce033403086950f661ab48ff520182ee05ca8ffc1af1dce03340d88f47032e016483d8f4100fa47f622f80aaa3f73ca41908eb4a3f30a748dc46f98ee21be2884cef51e2a020c88451f7a3ee3b6a13fc1d904fd47de1b38f248e871e943a151f583b20a4a8f9c2991e0547c607b9194a3df01fc140826aa3db115c33a8f1323d70a7c8f4c5ef0bb9479e8b280aaa3cb1abc05551e3819a3b7a8f0c0eb01d23b1c86d8eb0a3bf3c541b38f28a3bb020c0ef4e8982ee05ec8ba8e8884ff020c13f826ca3b746240df51d980b203140468063230e1a928ebc0ef026147560d791d3853a0e728e6c07b04bd43d687a80aaa3930e0c1d451c58f7a1c863db8720a3870164066819b037e04c489f86d6a37f1e3c37b51b78eb61cc4355517580fe036c1459174a3571c7439b46898d121d6a0efc1df054209ba8d4c6f9002e45b63b88682a23f436c05e81b10bba3afc32e8ec0a19f433c03150ffa1fe070a87ac78f0d6520d62f885dc8f570ecc1cc471d8f5a1eaa2e9c6b5015505c676790db1d71043686d8ecc81470b94180409b8136028c08688350ba6436c38e8f291d72016c773819b02e202ec05e81b11e8e43d478c826f005607642228ef91e8201f422f911ea1eb43d47a485e10ad645cc2c28f08a1eb118c8d54171a1b61c7475c8ee70336016c79488350ca205d40b88027005203e40ca916d1e3243d48d48f492356115c23084451e8146ae03d80d301561abc79987b50de608fc13081d11e1143d67948f1900f6034c05f91ab05523c248b981d10ad609842ec86f30bc643d28d5c2ad234708fc799516da1b63ae40cd91c704de0a1405f82a51df211047a48f4100fa118488fd12b22233ccc12a8e6ca1c33be486fc2311e65227e1378f188e3b436c328864d0e3a227c41a86510c2e182c327833f067208a488f823106920a3c4b1471d906a194430b860b0c9e0e8c4b18883067e0ce4114911f0e39174e0868ecf0ba6437c441c3a30e3e220c67450df8c9a1944051810d1d9e174c44fc3bf1221174e2e980bb01463b2c0868ecf0136185c305831b04523b1c19b833f0692227c1528edb1d860e946a4865d22e23b6284bc301164b042425d496396262dac1c18b24913f0174764913703a245b486c45d3821a028c04d889f0ba63b1a44fcecf106a1944326911f113e258c5898b6b07062c941a483ba92c719443278962913f3b3c328864f113e258e14782311d99244638f8c90913f244458945d381460434328864d043a0efc2e948358ca2193c041807f052620d22e9cec3021a3b1c02e80a31d963b3c04d819d074a034c648889f1a920ae486983890e12115c3d286eb0446466c2e98eda821b028c08690bb1d951c76118828e8147026c30b860b01462fc44b1871d21b6470c0d790f3073a0cec16682db04562da42ed90e116c91c7604d80a30e3a0e641d98ecc8e3b026c4b180a317e21c7416682db216e2da4764823b1d8e45cc2b585c70bb6437a38ec09b01462fc430b860b073a06cc38e825106751c765f8839d036e3b640d98eab032e02d4761822f04721c7488f8ec51cbe0e6c89b84632255258e0518bf10c2e182c5b582cd07320e740d982510cfb08ec19d40a38146185c305867d1d9e258c166871f04a247225bec251066d) (ReplayFast.packedGroup 6 0xc6c3d54b838b9206e4484c00f1d860c843d5c19700b2475c362878f0dda482a2e4c1b91dbd0c8e908830d87020e1466541d7982634b41c48c88837342340dc81d7061a0c8c18d87ab1e0d0c8e84681b903ae06dc788890722a2003c76380cd032e01648a091d6863b1acc055430d837202f405d919b0575075e0668059061a0c8c0eb86d70db21e943c786990d861bac359870b00c2065c02c80050266130406680bd017601640338407063a4424053847d8ad6100a18ec031000e000c01780cd032e02f405d805912120b04055822102ee178c2e485dd08f9075e18680cd032e01640df817703ae1b0436287b30f1e1a5438286b30dda01840178003000e00c418e8909832e02f405780bb016a0ae416080ab044209c42f185c9012e1774749431d815e02d404c8e8683af065c06681bf02ee0714191864d03ae0c6c1cc8651061a0f0c0db800f015e02d402c890901de05ec099831d1d223bfc027809892133b642968ed6864719340eb831b0732194418683c3019a003c0cb80bb016a016412186950d321ecc3d286c10dae1c240e281bf06463b2c15c827104e609ac764432382ee06dc0cb80ef02f205ec099831d1e5e3a4475382b904e2431218ec4ff0a0646144f6430d83ae0c6c0db80cd001e065c02c87ab1d9a3cec077830d1dee090c34a87b30d8204cc2618f38861b003c7668079019a065c05e80b500b23a2487b80ab08be448a121c059121106e60cb82431d2a090c096800f037242340668197017601647638f0901de475c8f091c30d863a0c0bb81790f4a3a7439590c522323c0c1b3838c848704b400781b909fa42340668197017601641218ec71e1201e40778323063a478474191e302ee05e474e90c504e244647818367061a45d47788035039a3c3c12f86f50de61e943da86990d861b54031813309aa0712186c00f1d8e3c24781836704e23a747838079032e0164328864d0c9e3c141df828f061a2e0c18087170e7a1f0c64b90d30cea197a88cc27100b247bc1428f051de200d488c82b8a3c74784741800f1d8e42340668197017602d402c81bf22961b641b3878f1e061c2c13591ef04e20ae478251e1801e3b1c03c908d019a065c05d80b500b205ec0df914b0db20d9c3c78f030d4e09ac13880310119452e077807923c60592121c00f019a065c05e80590ca219341908ecf1e66227c03c80ef229605dc90681bf077e1b5c3d2867b0d321b0c09984c10486018c00b8407078a0ff2121c03504863be28a5c32123c142361d1914b06360e648468321241a478690a800f1d9e03bc09681b9019a065c02c921d00c61a543d986c10266130428c852323c1487605780b5243300bc01880991d1547860078ecf019a065c02c80630d321e9436b91e10381227e05d80b50392074444f5215880e48647a192151e7e3d162068f44a433103c7a25215801e3b3c07780cd032e02f40578059242a04cc36087b30da647840e085230939478605780b502f205ec75091e11d15485605e84c124294836007831b07320c8476780ef019a065c05e805902ee48340e086d70f4a1a6436191ff0266101c2608f45081a3cfc90ac3cf07f94836007831b07320c8476780ef025a06e40cb80590a46146426081330d821ecc34a91ff1e8a101c29180bd015e14d424e8f42a3ff03348f6c05900cd478e36686cb0f4a1ed436186d50266070426085230a3142361d1914b06360e6400786511e120e041c28995211a003c76380af016a29c40bc817b1d3a3a0c8f0c04d0131452e066800f032e01640eb8ec700f2475c362878f0d66452c055512b806244aa8a5c9071e2206dc78483a523da3c12895c17b0119447e792827f1e013a56066882c83af033490a400f832e02f405d80b50c2e182c86d81af0362003c74a81d7223e0cfc8f18f091e223b7c90d921d1e06471c1378271004e00ac0b9844502ee3c2c03e912b074a4844782920d23de1e3c74186a7011944ae90d91e3037e470c36c91e10f1e3a7435391bb011a3a0a88fc0bd017647748959135242e447a89ac07b00fa463a88fd1dd03ae3a540cb8059223e3b8406680ab0d6244d43d28005229544d68ee8ee1019a1a0288fd11f03ae3a540cb805923fe001489a511f80be033435b80c5223e3b8a8ffc05f23fe48640cb922180b244a28ffc19700b247fc88f91288d030164340511f82be026c05e80bb019a03447758e7f22ba447c77451ff832e01640629128a25747740eb8e95036206bc0cb80591e8e3bb479180cd00f644ac05586ad0d621ecc3d286d30d8647fc1d28f3b046e3cba895c1b12441075e74a800f0362065c0eb8f111dda47747918f3b00f608c477f912b24434884911d07b1ea1488605e80bb08c215fc7ae46a38b563d420ebc00f035e065c05e80bb016a01640eb91e31e123b7c483921b243a3c0c8e3826f04e2009c0158173088a05dc785807d23ca1ed4351808d1d0647bc782921f874a434a90ec00f2436241c8f1819700b201ec894521b806200cc74191bb1d39075e05e80bb03ae485e231857f2185447e2d588351ddd19e61d282c08b0b02f405a844083af075c2c282350cf116168ee912100f63a540cb912b047e3b920ebd1dd1d2a057c04d819700fa075c2d58ee11e2e08c48958ef283af0c6c88f81d70b0a481e78082311e79075e05e80bb045a17840eb8f00a23f)) (q (ReplayFast.packedGroup 6 0x174476d4e9b8ca2003c0438191036a06e48ee819700b23b2478c8eb302f60e94077914b23860e24542469980b200d403086990f4a1c2415e867904e63c62740c1b923ba003c0cb80af00b240dc0da90c31d5e3be47628e811d363bcc1b3914aa18708d40dc508d8d5a02aa81bceff04623cea76bc3a506ce2c1a753c1b9017a02ec90b85e3001e06e48ee9137032e016474e800b01563a9c35687b30e0a19e486f4ea781561e3435687b30e0a19e478c82731df13a7643281b89707117c8a445c9817a02ec8cd41b9817a02ec8cd81b8879b0d9c65f43cb88be0e3e83d8f40837317240dc81b3071e003c0cb80bb016a01641e58f131db63bbc7a48f5d218601e405586ad0f661a541e68f2504de07641218f00879b003c76d8079032e016486180ab0d5e1ed437986cb017a02bc05a836703a2097c13890c721d205a21e5c5c9037206cc1c7800f07963c447a38ed9079a3c8c1b38b83182711849114b83879a3c8c0e8800f1db201e40cb805901561abc3da86f304ca16ac91143cd801e3b6403c8197017a02ec05a805904de00ac0e481d9088a3bfc7a8803508c23a721e5c5c9037206cc328864d18260efc1e58ea717060f3476f8f091e163c1432e8ed6913f0e9469643cd879a193432881b3077e02ec05a81c90396227c13791090cba3b8478e8ed7874a13a469643cd88c6065c02c807901561acc3c7876f0d621e9437586ad0f661c14326865103660efc395821f063640dc32e8ed7079a3ba42748322a06f15ac2318197017a02ec05a8f411e323ca4274826f04d600ac1388405057a13042e385129daf19741e683a51dae0c8a1e6c07908c634b41e68ed789d23caa753c64d0ca206e40d983bf08c6003c0cb80bb016a3b1c7678ec31d963b2432e83a504de229c0e483cc8797193432881b90366304c1df8463001e065c03d83cb1d8e3b3c7618ecb03a20e941e64c1388c617240078c1301363b1c753907b22993a9e0078197017a02ec05a805904de47bc01581c91cfa01dc0188e9d81560e9e39586ad0ad61ecc34a83a69827118c2e4819700b201e405586ad0f661a541e58c1304864802609c4630b92065c02c807901560f2c5c186b30f1e1dbc35687b30d2a1a840dc81b3017602d474e865d182613a478e826b23de09c48958e8c9d3b01e405d80b51e3209ac8f7827122563a2a609c5c9032e14442968c131e4117ee2fd84a29827003c05d865123de09fc0c88ac302f6090c7404b83817a02ec05a8429088a00ac137918e8797118c2e4819700b201e405586af0f6a1d3436581b9036602f405a844100f2118c0cb858517063d0427485ab07952e0e32e836709c2332a2c2c5851dcd24262d58cc48b9306e40d9838f001e02ec06680cf018a03447618ee71dda3bbc7718e7f1dd647bc8ae8ee10b0b3ba41b385ab09d233120dcc38f0372003c0cb80bb016a01647558eb11d7e01e42e492030b0a3acc137802b12121cac06780c5240a3ad2484c0bd0c1618542b5883d89a61012395d0e5044116160dc838f1d7e480c75885c9001e3aac03c8197017a02ec02c85851d8217842ee856b04421bbc3b886b50156033c0688eb50be23af22c2c1b9071e3afc901800f1d5601e40cb80590b0a3aec27485ab1d5a033405586af0f6a1b2c3a683cb887a004c0be8166871f06e40da81b71d723ab41c78eb7074a094475a438f837206d475885c9001e3aac03c81b71d723ab406686170c160cfc0cb80bd017601641c782210ad60f2c2f08eb51d8241ec75d846101561ab435787b30f6a1a84379883d1d660d9c2d58264879717240078eab00f23ab40668eb9032e0164328864d055e0efc48883cb1d82173c1e645c9817602d40e481d104de3aca1c7c059037206d40db8eb9001e3aac7588ead019a172403c86170c160cfc0cb80bd0176194432686ef0dce1dc43d986b50e0a0e3c8fd83bf058224442f190370bba3b021c7c1b503723ab4066800f1d5601e475881b71d72065c02c86ef0ee21ad405586eb0f4a1cac37a86a9017a02ec41e8eb303a20d9c1c782650ba247a4760483d801e06d475580791d5a033405d80b504d647bc138912b1cf5172603c8197017a02ec05a90d50dde1b9c37587710f661e9435a87050e5602ac1c683671d6609bc135802b04e2111415c8ebb1d6a118422c9208863f118490741b983721724484831e8f5709c4135431f863e06e477346d1817a02ec8f446838b563c621e6c059019e02ac35686b10f661e9438286eb058208842f185c10ad634fa1e5c0bd017617842ee856b0bc6088483a82c0863f06e418f85c9001e3b0c3d580bd017602d402c8ee507663b8c06783251dde17842ee856b0bc60b0438487a50dd60884053883c864b16fc15d431f8372003c5c18325063e3b0a192c1b71dcd0c7e0dc8b831dda0e8c2e487ab113e03bc03c8197017a016418f8f4301a2116c05586ad0d5e1ac43d987b50f4a1a5433b86cb0dd608842b5907b1e8213a40b38177064a0f1400483a787fe101c0324325815e02d402c9219002d0c7e6098325063e227c077812d00b20f2c11086ef0ee241ec7a0845f09d20e9a1e5c0bd0c1618542b5841d09a6100a1d3c079032e016435a86830da202ac0b380cf02ee48741d380170e6a0f2c1e68e898f6e1e863d086089827227c0cb8059043e1bbc3b886c723ad1eae2e481b90732) (q (ReplayFast.packedGroup 6 0x15fc005432584ca489c2b7907b22a20c9282fc26521c2003c913851f02be017c328829b239643ac1d0833320be038c0ad921d00fe1f3c0c881610f8d472e9138265053615fc8b4856f064b472c917426584ca48d491c8324a47b1b4c0e2523b81de34fa91cd23521c2003c91385210c2e182c14e839d07420ecc91bc4cf067548d613285bf0ade48bc2f8d07b23950996870800f244e147c2b78f490be20994919cf4922270aac007911284cb43842b79227001e148428f8523098201e47848ee720f645c489581991e823ae478c922f086603bc0e88d3f0d821b143d9878f0da61bdc0e0816104c917c6326829f0bba17c42a05231a0be147a917d0e1001e489c29084c10ade01e402c91711d7203bc0d0922d815644f4099522b8556466a914c15f033245f47738333074111160428444a44f11cc870456fa1c2003c30b860b06fe15bc06180cd019e0314771921906ce39fc03f8473243a45a47748edf22e247ac19f8ead1dde489619085ab180d487614d80c0a4333b848848e7ea42f3a3c8848f1e8adf4384220856ea42b1174907d1512181474620584888adf15bc1b381a321c201e4007805923a2115c290851f0982148c90791711d7603bc09986c10d861ecc3d286d30d9a05949088ee9038a05ec1d28e8d1e5601fc14d91aca4233aec4168f0aa41f15bc8e88367085610cc65a520d874a3242033c067241746240e251d18346438403c800f00b202ac35887a50d86139c8b8847323a23aea904c00f08e61484260805923de481e0778132a40b0a6c8f452038e8e3af2900c0590b0947be8b88ec0a243068c03c9120a233016488c51e388ee45428bac46908ee3d5a2b7d0e10ade1106042846f088115be0d190e1001e452c8ba856f08c23a9c8b8808303be430c33a83211d2a3ba22b7c1a321c201e4007805901561ac43d286c30ade47748b8847323a23aca2b7c0790346016405586b10f4a1b0c870800f23c2139c8b884730ade3aea8f0c00f00b245c42398eb123a3148407784c10265473e02c91fb026e3ad28d6c64d08e6147c06080e30a8146a603c81a3001e3c0c8b884730ade3aca8c2c4690a4145d6870914b06fe003c30b860b1e4a3d4c04181df1e2645d42199171067e3b0444180ef06423bbc6038161238545d6792808303be3c4c0d18079001e45c42398ec10adf14840778321098215ba88fc6ad0f661a54121911ea29711dc8a59151855215fa8a5c00f08ee068c8b8912b1e064506759882d864220b2895c2a52335448e23b91eaa24303bc190856ea1c341ec87051198012018a884c29923dd433e007829d219e0e7287bc1991dd943a6042846501c603027a4c39b1e9143960668ee8874f016404181df04de3c2c01581c903b23bec0558035074d438627084e71ea1437e160907521b1433e1d98f3a8373016413781d903723bfa76ece8d05263b5e13a8ed69d3b1944327808304d609bc06081d901ba0a5a66ac083054a09bc0158471088916162b5872a885f11ac15291ac83ab02142388440837302ac01a90ce801f02ec05e800f03aa033c06280d103723b2c73e8ed522ba20d466a422f9e463a1478f84e922ba3c720dcc1d5019e03340dc8ee3045e43ac772422f83aa03340628e7f01a23bac8ae8ee9037247747708e9d1dde16ac773822f06ce33142178cb4845f075406680c51cfe0344775915d1dd206e48ee8ee11d3a3bbc2d580cf1dc6003c89b8ee70b0a0d9c77681b51d5a03bc86f822f1db9437e02c8035039a46a413250d59d723aec863c26308791a8e32e86a2a1873b042308ebaa06f47742bf8ea7a31e11847924e9ba31e13a47914e818cba0e4269fc059026507560dc823b03a933560dc91dd001e219604d914d1db510f62d5843c8d3319742748ac28cb7461c3aa426386ce004c00a816b086a09920eac1d5037208fc79341d58372219434c81b900163b9c0ea81b923ba002c34c800f0ca219347778ec31dc20efc1b382631921075634c8eef00b2003c0dc86990016477477381d51dc2098e2d5920e83ab44dc04d8ee1032e0d9c674865b03aa1bcc3da86af063e02aa0eac26504c607540e682b319ca168c2cc8ce7209e33524b1c4e719891a660dc80bd01761a642ee800b12c60e948d149638d3206e405e80bb0bba002c3268651077e258c69f91dd001e44dc0cb80590c9e3a6c7408edb1e4a47dc76b8c8919220a4c86990cd08663d5c8ae8f529d03003c0dc91dd226e065c02c8e809d37003c0dc91dd226e065c02c8f491d03434c6a5c5c50b96352269fc1b923ba34fc78c827321c134fe15980bd017617740dc91dd001e352c648891123ee08ac69f4d4b856602f405d85dd037247746a58c970b863c9413992069a9706e48ee825d2241258e3268651037202f405d86990bba002c1df91dd001e258c7408d4b1a52324c6a2825d1e4a3b2478c865d02c605841c48f23036a470c7594e81a3ba0e948e88f1892c706e48ee80bd01761a642ee800b0c9a19441df800f032e01644b19137057e352c6498d450ba247dc7a44963817a0e947a4896308c2473a4b1c00f0372477489b819700b21e3234cc1b923ba1944326864f1d4e3a7400583bf0d3208d414746998bc6003c0dc91dd226e065c02c86510d3240dc74081b5010e00c40c88e9b04ea258c7678eb9242a05ec8ec4963874a3b5c4b182bf1652) (ReplayFast.packedGroup 6 0x302870cf251e323c7c32e80e311f20302867c47308ea433c87084a10b4243ae1b3865d1995438623a84671ead433e2338f1e9e430d9c665887d0cba03040718f56879b002414d800f079a304e0d19228879b0f34004800f05360e84199831b21d63c821e6cc1300120a6c1328079001e016405586b10f4a1b0c1e6915120be3d247a3907b235a430e3418f40a0bf0a6c8ee8265001e1684290890918ab0d9c43e91ac9213130402c84cf240e3aca2d0cf231eba41ec1b389091ea10f3603c8059001202ac35787b50e9a477413285a1079a31522d0cc13240a00221e6c6b30f1e1dbc27e800923ba09942d083cc9827002414d800f18260dfc1d090eb24520c6c1998f2180f2016405586b10f4a1b0c8eb8eb69827304c23983a6982700248ee847504ca01e402c80ab0d5e1ed43a68c1318ab3c647a4907b244e3d02609c00923ba11d403c805901561acc3c7876f04ca417c41a8c1306ce331466585cd0b06330a609c4731e4520d68ee85a18cba332c28883670a563c821d3c1a3034a3d1a004c00f0c2e182c004829d073a0e841d9833b074e115c2d091eb053a0e6c90984610e8e43a48b88f508b43115c23c92310bdd0e9e0048265106a0e9c2d0839b053a003c1ce83b31e6e41ec0718f350182020c47585ab1e2d168614e800f073a0ecc2fd8f36874f20d4004829d001e0e74132864d08f248c429f83a71dbe3c442978e0b1c0a237416585dd1c0e170c1cd43a7874e0a74007839d06fe16847a482db0bb920d641a8009053a003c1ce83b308ce3cda41ac0b900120a740078835235a0e9a41ac00908ea0e6c05c829d001e0e741d98f07053a003c8d685a18d4611e4007829d07420c6c326853f0b42433a351c00f053a0e741d98ee48b4301e402c82650a5e382c70285cd087744ec05543a7834a43da004c009074e3d0c21d84570bf617c221dc009074e3d0c03c800f00b210ec7a38ee708d2066429084c101561ac48b887a51d721b0c91d443b80120e9c7a180e304ca01e40078059034a16842fd8f4901561abc3da86cb0e9a41ec7a0868301820a6478c85ab087a10ec00984f902cd1a0e041868311d517ee14f88348b4300241d384a188ce3d0a1d3c265001e185c30581a3074e115c250851f23d6148c83d9171067e430c19185a10cea0c8462d85d118a9168690486c11dde1ecc91e44a18942484c6098f5c8943115c8f543a7834601e402c83a701561ac43d286c323c20e9c23981a300f20164007826501561ab43d986d30a3e148c29084c10c2e182c8909171067e3ab419181c4874f0024132800f21c247ac1d38f111e1a3c4c32e80e3199623e4060836723e50e9e0d1807900b2002487091eb01561acc3c7876f04ca41ec88c83a706ce33143518cca874f41ec0d18079001e1684250918f05320e9a2d0cf551e46038c78744a183460994007865d0a2623e428885232396030414c8f1f0942101c2fd44a18a4609946be84a11e42168426b8e26a397057c32880e301b6485c7758191223f05ec34c5119834601e402c80ab0d5e1ed43a686f30d9609947ab911f2182038c1b381d104c610dc43e816904be022c0bb8271013a3a4a870c1a30012099403c805908ea02ac35687b30d2a119c7aa8f570cba332c1b38f1f04fe090c77e45858f6a1d32004c00908f2003c32685851eb3150428f4f0f81060a64060458588e600221fad119086d0f160b5800500c50026132807900b200242f783f51e8e3c240d2907b1e8247ac7a480ab0d5a1abc3d987b50d2a1d3478783c5002a446420385848bdf116c22c922287eb068c004826500f201648f580ab0d661e3c3b783f520f601e40d1805901561abc3da874d04ca17bc2078f5921c20d9c66591cb1eb54386359878f0ede1abc3da874d0346099403c90e1223d3d662038079034601641e280150b0b16141ff45efa0f61abc3da874d04ca01e42f78f5906ce332c1e691cb887a472a7acd07b0d661e3c3b786af0f6a1d340d1826500f2003c88f8f590cba14442958f2105320e9c0dc84370906389216bc05901561ab43d9869500ca001c39541b9810609ac16b80c08013099403c8059017202fc22b81b91e8e069483d84751e823d2405586ad0d5e1ecc3da86a10e9a3c3c004921d1e32489e2d5844908754876884826b1d1609c422580909e1f10f421b8f190896442474541b988ae099403c8059034611d405586af0d661ed43c7874d0ede41ec0dc905f1e1e43841b3843d1996472e32e8f50a1c33d6432e851108fe36ea7accf511e4610dc884844b1d213c3e02c826508ea115c03c81a30156417c359878f0ede3c3c0dc840f080e1ac43d286eb078a00547ac84c1080215ac1104f598346115c2898f58a0bf1abc3da86f30d96068c03c90c1223e098c82f4f0f8346115c1facf111e261974288852b1e1d06e683d86af0f6a1d3413285ef20be06e432e8e211afa0fd470d85c10b4a38920dcc1a308ae02fc05c826500f206e282fc6af0f6a1d3436581a308ae02cc05c826500f2430488f843706ce111c22581691e963a4c0bb8051013106e60dc8f51087a3c8a289c65d0a2517be35687b30d2a44621e6c4790c9a14fc1328f5d1dde447c29783cc8adf15ac2f785da84cb003c870856f04ca030c06680cf018a03447738ee31cfe0a7403f8eeb064b11a40604265a44e099482f8325054e))))) (q (q (q (ReplayFast.packedGroup 6 0x9b4138878d079b178c24f426381e60c3403c805905ae02ac35a87710f221acc3c7876f0d621e94361800904ca003c1e68f131e06478478684671e223a74289865d0a2202c4260852304c50f36079830d00f2016416b80ab0d5a1ecc38283c5001209942eb85ef01060f342d680bf0ad61e8441a8e210b8238943c685a504e20ffc015826c906b17342e38f2119891e861e2807900b202ac35687b30d2a3be428e80651e9610347ad45ef85ae0f1400482650ca2193479291a90b4219741df889f1dc1175e326864f1e3e17fc7ab85ad0ad645ec47545ad810602ac35687b30e0a10ec395831b03920c8c136827105710f3604183cd0789128e06e809688fb09b4138878c885f108c24f43cd84de0f3413543f580b202ac35887a50dd61ab43d9870521b248041c2899085af0b5c186c1a303323b9a16bc2d7061a0f14132807900b202ac35787b50d961bcc1fa8f0906ce21f40b58169002205dc12f827104ea09cc74191771de10fd635887a50dd611ac02c80a70ad617b42ec430d80120f1407982650ca2185c305864d1e1a3d0c0e881a306ce0c341398efd04960cdc1dd832319110b5e1e283f508d610bc78c81a305ae101c2f685dd0162127a1fac3c501e63c3478f8f4301060a94137826b03460f360e4827106190f1600483c505760f14079800923623cb21e2c0f300123cb4132807900b23ca40d185ad1e6202ac35786b10d661ad43da87a50f1e1dc436586f30e9a1b0c3b78791223a0f148ee90c71e290f162338f291e62068c132800f1e0a417c79783cd0a26197478a84c10a223a7429180b104c7098c2f185d7083a11f2131c467083a128a079c265001e185c30580f308ae117422c85ef21824854915907b22e23d04785914b067e3aec1b3832117fd03ce00480f3057611e4004864d0c9e03cc2ff826500f2003c02c83f5106a0f148ee8f1b034602ac35887a50d86098c2f28c55198e16841b389090a41098e07983c523ba01e402c826508f20024326864f0bfe0fd478d81a301561abc3da874d0de61b2c35687b30d2a057c13143c5906a003c3d080f307ea11e4004864d0c9e17fc132807900b20f147a48f091e36179481b80830ad61e34395827123690f16079807900b202ac35687b30e0a0fd423c80090c9a193c2ff8265078a17947128cc71e430e0c16043c5878a020c079807900b202ac35687b30d2a0fd47898ef900ca103c7ad4ef980f2016405586af0f6a1b2c132802f000a001c0188167061a3a4c0bb8271013d0f16079807900b202ac35887a50d861abc3da874d0de61b2c13283f520f620d400783c50a42478490491a9099e130489090d4906b0fd423c80090c9a193c07985ff04ca3be48ee8f1b034620d278dcf491e32179483d8f20906b01e402c80ab0d661e3c3b786af0f6a1d3437986cb0d5a1ecc34a91dd08f20024326864f01e617fc132815f08e6168441a82629df311cc1d3826501e611e4004864d0c9e17fc1fa907b017e02e403c80591df23d247a085e51c3a1e342d5827104d63c6277cc26501e611e4004864d0c9e17fc23980bf01720f14137826b039209c41868f1318aa3c42186c07900b202ac35887a50dd60994869830d043d0f1603c805901561abc3da874d0de61b2c35687b30d2a11e4004864d0c9e03cc2ff826502be168462a8263a1823c948fb8263078a331c240843698ab179432e8e2487eb11e4004864d0c9e03cc2ff826500f201647948f3118aa068c83d808303be3cac0558f050d621e943618f1b20be3cbc32e8ef907e9417e0078521099e13048e743f5834601e402c80ab0d6a1dc43c886b30f1e1dbc35787b50e9a1ab43d9869504ca197428885d7090e120c1fa4f1b8012020c0ef8f050346099403c8059017e11cc1378f2f039219743958ef99c42170471240f381e611d491540f381e6330e23a915081e7003c23a80f30f43068c0d083a722a63ae2079c5ad08ea01e402c80f31e1244ac78c81d1240217842ec80b70162178c3c6827104ea09cc745916f1df103ce2df826500f2016405586af0f6a1b2c3d08367198a332c0b580f501e615f4661854b0c5615c474487808f4316b423a912b05ae15f4203840b07fe0f3c78d45ad8b7e0024132807900b23ca40d1907b08ea44ac79591511e2a477c78281d1198a332c90080ab0b5a330c357862b0f6a15c4365878102d61edc07a80f30f4140de2f288ea85af01e402c80ab0d621e9437586af0f6a1b2c35687b30e0a1a541328f031e320b5c032856b000a001c2ec816b043e178c1c082c09e433d042d58e1c878b099403c8059078931568ef8f31198a332c609c5c3198d02660bb809891d7389470e85cd1c2d0f3679490eb1e610026132800f0012477414d83cd08ae304c81b857f18aa3d242308ebd01c6030447c85d111d531569098265001e31542d04ebda2d23d32609c45708ba116490743cd80120a6c0078c13079a002414d91dd04ca01e40af800f00b21944790839d07420e8c18d833320be15fc1cd90c301561ac43d286c31d7a038c87480c100fe23ac0c885ab100e3ba40bd8e8ca187003c78f8ee11d66038c07780c1238601fc0bd8e84a0bf01e402c80ab0d621e9436184671d7b01648eb8ebc9e430f34004829b23ba099403c800f00b2433c2bf80ab0d621e9436190c320be3c8487050c39e863d2407190e92186) (ReplayFast.packedGroup 6 0x5d4014838f22c217621c7c475001e099429084c1026a0b1404090db055205d48cd82a501ce01642b59141014e01ec0e886ef24021dc436382c91d760b3e19081388593185c305833f026a002404d86510c9a10cc2504265826a11d416282a923360a9402c82651e06486c788807b120e44a2132c13508ea0b1404090db001e0aa40ba919b054a00a48a082cf05920992167c60b0c2a20f2164c1d100f601642b59201014e117c3778ebf0ee20c848a342c58012003c7658ed31d8e033c1628521099e3aac0d3882c858b00248958ec903a2026c03e8ecb019e01640798ed9170648041fa85d90bc61e3412e84df199509964168eba826b002404d84a3026a3d2413285ab071d099609a826505323c6209ac4a3001e0b2409a91dd053610f48b485d6826b41ec25182c90012026c00780590c2e182c167808121b643ec0ba843d067e05dc07380f905320b1429084c10bde17ec2d58f0b1d763a8c1908033026a1b043d986b9021d17ee86d8f1d1d66069c2f845ef80b23b047928f13034e0c8487885ac858b0a64040800f02ea039c86d80090136016407985ef0be2463c9118f0b1d76074432e8321181604c412e86c5160a1e3c16286ed18fe170411245f18102003c0ba80e721b6002404d805900fa11842d58f031d660c8409886c50f1e1acc05580cd1dc117be00480f30102003c0ba80e721b601647928f5d0b5a01ec90986c50f1e1acc2f780aa859f003c2eb8083053209ac16780c08bdf0334777443d8ca210f22ebc00910c90b2611d82c88b433acc8e18ee0859300242d085d701e602fc05c84a3001e17bc86d8175004e039c137907b0592119c00a45ef88ce3b522ebc0bf0172002404d800f08d245d42378ed51e9a05d42d5802704de3c7a2d0c23b001211cc07984a301a202fc05c800f0b42436c0ba802701ce09bc83d82c988ae002404d8059059201ec05586b10f4a1b0c2d685ab1e16144475d45ad80b23b042888f128593115c05f80b900b20b247818eb300fa0c84055913d231516860688457017e02e4004809b00b23b6c83d914d1da609fc884826b00fa3b1473e8271015600d422591650121160e0d38ec11d7615fe2d58eb28a230c84098443d810243ec0ba80f9087a0302251c47523d510f606d8194875b11ac2fd42658012003c7678f1901020992164c009001e3b4c78e8265a2b205d2079c1a703563afc86d8ed88013002406680cf1dc603cc00480cd0d4503ce00480cf019a3b8c11d8511001e099400480cf018a0344079843d019a030c2518e8b1e9201fc8ae8f410b56119c06082c305920b1c5a78e1d1a4e0eb439d873d0f3a40d2251c00f0012030c132851106ce21f406880f3019e031421e84670182185c30584a28a230024067915500120314066921889470b1c5be81d6887b3cb47a18f57242e0d9c8758cc51eaa16ac7a6846f1d7903ce079846b0bf60024154c0cf22a903ce004801581a2033c79682511e6d002600480f3002a0aea0b4c05921bd005600a80f308ae48aa079c01500120994328864d02d203cc16b82a906ce331466585d1077e3bbc1e5c3a519110aa600a85f101e703cc1e582a9235d0f2e0798169002a02a422b800f00b210f41e58f091e8e148426784c11d7203bc69f86c10d8a1ecc3c786950dda018405380370ad6144221ec00904ca003c32886170c16193421e84a28a27075c282d171067d128e282826502d20d9c25180090ca2193428981d707760d7c4c5451386ce099430b860b066e0d2464483a51dd914160b4836704ca332c00a8505197e13f4326853c81e705a400a845701e6099400786170c163d0c8a883671e1a41ec7a6845f24061d1c190833f17fd128e00a845722a20024794801504ca003c32886170c16193488e845f1e5e10f68b883bf067e075e19181d682d300540048265001e194430b860b0c9a05a490982d7061a1184753808303be488c1df831f20f645c419f8f41078b0e940eb430d8ca2185c305864d1e923c9404181df077e3bbc1d281d7133a0d3c19b42d7a24a3cc20b4c01500ca3c648c7845f22963c8a032c457225500560048015057600540049112802b0f14079800904ca01e40078059061a01948ee80ab0d5e1ed436586f30e9a0b5c28981691e863d2483d8f410d0616ac21e8013002a059c130817704e209d474580dd013905a6867830d00f20d9c43e816b02d215fc00880eb01de05dc12f827104ea09cc8b484a321aa43ac8b885a089473aa47498f0100a6128a2bfcccb198a193432785ff18263d5a289c2d701e60c3403c805900ca477405586b30f1e1dbc35887a50d86099478c8f1f219e144c20e85830805144e79282650982242428985a089430c8c1df81d685af03cc186807900b20f1403280ab0d5e1ed437986cb055212842bf82d71e8515fe15480f304ca01e41b3887d02d605a400880eb02ee097c138827504e646bc7528e8f1dfa454402980b3012d128615491dd1e3e0b5e235857e80cb03cc186826500f2016416b80ab0d5a1abc35887b30f6a1e9434a86cb0e9a1bac03284a11e863c247a4907b1e82029c21e856b078e144628e8f3e89430c3403c826506ce05ac002826380b20182032c0f3061a01e402c80ab0d5a1ecc34a83c50012003c1318f4309423c2478c8e9d0162144428e8f3f006e3d140324511810615ac395841d0392)) (q (ReplayFast.packedGroup 6 0x22623b8f588023004405a80bb015e02f40cb80891da63b1c03e805d0da2219476d827f221209ac2308ec51cfa09c401d8091005e031c76140918012397c227844b1da23b5421282d1093d02260488089001239bc1278f34811305ac32886170c16099419f808904fe44240c8825300f200247328e5d1cee39847318e5900ba0c84230803b02f6031c52b91670862293a044c6170c16099419f816b011109960b58011036a094c0dcc0090ca239dc82e8e751cc243ac7339109032205c688f8e58821b13a4875810c82d71b4400841659d223bb47aa817b0896298a079c64d0a7e002482e8e751ce239842978cbe80bf301c02f8bfe81230024007408984a60024733836702e100468e08009001e01e4048801101060a641358271221209fc0d180f304a600240448e6e81e7038c23380c08113002473b84611cca0174044409781c60c92048c01108ea0a640dc85dc811300247388e631cb200ec22580cb005f479c0484011802200bc43281a303420e9c8b88eb8805f00bc767912301e500be89183a6802344dc0048011094621940b5800f0c2e182c19f8367005e3c2c75d8f5300ba074407783211816301c32e85cd1ea2089423985210dde13043b886c7027100be1b386170c160cfc0b880df005e139c662838f0b560c84789402f86ce21844318bff180e10cc274838f0b5610d40778f131eba11cc0e885210982448409c86c50d861e3c3d2867f0dee1b3400b825f02ca00bc044827102ee025c74941d5948a0e1452f41718012399472e92251ced05ae25188650c2e182c008833f0012399c78c8f031d663c9402e80ef064205ac2398521098204e4362878f0dda091477981cb043d05ae7918e9b0cba316a02fc43117f9004600884a300be2192086cf5d0c9a043209ac2c70181043629f810d1ead017e129805e821b0d9c8758cbf0a5e3bba02fc0091cda39bc73b83670b5633148b8905c802b002473080d51ce100460048e67049e3c5a007c2531cd9002e12f801103a205ac78584e91e210026007805f002a0434153839d07420e8c18d83330012002c8be813508de10f2005c009021a002c02f400980be043400782a707420cb41ce86510c9a0f0c0b8805f021a003c15383a106660c6c1ce83a323ba10f4004813508ee0e6a0b8c05f021a003c15383a10666477400a913923c6175a086c10d00be05c415d41758f1e1afa004c0150012026c8c985ab232d05c602f810d222504d6040800f02ea039c87d817721b6005409a91c303523bb209acead033e3afa005c1d50015005683d805f0012026c007813523ba0a9c1ce83a107460c6c1998265002a43940b8808121f605d4154817701ce0eb42d085ab0735099602f8135001e0a9c1d0832d073a1944326826507860204007817501ce43ec0bb805f23420a9c1d0833306360e741d191dd00b210f42d080b308ae01ec88080ab1d3200cc340426580be04d400782a707420cb40048ecc826b017c30b860b026a05c486d82a923aa47e41d9833a82e303340048ec2826b043402f82bb026a115c915805e826b017c09a8bf10102003c0ba80e7004e43ec0bb90db00be01641ce83a104de0e8c18d85a100f602ac35686b10f661e9436986c3037e04c47564135821a017c1bf80091d963b4c763813508c248ca09ac0091da601f402f800f00b202ac86486b10bae3b243d282ab0dd60da41d0410d80be002400786170c160a741ce83a10766043419d405f8012003c02f8ecf010205d4014813508863d0209ac00900be05c47678135055246f404d807d04ca3c248ee8f190b563d2416492210352478c7a342c988ae4542132c00900be05c4132819b1dcd099609a805f001205c47678081001e05d407c8ea10552456c34a87b30d821ab403e80e700b202ac099845708be13042908f4680bf41ec004809b04ca0b248ee85d721b6160c13282c923ba175c040800f02ea03e409a82a921b6002404d82c500b2017c328864d061a43047518f1d006601ec34080ab0ba20efc18f83a502ae26aa186c265059247742eb8081001e05d407c81350552436c004809b058a016402f86510c9a01f418680ab08c210cc1df8eef02ae0e944ce430d8012026c8ee80590d5a1ecc34a830d0b56434474f430d8d5a1ecc34a805921a23aa2164c265026a11f486d82c9026a099423e82a921b64844132813508fa436c30b860b067e002404d84a104b20c8c16b846108660c32191d1c700fa0204007817501ce0aa486d805901561ab435887b30f4a1a5436185ad0a220c8c90d8060864701f402c80ab0d621e9437586ad0f661c1435082710012026c15e90d30b820c8c39582230862001c0e5832101223abc1428e7a8a23016475a85111e091286040800f02ea039c86d85f10bdd11f6004800f1db6175c7658ed31d8e01f4230847d034e03cc8b88eaa88fb033c04180090136016405586ad0d621ecc3d286950dd6128475583210876087c2e081c908f912860678009094203dc8ad8e968943020c004805904860184762802f006e076401683cf1da10fd61d281be871f15fc76042c59e563c542d58f3084cb11d48a88475026a0b1486d82650593069c0ce8eac84cb04d423a82c50102436c00782a902ea466c15280e700b2099429084c1071e3c0c7588f0b00f604cc362878f0d660b24055438f88ea003c09a82c50102) (q (ReplayFast.packedGroup 6 0x441df8089034601e4004800b1cde3c2c7958f531dd201741d280d3021a020c0a88f51014e054c28f80990db21e3c359870b0156352c33c415388ae05c2053cf2b1dd2034c03c86511d1a0644053817b017e2a14540851f0ba2148c87f41519dd23d4c0d18079242619740558d2d192e1ab40b087b30da6070c2968f4e821b3cac77483a5001239bc7a9864d0ca20efc32782ad1e3a0aa41b3807f01b2324464b83690182170c23485ff1925002e326865100220efc044800b021a04e40a881531dca00248bf416589ce075a0a9c083034601e400483a501a6054c7898e650cea11cc28f80990db21e3c35980ab00b645c4758415381a60e9404181a300f201740a9846101561ab43d986d302ca05c404c851e82e3017404180bf04d609c48694165834601e4069805d08c20e9400481650a42130489091711cb905960418009017e11a413582710e19054e02e80d3074a020c0d18079001239dc0a9851f0a42130404c86d70f4a1b0c8f780ef059d026629180d9008a02640e1415380ba020c05f917504d609c4866415189fa19440c880a7017e147c29085230982054476f8eef063e39fc06484a282a3068c03c83a501a60544741817b0ff208ba0a8c1a300f20174117817b1d26118489084eb1cf504e6326865100220efc044813902a605940a88f1301223c420b2c32d1dd9054606c80450c9a19441df86170c160e940b884e702ca0f146938d2d067e170c2e681511a5234942c8807282e3034c02e81a300f23d7490984e9015605941e286b106361e943758249043e072c7804153801239dc730905d1cea0e9432e8d2c8273193432883bf032204e40b88651032204e432683bf0c2e182c7778eed09d21a640b281d71cf20cfc023815301ee0d0c0954171874a05c40488e9102f6139c53c41719eba3a4c274817b14f104e60048e771cc205c473a410d8c9a19441df81a3001239a47828ee305ae3cc402e80911e5e04342398521098208848b88eb523f603bc42081388443020c0e481cb04da0a1477a416b80ba0882086ce87018e029c05f8521098244848b88eb4814f020c328864f221609aa048c6170c1613a432e816503ae0cfc0a889ec801719343288011077e022415682c500160244053807f01b211cc06040a7802202243268651077e0b140c880a706ce193c14984e70645029e7818ee11d0a01741d2817b061a13bc53c4091801239dc7338e610b560d9c906400b802202243268651077e029c048810d001605aa086c2c9012209940868f10858b0b148ef896281130224152808304d609c400881a300f20e9c7858f2b1dd201741d280d300ca434a1d3c01101120a948ce864f0ca2020c152826b04de076414b8271034601e40048065074e11dc06080d9079639a21d3c64d0ca20efc0d18079074e0f2c06c847501810f2e0048e651cc21adc02e921e874f00243268e691dc63cbc06c84e9018211ac29f8f2d0a5e348465f83831c1502262e4808882d70cb478840a78c9a194400883bf1e06002c0b540898022022478e83671e16017479585bf0346194432683bf1dd20e940698c9706d213f423b851f0a46150423c81c50dae1b643d2878f0dd61c2c05386790c5641f21b4cc89192e19347a885010a7a322a154cf1d1e5619443278edc81130044328864d077e02247818f051dbe097e1b38368811319343288011077e022423580790c9e01740058521098210d41b381d10552128421e83cb08fa128c1d382b11dca097c37a87a50dd6087c1c28b1904920a3a23ec6170c1610cc23e44a3a24245c475644a1801239841b4c3a519220da464442a980220224005864d0ca20efc235851f0a460aa406e807f0012193c7348045215e3c9a23ecc9122e20cfc441443588d6147c291864d0ca20efc78a8ee1074a034c21e8435074d10f630b860b0a2510d60d180790c2e182c0b081c30db21e3c35980ab0866141438f42a980ba068c03c86510c9e0a4c0c8830d06ce07441548323086a39fc13a80c91626097c2199104886b0d9c19183cb874a0e9e648836988623212154c367001239a47718e8702f6286413b82a91de90c360d180791e2a3a14770817b01920e94117c1c3150229e436c843321e9002e02e864d0ca200441df81a300f20244164822f06ce0da418684e91dda0e940698c91086602ac35787b50d961bcc00582731dfe092479d43699e5e0cb6274830d84aa0592117c045010e03843268651077e11e430b860b1e2a3b8411783c502ca0cfc0a8841f00e50b26328864f052606441648367061a0c8c2748eed1dae3a42191cc89161a0e9413a8e7e861b3b8c7438f2f02f613a453242c99e2a3a147708f2302f60e942748a78812300247338e691cc241741b383ca81130244781836700223c14328864d077e3b7c1d28c8909d2022478842a984923c9a0b2c6510c2e182c32683370776075a048c0110122194432683bf02ca0224132c05d034601e40b5836703a2099435787b50de6097c138819684cb09947968eeb1eaa034c8fe426588b202ac06b914e832f011406c913282d7193429f8f151dc23c8c78f83a509d214bc69041658c9a194400883bf03220224328864f0526193429f816b06ce05942748a65195a32fc6448b0d011606f473f416b8c9a14fc78a8e851dc23c8c78f844b074a14bc68340918012399c1b3864d01e6) (ReplayFast.packedGroup 6 0xffa373c45b09d51b960269132829f053c09545fda25a440a2fbc5fd0bee1962363c0c50d8d0a2e06d804f051644ca370c29d036e025a36cc1b70d951b4607b814a8d9f15ac1ff46cd91ce1b52351c4770d451b2e15590648d9311cc1fe46c78062098a362c2e506d51b0e229808e8d83119c1fe46bf85fe1c4439a83a88d7b14d40e045f988ce12722f9c5f90be6196235cc0b1015e0e7235ac02b07e51ace27591028d6305d418646afa30e018a356c3390e1d1a8e15585de8d430f242ae469983660a4607b8144851b0a4432b828c8d0f457c13046838ea21222340c08d0d4a19fe8c3826280c306640bc803300c119ee1e783f28cf3013404f467781ba127a33ac4fb021d19ce25183aa87a70f541e9861e8c13069427542a984c61fc415445fb8e321c3a2f7c0c9007609e42f7433d828e18f419b4335866a184419e438d8e5a0e32007c05d001d17c60d290f880cf016403345ef80ee45122ebc05d0e5510ee02e843a8b9318a48d245bf81a247422d6c07723b116860cd8d3e8b23066c74a406380b2018a10fc05d043d098603d826082cf01e40b3408d80ee023221cc07d0871089602e822484470174111413380b604ca09bc05b026d10de03e8436811f01dc04745838f5a1e8a2bfc7ad0f0515be3d6871a8a271eb43bc45118f6e1bf216bc7a505ad14163d2876489f71e9435e431f8f660c7a275c7b321190b263d982c889571ecc3a544a38e7a1cea250c73d0e5111f639e871688d71cf438144438ee61da221ec79b0f1510d63cd878488671e6c3a443cb8f361dea19cc7bb06710f163dd877e87831cc43ad43b98e621d121d6c7710f210e9e3b886e486471e3c191438f8f1e1d9a1b4c78f0db10b3e3da82ce86cf1ed43a0433f8f6a1b8219cc79f0c110cb63b584fa86471d7c255431f8eba12aa00bc687002d0c3633f801685af19ec00b42cf8cee005a164c673002d0186066805900c10b161b381a307190ab602e90d8855303bc02d90d68537220c488428597e243ca13fc6350c95027e03f809e84df0214221426d810609ba134c08304d109ae041826a84cf020c133409d80fe02720b7c08102dd05b6040816c82e702040b9400980124602132c14f23e1097e1eb9066849f002473a4249801239ca11ec0091cdd08e60048e68846f0024732422f80123982110c0091cb9077e0048e5883af002472f41b9801239b2030d1db00c1019e29a840f00cd05c613e871502cb1e6c3804153809a44520a8c375051d04e606983a5057104c68a186f2821b011406c9114814f46fc367409b8ee21cba04cc3c10caa0ee2048c5c71c2900463d986c8801702440058f34801f436412e910680170244799800b001e024400a807d02be185c30590db0672026c32686510776075c219801123ba08cc04c8f271dca069c02d80d3074a44bc869409980fa436c7568eb5014e0e9404c40118016057c30b860b21b6024419c809b0c9a003c32883bb002103ce03b80c904f200ec04640918016003c04880091cde08f478582491df6072c7a090db1d76016c190821f0dce1ecc38286170c160cfc795815f0136194432683bf1dd2034c1d28bf90572097413891c71e39024612a80908157005c8b686ee814f436c7568eb51d5e067406983a521a609c413991c71d65024603e815f0136436c04080090ca2185c305864d1cda39a472e805b034e0efc35b8e6101220e948e381df04e20cfc8698433078902668ee889d19860e3a048c07d21b6002473486b71cba398402d81a7074a024472d80e9013206c473a845f01561ab435887b30f4a1b4c36181c5026204cc18d84ff03ad026600490db1cba016c03e90fb02ee06fc36b86d90f4a1e3c36186b3026602ac260845708be148473a40918012399c73486510c9e46ec07c8e59052642d413a8b210362137c73a400f8012003c11b82391cd500560048e6a801f002400a800e802300440eb40158016436c30b860b067e005412786510c9a0ef400590db0c2e182c19f8f3503ae436c0af809b002310c475b801106423c1a008c011181d00be02d805d1d6100560af809b21b602040048e651cde398472e805d00fa067419080151cee11842d58e67238e09fc884829904de09c47318e59004e031c01d802f216a10c40d88c5b0cba39d200ac07d00ba002414f83ad1ce2005422c80ab0d621e943758091044a07240e8826f1ccd024614f856e8017002400580911cbe08f476640918122468c00540918c9a194404883bf0016477404c8f2b1dd23c741d28367192e32441b491e31ea6170c2e68c930b26323a04cc00b0122193432883bf048247740048e671cd2097c730409180160024053800b00120264048800b047247740048e771cce16ac1b389628123002c14d809108ee47a2048c00b00120244053c2391cd9024600580090122026611c8e6e8123002c04882390371024600591dd075a08e40048e6706ce03ca044c1b522e1002e0058ecd0012095472f405f80964162005c00b00124442008c05f0706310a005c0890022068c03c86510c2e182c32683bf001602d405d80911e163cac7a98ee900ba0e9406981511ea206d419f8ebb12220c845fc8c2106ce17442e18f1d0f560afa048c00b002202440da86170c160cfc3268651077e0592048c64d0ca200441df8089001204e47348f3101223cba005c64d0ca2)))) (q (q (ReplayFast.packedGroup 6 0xe438d44ed895213b22d6c0310b593d6e0d8816c9e1700e47854ecf8cda3b3a1abc37306ad3d661c29092992703746494f5780f201f48a4417382e600a487d80bd088a06bc0054f558362041a746c3791d193d4e333827e854306c40b742678542099a7a8c4ef09ea22da7a7cf4b10fd3d3605f84449e9701e403d87489e8f00ac222447788ee0a940604f4583da09f27a1c71d0c893d0674184b89e7f144c2af4f3b8c3a0cea79bc0dd013908960e882249cb7396c7e64f358c62189c3168e4e9e6320b42af85471ba13cbe7968d930b82365a796c5c70b86363a795c63d246d1a0601886809e53132485946cb81b21b2a793c1b10f593c9630f83d31e47155c01646938c461a4a790c3cf0d813c7e33685fe88eb15f423a4681818a1a02083c10721693ba607f91948bb70df43358ee88bb3176405f85da8ff3151441685c70ff10cfe19f86e88ecf0f9c3b384889e3b012c21380729d5718942a28eab0c893c6e76f86449e33199c29e4f1383063c4a349c6930cbd05ae374816a992f066c069889c8df3473437c8c969e2f042425f4f1589c2059a789c27901193c4615983ae8cff19fc36b4f0b83063c2a786c07b03a20b3a785c0c7011d3b6e01c80c71db53c2630c84bc9e0b258c2f34f038f5e1922246c68909193c060e5821e9dff09748194efd8b8e15c277dc5c7070a304a77cd19904713bd632a853c9de719bc29e4ef183a2175a739ce730ac1330e31e8cc2855300c41544eef8f722faa776c2bd0e0f0cfc3834eeb84f21e32774c5b90cb13b9e8c190829dcb09dc7b44ee386161962770c7a90e22420a76fc3390f4d3b7638883049db7060c4754ed98c46197a76bc1cb0bad3b561c190a69da71c4417f4ed18a8a157273cce790c9123ae475808e9d9f0dd416a83c29d9b16ec32c46bf85c61afa765c79b10593b2631585c720f93b1e1c290931d8b0ea4761c4a30f85068e0d081a3211d2abe55784d715893b060e5816a8d5f1abc3aa4045808a03640394ebf803e0094015874fa07212f23a1c459088e10dc1f387430e9d3af683583fe88eb11d41ff4ebb816602c42f04eb987a2111275bc0c922ad3a060d58e809d6b016c0d485d29d6703ec00e82f102553ac60c487ac9d5f1d6c32443df87be187a756c0f921690f7e23883df08893aae3d4904b0ab93aa631286429d4f12b4752c63d0c3d3a8e33790729d4312fc25783f29d3f18dc74ec3510c953a6e2a3855c9d3318f42694e9787ca1572372c65703221b940c74e9585e6045c18b4e938b82152c2d74e919fea3ff42d590049d1f144c3cb479b8f361df2746c07f010616ec10a82949d17081c1464e87840e0c62742c4810bcd3a0e307864a9cff399c73b8807900e13c43ff4e7d80e2056a73dd0410cc139e63d48711014539de27c84f3117139d625391789ce70f2c38a4e7180fe02040c947d789ea1f5a737c389208921d63d4871118f105fe12e808310ea39bc0bd817f1f3d39be43a807f01063dec0bc8f809cdb02dc05a80850742002a735c25d0b6139a62a3825d086216d2733c3771a9515de2bb861e9ccb206427988f29cc705847e14e5d86f23972730c68f0bcd22a621e872490eb01fc04180811efa3eec0c18f9c90cf22a443a838310cd22a61c083891151397e2a3855e9cbb081c14a46918c521a4272dcfa902fe3e62348c3290c8e1a443d84e5986ee06426a5c07f010206422c1c5830f7d1ede1ba87b69a7f0fb437b4cc3827e12b425c84d308e61baa0f1c64d03c307840f1861e992f01ec2e94c938ada0df488a46eb879e1baa62ac1cb03e50a0606d82812265304e3158660880711d42014c0b88ce127a5fcd03910f92e0e02480728f731ee43d34b7d8a8e413a52fc5611433413432243db896613341ed861e933b1d042d849918bd2258e34787ae92231d6c81d46878b561a1a484c0310896023a483c3cf097123ae33a86a491c7010408748c581060a8c060489f820a42d244ec05b2459220e02b802c90fb155431d861e82630ae409891cc90cb0734139826090c706b407f814a8f4b11b43d2486185de0dec1894737835e0a8c1cb43478c6e0d1c32542dd85ba1cda420c25d0b86404241ec389215520d61e186e18dc21502416c5450abd1fe62b987bb878a1dd23dbc2cd07851ed6103831086af048c1ab83128f6719a432c47ad81f205b23d5c5c30cc11e961eb83fe8f47150429e83c30dc20ef23d0c6650cb11e7e28887948f3711f417f44ed8a0e13b23c8c79111890dbe1c1836e8f2313c4471478f842a0c5a3c5c4ad09791e161f684be8a7319bc29c47838cd6196224ac66b092a15023bfc2e3070a0ca23bdc4ad09751de61b986588ee70bbc18a477186e60c4a3b7c72305ba028a2d9c5c30b651dae31e813f09a51da633682db07851d9e1b387528ecb1ea4323475f824a12f23aec5530aa200b23add1ab07551d36093831684f70acc13d474b841e0c423a4c2e506e11d1e0ec82688e8b01f403d87308e831c743c4473d859a0eea39dc71d0c8d1cc62a385b48e5f0a8c8dc472b80fa1184275472981ba1c7e02891148e37060c0464717835a03fc0b646cd811a1b340e046c9879e133c364468784e60734343470d80a244ca382c29d05bd1c0e1ed83d90c3d1c061bd83108dfb119c1ff46f7895a12e2162c72d05891bce17783108ddf11cc20246eb8832) (ReplayFast.packedGroup 6 0x347e68084d91a3d39f609f834f1cf948a623c8540a44f44c425f5225927e136449e52238c3a12e290fc86302ad39ce73982fea43b13c46ae4b2f965613c45974d779ab213c46bb521b975613c45d352198a8e3a5a90bcde1242b13c47124c7f8c4618a463f4ed383da3b4a5eccbdb09e22f0a5e0cbc109e22f62909c2790d0148465ef84f1178d483e06e870ca41b199c74f49eb93d613c44e7439f816202bc1cf4ddb9c3e13c46ed5209844e0cea903c3cf080148162a385aea4070d543b452018cde16f43bc51fd89fa3d628fdc629143147e68eb8310a3ef0e141d451f38b86264484d51f187c23aaa37ec5c10ae10f6e30f83db0af21bf28f7c2b322bd47ae0598520a3d3135c4eb51c789de471a8f3d1330321180e301855ea3c718e430f8f238aaa3c8a8f0d1410059477e7dd91648f73188c3dc4f039e06157a879c66d21e51cee284873b0f7d476e15990350a660eba8ecc3e1097d05c61718170a3af07f4106802ca3ab0d7c3b444b38966155489451b7896621f26e6c4f11b9941368db84889e070f2c78147658c521d9273dc643209a397a3c9ce7b0f2543c61c285c321e147462788da09d8b0acc76251cf8a0e3d628dcc1ed237147360af818ea3971ddc72f51c789ea2cea8e2c5010a06379a8e1cf59210e43820b8c1ed02e14706280850313a53f367e691bf8a8e16c239cc2b3206a1ce41d451bd9d1e17aa8ddc2dd060146e61718ecaa36b134c239851ea32f189c8cb47398d1e1ce28d8c1030291440e2e191589e87440c7a1419380a2064a8d7c5c3210946b63158d66a3530acc2f443c5878a1e4a76bc19f1dad1bd632983c285af073416b86f5239946961af815ca347170c2f3499d933a19120b8c17105fd3b7e312854b1dbe3aa28cec5cd0b61466e1718629064d465e2a585c121fd465631186290c4a31d28c9c55303fe15a2237c46f1d71463e26d8954a317135c5d451818a9617042d8517d8c52189c5ba4bd1824e12fa5e4cbc917be13fc5e84bc98a0614045e44bbba2fa2eea349c5c30d2545fe8998194a2fb13d42778bb8a2f7135c26d89aea2ef26cc26c89d4a2eb154c0f2517189ea13bc61b516f85660ea28b6c4f11c0d459e4f184f1138945962e18ed89e0b3c1484d509d823a0652303c4a70c0e42728b0c5b70f41457e76286609cc31ebc2408e60a2bb154c2a78ebca2b7141c76c515993222faa8aac5c70bcd440e5f587a72082137c881515384e617a28a8c5070cbd427684e84bca29f04743c24b4b96962cf62788b3ca29b313c2788c38a29707b43118ed2a09f0f441374ed397d61e6e82787a90c0a3b4a301c6030f35381670284f509de36d2702ce0509e237028a3c11d097d44168829146a29313d46ac510589ee44128a3cdc109f22b228a2c4d709b635a28a1c4f509de36c2704c3850a112f165ee84f11789371670484f109de3712704ce0909ea36e28a0c63b0aae187a5ddcbbb09e22f4a6e3cdc709de13d46dd50a585c6429289ecc5d09de314289dc4f51885371e6e384f11c15341e89d8d0709e2348289dc4ef09ea3412700cdbd09e2380289cd039097144de25c913187c22862897d04d0c85437e02a83f29e873d0c86f512b8212420a894c6390c3d449608484bca127424c55484f51599424e27c84f71b893b5e0698ed68a630e1489285310a4a0eac7619092a24b0e1481d90ab0f4e14a48209092a23b447427a84f71541448e88f8d0709f229ea88fc4f509ee29d288ecdbd09f22b1288cd1191b8e13e4567511989ea13dc55551139c5a13d46e75111a2222eec27c8a3aa22313d427b8a36947b2ef427c8a3ca1cf173486f90e718251a3634686448d7f0e1435f4a1994323a6a885d0df21ce440a876d0ed22d1441e1718c38a20b13bc55e51038b9a18ac32f476585c63a243b251018a06197a87fc4d90c8e1ebc21a85708d5b18cc35650f98a8a189482750f785c618cc19c50f58a9617342b850f385b60eea878cec52109434631d833a97e707b45f9903a974b43445d250eba2622bca874c6250c8943960f690e185c60bfa86fc54b0b9a16ba86cc04f2229435e231878ca1ab0abc14750d18b9a2e7a867c0dd222943362e6866088e3119423885fe8ce719cc3e150c984160a3a5f9c2e317e5431e0de89ee9e5b0dd47964a8f82c22a3a861c9ef09b626d2860c1bd12651cee311873aa1730d2419a47b386ea1eca6f7c4db09b237ba859c381122142be0de90ab870a24427a6c02700523d341364f47817602f47a350a1835e0e72847c027216942363338658a10b18bc1c286609e37152c3128f1aa0fb0e0c5f587610d8941ce05190a117d53d1e7a3826ca0cf417c7ddcfbb0f7d1ab617186ad2105419684386609e87188c7a18788a0bf18ac2e3865e9b23170c2e68d909dbb3b743d44ded8a0e37b282ec5cd21714166335853e85a70b4c14b50378e92421463c47b98f72191a796c2cd052d36567968d94a023170c85c4ee19dc240ea7e6c43d0f8219827e1c2170ad13eee38e8bea9f53171c6094f9f8c46413a7cec7410b653e6603881569f03170c7374f7b871246cc7b4d1c50cc12fb65f685cd17e920f6317883c8d9b031c366406781a2019a789c0d31e253bf63158efc8e870f1c3a14eb780ee3ada7aec0cd038105a606781688d9701fc3654f0d80ba3c3262ac03518a91b0e06586c28e37)) (q (ReplayFast.packedGroup 6 0x4612395c66f25be04b42a092dd023a0d7c29e846925c602640db8e7f1e4e1b6421f805b0a42130409980ef1f8a1cac7e552e388d21094970c2db093d4b7e02f8540a5bb0d7c0ac52db87721aaa96cca99151a140454552c58cce150235ec0d50d7949d607f92749e1b26ac4fb81bd126d0cae02d805d065505ae786816aa3ab011412b41518b720542887c0f702913a3e09f815a8f37048c18c46038f361804301479b8f361912566c37723a9122e22c848a9593015c10d4ac582121dea39dc4d70e7529ee09388608edb18942e6865e8b07160c331450f8a1e059c887876c9477171c7374a2389020f942f38e8f0ab91e5e666838918b916de53d8797258a16dc56685a31596194c32b8ac714460b342f1859d0b79288e1b083bb06fe3ea43e08a3b0b3a2b122dbd2c5158e1e5c2db8acb1592288c54f52cba08a4a948ac4a2397d61ea43d787870d1e3a4c22491548b6f16e42db8a23158a2b242e692cb25af1ea45f552c58b264b1296ad2a50f554b2e3c392d5237d4b165658595159a188c2c68ac517d61ea43d787870d1e2b2454f92a98b86286490284470bcd4a961bf92a4a3cb0e5404c4f1586fe087419b4ed989024552769c373258928ee2a28809886a3bf23cbca7b0f2e1ea43d787a720961a3c82088090b2a0d843348ac70b3a2b142d18acb0b8e3ea441685e906fe0abc1dd837525ad20265338ed3158a2b3440490450b3228ec56548099da62b142cc8acb101228ee2e3858d158d202653d8ed3158a1e5c3d48711071229449548a3b18f2166456582e5159a41cc1c587a720821ebc347880b10123b6478a85e72586456278ac7210bce456422d82b504e647941b8910f01d63c52954c373041e4b12769ca7b159a188c3cb87a720821ebc34792cb15964aa45118ed314760d5496c86610bd20dfc1578098a5b34b2c56585c315914aa653d92cb15961e5c3d78375059a4aa456452d386920262954c5c325514b3e0d592c2a5971e5c3d4904b0b4a164c5468ac70a8a3a5c54f4797a5962b2c5f58acd0b2a16745638ac50a8a171c96782af0bd21e5c2bf8efca59f2fac5668595158e167456285450cd20d8496792d725a6157c1b9877d14ce28ec23e8c78a5af288c0f68a3b06e60f0a965c5a325954b5612e8a66a5a716541b08669158e0eec1bf92d10b462b2a968cfa90eee20b2967c2cd06ea2fac5668361259b19a41e152cb97d62b32964c34b01314b1e1a0909ea58b0d0437952c381ae116c86952a98a8e0f2c21e92a90abd49de2e19277077e0abc8ac52c186ea0b5433683be8bf718bc2fd52bf89d23ef295ec4cd09920782943c03301d605e40668167250e018a192c0e1036e0c9295dc4170d910aa606282a8a57304ac3bd52b7870a3bba843d08701454ad61c092b385ca0db2958c35f02b5258e4b18644a55f0b9419c52ad8e220b943038338a5570bac1c08326a55346fc0f38259051d4a9e88a8296a54b0abc1dd4f098b763c242b452a383c209b2055c1cb01563c023fcc62b0ff13c4e01c8f12a47f0dec91f520386e6480a365c1b70d951c6e063871aa07f18dc81f439b87364a8683d800a97f300ac5fc41a38332068a3d1c66f0f4517c603c85f0a4df066c937529f881600dc031529d808e01ca3dac3790f694a6e1bc86588eb71d6c322529994ae4a5e27c8c3ea37746ec92642d381260b4a94ad0171fe217bc7ca52938706457a948c14124c6134a09dc13b06754a3e1bb8768a51b0e0c5c2528b8fbe136c3ea52898c3212e2943d10f0d2d4a161bb8194a50713f429e5281870625a2930c1b70739493e1f8924ea45b49846a64f359e6a48b27f6c11d0a7a06347aa84ba82270dec0ca819102263fb243ec2ef10f941961c1906518f149fe13983a8a4fb0fac75f500ba01632fc2788caea01713bc27a8cac9fdf09cc3624fed810200b27c8c65503293e36807901704ea3e527c2cf8520163e4413b8fee9f0b3e1413982791f193e167c282751fd92bd61c2838315e949ee1c1836ca17708e485d800a85330a641355279853209a293bc37f208949d60d681468d8700f43614145835a03fc0a2527383220654040926901f2468402a800b07a200b2938c26f0aa20f442b4526f81d204ca936c2a304d949ae2d58260a4d300ac01390b521c602f4222c4450015499e1ee8444a4cb0cec19b81b3028d47ae05791ea8bc30aac2f0526388e60ffa92ad25516dd1dfe317877ea4c333b41c08c80a49b0e0c1d54ea585de3a9219ec33d0669325e0778c968bf743842fd877e88e311c48b445919f663dbc80085911fc548e691c924ca4bf0e0c5fd525d870233a292dc0e9033622728bdc3cf24a545de8bd9176a4b30cec92bc1030c3d495672a825d19d9494e17882f30059493e1bd83eb249d494617a82f70059493e093924a9f6b400c7b88fb50b223f92926cc950712307a925ce95062e0bc40164ba59836173460c4ba1974a2e82924cce70b9a3382923c127063112d631e84b505ee187a922c4a90a0e1312921d039005a045425d50a98c7a42a2920c13f066948fe08d831898134214604866088231204208523d87060daa8e0c381132927568e089e30a0e275291dc9ed09fe278291cc38518130e0c60452378ade1efa91ac0fb01fa187a919c87517d548c61c18fa8a45f024c0c8522d8c4a37e27ddcfbb1db148ae6ff84d91b35) (q (ReplayFast.packedGroup 6 0xb9473953278e060ff2992c5c3237d4c8e1c083891a014c860c8804d031d4c7e11390a8a63b09748c0531b86b6048c98cc4bb11bb187425784b111b922a62d888a906d54786177887d23c14c5e3ae821525ed4c561bc82152495433e02690cea58f120c2f3434586e63b4c02992c6823f0bbc1a2811f062949061a79240a62709641b5531186fa063a035c6270c4a18a43118deb18b6386c47c89ed027e08ac1a790a907f24944035815aa39719548e5530f85de0d14854530d8b26386a3c7c3790f1d4c2e1bc82070de54c2655b84f91b5d4c1e23c853a805300a400f812a9bff13fc6ff53059bca140c70153039c0e4714712530189de13cc2db52ff8cde0ddc1de52fd8b72127a97dc5c10bcd4be65f8839ca5ef16ec2b4528187d612e23a6c37b0e99497e069878c814f323c8d98261014e059a92bc25d191d186e1098129062d183630d860d066d470622d81ab09d525ae4b591c1070a0e244c145ef830617ba91cc377077d1b9e06a86e683970dcc96340d1839600d406881f7074f0e9c34e522d8e5e02626d8c3cf1b61469e07191a68fe31fc409951a7853e469a8f6c0cd00c51fc63f891ec8203040492b5075836e148282bc70320ad3bc620e86c091070f4c44140d181a2018a2f6c07b1de115ee83a8222838717b424f413982720e940ce81c28aef15ec2bb4db1883211d2671c4bb21121eb2646c4f31b61305e2dc82d105fd1aee35d8ce3070231d2602cc6d1a760e0466d4b299652305c1c48c8c96530e141c18c0295ef1aec1c2838318092bd657a8af7160e0e245944af595ea2c141c08b18a38325ac8e089aa92d725ac4c051ada47248b288fcc150712322a4a1c94109de250a74cc1431d311b8e1ec84b88b57279427889c6891705d43714439888e122c2d587530b0a10e2245c44709151abe068840f0d5e123a4b5d28112d531765bc8aff03da3172600c383070a30027bec0e1253939761c2925e91c318b48d648dda3ae0c52450cc2309f2292244cd11f19e921e62569128904f128c8e447fd8ffa209a427c3450ee5201e15983da8ec340ec3b090328ffb1ff44508899112e21e4045c25d0115044e03f80831cb9022e042807f010602040458f8b1efa10c40b08886803301fc0128019004639dc4278113100d230e46184f111c122fe46e88bf09de22e246ec4f109ea2372427c84f09e2213297ac61d097539c606b813091df0dec0938e70901f2384279880e902f23bc2798816a5e70f8437b52f18caa352a977c07f0106194c32a8294a5db09741ed52eb84ba458c81951bb85ca46ea1cbc0b7016a39fc1cb52e98cda1de2972c0b7016a0e72970c17b0381242e012801907e51cf61ba873c907320e4485825d11154af6015802905f148fe103923e8f4316e43d0512f8c4e32fe8978e9a94cf299c65f84f714c9299e27984ef14cd4ac656184f71c153f0e2dd83f11f850bfe1bc8207051d042e174810b0601074e0e581d305fd460e314918321c12b3e30282fe8d171a2c2ae45b78b6e2b3a94fc22d04ad48ee068929ea397145c29e48039cee200a3adc6290eb5055e0ab825502b127564ea923b13ed46f6172825d06e144968e587aa933b152c2e0899ca1ab0d8439e5069870240cc1d4825921a93f762a386450f521e9c7b1ca191ec30f849564f5f89f22712792c1ed0c051ad600e86b48487033c1214303a24a0c0a790d1bd0ac107ce06781cd006a09cc15c870703e53b9606880cd1fb917be1d285ee9d6713c454d4445888a0f44005414f895a1dec25c8055029d1dae256876a9d5b1dec649c0550971323e1c482eb06d530662e185b0944304c48df46f386861bca4b1c18d1926063a385c3130ca2187a36ad2d114291aee6a18c8f0712306233fc2a504d90f6e81983810d750ede4b185ea85830aac2ee41c38386071e1b4870a830f19bc2a080e30a7a11a4970414b8062023207dc4f1144100ee01d80c7030e0e8c29181c7006219fa01dc187018e3b94160803b1cce4ac43e3403b8cde052c29e854125ca3c8428b84c1079e11a483883a30a46061c06381c70daa239c36b913f1dca12dc1608ead0076039c07d83b7033604ca1dbc22107b500ee0438e591e420f3c234907100aa031c016803b03363d8201dc3cf00aa00b4790851d08d241c41108f25257a41a47598f5f02b60edc01d4f61898204cc00280ef011a4b7c95e90691ec609dc7b052e781de04ca972c66f0847108c2a04ee58cde150495d853c807700ec0798ee50119052e3378541018e0b040c38087250a052c972841712494b963bd84071e414b8e13a82b89f970f541f94ac98ace2b221dbc3b71f954b7e0b981d6a5bb0da40e24fcb8bee038c24f4fb1882e3c820a7c0f7029d3eae01880628f4702bc05e849e82971dec337815d0a7a055c25d834b036a040e081814a86670bac1b6433186660cc404c42c18cde0b0407085408acb15945644131839a09cc098472b87e61b6e015802905f20f4a369ca4f09e2292a160c66f25be14f41af82c101021e8c1bb87171e4e4b72160c66f25be0e8c2918fab0332071436d86850a8214f4395877b029a1b4c212835f08d20e8c24f85e305b60b047d84fab8cde4b7c395877b029a1b4c1af8faa8e5719bc96f85410a7a1cac1af8fcb01311cae337854125c614f2369c19b0746148c0e286d70da644fc3954fcb836e) (ReplayFast.packedGroup 6 0x2eb46c4c4f5174d2cce64f8d8b1b1233dc6148b33175d4e8e06f8072a743015c1f94ac1824e2b029cfc61d264d4e760d7818ea73723bc093867309753fb67f69089023a12fc2a0853d00a23d544b1413585b204d23c0c0db013914fe3c3878082cf1e8c29f401185d64db41c0869103460eac077817d02ce00441964b33870218a417290a30b921a34084815f05664c44599539989e235ca6a8c4f909e635429cbc79523514e5627a8d569cc33984321539381ee051a080c101028d4e462a586fca71f1bdc290538d8cde0f0a9c5c215052d4e2687b93878212129c25d53858cde15029c1d2f506254e06337837707854dfe27e8ef2a6eb4dd418b5377824e4dda9bec12725ea1d329bdd2f5062d4de62e091a8a6ef1d349bac61d09794dc62dd9052a4ff0e0493f9032a6d70df414753498c4a4d229a5cb2521054d262e08990a67f0f848a34fad86fa16ec84643219fb20c847d65335833e07023ddc5450aba1eec77e52b78b724a6a0c9c05503250d5e09192f506ad410e27a8c98a07b218c99f4bd38c6e40f22d7c5af0bcd2f265e4904317a53dfe03b807d1efd3e2e82487ac989b189c626487d80f601dc03e8f8a87bb0f7443e524188ba179424751fd8c8a1ea43c3899104e616c285bd04b0f0e3a6c2268e92933b18944ce4e8789ea16de27c85b6959713644ee426183a20982538c3791d0d099e13390b7066d291e5658aa709ee370a23bc08308ed182603c860883ab07545238a70a0872f942838bca8b5f111c2d74ea9a076410c84247419d521d048c05063a4c6418a8e5c033019a098a724d1771379325e724934895830d0c43046738c3a12bc25891d70e9914563398fa8896b13c4560414f86fa12d428a909306fa19543288379192e47f499a86350dee053c36d91caa3fb1dec37b814f0052472e20c9262829f18d4256814e992f145425a837d14f31654849414f84fe053c269477f895a12e464b876a8a2b0df428a857989ee1dfa28aca790a2a0b9456284b506fa428c03584f30af13bd62798d70992f0f3c9314c09895a1dec4838120972339746544b7783c20a3253cc4b506fa0de48884a5b870629023bfc4ef09ea2a72375c4f5154515e62788a9e8a2b0df453384b5958a1bac53c8a5b07020bac25a851509820df41bc8b770af20c04387871120821c648b1873506663d2c9a5862f237630247ac877f2392118c64b4b778dd629e452d865506fa0de45bb8629070219143d487a70a7a1c8482084fd06663b54521816117bd2dde31491ca94b71bac32a851514f20df41bc8ac514b62ffc29e84fd256d296e6768b9121062916387853d208247f2375ca7906f212d41be8515148a4dac77a84fd16ee2b148438a5b09e6316228ac6550dee14f428a85950dd52dde5bb84f3145d472e17590a29d33145c74c51ab80fe0a3225ac4b5198612d437b83cf0ef6044475684ad23960dd43289141005a02dc1ce822b248129061d591ab17d512d61be8379096915e65ee84f3148112d631e8651095a3ab43bd86f7025603dc25a84d30a2a15e249bd371126d4dce2788aaa97ff332c2798a7094f30dd41be8a7597fe29e42788a7497ff13cc27c8d04948b2ffc2798a44a6d7316c2798a5c83ab291c0ea420983f608240164a47a6d62a141c48a46a6e313cc4f6536f89e634b22bcc5790dd52b2e27a84f915954db61c08332a6d70e0c1c08a5ca6d306f4926534da69a426a9b3c23b23ba0a32860d0c113e5421e8438ed4980b05e49264b2996523012971c3832565184630886170c3a4a8a284c3890a113136314862318994b8631386231bd50486088812100594a1e0cc92e0a47f06649434137833604da880c62d2201032606492e2a1ab0dd486a42d386ee0b4a30dc3790c3515961ad923e83bb07742b24ee5819e3b927d5c0c51f55054616a8150a3cb0d2c8f24f358c823cd2756c4ad1d592fe60128bf88ceb03a433a525985ee49629b2c62721fd49ce32892729e6b188c79a515d8aa245728a0c2f5228135866b08d7d0a0635c29b1c4170bf105b6845816ca133014c84c52e1818e4b829b0c3631ea54b9e0d092e6829709d40a5535f84a6405a775c0c91dd50ed61d883b50cb10a9615287469e77183c79d535d824a0454791511b879e446a860d0c113494d6e091877aa6b316e4829535786fa1e82368c6670c95040e08186d1097520d63378377106a4bfa9aac3e9097126464c88644a6a704248e650b9845642e29a8c5c70c561e4a9a7c5451d2d4d368d5924ca19316ec1ba82cd219143a63128eab07c243a43d492ad0f4d3b2e0f68ecaa697389c0b08ae09c93392472685cd1ca139262e185c71c914d267278e570b8239522abc55704d94d1e33787788f271e4c2f3519180f64642894c54f22510a9e1a68b1a845b095c153822ca68b19a49a2416b83a205aa9a2c37306b24d0e18893418c22192a771c60f0c2a3b8c325533f832e055299ec4ad0ef612e499dc0550cf54c4e1bf9312a6730bac74452db807a0f9c96d808e959f07b48258711159e157a99bc38321361ee43d885290946493243ac87521354cd61a9827ea66742241b18e82a6630e0c2844d9d9b3a361c26b8d6e831b041c0c642cb859619b491c532f85b20f0a994c2ab036e4ca49978377234346840ca532f85564982996c9b109e226b2995c19b03814ca672c839c9ce7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ec7514f9b842207fc0164c93a072324a370c3bd0dc214f27bcc5bb27153bd654c93149daf13cc27c8db29d3312b474c42a993aa3e6c7bc8fb905523f426b0c63d252106f649881bd13e11bae3758d609a5f13dc6974d9d8aa2418a43ad09b0f62128c3d48721070621d47f791c89b1b13c470d4d7f8cd63fb24ecc4d713b135ee82090cc9af313d46584d73844e490a6b0cac709f236fa375c4f70dd5357e00d91329ab30ddc84e4d51a64233d68998e5899e745146c14be5978e13d45f24ca5808e12f22abc2a30aad328e0a7829497f3007c5fc4c9d85de0cbc0a380f70625155630c855509762a660948a989927048425d4c2982320552613cc93097514a684d87b109460eac29487b8984b278426b89f697e7411c2a04baf8a0e3b525d5c4f313d12cce1a08a7a8ebf0fbc3af4aa19d5a0fcc37b4a99822e00b254bcab909e22a8254ac63b04560d3c09d811f23c129f653e8a9389e6348a09dc2f702750b7663c82dd23912a3e0929242951b01c408e91a4948313d46e549bd89ea271a4d8c2ef039626c407b833a936b4964932411f841a047a4d8d1d71da526be27e930692db356427c8a92927b45246c148999cea0ce243dce710bcd1d6e16693d106fe35ca348c5c3258d17c61af938c8b9344ac3bd41d183ce1d32053c161274a058454b8161014e19ac7f689bc82c3354405381d102c217242f88a6127760e2433693d68be3074452f45c983a222820b0c1d1014e2e444508a5f0be217249e088990d2229040de816123661c846bc416182c235c2348ca8d148214b477745c9a1361ee42e487a90f621c84251833325b2058467993691ae117c65c8866b27ad17266418a61215e32720e8c1d106ee029c2e485f10d2204749db469189de26c22f8cc9d1afe17c45d690e90b2636022f8c357136517260e880a70be217246b945fb8d6a12e22f8c66d0d2117261bf82db27a107465c880a703a21d6c43d85c90be233d439d8cf12116265a2f8c5f10bf6422c7778d610a02141c6b148b391de19ca2fdce490ef6042409389b312aa421c29691ba8be305dc2f845c983a221ec0538b910eb60e643358fed132e19ac4da85c927360d9479993590bf61dec084853d09fa421c4aa45fb92aa24f44d781ed0bf6130c8e1487b814e2e440e8875b10f6327439d8c9b2116261243dc66b1fda26123adcca91b1a1d6c43d8d9d211626fa43dd03b0f521c844df8333023a057c0c7931106f62cdc5f98bb48eb719ac348cfed137d17c6175903b107a3aa49a686910f521ec42318721094649ec2f891c88b9319ac941883c83a32e440538c3303a2309c39d896d211630920e8c66b1fda25b20c0c25d1f99029e0538d7b243a029e0e888b3193217244508a5f07124c8c3d4872106662a541c493230f521c84199871105d6029c279818106022eaa2e4cd8d18522ebc1c48a8f0b9107460bb88b30eb621ec54c8b33193e356c053c38905d618a49918eef0f521e9c39090410e32323c8d98329064e069407781d1014d327e6af84f11af92cce6198c2f16660dfc5b8914b15f20b349e893aa966730cc82285c318592a661bb8d8d18522ebc1c485c926a641ca43dcc9f194a2fec5c28ca922962c2465182cd06fe4f44821475b82ee22cc5c88b3326461ea43d3872120821c6443d8a990c520bac199836b06520c9c0af81a101de074476b8e6f1dde118c0538cfd0eb61a342f8c0d30be1029e77783330c521eac2708bab2296029a76bc629176a428c792810926222cda54cd3230f521c846198b71229641cc9598af90212057c988487ba6461e9c38c90411722329443d8bfb170a32a464190450c52180c8cd8eef1f521d6c34685cb1dad22ce9ea939b278e22cc54c838914bd2a6652f8a991ae63bd29ebd2831ddd2a6631486430f721ea4390833309c235445454a5f953213cc6be48b3a7aa4e6c9e38b9111664f5c5c88a5f02462fac77787a90e420ccc27089b094bf2e4452f4ef59dde149477a92d894bf12ec25f861d07c218a45f58a5f0f521ec40f387212772128c18b83330eb649fc1bc817d14354f5e9eb8d798f524c8a459c8b3263626d254aca9502c235e29ebc72106662a64680817d0eb54f569cd88a0a7a7097499253c799322fec31493c7193d4f46337923899472fac3d390410c521eac65153cf86aa29c29e3c12726fa12fc0f393c6a79b45cc8cd45ed87120bac3118ea9207642cc3d487a70f6220f40cf87210e32128c2318c8f064e472406985eca6ff065c0ae48278566209a41ace67106a3bca6b9d37f1ddd2a3e5478d72a64719145f586291865397615991f697232e446068b912646320a5c8cb910702397461953cb89f2353a543cd51150d43a62a290e8a79309748df53c787c2297a9e2c4ad23c54f0e81c84ba950f2a2c2788a86a783298427b8c9ca77f097439853bda77613e427b8d52a7772a3427a8a8684270de425e9375096212bc10982010059326653084f919312a5e6ae84f9152d4ee653984f919dd4ede25d84bf095e0fcc9dac05103294ece8719238a76342d472c53af9aba13c46bd53ad9aae13c46ba4d5b9af213c46ad539987c2181c3b24d55a73235529d5cc2709ea308a821d04319394ea678b80a2a74f33bc27a8cf4a743049c25d937d097e12bc9d0472b8e5612e28c5d18b17594e569ca8d80a74b357427a8d849b17) (ReplayFast.packedGroup 6 0xcec0d992f9056a0fee0a3855513690ad62cb82b482c30fec339813118fe058432187a90e421f8c3b8812717561f923b8c35515b61dc23f1ce7f271a1f8c27b90910fcb29bc56b8a591456495c56f41618c822b2c2cb81608ce704c463f86410c8a1ea4825856b07f6165c0538acb16be200c47781270ce612f41f08e9b0fca31da401cc7f0c8a1ea43908bab260d1f967298aff19c91f8e5ac8e3318c638dc92b8cd08f2f23bc9bb92d90e990f661bd9246826304c43cb835702770bbc31d834304560cdc19d81b30276213c8e9814d04ad04ee1a1863b04560bbc19b92e506860bbc31d822b066e0cec0d992f902762a541ec91d68f2f04c42cb88030f2e3b4c0f382ef0c760d0c1158337067606cc1b98c9d0c460dfc1fc87e5224a1f8a1fcc63b068608ac1fc89b0856b0bbc31d834304560cdc19d81b325f2474c35c839d056a02dc284480385de18ec1a1822b066e0cec0d9879706e6200c64e481d89e64dca401d095126d1e5e177863b068608ac19b833b03664be48e986b9073a02dc05f82b50a1232749cf830f09751426177863b068608ac19d8141236e475a15ac3430ee64a7412b41318b2e190405382b50a120d5c3cb880302620e64091931b010201fc477888710ce396c409480389b24c6c47788028f2f0d5c3cb839902464c6c040807f11de207444888671cb51e5e26c88d72635142615a85970ad61e5c28447b99d5240d44a447978c82029c62687970c861ea4390898910f60dcc1aa866f106a2c3c53687b9253129b653684f919691ee61c491b30f7213844f34b0fa0224a948f9487b989a190c3d884a3026221ec62686430f62128c57f8c9123ee2c4a57fc5ed1349262662687971312283c5008e7b03ce41e456dc6172401262662689810c86253457f89ab219a26523cbc4d913c226244b8893f13ae276c175838904ba170c2a388a88a1315ac2cb82b522ee2b6c28483a31cfe4e3425d81270f2d142662686430f62128c3d39041026225ec5878d311a3614246484b0f8bda14c48fb8b0e95b72b6c73f938d0976049c88c4adb989a190c5b18adb18f62bfe6a487b1094647dc4a64adb9cf6079c9be93c0856b4d6c1fd4131a1361ea43c386232022170c8f98b2915ea46fc15a8e7b05660974098487b980e4eac58043fba12a12b43bd8ead0972045c1fc83fb10f60e642228ad10f8e13cc3ee4ad1a2f6478a43dc37306aa39fc8bd91f88f2f441453387972232426c43d87a915fe1e1c9e94797a27a18a481d87a715b641043cb8ad0945344644e2912324f628a22aac0270aa94f1e106805506314f068918a67220a19243d4872102fa27129ddca9923ae0c6257fca1709ee2bfa9d5cc1b24bb0acc8e451f785660ea48fb925c98330e0c808487b8c52190c3d7868f0f521e1c73d85472022170c8f98c19071221ea96ac5c30f2a1ef496a85e89d5347dc2f28ea8a71b0d541b9861d0962397625791f895b7299c7c0910494534e3427c8a5714522a0472e8adaa71b34346ee8b431cba30fa9c5ca971d364da68fd8abd09e22a928fdc4f309f236d23fac8c31cee204c8fd87f4a1670fbc48ec3e915324f0a0bed0cd26da42cc0be891c8aab00842aa534d917e12e425f84af153148e605880af074248e291bd28501f239628f4c11d2621450e91b87aa93df450c70049bd937a27ba716d1e913dd1e5e27b8e291c5a1e5c3d54ccd93de13dc4974a6994d213dc66641038206451a991c9fb134246bc500527b8b863aa27cccbc1173e46bc5f749638ca61954147410387de3e64431810312c606d429d4219824e4ddc25e821924f54c862e68ea897db2fb45e0510f8292443c25884baa60f296456b8a2b15063bfc5374a97952e323627c8c8c953f13bc54f5149a2922ef22f8c375059a17c2982c1091dc1492e10983ef07d2081c92552a79806490a57bd03915ee04ac01683e90e9d2bde57b84ba98070fa489c4af7a6aa0482323caf708fa1ec432386290c4a319a57bcc7921c2300a0fdc01d03f64a9a35dcaf70d752e265e08b9917122ba477f8b74989318946244deda60a14046f64b6396c631b296cc3ef07d2494a963c11d02b92d6e5a284f516b5294666984f519750b2e05880af01660e8416549c5938a294295bcc8524ae3432528ca4b09ea2942624c6270c523122828c4f109ea380a498d05112614ad652a84f91879317e27b8c5ea52316640b0527b840a40e290ec0b12439497e6478dc6a0ab049c93e937d097612c482a503d86be40f2852c629164a429292cc64102c105e68598179256934de68784f11a512a9e69b8aa709e22afa69bc4f909e636da66bcd0f09f22a0a5afce3d18d62d7c66b90cd1a6d48761d093d0a3c3310427c8a58a3870fac1788a98a07b0ddc845811d032a40f40c74cd5a56e305c66a800aa37728dc2788a38a34b13e42798c36938b13dc8d245b789b616dc4e251a589f230e28cdc3f9154145168a2892ea29313c45ea4d799af233328a2c4f9138d44ae52984f918753b0e1c291f71d861eaa855c38521561ee269dc399165240725b1cd3b1c7e2d8c66d90cd84ba1d82855d03b0f62128c7548463215647dc0cf925ea15f0fac921404f809e014c0ca509d87e20fac843d2511d4e12b46b0875c9bcb36942788de4a0c7369427c8ab0a0a313e44e450478cde41427f7c20f0de53f4616693809f73)) (q (ReplayFast.packedGroup 6 0x1ea4390817914e6286c77f8a6081a314c4107855b05fa312432187b1094616c48608599093603448918f11148d05e62d882fd189205e453f8a770a960cfa0bcc0cf0a6216c417e8c490c86191c2cc864302f21eba323c7a90e42289c77f8a6a8c7f2b4c4338aa28b632694499852305fa312432187b109461ea439084f909e6004465a456389ee3d7a2aaca9f153914c60a4853124b1104e52c8a4d0c622952190d34f187d052606782fd0292496420983211526312432187a9209648644cc44139892190c3d4832109f21c840be8986867f43fc2e68a848643312492c86430f52412c4979219124d05e60bc821d8d1e10d42e086312352287a0bcc6430f521c84983414985fa312432187a92096280c4dc8a2b13f5033e2b18599019e0bf462486430f52412c32080a7029225ec427896912ee43a44bc41498c82158c05380cf06ca0bf46248149037a05e40f38e7b0c8e257a0bcc6430f521c8410e8ee11072263c0bc89a0843b190c27c82d10f5e10d44b0854b0aea087412b8045051a09645cb876112a106f648f8839125d052632187a9209627ec5158a02819f158c16885b904e20bf462486430f521e1c17d8207182e0de412c9031052e0114067829b029206f462f84131fa63f647b28c55067e3c020deca530aaa29220a4c5630536081c1bc8e9502920bf46248643182e096416882fb2062033c19081bc8827152c8ce8f0c8643190c3d487870a9616c42e69118837b1e9c82084131a5e06f41908eae88272b1c56a8ab11c1229fa14dc5b9040e0b441bc82970cd61e0c1cc800b19aa104a067c5b9052e01142f18271053643047e98fdf1fb23d9462a80cf1dd90a6e2dc878305360e640dc45638c82158c1b28a4304160bf462486430f5e10d431f8859256a15cc4be48598c861e9c38c893710b20b8c1958bab04e22a0c40a90ab15bd2166138885b174621648558bf4926f082c32187af086a24c42b9c54b133a17049a482590ae60abc146821d23a918fe6248643178225ec77081091e120f844e58a0b0f5e10cc208896c8ac7290c17e86410ac503467e98fe91fc608fc12a8fd91eca034420592071fcd158e1058e8d06f218fc44583eb07e2158c49b9253096e0c4430f82550491222e1bc8e95111604a49ba4a438c820bf42d44a3f925e431c4d04a3d8dc61002515d34f1395153e2a78d9c94030dd491745ed81ae49020a5c0c5029508662f688ef043126c647790548a2f145c29d49898cd243524b8c0791efd10e622c843892930d8c0ac40ab80ba02aa287c1a50a1d19d60198674926f3a3498a46e7833e1b9a09cc0d30271235e0838ce2914b1364897488b9d1a4c5a318c63127210bf62cb82fc8f6b3c944a4430192723bfc4a842fd8b26163432080a706021ed444582fd114a31ac6238627187639842e18c6c914b0c0432080a70f6a222c17e86490f4e410499189fc91230cfc0fb42fd8c921ea4388904b0f4e151c74d8e5f243220e41f082fd0c0e0ce43138c3491171ed432080a706023b844bb86490f5239e4770904b24322ff23dac641014e0c043da81310f351ed632487a920960c0490c81310c220c062c689fb02621ed432080a706022f0479289490212221e1be93b690f713c4710460589e2279a180cbc10c921ea4388904b1dc20c0463486051d2e30fa3dac5970f69219e2409034909f2dec90c8b72907319243d487112096151c9cc8e9a902f28cc51f927b14851ffe8ec8e9a8f6b164c1ec87b50b1a190405387ff1652280480889fc8f6b04c42c68641014e1ed45e0480387c21fd23ffc5470c921ea4825871124323a6c1f086070eca469452547b5a2fa190c3d4904b147a1bd690c86f48f372fa45bd8be724f62e7237aca370c3713cc5dc461197862e5c5b9927b178d17b6477924e827713644ed4131826204ec1fcc35b06f2081c3cd43d9939613e4499413b826204ec2cb82f3859a4f3c1aa8379025218448ee86f505fd0b0e14b8295058609b209dc1310c361ed4538858d0b2e04a409d82f30c2e187425c890b15a104ee098930b189a186c5388129040e0f642c685970c82164c053856b0276184415783f9159613642f6897113363b0c4ed46118f6a081c12b804500e63a2c0588610827704c4985861b14e2081c1ec85970ad64d9c8ee823b219e0bfc329813b0a8245da09dc5410275186e2c68597267a186a3face051d3627ba3f2d1fb1549186e0988207047e16342c9930b0b2e1904053856b189a19143d4904b26fa1ffc3f284b90c364e2c54b87f50c3240e41f2880309b22702401c1e504b22a9c62686450f521e1c825938b152e0f94401932513a10fe662686430a621ec425183f90676335c8f98aff1921200e6ee8cb515fe30fa3ffc3e1267a313432287a920964e2a3fac7f5118639dc1f287fe8fcb187418384bc8263163409847e3a16612e23b8cd0d09f22a022f6c5ed14bd19ce26c899a8bdb13644f04531a25614c42aaca4d14ae292c1f2912e8a6313e44b743f992d60ea21cbc33b15ea075427c92b686774dbc54242b587ee466a0b0c0771dd504ee88c89c5224617b4298898c8263164c0b08357026204ec0b0413182c20d5c0b0813106b64c6c04188a510e2222c41c8397070240320b0c13102c20ad4177863b068608ac19b833b03660dcc64e8ac1102e0fe215ac16105de18ec1a1822b066e) (q (ReplayFast.packedGroup 6 0x36f2121c14f0b72090c0f39183177a13d45f08f390f0509be314826f0c850b2606785a505910b9e8bc8e9a859318a432187a90e22412c3bd86f702120f848418e9b0f3509be3d4904b25e63a6a121c2d10b7204ba10fcc4115f64de461e40f1a6f22ce2068c54b133a17049a492fb039a47f406b82b90e0e07d2067c0cf0b3e03444bd80f101a208768d286d281e34e6c320836501a2033c17e8c490c861ea48878fb30b4a03c432187af0d1e1ea43c38c67187631ac0e7c5c11d2611242f340f180b6101c3c3904b1cbe151c74d874500860f8425c84a7095e09bc7449021039e03c41e382c90e7e11341f340d1819e167c0684219971a13d45c340d181a2033c17e864127360d9462486430f521c4410c8419097212fc257810904de420c81089570862256a10ccbc12106042425f8a0307c23aac4fd40d1819e167c06841d394ee13e4681417d82fa13e427989c282fb24ac27889268293052427c84f31b3d05267598aac81a30bf4068817d029106a648f84f912ad05f68a28c490c861ea48258e9b07c2152c25c84a7267205d64c584f3124105264fd80d10a8a0bf462486430f523aac1f084b9094e4ce453640d185fa24c2067c0cf05fa312432187af0d1e10d432080d1029230346158c2d24b226c41b2817515f24de42cc8c2e82eb082c2cc8573185d052606882fd1892190c3d78435043205d40a481a902fa30443188599183905f617e80d1043205d40a481a90b3203440ba81490a960bf462486430f5e10d4320868f019e08641b281a902fa0b9c2ba936504861ea438881d3043e1bb439690ef0b9e18c4581886f240e0872173cafd26f21664625424396ea18c42cc8b7e82fb312410585990ae621c4903817c843b4d9432187a70e261ea43888607255a13142638eb51d020ac434641a99892190c3d4821d240e152c3d387130f5e10d43d487110c0e3a2417482e7048613142ba84c7035242b2121d04b188e486461a421da096213a0a4c17501a2033c17e8c490c861ebc34784331836052410e8b010486166463b4243a352171c63d421d90da05f42cc83e118ee104461f414998920524321417581a20bf462486430f52412c0ba8c6f1892190c3d7868f0b3231c461e8e850b8631d20bec5bb04164bdc78491930aa22a3a0bacc6f18ce486461e41498f52412c1908c6881a3033c17e8c490c861ea43c380d102924e6c0ba8b9519f62c6c67c883919ee166467e931d190505d617e80cf01a205249cd8c490c8626dc4dc92590b32152c3d7868f0f521c443d3817915ca4de45d9414981a2033c17e8c490c8605244d2939b134605d44d2854b189243fc5d0854b1892190c3d390f7094e42920bac7a90f0e1c8458f82431a2e321c2cc931d1a3905260ba8599043205240be854b01a20bf462486430f4e1ea4388821d26ca05e43d784350c622fb210ec54b1892190c3d787a90e221e9c0bc868f086a2f3c9bc821c82eb08640a4817d0a96034417e8c490c861e9c3d4871102ea05e44af41758c861ea43908174848720e45c44219a736033a0bec14901a2033c17e8c49273605f42cc86430f5e1a3c5028947206a12044e4417d8c861ea439089f902eb20e4180414981a2033c17e864127362f0477087b5021205242cc89fa829316a493e840081a3034406782fd1892190c32089b925221ebc21a8c490c824964105821906ca26dc2b989ba81a30bf462486430f52412c06889a5029216644d1854b02ea43fc2e689aa82eb345c90c8d0282930bf46248643019e03444d2939b0f5e10d419f82e302923c6c0ba8631095234a20bac1751a39052617e89a301a3033c17e8c490c861ea482580d1273605242cc817d0a96090c0de93650b9a259a121c7a90e2205e43d341bd979a48645db417d8b3206f20a4c2fd1892190c3d487af086a1e9c06780d127361c440a4854b0a6205e69c4908282eb152c32187af086a1bf20a4c2fd01a2281493d8a0881a3033c1be82fd1892190c3d487110c8203442dc82d127360d945e090e103ce04be147829720624752068c0cf02ee0bf462486430f4e41043d7868f08661ea438880d117824384841803f140605240bc812f021e272c505817509021a6c2f58243082905e63d387130f521c4426392070c0d05266fd8efb1bf903463d7843305fa22cc0938207097a08641f08a031d5637242088e3c819f0bf406880cf0292312432187af086a05e40be897712763c944a74179942e28bc52b84131e4a1664529414982f213e40a48998867f2e645cf8631174505260a48179019e034417e8c4907b2166432184f90f62128c3d784350b620cfa298c9650c62256219fc961140a251c7708185830a3c4210ecae90c622bc20dec961107227e20bcc923124a05e417e8c490c8624cc06787af0b321a3c0de821d154d06f631f8a2682f303440de893281a30bf429880d102f205f662486430f5e10d494b84f9186a30f4318859923c105e606882fd149a295452b8a490a964d942e68a5c81a314c406782fd1892190c068817902fa0cfa0bcc92302f2034429880cf05fa312432187af0c8e08742cc8a4682f3034429880cf05fa3124321817902fa0bf4624833f8b32190c3d7843509f2335c68586311a0505f62cc87a909f21ebc21a872102fa0cfc4e445b1938218c44e6433f996e18c4655417981a2033c17e8c490c86) (ReplayFast.packedGroup 6 0x5c0e9855b02ee402c077d1830c5219143d48711210600fc17187a70e321c84866838126da1d8419480ef039a07dc245810e802f074c06781bd088a0cac0818a97019e074c0de84450656040c31486450f52412c3d3801708920bac20044c789f2186a081c6290c8a1ebc347811d0206158c25f925907c2136450c8df5168e46a42e18df68657131c314832a888b14c422281bd03a615cc93d8b628ae718a432287a7208237d470791cf1c8511162988445019e2a5c2b1c11d020607ea298c0cf037a18a40e986450f521c442a38cbf0a620f8425f811d154e49ec9084445888a27ba200ca3109e62e2a0dec4010ac62a5c31486450f52412c00b85a5243613640de4563952e18a432287a9209620e42d286f5243514c684193870ec9131e26380172221131e55784f91b7a135c6d144018c521002262cd79219a2cfa222c839177510060678d7f065719143d4904b1006451a0e9c32b0802131c0e9433f8b863a120e9c32b0802167c262858d0c5219143d487af277210d419f81d305c6136429884f9088a342c2538ede8a632a0c3188a7e898f033c09182150ffa4c6a262c5990801111638884bb088a042427c90831465111625d810921062e5a200c4450656033c09184bf0c521002222c32b088911262a388990ab91116314833b021212fc200c3e1143229f219dc6290c8a1ea43889083146613cc5cd42159d1a0854445878f24fa0fc4929432b9a0e0c8e06781c98392092632a8fec83f70df40ca80951d4242220e4c11d031e218c0ab410b83ce0f849bb40cf819e18144e540cf819e25bc2788972819f05f40e4810b0c52033c4d881fb0c8a1ea43d787110d1e0924186877b0212166484189651272255c4338954861b4cb426c89c109e2274a124c9b10f0a0424841839683f726c4314895305c607ec4cb82430ce507ee10f8784839305f4067939b0b56005c1cb41a9a7962a22085c10b06f2092431481a9039216ec10a8e8d26f6222c8e1831104a219147bc828f0f521e9c86782590e42410429d896b09fa198c4d59033132907260fd84f9138e18a40e482eb09e6262a0fdc2490c5224bc0e482eb124106a60858379049219040d485bb042a3a3444583eb07e23bd492983110262166412886710bb207ec32c82bb016611120d4c2490c52033c0d484ad226e33320d4c563125a135c494410b849206a406740178c5219143d487112106460c01f87a70e320b8c19587870a8e1d1450c81eb08023a2408584f909e60f24186801706460ee426c83e6835306a431486450f52412c17190a302121dec25f83e11d3645143c2833b09f210564e084d913590cee49484d9124909269cd833b0491100601f86450f521e1c2a38745143207ac74480ed07921ac4471433b8c5219143d884a30f521c84388904b06760e5e4ad84f112ad0cee1be90e12106079c08484bf07c23a6c2d585bb20d20c064c384f11315092606789830c820d9431482490602269c7c089aa8603176c1cc896b1e6509264cf84db09ae265c4cd8d3f0dee44c44d042438ef6087e08490a2839319143d48547143239d4744412f824a04543ae40d18b1a082c2dd859f025d033e068897b01a20874067909501a20724124864106ca033c12186490f5e163434785d9204e0c0410f84f118ae17046294301974a3082164d1712299092606780d10c921ea482586f70b320f842c98e9b18ce31b47a18c508393033c06886490f52412c0a782710c820d9437b8ead1e720f8474d8243041616ec2c6859f07d64dc47f8812f25de094c11d92431ede40040e4803511223c02121c6490f52412c37b83e11d3634ea089c5c323e640448b292cf0bcd034606882490486044c31486430f62128c3d7868f14161ee450741138226081c09880cf029e090c06882490c52190c3d884a30f4e41043d487210dee0f8418085bb20d20b22180c6290c86280c3d390411d5638f471c8efb1c7d0b266748ce51df63372124c0d1048618a432187a720820924335853d09fa3d64507424981a2441406790950225090e0688771022603440988d3d13622f448f88d34822718a406886430f521c4406785c91781034608986290602190c3d7868f01a204c420a8243154e49ec40e844884870c0408986290c861ea4390841519ae0cec1cb90108227090c2dd80d10226033c0a786290602190c3d884a30f4e41043d48721041e04c420a864111160fc41f58e9524a647e4128825504924a6c7bc82ff0ce21ca412c853b09fa0b248348f5917fd0b2631486430f521e1c69b91810801034620a8243019e0344180858d0c52190c3d48711059249ec3bd810921064842164cbab0591105612189b1082911265aa93791c35105620a83010486033c2c685d90c820d9431486430f4e41043d487110ef6409c0849083089217047cc444997da42145fa4415848626c40684413890e4bea068c3010486033c32083650c52190c3d7868f0f521c4406844019a861aec80840d18ab618a43bd86f70212159c2c690831fe22e8c0688b9e86031664121c243019e40ec3d4904b06021bdc1f08e9b152d0c8688c93210dd50c0684a80ce85932b7c9908ad284df0aec00542438486033c16486290c861ea4390871104de17245768eff171d0b2631486430f521c4413785c91739090e06782c904de19041b2919b0c82090c2d442fd890e)))) (q (q (ReplayFast.packedGroup 6 0x1b544ff406980d2027c0fe820d05e20c4c17d801918062a62178c61d061212ea04fc069062218741788565013e12e43f192ef0845159618882f10c3a01a41aa809f09721f8c05680b7092a165c21385f4813f01a41889223117e4b62034c09f0aca01a4056824d062218748bd84b88b7b1dd482590410f2a198c4d5894d206a284a04fc09f06aa0e64040896b0f9e1f1c73187dc82d7275c0b589fc8a7f176400891ad192e407a04fc53f013e081c0ef86672685077e1aa861a813f4e0c29f81170c0a12e4094861106aa027c2d1861a813f027c0ef861b0b7a423230dc01113d518468e1874a8c0b187472e453f8a7e1f5c3ef41df873206e496f822f03be05ec0ea45f78022424a29fc5f703fa083429f81fd041a40e448345f786223a5430e82f1120e4eea1e8c3d11ee50b7e86189fe817702ec05782de8beb0b7c94f45cf9bc613e457045758aea002a245caa909e636e21b9c93509f2273a1aac35509160dcc9c145758bb2091c15d448b9cfe122c0fe835500760dcc9c6811726aa4eea27fcded1c3613fc6fc45559bda38c2245c35520ee39fc01d92d92445120e8828a47212647cc88c43ffa5460a32148c6f707a62a82110d26307fe0a4426941d78332066c0eb90db0441102e2a0853d01c617dc200c469093d0f46815840b20510d6636c8f1e86af111c6a943198c5e1552148c0bd05210c5e0ac804480774e6c01d42f39b3235742418d8480770d5401d422d8c3a12bc54c831680770d5c1b9803b0aca02b49c684bb022e08b401582f123f108b61ab83730076159405782d9015a026403480b10a7e0e841b983570076159416c83c3015a4e341ac84b907d6193490182ef17f216a2102d3c7010a0f4429f403b86e60bcc200866f00763b4c83b83191cfe185c1789347040a470c11685bc888b111456c4205891600ee90183730aea015c73f820505e610042ba805706e6158c88a85bd268e077c01d822e8aeb12e473f938c88030dcc20090770c2e15d4974866d0bea0f0a2bac373080241dc18c8e7f0b9e470c9a285752125173e2458401a406173c200820f0b51173e0988a78898f131c724454d84be42ec2b94205840a0fac29f42f386ae0bca209c54d082514fe929853e898f45dc26345c99b26359c2838d74874f0e9c62a435986e60d64966422d85b6164c11645b1818e43f213bcfeb1f0e09dc7fa45818f32127a2bac641026216a2192c3250a7915ce2c0870320d64c9a2a6cf2f0a99071606681c4845b08b41dd456d88d214f22b2cb8300e604a418c45638cde4cba2aac5c30f25131e4fa84d513bd10061ab83590cd2100432544c5898a131a29fca99062505ae0b5894513f2263c29f931c8a9b36446cd447f88fe377a298c49b2045131e6f88e370a0e4c0a262d1c51bfe4c0a255c0bf2219100630584008917488c83b444589e6387a209cd951b2d10061ac86690c96183c9a284b90ef2159c17985bc87f31d749288ea686431f6426c87d483a7072419082d703a643d42798aaa8677367c2798a9a86571c342b691eb0a750c8e8288db309de36fa190c4f109f22b0c87a8aba85af3b5c551429581de08562aa84f709e636ba0fdc4130c6236820e9cdbb21ea36ca07dc1d309f203ea0e9ca1d09e62cea087c1d309f2043a0e9ccad09e6298a0e4c62700d613cc75941bd823a07ea0b5c9fd0c6227e20abc62723a201aa096c32d095610da085d2e3180a028a067c1e704f9004600880cf0216087484581c88237079c301410b80220b22081c3891f5100460089369019e040c8458322820700447024017810601fc14a40118022033c9ad80110206005c085811a82070044081866b023618a432287a720821ea4388877b0a7a042427e90831eb2484208dc011002e1dec084833a821718a432287a720821ea4388877b0212420c55391af2421040e00880cf26b618a432287a90e22005c00884ad2696444200bc0cf2116004600b812d019e0044081810b02461e1454384d90291042e00886290216033a081c11b06f60654081818e8217048c913810a825b033c008812d02460852096c01106f218a4067812326f6042c0f38b7c807f1d1416b8730802f00440e980cf002e18a409184bf07c228640858215039200fc31486450f4e1c641758381065204b40ab403f807e13e42798cac807f043c01f410b952e048c477837b274206540c7924b0207065c90f403f94c6433450e4017819e18a43228011002e26c409182150f62128c2cc8a29148d005e0e98011019e048c00b803f07f229a48668a2516ad00fe31486450f52151c65f83e1097a299c2539338802f18a40e98011002e131406785650021005e65f810b1cf5004601f8011002e033c08181c903ed040e081918b229e4442081c4db09b22f2a01fc017002200fc31486450f521c44841810905c612ec2538f1b0f0a2a1c26c858d20c503be27c84f109ea2ada01fc1d3019e072431486450f521c448419183007e0b8c3d387190e424224253900b1e363a249b6903325561534075816a8023033c00880ef0392040c0de41f7898e46ea0dec81709f21842081c599002d03be5dd8011802e156c31481d30c8a1ec425187a90e42033c08185230392166455380ef09f213cc0088cac81df49ec0778aab021f13c4532410383a6040c0878a4724f64462087c10303a6005c2c383208207) (ReplayFast.packedGroup 6 0x158482581f30f2a29d473b8aa701f64de440941e5a5a23c543fc40bb81760a648e9860d03c9060609880f5000e081c1aa81e714f6060454b422d845a448a128c80f105a07ca103c00701ea29ec1aa82ef0ee61bcc32a8651040d08b679a86430f4e410488c910514ce3b5460c84c4840f190433c82070c7a3a9c1338aa714ea03ec15984830dee3a641e98f850ab2474c1138336840f190479a86430f5e2a9c53a80fb0d1e0acc81a9229090507e646e874f0e1642040fc41f3902213cc47241818302190c73d87a90f62412c251882d1c96391c66e8b6524ba34f20c0c6011e0505762e391a881eb0d0c003403580a21592003c0070b320d5401a806906ba00448d64035806a0d54003829b01ea0d54034835d02ba33b47228b6f06f639546f18725087a39a4713415d82ba03d401a852300d20d6c1ae899312961fac4bf87e905d618bc0f98177141a060492b825d0ba21c8c39083db0ade1cd415883290bba0eaa0f9c06906b60d7407a837282bb00d4003835505360d54034835d01ea34e45938c1f192a0bac6a680071a8e151c12e88a90b9a164c6a040f586aa004201ac35502ba01a41ae835b01ea27d407a806906b627dc1aa806906b6001c01a8c1704b203d40f982070c4625d48cf9032840f01a41ad898c83e734cc6458c150c46467c64740f580d20d7407a8035000e305c12c806906ba0d541ad81f309b6029c2d2800683e7341c294913b0ec226520aec15d03ab13fc600911e82bb075427a840481eb13d42778db8806b4e6c034835d06aa001c1ad85a50b26424c8ca80350c8a1ea43d89123021e271419180fb0e42128c93f90f8806b28fc16f8b2912ee244453e400780d20d6c1ae83550022284401a859f006a26c41aa806906ba00442e782fb006a156c1aa8399041e01a41ae8011235a0bcc2ec8c971fe60d6c0ae8271000e1b7c88b85bb01ea07cc7d487bd0e421e1c128823f05fe401c12c91811e0240cc67340f58022307c67f862f01e9057600891ad045a096c1038fa90f86128c1d482b302b90bce2c6803484b700446a38c1f060e170c3178f68840f004463982f316ce0e1476241f38022281a0aecb670b8e096a07ac7930902344201ac35500d20d741858011192e46b401a8e511c9a31f472b8ceb0a96439c3158c130f7a4ce42718e22806b0d54034835d002246b41cc830b192e17640ae840705f603d413882071fe607cc01a8d4c83e70c2c1aa801100d20d7464b8399235a17640ae80f5040e3fcc138840705f607cc01ac251047e095480c90071eea0adc01a83a700c507ce1ae835505f6351c6a08d390c563f341288255203207cc7ba40f5802203d212dc97f1df61f0434791a9129503d620380f504b64e6c56e425b89e6388a07ad1ad061233b472789191c8a2dbc48b8d4d1902151415987390c660f6c1d4825b0e6a412c3909339105a3b4419983c903de114407a907e861346b41c0830906f20f441f4c62b0b8e3ea42a287bf0afe15c21e8cc7316ce0bac15991c91d8e1cd4390836d09c238621bccce1162e171c7d484a523510c261848cd906f22d821c0cd411a72307c5938c950b8e3ea496882eb0f7a1f04390868f22a60daa1bcc8270f850c2e2cb815c860f00446a38c1f164e495c64a422d80222dbc6768e571a9a320492a880683bf0fa454c415d80d20d742d4806904aa4e6c0ae41b99b9a38420aec06904960d541ae835b02ba4dec25f837907c2004422289ff13523a6c3ba821d021e4bac07d415d82ba466c0dc802b1de20ff4239853a83730d541cc806906ba092c183830b002246b40dc8e95233604a42b9415d80d20d742d4806904aa01a41ae83550bbe01a4125825106aa0d741ad939b02b9075652884f51a260e04621415d9d2a057435a890b045a4cf425d8c27060e15320aec0a70732126c0b581d507a101a6034815d03bd01a603481df0246166429f8123097d14fe485931883f3220c18a41df80d2168c0ef416b8dee131a0aec07102460572034c16b06aa01a42d381f886f700445b780111caa33b46a68eff190105ae2cb8068816f04a489c406982d6083c034830f016e19542d48e83097505ae2fb837b0a7e02dc2aa859d06aa01a41bc8f5307c21954091864b0c4225ac0b586050a8214f423c84fd0b7905ae0b589fa8c0b3a6c7688a028aab14fc03486550c2201a429f86550cae3b8c25c453f816e0d540fcc3990a7d02de2aa8069061e0d541bc85952632004405b80b903f117d6070849e8aab01a41bd859506aa17d42fb8655024615522fac0110bea05744f545f58246186a202c40507120e14642440597fa0e0c607437b80d217d4107830f03fa08341bd840512164f0a202c4bd0e9e12bc25680b908090dee1aa801106f629e22fac0690caa17d43028611a6820c52302c0690c0a19542fa85950cae3b8c90384b88c0b01a42fa865504fd07560ea9123223213dc60045f7a5ea0c522fac35500d2177e1bd85f68acb15940ca45dd83361aca2b2d133015e42d22aacf7d0a810606506899313fe28540c0894a83f317740418399121a20ec446891b122646b442041f5a49233b2003c1f5000e07e227fccd31a660e046324313816202cc2ef4069a73601a2188c4ff0aa90c2666c8e411a7239149188e3a85e7004464b8e4f1a82421463942f1a05e0bca034c06902464e0a04fca11140e)) (q (ReplayFast.packedGroup 6 0x1dac940926282df061c09fc155028204fc1bb8599041a16ec1478297010602540e983eb248609440b79177095a18f40f190ca84a3479408e88d7262108361bb8155028219040fd820d251645dc0b5877b07e20fac08a83f90c9e193493890bb001601cc1ca8285265d07ee1a5811d26fe356209fc00702aa04fc0a0830d0b1a00a209fc155028247940fd813f01dd06060c084d709b635ba0c0c1811b0d07ee2c6825082ab055416681fb0b1a19243d487871b8e3814191900b0b9a152c73581fc852304940ca41fb83f616640aa814102de0d2416c92ff04c20e54133d0e3040f357c103426186ee3542107cef3270a038c20041fb82aa061c157864109060b6c0aac58d028207ec1bb81550b760a3c14b91dd0692095c02291e5023a4b240c7908f24d905560fd8141041a083c1308653117e0554944856882ab05541f583f124a2099c0cb8073016209ac7c88115005a09be113917484cf0fc41f58d7304ad05561bb811d032a065c0aa4261841e07ec0a0820d06ee0eec1bf825b9c0a371c82e832283f707ec0a08007005204c679a859902622a9a0fdc59902820e8c128877f1e6a190c3d787a7086a1a3c8208a47220a4ef488c8e870b8607ec6d291011b7d09468f2877f04873bcc116d185270904fe256863d027e46d2014c77b1d5a12b40148d610255083e1a48140841b0d249c04207a46e4ec20aac34904ae0cc40aa40ef81de05d20c0c4d91be503461be90c9059a034491691e8823f047c845918f12b905060a08181059108165b984f516f105060c081410022432412c86290c8a1ea4390925f201505060c0814100220ddc00386291776191477387a91c0a402c084872103fa47348de41fda38e2d2a0c0c1410b3206042dd80111d460b4c77993850c2611a421792f683f33f0c857418182820044779938508d20604327866f06ee16642cf840b0f46487424f41f3859a0aea0efc87b1bb9074e97b812f1e1106ce93b8bb48303411c30992710ad2002c93990bf0e1905fe337853d20ea02620bec5bb052d05be166858d0b763a8c93885d904dd05062cc80070282167c0b781f7043a05d431482e3048505be0fb821d09f213c431482e3048605ba0bac33b09b22a1a0b7ca8b09b22ab20a0caa70b1a167c00381408287073c5484141a32a04c43bd821d260a07da098ca8702621f9416b9197067504c627c84f11cc22aec2e08abc825316dc9de4123959626ea08fc11f09b6362208fcbcb09b22eb208bd229206902765a28d131bae4de46ee4019813a3aec00c40f59a0a456c68140bb855a45ac13040b582de1c5c269402587c600fa00cc7811e6e17fa003c0250b2a001c1a182ef004a08ac00c80b50c720cdc1aa92e5004a0bbc1aa8639068608ac19b90d102864be40a08129278900661aa8025016a18e400382ef068608ac19b90d102864be4985801910c21dcc2848819107622340bf890c806b065401a818e816b00942ca80071582006405a8e65263502d60038355004a18ec17780f504560cdc86881b325f20fea042c233010a01ca045d0a1032100969cd802480d3120417e402581ea045c00c80250b4e399437b859f00d212b425d85a72616077c0fe85a50169009608b84ad01ea01a417780250b3a09fc3268c271d4e3f2c37b402581ea01a408b835526160bbc00c8025011616a405d9092811712b47f7808b0ca23a9208bc0f500d204c431b811f05de045c0919265046a03d403481310de619541a341318032047c09189ea823f03d403482ef06aa427c3b9865103fa083c106811f0c6e08d419b92e503f1047e07a806900324c2c01293188117083c2a8855315321dca012c90d1032223441d88d1011623ca010c48b09f212d200cc0192616001a00cc0210b1a0084107800706863fbc32b80190ad2167c3b98129022e457200cc021041e001c1a1877302460084107800706861dcc02a8fef0ca21954177870106aa0bec08b83ed00321664753802522ee08b2012c53d23d610042a0401980321d72010c0210b260092042c6b9066d009600380f5010a009205dc63d0dee3a642d2904f052202e697c800a810b4d6c53d817c804b02ec0108007010a009424a830c804b008400380bb010a45dc01281fd041a4d3445f891c804b0d5407a8021000e02ec0428a7b184a099c7168f350172183c25c83e11da244143ba80251af502e600386f30ca203d43b98117004202ec04282ef01724992042c11f024612ec2578085097d02ee07a80071e6a02ec32187af086a29ec0e983d88177001c07a81230ee6079c53d86430f52412c128931a8173001c11380f505de00843b9825b0b4a0c8205bc519055102162d283f2804b05d41c18a74804304c400382ef0042190407a80b503fa02dc01280850ab215d475340b7895a12ec18781fd022e18f417786f7040a15d444140b5895a0bbc1aa86f30ca23a9c25c83d50ab2089c05d85a9084e095a010c1f3000e0bbc07a8355016e02e401080b525ca08d419e40b9816e08340fe818103e640e425d84b903be0c3205bc35503e6001c07a864105de1dcc37981170caa0a6c05b80b501721484103429b844e02ec93285a904ae183c86e40b78c8203d40038773016e077c2d4426793b227c212dc117025200b41e980b6840f14f445f41f3800e03d453d82ef06aa048c18a81e7097e12ec1f088dd101e) (q (ReplayFast.packedGroup 6 0x4d6209ec743240904ee09a83be823f0b34089c37706be0f0a072c0a326a64aca04ec0e51b8e050413881310ab6027408f84db24b22a3427a895712de044c4c3411f8282047c138809d09ea13bc61b81131959047e04e84f516e62e1c0a1883c82272fac3d387190f521c8431183891fba05d204ecbeb0f52412c3d38623028204f4072811302de047c04e844902d6441a04ec11f0262156c09d8a8d013a333c1fb90e91c5d04ee4438109023a41cc4c6411f82622574546811e8227039409e8beb0f4e1c6482087af0d1e1ea4390814104e20e8c09d816f031a30e445e88bb0226061c657418d827a03940a0813b02de05ac5f587a70e321ea4390827118c2333c0c3c38902eb43a49e686c482df45b46e1413b81ca04f45f587a720821ebc347814104e20e8c5f1885110a6044c5f18b7917d61e9c38c87a90e42188c5c6838905d604ea0b5cbeb0f5e1a3c3d487870c464aa20a1c50109ea2ee20a0c0e517763c940fe40e5826219bc0a182cd27a20504072853c8283050c166813d026205049e8416784ca3ba40c74141895605040db83a10162127c9c241438262050c16c826102aa06c47794143828604c433793d10a7a4e140db84970115050e09e820f0285055613082072169050e098813d27a205040db83a10162022a0a0c4ab0cde14e40b38580827b04c433682db027a16e49ac847102aa002a09ec14302d604f43148be502823c947ee8b18827b04f45c0416b8b4a156c0a1925902de05ac2c98e6f17d61ea4390862302ea452c7ee90e916c905d65e0925721d505ae5f587a90e2208140b58c7882df2fac3d4904b0432452c5899219161505ae2ad820518ba13d48a58afa828704c416d866d27a2050c9ac8155857612ac2c985e0828704c416d93d11cce0b2c13081af011505067928b6a827b3c94582413b991e28ec8b983268263001c0fb811b823604be0148a97000e04bc0988aab09e636ea098c12f01de2fac3d884a30f521c8438887a70c4604ec279813082772a9451b8a630a8e3d8a098ca7503ee042c656412f800e04ba01fc2e9007d04be0fb84f1021e04bc9b4806b143104be1f082e50dee072410f84be81df03bc1d18e870429048e2a28efc81eb056c09e824281df00a454b80f5069219bc3db812301de3c945a284f9145903be07a8ed301dd048e07a8ed303ed03d60918029025e0ad462680f4825f001c0fb4123800e00a48ca81f701eb19143d487a720962a5c10e936905c61122077cbeb0f5203ec56781f681cb19bc0db8541084612449c74089a0f6002c0db829d24c20ecc30b80890c1619f41d040b9878e10e204ec9f309ae276a048c5c30b5d022e133826080db125c03680e4805316342cf8091005203bc0a086410b3219c42ec809d0b760df49b8801724e2184c30b800b03a607e415d8bf101164424137409d813a19040a080ef012216642ec80b922ee05ac945909d0f4a002c15d86b90e0902e607780912016096c68383831b8d027632080ef005202442cc86712116047479a86450f5e10d434780b9013a34540fd81fd05324de419140b98b760df49b8927100162fc49ce839c813b0244077802921163cd432287af086a166470282991a0e371c60c900a8123167c0a080290b320634077809d0b760df400b81d307c202e479a86450f521ebc3d38787086610d434790410e26048c048812f01ea061c12840f59b2e10446ee4091800e03bc79a86450f5e10d43d390410e26048c34780290b760df400b81d307e205041f59251012210540989243044e45d412c80f50f560cfc1c1898481eb2f0409d907d1309024679a86450f4e41043d7868f00520df42dd80ef012245948f985c3055e0a3c12c87410b923a1407a81e31b49024632287a70e261ebc347809082473cd40918175242a05540a184f121ea385a0a1cdfb1c3a2ebc6a240b987d60fc42568e990f4a358405c409d805216640c680ef000e083479a86450f521ebc3c384350d1e050c14c809d1e6a19143d387130f5e1a3c21a80910d26170c0e7816f067e17220e7c54b0ae104b626f812c813b077c04e8187839e3632048cd77030e3a1427880908533485c0ba84f11c2e43d470e41439e6a050c09192250262104c8d4420d828200a407786f71d321dec75683eb209e045405c80231d7902e61f580b907f106368a7908b023a422425884bf07e20634195820d23d106360c68f910f461502142c32b0329083685a87a3036214ea0bacde11bb243d46e9411982324ed20aaccbd19be491466341438ce613640aa413f8ada1502098cd1f027e33ec87a8cf880530a5407785990282001c0148f350c8a1ebc34782850b3204c40038141005205d479a86450f5e1a3c21a87a90f0e0a6427c814324562ad43188ad48287083419f8142853325b427c84d9156500a669f80288263167c098428587da12e430c92f70ad2194c07d8aa7022e29d2128cdad0c62375a098c007028200a4098420d95ae43d456941fb9bde33ca0f1ccb3175e36ca0c3cdd11b6a49146d340298efe00a209fc4d9027d05be5a08cb3177e21d4685415593ba24fc43389c0827f347468c8ed91a0504be4f084d9137d04a630c812f097903be2cf813f059a055409f80ef0c8216641078141053207ec945816b07e20fac9289243047645d2077c155074605bc094815502de05042c680ef095a) (ReplayFast.packedGroup 6 0x3fd4138874684771a540708f6700b203747c380771faa030c11d84eb0336436c7d7423b88c208d683d8ffc83771a74342869711ce461c7fb8f6700b23fac78980f304f23e840bb817b05723ef40dd80f91d6e3d6c2319002816b3ec420b80b3079e41c40708f6701ba3e1c01880771faa02d43648faf046a118421f8ffc846b066c0619220816b03847b38fd52002016406e8f8700ee030c05790030a5a118c0cf86b302ee05ec05a8fbc845f18cc1c285c722bd08a612e85c306d622a425086010f861eaa0f9c5950b4626242ec81f283af075c1174227a3821a0a112c20b0585088e7a390b48427049c10942219c3213c46ea421f8c5a170c8a84217819a1aca107c0071781065e02f815900be04743944135826a0b340cb41359cce04d2106c6d900fe4ca209ac35f059a0b64239820d0269065e0cb8d58841b06c40da8c2919e9077e0169251241106a607584e90a1d03b625686350dee12ec1f58220812302440ef40a783b2460a048c0a71aca16640538d650b3a06a46b58d6f1ada02446b38beb0f4e41043d7868f0b8e41141bf88e101da33c44c88251055e4f446b140ed81da35ba085c20b005103b664d809111c2029c6b282e5070603b4832866103ce1ef43e187210946042c91e91c9151209641578273165a16ec9b540ed8122359c2e68d68814f02446b38d6f11c2326c05380ed041a35aa076c38305ca15147d4851526a21ef43e1853320961c443908e890216157405192e301da0f2422884e5063e0cb2106c8ab115a02446b38d6f11c2326c05381510b4635b20a8c38314b63c948228eef0d1a034c0cf85c721ad029e64d82e50122156c6b788e11ace22b44558cf1041e35b405386452466452c3d487af03ce2cb41a487210d1e0dd41068d6b21e64c4c0a8420da0ce171c2f39045041a4562107c2170b4635ac1b0820f1ad1085e64d80911ace0dd459681ed18f21c541e5882c841f02446b38d6f0cd2238496a90b71a9d0816567939683bf001c5d441d983ce00a2048c5951ada02440ec858d1ac907666b485471f3e35ba048c5951ada35a40f380291aca151c6b7862317d61ea43d78a190f0e1a3c2c98d6b0122353a0e4c62f22860c9a085c4a308fa128408541af8c8a2fac3128d92832b4a345ca4175842e080c0164035897612fc258803482d34d7425e4147813a0042083c4c920d904060ec8007043503be0ef905e81930d7c3db40b7823a09240ca409f8afa100a029c459088e16fa00dc03700c648ec0668fd680330d2400d866f003220d4029809f00c2309c09580f7066a0e4c05b409f80360064114866f013e02de1ca8bf2813f0d2441a80530cde1cf411381af0b4e03bc0104053897612fc30784b107de05bc57b401b8692006400d805300c24372029c241003700642cb801b0032027c1a480610976014c1ca820f0529014e1a482d9059a0cd493a80f700a60ddc09291e680a7169c849812b00a603ba04fc23b003700642d383490036169412b81e725a60e541bf8061097604249c9831b0a32027c7da8f350c8a3b745e440618c1e081200dc2270032018400d8294812f3c945f24061a5a60d241ca806106ee063c08384ba80c30d241d190fb00c1006e09292a68033006c04b80190cde0e4c192854080370d2405b80190cde025c1ca801b07621b8200dc3490cde1edc31d816f0456095c10d8ac90036014c06440b7812e00641a6839507260d2405b866f042a16a424c82608193051c79d84bc812f0064337834d0692026416d82c70a8214f404b81b5217216a205bc2db0b5100661a683490746131c00c817706ee02dc1ca80c90b5208ac0808045032a049403982d9049a4a52080c34906ee0c6c10f859081930ddc1a48768816f0d2411190f30b5100661a684c706920e8c18d8019008a3e5405b83931fc6031c080856b0c7608ac0b79001019209c41668175202d03261a483a3063609a48078225231a1c24064935e8203131c02285a905b63b3c1358f8d1296093407740b78692131c11185a905b6026200cc34d098e0d241d1831b1ede02dc2d485e30cda0b6c80b809907261edc10a826b201e00640b48f8d2002252c11a80ee816f0d2418d863b0456088c1ca80b7201e155c0808590816f088c1ca8349045640047b7831b055a445c34a8fe323963e940e493930f5a04ac02680b684470d2411590010c7605bc2b583a30636407485c8099044649d416692790dda3f1c162900e84df01cc78e8ca480c314644ea8f711fca3f240308fa6843f49d410f412189720fac09042678c323f0c81c421d843a330a132cc9320724a02130c0c109260d6482c425b8c6e1b42128d1550a4e417a121c21d0efd087e9c9818e82d709240b54107a092041a10ec4ad2282302210cc48126a1085632986570785083e1bb82cd05b2083c08390e301f21d7c8bf4193824a064c25e420f859a0b6437283b4841b0e2c961420786ee0e541de42058c3218744da41c985ee03dc0e441fd89023c820f1cb3703da2ed20efc7771da1074e1788e3508fe36620e7c2491a95072611590d0835f014c10d418d85ea4c7a04ac0950521061e93691dd066d05d62bd82b88107020c8d5416f804e0bd4113926482d7451c08e908b07de0a120a1c7bd02771c4439080e4825b0f1c096409d800e0272045cef3270a11a424b82610362022c09d41418cda))))) (q (q (q (ReplayFast.packedGroup 6 0x3f540c48fbd0332006c29181771ffe03540e086d7230e47fc0188ffe8007006c0bb852300063fec0478f671faa037c7ff8031018a3eac056869b20060da499a40df80063fec06ec055000202ce20b8467093e14742c3911a80c301847ff408f80063fec0008055007b106c08e80728007000c0638fd4800740041f08f07007a3ebc04780b31ece053400140b39f7a006c291840d1f561a6c1b480b1a50e3f52047c03d1f5e03dc0d690b4807b00f40bb80b10d4e023c2278234816305dc00d852306d24cac7ea40ad81aa3eac34b88e7121206ea02dc1531f0d006e0568fff200202cc00d8faf0186016c058815b1365036e26084c307fa11cc80140b1815a3ffc058900080b702b47ff90010166006c7d780c300b63f5406a8535033622c406e8ffb01b60f5c1ab8ffc81bb02b47ff90010166006c7d780c31faa14d4458819b01aa016c1e780db84a611d47fb90050bda117434440c380b60004204840f1ff63d9c25b824d04a636c41378feb1fee401408e8fd508ba17940cd81610e3e3e1a00dc0b3200202b47ff8001003610242078ffb1ece12dc0a6826e803740040568fff0166146c801852b136604740a680c31ece006c12f40c39ffa400c6b88717257d006e80080ad1ffe103c26084cf200614ac26e838f00363f52059d001015a3ffc20c8ffb08423d9c91d869f078202c40298234816314d47ea40af88321bda056c0010bf202b47fd80af1ffa0f1c0008407016204740a98f87007a113c1f383b90d3e3eac20f8f66816302b437b851913aa400a057c465015a499c25c40ad80024d8a046d2e71f79019e07e84b880c33d9c018c40f2001001622992da800712e437b8061236100060008f8701b23d9c02c800520063f540468fff08b6000c05880c3015e47fc34a889f0c123ef2000c00520063f540468fff0a5e116c05880c300ee075424487530ea2239c018808f00021b9a018c0311f423f540578256806302347ff800520063f54297845b0162030c01c818300623fec033904d011d019e0468fff0166112c75c8ffc8063114c82686c2800b47ac001808d1ffe13040188ffb00ce3d9c91d86950d3644b41b484cf20023ebc00292e71ff23ef40d381051faa14d47ae81771eb5019e0188ffb098202c40468fff018603647c38fd5099e40047d78535033603747d080670d4a141426e4067811a3ffc361817702f63c9c7de4031811a3ffc018845d1b624012018d0010062019c00180ad00960f3c92890be80cf00c47b38067099e3eba036c38f09b9019e7ea80b1000a41bc00dc69b23fd00167ea819b098202c40468fff018604dc2d0831b000a0e641d1801a80633f547fc80311ece037c04c900100623d9c06f8ff7074a06740338f87016202347ff853500ee16c444d889300da1f42018c19d00ce3e1c03b80b101860164018806fa24e47b2033c08d1ffe036406d8f671fee3f541d2819d00ce400200dc535241647b2001c0b1011a3ffc06180032002041c7b3806f1f0e036c7fb8fd50a6a006c11d814b038a47b47fc869b074a067496e423b9e0e117422c90051ffa132426683de838b006c0378f872002041c7b38fd5011a3ffc29a80db1fee000c783814b0d5e178c2f290050d4612b42bb414b800a006c2608fd5020e3d9c00180b10186133c7d7819b0fe1006e00d8ffb01660f3c20c83fc803740040838f6700de3e1c7ea808d1ffe14d406d8ff7000602c400d869b0d3e0da41e085ed00a640147fe83d7029602a40e283a3074a3fe41cf8f2b0afa1bba037c06f1fa9075604684551ffd01be0838f670062000c058808d1ffe47b434b88e703aa3fec11d806e83ab041c7b38031016247b434b88e7011a3ffc05784530d863c2c0ea4107815e03647c38fd5020e05dc0c1817b04a23e82083c0d91f0e02347ff81071ff6114c8008fd50a6a02c406186c30d4e1aac1b483c1091202a435e4107800602cc78383cf0836041c1fe423b889606ee2378ffc80df030c0578f0b03aa023a001c08d1ffe400c001852b2001000e0468fff2006116c0378f8701b2036c7fb814b1ece3f540468fff0162030c02c87550ea2461c373800300c5052e058808d1ffe030c24785ed0bc606ec802406f9faa400c0cf8077011a3ffc22d80b1018601bc275875101c21222037c0b1011a01647b3806f0a7622ba058c08d1ffe02cc78384072002103c2048f671ff6037c06c83cf1b623fdc7c38fd507fa40142f285350476400c058819f20da052c265805b1f5d08ee0468fff2002103c7b384091ff636c4802845d080e02cc1e783fd09823f5429a80d91f0e01dc06180af0d923ebc02d819b01ba1acc0eac2571f4102c60468fff200210247fd840f1ece012c1e780ad24a23f5429a80df0a7602c404c81d51ff1052e0468fff08b601dc061848d01c3112c11a40dd830617f493740b1815e02c405692510741023606e80e11f0e3d9c04686c681c704047fa40b5881a36c47fd408d8d2e239c0708f671faa03747c380e31fee02c40468fa103063c4c38d814b04823faa046c69711ce02d480280e11ece03747c380311faa038c7fb80c3015e095c04680f3029609c411d425782ee05ec128c7ad1f7908ee7f582a51fe906ee2be8312816b400406180e301c203747c38fd5016a3fec7b38031081a47b40dd869711ce3fdc058823b1f7a05ec0a5808d0483) (ReplayFast.packedGroup 6 0x365c2c6825d133a364a02ccd5518660164611405b81ae116c11340598b3a30c45f587af0d1e16646ad858d1856171c8229067035621ac434802922aa079c105848508f648cc57c831d23520e3202bc6330b8e0e148f74055871208a200fc4ad00521dec25c8111003d014e2e39158809b079c097404b83ce1e5a023c6db21bd01162e38123078a179a020c7a90e220c140fb4039978217345fb4037968617345a040318e5e0a4a00fc3eb1f35006e2e18f0480270e0c82240058832481a001c14f02f900067ea801f033e00dc7ff852f01aa00147c380131ff6000438f817703821b5c89f8051226600e40018fa1079e0fcc98890db1f5e49bc260858d240d004e01b80051f0e007c7ff852f20f63ff422f819f088e006c7b3801301aa12243ab83690062070201cc01f006e3ffc29780d520f63ff422f80031f42101c01c8ffb00820f1c22387668073101c01b80051f0e007c7ff852f033e000c7d0800108363d9c0238032806f015c00f80371f5e00e40018fa101d241ec7fe845f033e01f444e80c7019a3e1c0cb8f66806f00dc0228f672002016483d8ffd003e117c0cf807d0a5a085a022c03720f63ff400f845f00063e84800852d007201140d48fbc808b017c0d680ff02da3ec201cc4c11f6100ce01991ed23123d7201bc0031f4205dc0c187291f0d007e83d8ffd00063e848019001007211642308fff200a007c0228f67006647b434a912d006e3fec20b86c9079e3ebc06d926e806f400c83d8ffd007211647ff8461200a007c0018fa1008a3d9c01991ed0d360da434b83670d2a1bc4054845700020f1c1f3844f085a10ac7c3923f00fe3ef40d884770182469c7fa80371fee05dc43290d91fd50116801907b1ffa00e422c8fff0006107c0268ffb008a133c025404580063e8483d8ffd1f5e0564074804500c23e1a00fd0010006000420380b51ece027c23a84cf003e0564039404d80a6017a025cebf0d8100e60268ff9033a400c83d8ffd00fa000c7d0805b1ff601547c38039018e001402580671ece018c02f406780b201ba025c0031f4201547c38183018e016c7fd804d1ff20674801907b1ffa01f4203804b1ece01648ab86750d923eba025c40700aa3e1c002800300b63fec8018001009601cc031d2bb02b1015602d8ffb2002400c0008f0700c6101c0368f6700aa3ffc234920f00ce1ca2036c0510002103c0598ffe80c701347fc819d20f63ff403e80031f42018c7b3805900660334037406380b63fec801800300c5019e1be92fd0a6e1272031c41b0d920c5a030c44f1db5016e00191d8809b013402bc003097d0136801804d00ae3d9c21281b7000211a44628ff5049a094c7f58ff700b6070c802405b81a641ec7fe8001079a1a1a02bd003009a41ec7fe807d00063e840668fb12576130492d8fae809b4004801907b1ffa000c7d080011ffe001429a8f8700fe1b64802804d1ece00cc00d840f23da1abc7fd86950bca01443788ff722660a0414582711fea3fac0e6926a809b00147c390011ffe14d406a900300aa000403f86d9200a06dc83d8ffd08e6013406088c5053a3fd47fb85ed0bca1d6405c83ad1ff617541e7841b0d9d01568008003080e10240228ffb00a71b240ac404da0f6000436581b7118a3a42002c0031f42060c002404782ee1c7a01ec6b5278500160268ff7008e3d9c002803d00ae159c03085ad04e209d4071404d848e00f2023c24d007b00f47f580031f4201340758fbd01023ffc06580390002094c7fb827901e640047ea86a90a6a1b342f78685033e3fe415e90030db2011a01ec03d0d023d9a01ec03d1ece000c7d0804d01d23ebc0758fbd035a3ffc0658039010e000413b8f0f04c61a5c473890908da3ff2026cfff08aa3ffc06580031f4200e447540478bca4012002cfff1ff60014009c409200100167ff8ffb00063e8436186a509f6032c4718013000900f67b38feb24263fda01bc29f05563fdc7fc80d307e900c60bb810c803748ec32d80528007006c01880031f5e00dc25c853b036a3ca201bc4670062107401b86f707f900de01886e28007000c0188066800700c47fd9001000610247ff86f7097212bc77840038062000c00d8f07006e3ef401e8f67008e001c09586f70972183c30e90570a7611cc0389326807b3f540188ffb0006006c2918001007900de02690032002130c0188ffb0036148c7ea853b00aa3d9c01b806d0d35015620f86f7012101360188003054212e201bc03723d900f601b80cd00c61a6c1b4928700b500c602a90010006006c2918001079e00c47b3841b00e605347d780db01ba3ffc06184dd01221d8c28b912d0f5a0232018c03101ba3ffa018c0311f0e00f40709001081e3eac34f83c10d360da406280030036148c244845b20063d6c0588fbc807b000c000805b079e106407b8faf01f23ef40d080e72002006c29180db026644fc36b80b0806300040a98003a002006c0018f8700623fec01e8fff1faa06247de81990a4605dc06a81c10dba0f04204804d20f612242238ffc809b116411a403d80623fec0018f871faa06247de81990316006c0bb852300023c1c01e8f67006e03340e086d7230e018c20385f3181500f60018f87009a006c0008f0708ce107c89985db093d00c60018f87009a000405980031f0e01340008031007a3d9a018c0031f0e)) (q (ReplayFast.packedGroup 6 0x3867aa82a30e6e18dc1ff40bd86fa02f40c840df888243b205fcf5724d244d4936826d001602fc8b440c7818a001c06340dd8cce4b1409f8676818f169c06388451092207c42580dd0b46216a06ec07700f6120413d82b30f3e17aa06dc667022d03662cc8888818f199c7f680c681a3168c2ce8900818f01dc03d87d30f921f347a5872502ca3d1413d87e10b321f9a062c0a9012d02f67a68222815b05cc7ab409791e2022627888ce81031dbc7a5407f91b613c445e4073800e025c003914b177501b699b85251da9011e0638bba8073000c00b80110041000e25684bb00e6053c057908b000612b40c9806d0062005c01c80ad00220e648d68f6d203a4cb45068a11142a25fc2078318807301cc25684b9015e00e40938031002e011c36d83eb0c7216a2023c0171cfe000c25684b90072049c08a814f032602bc016807f03c24324023407f807202bc03f8fb9154101fe26880af00fe02f4838407f815e005c03f84ab20e101fe03986390bb212b40a780030326045400b8e7f005a12e4057908b00da00c4260808120b601fc838408180e61764256814f0006064c08a80171cfe00b450084b9015e422c03680310982418428f807f88ae1ad41018029059a034464b81d3047e3f3c7bb8fb7205a4024772912080e712b40a780af2116000c0c9806d007200c400b8141015a00449968399235a40747b6840f0be6406a036c07301b2064201cd08b015e005c2568e6d0c1641ec00590bf0d324a7426980890db23be2018c017015200c41cc92a080631bdc845877b002e18d484a80af01964bc4023858900d9000e25680810ef6049408a8189000618d437b9273079e032c01690990ca601fa001c77b024e062408a81250102422c0578017095a031400186391e4600c49d1801510f20be40ed81e1194616ec3954031829e005c3bd8189018a000c0188011073200e48d68f32807302043bd8125022a3c8c31c81270312005c256887905f2076c5bb40318132085401840038dee00e405785a900061dec01c81152116005c04080af07d605d40148221142228544e782cd265a25ac10c40038ef600e40c4908b002e051404080af0b52153c001820303f103168458017015a1dec0c482cd018a092c14640c5a116005c056877b03120b340a7872f077e194c1258f2c80730b443bd85b90312053c14b8115018a0a4c06d80170e6e03748458665015a19340f38737024a0454040802d024e057c0088259257a19fc8d684b30072407a06ed0530446002a06dc66d05aa4eca066ca411c55032e0a780af1d9a4cf2062d1f5052d02160428014802f02bc00b40b1a4da258a00bcead0dee005c33d407f83c2328a00bc59f1d5a01fc25680b122523a9c2a8814f0b76082c00b9086816334fc3098fc3095a12e41f5904f0b1a002c3bf80b1002a42f403940b180160cbc858407f80fe1bda01cc22103ea40dc01c407f9d5a0bd417b80b100fe0312058cead05ea0bdc05880c5879e00b2058c0b105de0bdc756814f121639f46a592b881630bd40a785bb044902a61b085a70cd209fc2ca92070cd23d0202cc4d520490106020864880a3189c5a4403d800e2f62012c0590152009427880510ab602c48a38249039e04741f081191d5600f406286271432165c6e840c5818a369a058c051004a13c405880a8818b28643118dac8163272c4e086270c8a28643d483e10e2212fc5e88109072e028c1804051804a13c4054805900a210548a380b70492073c844811d023240e401e8029040601ba028c02509e202a402880291362453c3c281e702120e5c182847d0f622fac32286271b59014601284f100b202a46d18dc90c4e271c3228d7f0f4e372c820821f1b9d00960628059015201ac32287a920961e9c02889e70892286472f82e103a219143d4904b0f4e11248258e5f00860f842a3878701620e5c3ed89c3255a0ba4226802480a3156c0359147016e073c08e83e100a200f47558a190b2e3852062c059015203148a380b7039e422425784b1019600a40ba806e8197016405480c51afe01ac32287a720821ebc3478e0d1c1e384c2e19165135e179a062c9e500d619143d48711005226c40f380c50f0a04241828396818b00a419081ff042242bc89c40a9818a052431386450f52412c0549368818b052426c8a870b3e2a5a02cc29500b203148b3914f228e38140ab83e114323802063c0a32015031627a84ef09ae367a02cc2950c82131c0fd8181023a12fc06284db00b1031631183e11432380401489b10187079c5dd92332015030663c900a8173397c5e040b591de084a059cacf0e6a1e548ed40b19cbe001c0f68396815b001c1b240a9809a397a04fc3e503f902560f987b2811f168c6ad405b97d6170c88187af09ee41147dd84f90d1e016c2f3406d8b361bdc03680ec811b0df404a4087869e0632042c049010901be028832a80db0fb484e405f8c9a090a02cc4d70121014e6aa80590b3a01849d780530b32042c02f4053a75e014c01481e724663262029c599021601b42c685991ab6014c0d7406d8216356c1bb866f0692017c2c684132595014e3d4871100ce32a46418b090566014c2c68ca080cf076463c406180c24e92031c1d9246501862cc810b00be16345f587af0d1e1ea43c38d5b08263eec2f38527201636046c1931d1661017e6ad8ca9166e) (q (ReplayFast.packedGroup 6 0x2b60568b310d222caa067c38301c9032e1bb91a11cb101360268c78818f027488e40c5826a044a060c0c1177502fe2a2809b10121eba05ec61d05c20c0a057c2b322062f0204dc09b004a192204dcbeb003e2fac27984f11556422c4e84087833a117406a83910136021a056cd5500e62cda024c59906963a3c41a812f0466012498790a903b6086a042cb09000e329c6aa8ca922962e1202dc617010a3bda006c00d00b502ae0068150814b003435940a1801a02aa04bc00d0bad022600682ce810f00342e94081801a10ea03fc00d0f1901f600682be80f70034869407984ce048425d40778b2a2f5a03acbdb16a23c94707405f94ca13e46564031977213e451c401f8062389c00f85a71af900c603a803116aa017c7928e1280bf007c6be83ed1e2e076400f8d7d060a11f43d886450c4a162c70d403180fa007c6be8603015e4b8432287a90f0e412c3d381f104e223d46dd8e21004a32fc22483e3089a0b9401f401f803e389c018859d1c2500c600f8e270b2a00c400f8e2713da316c81f8e0b000e2f7c02f83e1228e01ea018c9ed003e389c003807900ee37ac9b08031256101ee27b8ac280ef101c2608005800a28f200fc0771c4a4c3403b8e25003e19243d4904b0b32384c9a78dba80ef27b403b831b000e2f7c03d858d1c26017c1f28dba80f7007c32487af0d1e01ec696807f16aa40d42408dba80ff042c2f18641080e16a203bc00717be19044f68c5b00ee460c0ec8e1280f727b400f800717be19243d4871100f6079c0148e1303da2d542f88dc680f7001c03d8bde80fb042c709407b98f2332a00fc9ed00f6384c00f859d1c4d007e03d8e1311f2136400f8dea80f727b403e807b18b501f647c834f00fa389c81f86371c16192c26a864d043a37aa03ec8f909b237ac0438c0880f7001c5ef8077000e2f7c2ca8e1b0a8a01ec76883e1097212fc25381090d5901ee70d87750efa11f40bc407997be01dc5aa81ed21ca1c541e5882d00f101de203855b1c4e04c4792807680bf316c02f8e271e4a2d5400b8deb114a388202fc40711f22f4c81f83530cca017c7058e251bd6121c26a853080f3165470d4077837a2d5203ac00717bd00d600380ac806718bc7bd402d821200d2006c00d119213c4474400d801a00b43a287890a263a6c1f0871d0c921bdc012402d801a00b4019807900f6243c5f587a90e420dbc4424033801a01d43c4871d006501d603a879100ee02242c6890280ef003401680750f2201e403d80770b0e240c5f587a90e420dbc43f4077801a00b41d1891517d61ea439080a080eb01f403d854b0b6900b6006802d006719140068623018e00cc0068623111d00ce00686230c4e020456288d4805b00b401987a9000e01d446f84f1118100ce06c80070f521c847a5859917b100b603f802d0f5201dc019800d013a23fc006810b00ed00ce1ba800d013a1e1c03e807b0b66240c04b866f0065025e05f8ecc80ef01dc41087a90e4201ec41f8c8f104901de03b8007012d01de3d4851100f601dc13e81e70e423d2c006809d005221fa04bc00d013a1ea4288807700f621540678029001900b600687a90f0e025c3a2802d1e4a083a016c7a900fe025c39080a50f52412c04b802d00eb1e1c3a2872100e902b600b801880eb02b45e0402d817e01d403c807d00ee0d141a082ef1da6072c10081e7105a157c3c885430c76187c0168fc51f2606247c5402d8c7648d41ee802c814b156c03c807700f620947a5881f068a0d0476981cb02023e247df8eb10312431204bc0070f52025c0528bc10f521c84056cf4b11090296006807b133a16343c840978e42001c7a7885480ff003403f87a917d6229a044c00d00fa01ec7ce8bea80ff1c8400380ac801b0314044807f0019022605e8089001a025c27b8830812f02f40448097014a20da04bc0bd01121f2405e8089012e40fc4108595107e16743c8838507d220ca05ec00d012e01dc03d80bd019609ec235879d09ee16543c8815d11f9032e00680bd012e13dc2d188fa817b025c05e80cb01a2037490687ca81bb025c03b80bd00f6032c13d80d10b2a1e4437d90411df61fb2068c07700f609ec235879d207e16542ce87912352171c43980dd1205032e06580d101bb01dc03d81708197032c2d1886e8197168c81f87e6817b001c04b80bd000e025c42180070b2a168c42f879100ae216a05ecbbb207e0e5a006c00d017a003406e80cb102903760068077018a1fec04487ef00f609ec37d91631e961fda065c089001a1fbc04b807700f616642c7880d0f223d140f685451e7e1bfa044c00d011223dc279881a815b21147a588768113022427984f9116d022600680dd101602b42218088815b025c333800d100a02b403c807d09da032c40040898e4e022206ec00d09ee13bc40240c7800e217a05ec0070fe502962d18096814301e403d888906de228a044c00d018a01e403d87f706de1fea03fc4f91129003600688f101120036006807e806700cc47e407f9ea201fa019c4f511a500360bb80c501420034052807900fa01ec2918667018e0df405f9357211a02f414480df1f8206247d18fdb01ba1504203803303823dac36b842509f6238c80940bd817a21f406fc66701bd02f6333853d00ee01f405e897106fa02fc846828705063e3c138852302ee03847cb81391f05) (ReplayFast.packedGroup 6 0x180c0f592a9264a22d437c407580aa007c311805f0062018c1be809b0f5e1a3c3d487870e421c440678d231a4e4aa4682406380aa017c03a80c300c602545908b4f003e170c0098b0c812b015402f8f251a460254706406381a2007c03a805501361ea438880c318f23314881805501361ea438880c318f20bec03a8b0d0566018a068c1d900a9030e03a805500be001c5cd8bc115d602561599103003d01d603a800717b501d602a82fb00ea076402a809b0f521c4404a40ad97d61ec425187a720821ea439092e320fa296c76a91c90026069406984632321025663c8cc680c7017c5cd8c791911017e02f809513de018c166805f012a33040038bd500aa007c018837727a20dfc056406380be0254660800717aa015400f803106ee018c5a640ad82764b5a031c0631c19025602a803106ee02741a480950cde3f442b1820702a902560038bbb2016017c02a809b0f52412c3d3801f0c46381405687f480f34b2401a405f80be0154018810b0ab6001c00f83770b322f6c5a88e1d011e018e5f587a90e4241cc9a991bc80bf015400f800700be030c014405f80aa007c018800706ee19bc93b8bc100c6331202bc5a50019015600f803100ae000c6f4862d000e2f7466482e500aa384470f854700be1c3c0518109164a12fc035c4a707c21a2a02fc0551c22015c0188e1f0a8e000c6f4862d000e2f7466482e5255e129c59280a30e2a0f2c22440579b8a00c402b800d02d627aa02bcdb900aa38441f2800717ba2d4c0f68e731991015670f80550b32388a02ac0550b1a08840188db90006167c00f8de9001a18c41e28ed880ab00c45a985991c46332400f8e1f000e2f74172822900aa0dfc1c18c591a560d2497f8dc48063017c010806b00ae40fc0188a4f09f230da018c05700d6199c01880d1003e2914841810909760d8c30786d080d724ac27c89c280bf04c400381f700d6017c55c80290b32079c55f86450f521ebc3888433060a04243bd8785097e2ab400683e109b2104454e405f991a017c097820309f2270c45c807880bf166402f812f03ce026c3d487b10e22128c182809509f203ec0c28d0481a3017c53a40b381a601fa056c5471ec1025e2ce89e4812b13e46db40918b4e0032047ccc7010b1664660405f806202a4010801f025e079c919805e80c32d3c8a58e0c8063001c01840578af24c22029c59917a900ce0988a96801b003401993ac801b165400640438bb20e6a019cc9f00a6010c019800d000e2b942d180611ab6355404a819507d1014e00685a300a6015c6ad81030f7a412c38880a30212003425f859d07c23b446aa405780862c240298c99010a356c2e3831b0ad6410c1be8033001a42342ec81f317223d22029c053010a356a029c043001a015c57c82a70086015c584838307d2014a02bc5c70bc615ac019800d00ae023c1be86590bb23d2479e8351001a07cc5c8408f91423a7c0064057801a199c9de800d0cd2199c32a904301a24e9a021c057010a356c021800d00a63b2c0f682e105ca2fec31b835103c9015e00380851ab6171c021862b001a2dc45c28057069a2e5202bc2b32525010e02b80611aaa001c00691b9008502162d1800c80af003402b808e80c31674006404381522e52019c0610086195c327800d015a1e842dd8d5b1aaa001c5ca8b85176a2f045d38091010a2dc401990f0810b02140064033856e170c1c1862f05d646bc0198fcd03921ef40d181cd0f0e42dc04b842d2409024605685bb00c2001c5da8043172a2e141c18657001a193c3d08d551ab64b4404840ad80c200340038b8515ca2ed42d1804300c2001c5ca8383001a356c15983a90e66410491880918b2a2ec2030c0430122340403080530cae003432780611aaa45846ad8043012233ec3298ecd16360b8c02a8c828123195c32780611aaa194c7668b2f0122195c32780611aaa00348b08d5b0566014c11790f10b2a363a048c657001a193c0308d5522c2356c3298ecd166e365c159809125da32a2048c05300c30034047806101222cdc0218d01001a02cc5678d870f2a036a048c043012233bc006808f012201840568b2a81a30e0c0a19230815b081404885c7001a16546ab4091801a023c04884f500c2003405683510b2a034406c85c704090366006825b1b010346006825b166102b60308b2f056607b416e86bf17f5024603080430ca6003458d81ed0b2a3a7c67c8b9125a1021631b86531d3901862ad932d037a2a1a007c0d7001d010e054800da75e001c030800d1aaa026c3d4904b010a02e45da8bc103ce3a6c021809b0f52412c74d83e10f4e41043d7868f0f0e1bdc04880ad1ab64cb46bf812e810b4ebc0068d55023602140de932c815b3a6c2e191a3043e04f2042d3af001a355405686231e4a026c3d4904b0f4e2cd474d854707c24ab404240ad9aaa180c0f3812f1aaa026c3d4904b1b2e3a6c1f08547000e180c0f187110f4e000c30380910c4e4abc654400da75e0184006855b014e014a006c5991ab6001c4238bc1015a28d40068bb4815b001c5e085991ab602b43378377036502b6003810b15ca2f042cc8d5b172a0acc8818bb480c302b40308d54815b4ebc0a38007127a362c0568d5b0b264e548749042815b4ebc04d87a920963a6c1f08547000e362c3d7868f0f4e156c03980ad002e024431392ad2085)))) (q (q (ReplayFast.packedGroup 6 0x3ac050400f801602741a48007002a2bcc05f8aef045600045718bc1013a026c3d7868f0f521e1c18d83a323464c940079102802b002c04e809b0f521e1c390904b159e005401b800706922f0405c8e9b0b8617142e081ef03d221745f7822b00022e4c76093bf04ba1ba422683c70b0a022421b82ed02c60dc201bc09b0f522b3c01e401581361ea4567803d0016001c04d87af0d1e17a42f380d70f522b3c3c3904b07462f0405c93c91441004e9718ed509c2007a005c0130016010403940139e4a002e00580311639002e00580410026002c0988015129900be2a486a1255d004e009809b0f62128c3d390410f521c84388800b0a4604c40bb8623005e2c5441180370d1a0ebc8ac83b7070e172c06a80a4806f004c0058131028e026c3d487110e421e9c820802f162a02fc588822b0c460c6c15b803f214e197c1c385cb006d00fe009800b0a4604c404d87a90e221c843d390410f62128c0178b15056e208c0bb803f208a0eac2e5819f014900fe009800b0262051c04d87a90e221c843d39041005e2c5415b80bf162208ac3d7868f06360e1c32e85e708b600de0408001069e0c02017c0cf1daa1954941400b81361e9c82087a90e22004c003802f16b6188c805838300da1eac5dd882f00160302017cb5916da01b458a40138262164c0178013003d00be0258073159e00fa009c02f09e201145a28b0b006e004a025c7a90135011601f8f25160e164c8748b22808304c401fc01527360e5a017c4ef16790056845914700de02da005c1eb01590026004864d04aa1eda004c0090c9e0ddc166828f23ba193413883a3047208dc02e81d7077e1adc8cc806500f50026326811f049a0054017800b08520022017c64d0c9e09c41bb83a301960ecc118816703ae024c11c802f23321adc106824f007e178c238807d08be08f201fc02f07460b0422b807a807719bc16693d1000614f40db822c80232d945b48b5d017e2daa006c03b001a159c008803b03ce001c25f86f7021200940204011801a042c008903d000e0e5c00680a7007600440f38045021200fc1644045860a11f43d88beb130100fe1bb804f0cde4a14899828b247100ee014800c806313c400f400d8022003404e85aa801b003481e803a801b00c40638031013a444c018809d001a2b344de400d8062126c04e80cd001a00c4166809d04e201a401f90c30036372400d84f51c5100fe0bb83a306be02647f0901506fe034c777819f037e071c15c403180761d6c01d8031013a003401f8e431b9e027463686290c8a1ea41ba8481076e0abc9e8837f0276336a01fce3f0bb63b3c960801f095645a46e7843104aa08f201dc031013a04bc0f39183225500c601d809d2291007e01f859d00a601540068031007e007c23c92c51a42121c2d18d28803f014c018801f009634a200fc0530062348c00f80571a49007e022801e80a702a401f404387d60fc49284031800e00c401f80430b3a2f52021c007006200fc03b8031007e168c5ed801f07d200c41c18b8a806300fc029801f00b20e1431782e3008600c402f93330cce422425380610b06151c70240618062422c01f85950621017e029801f00b218bc171804300621514844806b228d016601f85a3007e169c01f804300be40fc0308353006200348458e070a32379c262805880c3010c02f8053007e0d4c81f801f0062422c8a3851907c2169c2ca800d0f7637947018ded00b1017e0298043007e017c2d18c5680bf00fc02f859518a5017e02f8c4f003e00c4030850321163112030d33f01dd017e01f801f258a3c642d1859508f213f462b8ec918a5014e018803f0086014c02f86552665017e018803f023a422c0c788631291015e2ca803e80ab169c01f404380aa010c4a081ed138600fc02589e90566027c0484055812e00fa021c2711386250401f85a30062279c00f803f13d2170c27a89e300aa27947d68589008501564f389e90b8600fc2a38a230121014e02989ef0b3a00fa029d20d007d012e2d1803f803e015402b803f2296014a01fc03f0b32015c025806104ba015402f8d23000e41f45ea4061810a00fa02bc03f0bc6015c0478057006201841be805501361ea4390871100be014c63c81e70052033c691405380ae001c029803e80af001c025805501361ea4825803f00c601d402b8bb880eb012c02a809b0f52412c74d83e10a8e1e9c31192ac80c7012c02a809b0f52412c01f8cad00af486402b4061961a017c590805514b6026c3d884a32392034c41587a720823b540cf803f0bc6004c02585d100fd012e031804b00aa018410740638b3200fa025c0631c1a015401f859301361ea4825804b1b6a38549a784950019012e03a80310006015404d87a92096025402a803f0062164c3118daf2016380c46c80ab269e43e45dd804b0019025604d87a7208213d465693311b3d01d602f8d2680c7042c02a403f80aa018c085803f00ea001c5ea407580aa007c311803f01361ebc34787a90f0e01d40038bdb25522ee203ac20f007f00c4031837d04e2015402f809b0f521e1c390871120961e9c00f862300ea34a44768e1d1c1e180c2a38e9b03e20f846db8607019e0f8c226803f067101d603a8cc500be015400f80751912440c15b8cc100c6015400f862301361e9c82087ab0f5e1a3c8d191650356116c13887a90f0e) (ReplayFast.packedGroup 5 0xd2400b80071e720062007c34906ea0b3400380830032193c3058617051e05bc0c340098636026c3d787b10d1e128c8d490351e22021c8b74003860231e41cb4001806200042ad8003013a026c3d4904b0e2204c45998009001e005400d81e70ac2397c79880b907c2232c31d80bd0021006e1668009010600d496480b10191005600781310006026c3d4904b000212bc25882cd002a020c0469038802b079c1048e5f1195003e001809d026200042ad800f0c1e00ac0138023003a002401a834903be436c8f4400f8046000c0008131001202742ad8035151a17ea001c131028e026c3d4904b0006187417082ef001e0b9c5e0400f81361ea4388909680070054001809b005e001c29187a90f0e412c000837d02ee190401c8025001e3a6c2e1801b0d26481422d812c805f1e9c82087a90f0e000432080390006009401785c3007a1a4a017c02f1a19005600a800106fa001c007401581361ea48258e5f03ce1d345e3809b0f52412c74d83e11976026c3d48711275100460b4861e800700540008131000600442c980371a26340c6858beb0f4e4104686801f0a0e1db201bc009028100460008131000600542ad88cd1a1e378404e8009007600441bf82cd00f1005601b8015197500de00a80371bc2164c8748dd6806f00540038bc6802b0e8c5f587a720821ea48258641000200e400a802f0a8e3a6c72f83e103ce04bc05a900b0c464ab45dd402f9b4e37049988cb4802b0e8c5f587b109461e9c8208641000200e41388015118e369c65a8ed5249a4724286850b016500565f587a720821ea439087112096000474d8e5f07c2079c09780b5002a176c2c9801f0c2a12f47a181091966028c5df4015996e004c5ec40119b521cec6e1400f81361ea43908711196a2f0468680cf1bb9002e6598c79177d0006005809d0002003c00880070692026c3d48711251e2f040268b128023001c007809b0f522b3c5e0400f8016026c3d4904b1cbe079c000800f00e604bc5668942801f000400582db013a0d2404d87a92096397c0f39381025d000600a809b0f52412c3d3800700022f645b68623001e151c74d83e1255a2c52007c01516d2000600a800f16d60004589400f802a026c3d7868f0022179c00787a90e22412c3d385471d36170c1f08b1901460424956878b00a10046007801501361ea4388904b006e028c08480010ffe2daa000c00f0016027404d87a90e2231e40f8801501460d24390904b0f4e0c6c2ad8623005e00fc0008010807f026c3d487870b86477c01ed20509be007a01bc00b002a026c3d4878720960e8c58c8b131cbe4c947389102800308ac00080bb0e92)) (q (ReplayFast.packedGroup 4 0x7dc033810e800300042cc800e8003007c000800b11860044006810b09e2000c04d87af0d1e1ea43888007112e2334414884d11961f148d480670b860022005c01f001e0054014821103fe40e40f3810b0022003404d87a90e22001c27882650026005c31d801900ce002c65a8f4319750066001800717b22e5c57380af178d005e00b861e802700a40f3810b0022003404d87a90e22000c0038043017a1bdc5ec8bc100262e5a00bc1e7001a000c125805a802b00a4085800703ba04a2009c09b0f5e1a3c21a858d002618c4078401381361ea43888007001500462cf800f803e000c04d87a720821ea43908001000e13c46848cb1177a004c6e74003801e000c008837701361ea43888007005a011a008c01f00060e8c98040038cde15040088349106a026c3d48711000e04bc0f3800300220d2441a812f002a19bc007813f002e09142fa804902fd005e74780f4802b00441a488350b3e00ca008c00d1cfe00442cf866f001e00cc1bb808a802300342cf800113dd003e000810b001e004401d89bc802300040858a96801f003c006810b000217c41af8071258e4472007c01103ce04bc166801103ce003c8f2810b0036423c8f44011801e17c404d87a90e22001c060400f8216005c0038001004a003c0f380111102215c91989048023) (q (ReplayFast.packedGroup 3 0x18b41c1800300021eac3de872106da007c28384e7002d00060058013001e007c0048383003a006c1728001002a000c2a384f1002218b42548582804300c4008401d802a008400f400980620022005c0310015003e018800e8037001c00c4013803a004a00ac023002a008c845801a80471dec2ce86f70b4e4cea006c4f10019005e88580168043141c2788010803b02a400a8ef30cde0314054801a802f163400b4001800206e200dc00113d500660008bc4802f0004110401580020082009c0011b8900460008daa801f0004688400d8002377a005c0011bc500260008cb88007376c000c00f01361ea43888001000e) (ReplayFast.packedGroup 1 0x42d380010b2a00540024001800e004c0078019002a0024172800100060082000c0010b32003400f40038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34469 : (runProg 6 (evenMask 217) (s34469,get4 s34469 0) p34469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h12 h23 h28 h30 h46 h64 h80 h84 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4087,(R (R Z7593 u28 28) u108 108),(R u1 Z3 1)⟩,⟨Z895,(R (R Z4893 u12 12) u127 127),Z895,Z895⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5424 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u57 Z2939 57),(R Z5817 u109 109),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4400 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z4987 u117 117),Z1105,Z1105⟩,⟨Z2042,(R Z5508 u127 127),Z2042,Z2042⟩,⟨Z3324,Z6048,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),Z4683,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5218 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z5597 u127 127),Z2404,Z2404⟩,⟨Z3531,Z6400,Z3531,Z3531⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4812 u12 12) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1554,(R Z5326 u127 127),Z1554,Z1554⟩,⟨(R u116 (R u99 Z2647 99) 116),Z5688,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3786,(R Z6934 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4195,(R (R Z7755 u28 28) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4929 u109 109),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5442 u127 127),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z3018,(R (R (R Z5834 u109 109) u117 117) u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),(R Z4456 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5006 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u102 102),(R Z5527 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3372,Z6136,Z3372,Z3372⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z4737 u12 12) u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1358,(R Z5239 u109 109),Z1358,Z1358⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5625 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3591,(R Z6480 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z4832 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5348 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2709 116),(R Z5718 u102 102),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3835,(R Z7097 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4252 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4950,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5461 u102 102),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z3071,Z5860,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4531 u102 102),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5034 u109 109),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2189,(R (R Z5560 u93 93) u109 109),Z2189,Z2189⟩,⟨Z3422,Z6232,Z3422,Z3422⟩⟩,⟨⟨Z535,(R (R Z4776 u12 12) u109 109),Z535,Z535⟩,⟨Z1421,(R Z5263 u102 102),Z1421,Z1421⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z5645,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3633,Z6580,Z3633,Z3633⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4850 u12 12) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1657 u80 80),(R (R Z5369 u102 102) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2826,(R (R Z5734 u102 102) u117 117),Z2826,Z2826⟩,⟨Z3884,Z7337,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4313 u93 93),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1046 u23 23),(R Z4967 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1993 7),(R Z5490 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5972 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4628 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5056 u127 127),Z1235,Z1235⟩,⟨(R u46 Z2299 46),(R Z5579 u93 93),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3489,(R Z6304 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z609,(R Z4794 u12 12),Z609,Z609⟩,⟨(R u84 Z1438 84),Z5301,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5672 u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3716,Z6765,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4875 u12 12) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5751 u102 102) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4027 u12 12),(R (R Z7448 u28 28) u80 80),(R Z4027 u12 12),(R Z4027 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4093,Z7626,(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R (R Z4897 u12 12) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1829,(R Z5429 u93 93),Z1829,Z1829⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5821 u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z259,(R Z4411 u93 93),Z259,Z259⟩,⟨Z1112,Z4993,Z1112,Z1112⟩,⟨Z2052,(R (R Z5513 u93 93) u109 109),Z2052,Z2052⟩,⟨Z3328,(R Z6064 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z440,(R Z4709 u117 117),Z440,Z440⟩,⟨Z1322,(R Z5223 u93 93),Z1322,Z1322⟩,⟨Z2415,(R Z5602 u102 102),Z2415,Z2415⟩,⟨Z3547,Z6416,Z3547,Z3547⟩⟩,⟨⟨Z683,(R (R Z4817 u12 12) u93 93),Z683,Z683⟩,⟨Z1566,(R Z5331 u93 93),Z1566,Z1566⟩,⟨(R u116 Z2694 116),Z5695,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3805,(R Z6972 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4212 u102 102),(R Z7772 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R Z4933 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,Z5448,Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z5839 u117 117),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4468 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z5010 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R (R Z5531 u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,Z6168,Z3378,Z3378⟩⟩,⟨⟨(R u106 Z486 106),(R Z4742 u12 12),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1364 u28 28),(R Z5246 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2458 46),(R Z5629 u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3596,Z6500,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z4836 u12 12),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5354,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2713 116),(R Z5722 u102 102),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3859,(R Z7141 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4267,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),Z4954,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u46 Z1926 46),Z5476,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5864 u117 117),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4539 u102 102) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),(R Z5038 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u99 Z2226 99),(R (R Z5564 u93 93) u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3441,Z6248,Z3441,Z3441⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4780 u12 12) u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1425 84),(R Z5284 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2515 57),(R (R Z5649 u117 117) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,Z6600,Z3656,Z3656⟩⟩,⟨⟨Z811,(R (R Z4854 u12 12) u102 102),Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z5382 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2831,(R (R Z5739 u102 102) u117 117),Z2831,Z2831⟩,⟨(R Z3983 u12 12),(R Z7359 u28 28),(R Z3983 u12 12),(R Z3983 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4321,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1072 u117 117),(R Z4973 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2012 71),(R Z5495 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3303 126),Z5988,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4635 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5199,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3500,(R Z6328 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z623,(R (R Z4799 u12 12) u93 93),Z623,Z623⟩,⟨Z1464,(R Z5307 u117 117),Z1464,Z1464⟩,⟨(R Z2611 u122 122),(R Z5676 u117 117),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3739,Z6818,Z3739,Z3739⟩⟩,⟨⟨Z871,(R (R Z4880 u12 12) u109 109),Z871,Z871⟩,⟨(R u106 Z1740 106),(R Z5407 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5794 u109 109),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4041 u12 12),(R (R Z7479 u80 80) u108 108),(R Z4041 u12 12),(R Z4041 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,Z7659,(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z4901 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5434,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u121 Z2957 121),(R Z5826 u109 109),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R (R Z4420 u93 93) u127 127),Z270,Z270⟩,⟨Z1125,Z4997,Z1125,Z1125⟩,⟨Z2061,(R (R Z5517 u93 93) u117 117),Z2061,Z2061⟩,⟨Z3339,Z6092,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4720 u117 117) u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1336 u122 122),(R Z5230 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2425,(R Z5606 u102 102),Z2425,Z2425⟩,⟨Z3564,Z6440,Z3564,Z3564⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z4822 u12 12) u93 93) u117 117),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1579 u23 23),(R Z5338 u93 93),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u116 Z2698 116),Z5699,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3824,(R Z6988 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4227,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R Z4938 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,Z5452,Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z5846 u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4487,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z5024,Z1196,Z1196⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5536 u93 93) u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3385,Z6184,Z3385,Z3385⟩⟩,⟨⟨(R Z514 u12 12),(R Z4746 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,Z5251,Z1375,Z1375⟩,⟨(R u46 Z2467 46),(R Z5634 u117 117),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3613,Z6532,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4841 u12 12) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1634,Z5358,Z1634,Z1634⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5726 u102 102) u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3864,(R Z7238 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4285,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4959,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u46 Z1935 46),(R Z5482 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3199 126),(R Z5869 u117 117),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4548 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R Z5046 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u99 Z2235 99),(R Z5569 u93 93),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3447,Z6264,Z3447,Z3447⟩⟩,⟨⟨Z580,(R (R Z4785 u12 12) u93 93),Z580,Z580⟩,⟨(R u84 Z1429 84),(R Z5289 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),(R (R Z5655 u102 102) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z6664,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4858 u12 12) u102 102) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5389 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2839,(R (R Z5743 u102 102) u117 117),Z2839,Z2839⟩,⟨(R Z3997 u12 12),(R Z7392 u108 108),(R Z3997 u12 12),(R Z3997 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4360,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1076,(R (R Z4978 u93 93) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3315 u127 127),Z6012,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4643 u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1270 121),Z5205,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5589,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3517,Z6352,Z3517,Z3517⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4804 u12 12),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5315,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z5680 u109 109),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3756,(R Z6845 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z884,(R Z4884 u12 12),Z884,Z884⟩,⟨(R u106 Z1758 106),(R Z5412 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2914,Z5799,Z2914,Z2914⟩,⟨Z4056,(R (R Z7527 u28 28) u108 108),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,Z7704,(R u65 Z20 65)⟩,⟨Z910,(R Z4923 u93 93),Z910,Z910⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5438,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u121 Z2961 121),(R Z5830 u109 109),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4440 u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5001 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,(R (R Z5521 u93 93) u102 102),Z2076,Z2076⟩,⟨Z3353,(R Z6112 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z477,(R Z4731 u127 127),Z477,Z477⟩,⟨(R Z1340 u122 122),(R (R Z5234 u93 93) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5620,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3572,Z6460,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4827 u12 12) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5343,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5705,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3829,(R Z7005 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4244,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z4944 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,(R Z5457 u102 102),Z1894,Z1894⟩,⟨(R u121 Z3058 121),(R Z5853 u117 117),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4524 u102 102) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5030 u109 109),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5540 u93 93) u102 102),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3412,Z6200,Z3412,Z3412⟩⟩,⟨⟨Z519,(R Z4768 u12 12),Z519,Z519⟩,⟨Z1390,(R Z5259 u102 102),Z1390,Z1390⟩,⟨(R (R Z2501 u108 108) u110 110),Z5641,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3617,(R (R Z6556 u28 28) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4845 u12 12) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z5365 u102 102) u109 109),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2813 126),(R (R Z5730 u102 102) u109 109),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3880,(R Z7287 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5486 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z5956,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4621 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5052 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2250,(R Z5575 u93 93),Z2250,Z2250⟩,⟨Z3472,Z6284,Z3472,Z3472⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4790 u12 12),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1433,Z5295,Z1433,Z1433⟩,⟨(R Z2556 u117 117),(R (R Z5659 u102 102) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3694,(R Z6692 u108 108),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z843 65),(R Z4871 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5393 u109 109) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5747 u102 102) u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4016 u12 12),(R (R Z7419 u80 80) u108 108),(R Z4016 u12 12),(R Z4016 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z4983 u109 109),Z1088,Z1088⟩,⟨Z2030,(R Z5504 u117 117),Z2030,Z2030⟩,⟨Z3320,Z6032,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4648 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u93 93),Z5210,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5593,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3524,Z6368,Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z4808 u12 12),Z653,Z653⟩,⟨(R u126 Z1544 126),Z5320,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z5684 u109 109),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3778,(R Z6878 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R Z890 u20 20),(R Z4889 u12 12),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u99 Z1805 99),(R Z5418 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 Z2921 116),(R Z5810 u127 127),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4069,(R Z7588 u28 28),Z4069,Z4069⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4088,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨Z897,(R (R Z4894 u12 12) u117 117),Z897,Z897⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5425 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u57 Z2941 57),(R Z5818 u109 109),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,Z4988,Z1106,Z1106⟩,⟨Z2044,(R Z5509 u93 93),Z2044,Z2044⟩,⟨Z3325,Z6052,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4691 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5219,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2407,(R Z5599 u102 102),Z2407,Z2407⟩,⟨Z3534,Z6404,Z3534,Z3534⟩⟩,⟨⟨Z663,(R (R Z4813 u12 12) u93 93),Z663,Z663⟩,⟨Z1557,(R Z5327 u93 93),Z1557,Z1557⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z5689 u117 117),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3787,(R Z6940 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4197 u93 93),(R (R Z7759 u28 28) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z942 u20 20) u23 23),Z4930,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u116 Z1856 116),(R Z5443 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z3019 57),(R Z5835 u109 109),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4459,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5007 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,(R (R Z5528 u93 93) u117 117),Z2081,Z2081⟩,⟨Z3373,Z6148,Z3373,Z3373⟩⟩,⟨⟨(R u106 Z482 106),(R Z4738 u12 12),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨Z2454,(R Z5626 u109 109),Z2454,Z2454⟩,⟨Z3593,Z6484,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R Z4833 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5349,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5719 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3837,Z7112,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4255,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),(R Z4951 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5463 u102 102) u127 127),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5861 u127 127),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4532 u102 102),Z334,Z334⟩,⟨(R u84 Z1209 84),(R (R Z5035 u109 109) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2196,(R (R Z5561 u93 93) u109 109),Z2196,Z2196⟩,⟨Z3425,(R Z6236 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z538,(R Z4777 u12 12),Z538,Z538⟩,⟨(R u84 Z1422 84),(R (R Z5264 u102 102) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2507,(R Z5646 u127 127),Z2507,Z2507⟩,⟨Z3635,Z6584,Z3635,Z3635⟩⟩,⟨⟨Z782,(R (R (R Z4851 u12 12) u102 102) u109 109),Z782,Z782⟩,⟨(R Z1658 u80 80),(R Z5370 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2827,(R Z5735 u102 102),Z2827,Z2827⟩,⟨Z3886,(R Z7353 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4316 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1047 u23 23),(R (R Z4968 u93 93) u102 102),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1997 7),Z5491,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z5976,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4631 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5194 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2300 46),(R (R Z5580 u93 93) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3493,(R Z6308 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z618,(R (R Z4795 u12 12) u117 117),Z618,Z618⟩,⟨(R u84 Z1440 84),(R Z5302 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2589 116),Z5673,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3725,Z6767,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4876 u12 12) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1718,Z5400,Z1718,Z1718⟩,⟨Z2878,(R (R Z5752 u102 102) u127 127),Z2878,Z2878⟩,⟨(R Z4028 u12 12),(R (R (R Z7449 u28 28) u80 80) u108 108),(R Z4028 u12 12),(R Z4028 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4095,(R Z7639 u108 108),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),(R (R Z4898 u12 12) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,(R (R Z5430 u93 93) u127 127),Z1831,Z1831⟩,⟨(R u121 Z2954 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R Z4412 u93 93),Z267,Z267⟩,⟨Z1114,(R Z4994 u109 109),Z1114,Z1114⟩,⟨Z2053,(R Z5514 u93 93),Z2053,Z2053⟩,⟨Z3331,Z6068,Z3331,Z3331⟩⟩,⟨⟨Z446,(R Z4712 u117 117),Z446,Z446⟩,⟨Z1326,(R (R Z5224 u93 93) u102 102),Z1326,Z1326⟩,⟨Z2418,(R Z5603 u102 102),Z2418,Z2418⟩,⟨Z3548,Z6428,Z3548,Z3548⟩⟩,⟨⟨Z695,(R (R (R Z4818 u12 12) u93 93) u109 109),Z695,Z695⟩,⟨Z1569,(R (R Z5332 u93 93) u109 109),Z1569,Z1569⟩,⟨(R u116 Z2695 116),Z5696,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3806,Z6976,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4221 u109 109),(R Z7787 u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),Z4934,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1873,Z5449,Z1873,Z1873⟩,⟨(R u57 Z3029 57),Z5840,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4477,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u71 Z1175 71),(R (R Z5011 u102 102) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2105 u42 42),(R (R Z5533 u93 93) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3380,Z6172,Z3380,Z3380⟩⟩,⟨⟨Z487,(R (R Z4743 u12 12) u109 109),Z487,Z487⟩,⟨(R Z1365 u28 28),(R Z5247 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2459,(R Z5630 u109 109),Z2459,Z2459⟩,⟨Z3609,Z6512,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4837 u12 12) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5355 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z5723 u102 102),Z2735,Z2735⟩,⟨Z3860,(R Z7178 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4271 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4955 u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1928,Z5478,Z1928,Z1928⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z5865 u117 117) u127 127),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4540 u102 102) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,Z5039,Z1217,Z1217⟩,⟨(R u99 Z2230 99),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3443,Z6252,Z3443,Z3443⟩⟩,⟨⟨(R Z545 u67 67),(R Z4782 u12 12),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1426,(R Z5285 u109 109),Z1426,Z1426⟩,⟨(R u57 Z2518 57),(R Z5651 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z6628,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4855 u12 12) u102 102) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1677 1),Z5383,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2833,(R Z5740 u102 102),Z2833,Z2833⟩,⟨(R Z3991 u12 12),(R Z7361 u28 28),(R Z3991 u12 12),(R Z3991 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4323,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4974 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),Z5496,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3304 126),(R Z5992 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4636 u109 109) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5200 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R Z5584 u93 93),Z2313,Z2313⟩,⟨Z3501,(R Z6332 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4800 u12 12),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5309 u117 117) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2613,Z5677,Z2613,Z2613⟩,⟨Z3742,Z6823,Z3742,Z3742⟩⟩,⟨⟨Z873,(R (R Z4881 u12 12) u109 109),Z873,Z873⟩,⟨(R u106 Z1746 106),(R Z5408 u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5795 u109 109) u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4043 u12 12),(R Z7491 u28 28),(R Z4043 u12 12),(R Z4043 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u117 117),Z7661,(R u1 Z16 1)⟩,⟨Z907,(R (R Z4902 u12 12) u127 127),Z907,Z907⟩,⟨(R (R Z1841 u35 35) u52 52),(R Z5435 u109 109),(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,⟨(R u121 Z2958 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,Z4421,Z287,Z287⟩,⟨Z1126,(R Z4998 u117 117),Z1126,Z1126⟩,⟨Z2064,(R Z5518 u93 93),Z2064,Z2064⟩,⟨Z3341,Z6100,Z3341,Z3341⟩⟩,⟨⟨Z472,Z4724,Z472,Z472⟩,⟨(R Z1337 u122 122),(R (R Z5231 u93 93) u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2427,(R (R Z5607 u102 102) u127 127),Z2427,Z2427⟩,⟨Z3566,Z6448,Z3566,Z3566⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4824 u12 12) u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1584,(R (R Z5339 u93 93) u127 127),Z1584,Z1584⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5701 u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3826,(R Z6995 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4231,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z4939,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1885,(R Z5453 u127 127),Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z5847 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4492,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R Z5025 u117 117),Z1197,Z1197⟩,⟨(R u121 Z2123 121),(R (R Z5537 u93 93) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z6188,Z3386,Z3386⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4747 u12 12) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,Z5252,Z1384,Z1384⟩,⟨(R u46 Z2469 46),(R Z5637 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3614,(R Z6536 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R Z4842 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z5360,Z1637,Z1637⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5727 u102 102) u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3866,(R (R Z7253 u28 28) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4287,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4960,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1937,(R Z5483 u109 109),Z1937,Z1937⟩,⟨(R u126 Z3201 126),(R (R Z5870 u117 117) u127 127),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4551 u102 102) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5048,Z1222,Z1222⟩,⟨(R Z2238 u108 108),(R (R Z5571 u93 93) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3469,Z6272,Z3469,Z3469⟩⟩,⟨⟨Z586,(R Z4786 u12 12),Z586,Z586⟩,⟨Z1430,(R Z5290 u109 109),Z1430,Z1430⟩,⟨(R u121 Z2542 121),(R Z5656 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,Z6672,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4868 u12 12) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R Z5390 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,(R Z5744 u102 102),Z2842,Z2842⟩,⟨(R Z3999 u12 12),(R (R Z7407 u80 80) u108 108),(R Z3999 u12 12),(R Z3999 u12 12)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4367 u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1077,Z4979,Z1077,Z1077⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5501,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3317,(R Z6016 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z404 1),(R Z4644 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),(R Z5207 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5590 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3519,Z6356,Z3519,Z3519⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4805 u12 12) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u126 Z1539 126),(R Z5316 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2635 u52 52),(R Z5681 u109 109),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,(R Z6852 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4885 u12 12) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u102 102),(R (R Z5414 u117 117) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2916 116),(R Z5801 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4059,Z7538,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u127 127),(R Z7736 u28 28),(R u65 Z21 65)⟩,⟨Z915,Z4925,Z915,Z915⟩,⟨(R u99 Z1848 99),(R Z5439 u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2962 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4441,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5003 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u102 102),(R Z5523 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3355,Z6116,Z3355,Z3355⟩⟩,⟨⟨Z478,(R Z4732 u127 127),Z478,Z478⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨(R Z2449 u109 109),(R Z5621 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3575,Z6464,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),(R Z4829 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5344 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2706 116),(R Z5706 u127 127),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3830,(R Z7031 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4945,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1895,(R Z5458 u102 102),Z1895,Z1895⟩,⟨(R u121 Z3059 121),Z5855,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4525 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5031 u109 109),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3413,Z6212,Z3413,Z3413⟩⟩,⟨⟨Z522,(R Z4769 u12 12),Z522,Z522⟩,⟨Z1391,(R (R Z5260 u102 102) u109 109),Z1391,Z1391⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z5642 u127 127),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3619,(R Z6560 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z761,(R Z4846 u12 12),Z761,Z761⟩,⟨Z1654,(R Z5366 u102 102),Z1654,Z1654⟩,⟨(R u126 Z2816 126),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,(R Z7295 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4303,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,Z4964,Z1028,Z1028⟩,⟨(R u7 Z1986 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3229,Z5960,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z363 71),(R Z4623 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R (R Z5053 u117 117) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2259,(R (R Z5576 u93 93) u127 127),Z2259,Z2259⟩,⟨Z3473,Z6292,Z3473,Z3473⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4791 u12 12) u109 109),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1434 84),(R Z5297 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2560,(R Z5660 u102 102),Z2560,Z2560⟩,⟨Z3696,(R Z6700 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4872 u12 12) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5394 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z5748 u102 102) u117 117),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4017 u12 12) u109 109),(R Z7428 u80 80),(R (R Z4017 u12 12) u109 109),(R (R Z4017 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4375 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4984,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2033,(R (R Z5505 u117 117) u127 127),Z2033,Z2033⟩,⟨Z3321,Z6036,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),Z4663,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5211 u102 102),Z1288,Z1288⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5594 u117 117),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3527,Z6380,Z3527,Z3527⟩⟩,⟨⟨Z654,(R (R Z4809 u12 12) u117 117),Z654,Z654⟩,⟨(R u126 Z1545 126),Z5321,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2644 116),(R Z5685 u109 109),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3780,Z6889,Z3780,Z3780⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4890 u12 12) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1808 99),(R Z5419 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 Z2923 116),(R Z5811 u117 117),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨Z4071,(R Z7589 u28 28),Z4071,Z4071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4091 u109 109),(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨Z899,(R Z4895 u12 12),Z899,Z899⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5426 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2946 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z4990 u127 127),Z1108,Z1108⟩,⟨Z2046,(R (R Z5510 u93 93) u102 102),Z2046,Z2046⟩,⟨Z3326,Z6056,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R Z4692 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5221 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2409,(R (R Z5600 u102 102) u109 109),Z2409,Z2409⟩,⟨Z3545,Z6408,Z3545,Z3545⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4814 u12 12) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1560,(R Z5328 u93 93),Z1560,Z1560⟩,⟨(R u99 Z2658 99),Z5691,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3789,(R Z6955 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u93 93),(R (R Z7763 u28 28) u108 108),(R u65 Z30 65)⟩,⟨(R Z943 u23 23),Z4931,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1857,Z5445,Z1857,Z1857⟩,⟨(R u57 Z3020 57),(R (R Z5836 u109 109) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4460,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R (R Z5008 u102 102) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u102 102),(R Z5529 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3375,Z6152,Z3375,Z3375⟩⟩,⟨⟨(R u106 Z484 106),(R Z4739 u12 12),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1361,(R Z5243 u117 117),Z1361,Z1361⟩,⟨(R u46 Z2455 46),(R Z5627 u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3594,Z6492,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4834 u12 12) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5351 u127 127),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5720 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3854,(R (R Z7133 u28 28) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4263,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z4952 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5473 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5862 u127 127),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4535 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z5036,Z1212,Z1212⟩,⟨(R Z2210 u35 35),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3427,Z6240,Z3427,Z3427⟩⟩,⟨⟨(R Z540 u67 67),(R Z4778 u12 12),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1423,(R (R Z5267 u102 102) u127 127),Z1423,Z1423⟩,⟨(R u57 Z2509 57),(R Z5647 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,(R Z6588 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4852 u12 12) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1659,(R Z5371 u102 102),Z1659,Z1659⟩,⟨Z2828,(R Z5736 u102 102),Z2828,Z2828⟩,⟨(R Z3930 u102 102),(R Z7356 u28 28),(R Z3930 u102 102),(R Z3930 u102 102)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4319,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1049 u23 23),(R (R Z4971 u93 93) u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2007 71),(R Z5493 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3301 126),Z5980,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4632 u109 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1242 57),Z5196,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2302 46),(R (R Z5581 u93 93) u117 117),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3495,(R (R Z6312 u28 28) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z620,(R Z4796 u12 12),Z620,Z620⟩,⟨Z1443,(R Z5303 u117 117),Z1443,Z1443⟩,⟨Z2596,Z5674,Z2596,Z2596⟩,⟨Z3727,(R (R Z6789 u80 80) u108 108),Z3727,Z3727⟩⟩,⟨⟨Z859,(R (R Z4877 u12 12) u109 109),Z859,Z859⟩,⟨Z1724,(R Z5402 u127 127),Z1724,Z1724⟩,⟨Z2888,(R Z5791 u109 109),Z2888,Z2888⟩,⟨(R (R Z4036 u12 12) u117 117),(R (R Z7450 u28 28) u80 80),(R (R Z4036 u12 12) u117 117),(R (R Z4036 u12 12) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4099,(R Z7643 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),(R (R Z4899 u12 12) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,Z5431,Z1833,Z1833⟩,⟨(R u121 Z2955 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4416 u93 93),Z268,Z268⟩,⟨Z1123,Z4995,Z1123,Z1123⟩,⟨Z2054,(R Z5515 u93 93),Z2054,Z2054⟩,⟨Z3333,Z6080,Z3333,Z3333⟩⟩,⟨⟨(R Z461 u12 12),(R Z4716 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1328,(R (R Z5227 u93 93) u109 109),Z1328,Z1328⟩,⟨Z2420,(R (R Z5604 u102 102) u117 117),Z2420,Z2420⟩,⟨Z3550,Z6432,Z3550,Z3550⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4819 u12 12) u93 93),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1574 u23 23),(R Z5333 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5697 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3821,(R Z6978 u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4224 u109 109),Z7790,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z969 u67 67),(R Z4936 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1874,(R Z5450 u117 117),Z1874,Z1874⟩,⟨(R u57 Z3030 57),(R Z5842 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4479,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,(R Z5021 u109 109),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3382,(R Z6176 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4744 u12 12),Z493,Z493⟩,⟨Z1372,Z5249,Z1372,Z1372⟩,⟨Z2461,(R (R Z5631 u109 109) u127 127),Z2461,Z2461⟩,⟨Z3610,Z6516,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4838 u12 12) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5356,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2738,(R (R Z5724 u102 102) u127 127),Z2738,Z2738⟩,⟨Z3861,(R (R Z7198 u80 80) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4272 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4957,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u46 Z1929 46),(R Z5480 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3195 126),Z5866,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4544 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z5040,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z2232 99),(R Z5566 u93 93),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3445,(R Z6256 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z574,(R (R Z4783 u12 12) u127 127),Z574,Z574⟩,⟨Z1427,(R Z5286 u109 109),Z1427,Z1427⟩,⟨(R u57 Z2524 57),(R Z5652 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3663,Z6656,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4856 u12 12) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),Z5384,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2836,(R Z5741 u102 102),Z2836,Z2836⟩,⟨(R (R Z3995 u12 12) u93 93),(R Z7366 u108 108),(R (R Z3995 u12 12) u93 93),(R (R Z3995 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨Z185,(R Z4356 u117 117),Z185,Z185⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4975 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5498 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3305 126),Z5996,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4637 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),Z5202,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2321 u61 61),(R (R Z5586 u93 93) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,(R Z6340 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),(R Z4801 u12 12),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5311 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2626,Z5678,Z2626,Z2626⟩,⟨Z3752,(R Z6839 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z882,(R (R (R Z4882 u12 12) u109 109) u127 127),Z882,Z882⟩,⟨(R u106 Z1752 106),Z5409,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2910 116),Z5797,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R (R Z4047 u12 12) u127 127),(R Z7508 u108 108),(R (R Z4047 u12 12) u127 127),(R (R Z4047 u12 12) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4111,(R Z7692 u28 28),(R u1 Z17 1)⟩,⟨Z908,(R (R Z4903 u12 12) u127 127),Z908,Z908⟩,⟨(R (R Z1843 u35 35) u52 52),Z5436,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u121 Z2959 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R Z4427 u102 102),Z290,Z290⟩,⟨Z1127,Z4999,Z1127,Z1127⟩,⟨Z2073,(R Z5519 u93 93),Z2073,Z2073⟩,⟨Z3351,Z6104,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z473 106),(R Z4727 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1338 u122 122),(R Z5232 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2432,Z5618,Z2432,Z2432⟩,⟨Z3568,Z6452,Z3568,Z3568⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z4825 u12 12) u93 93) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1585,Z5340,Z1585,Z1585⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5702 u117 117),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3827,(R (R Z6997 u28 28) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4940,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1888,(R Z5455 u102 102),Z1888,Z1888⟩,⟨(R u121 Z3047 121),Z5850,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4521 u102 102) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1198,(R Z5028 u127 127),Z1198,Z1198⟩,⟨(R u121 Z2125 121),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z6192,Z3388,Z3388⟩⟩,⟨⟨(R Z517 u12 12),(R Z4749 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1388,(R Z5254 u117 117),Z1388,Z1388⟩,⟨Z2472,(R Z5639 u117 117),Z2472,Z2472⟩,⟨Z3615,(R Z6548 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R Z4843 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,(R Z5362 u127 127),Z1641,Z1641⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3868,(R Z7254 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4291,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4961,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u46 Z1939 46),(R (R Z5484 u109 109) u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3203 126),(R (R Z5871 u117 117) u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4619 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R Z5050 u127 127),Z1223,Z1223⟩,⟨Z2247,(R (R Z5573 u93 93) u117 117),Z2247,Z2247⟩,⟨Z3470,Z6276,Z3470,Z3470⟩⟩,⟨⟨(R Z593 u80 80),(R Z4787 u12 12),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1431 84),(R (R Z5291 u109 109) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),(R Z5657 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z6680,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z830 1),(R Z4869 u12 12),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1695 65),(R Z5391 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2848 u23 23),(R Z5745 u102 102),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R Z4004 u12 12),(R (R Z7413 u28 28) u80 80),(R Z4004 u12 12),(R Z4004 u12 12)⟩⟩⟩,⟨⟨⟨Z194,(R Z4368 u127 127),Z194,Z194⟩,⟨Z1079,(R Z4980 u102 102),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5502 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3318,Z6020,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4645 u109 109) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),(R Z5208 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5591,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3521,Z6360,Z3521,Z3521⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4806 u12 12),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u126 Z1541 126),Z5318,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z5682 u109 109),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3775,Z6855,Z3775,Z3775⟩⟩,⟨⟨(R Z886 u20 20),(R Z4887 u12 12),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u99 Z1797 99),(R Z5416 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u116 Z2917 116),Z5804,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4064,(R Z7568 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u127 127),(R (R Z7737 u28 28) u108 108),(R u65 Z22 65)⟩,⟨Z917,(R Z4926 u102 102),Z917,Z917⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5440,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u121 Z2963 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4453 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),(R (R Z5004 u102 102) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u102 102),(R Z5525 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3357,Z6120,Z3357,Z3357⟩⟩,⟨⟨(R u106 Z479 106),(R Z4734 u12 12),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1353,(R Z5236 u102 102),Z1353,Z1353⟩,⟨(R (R Z2450 u109 109) u127 127),Z5622,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3579,Z6472,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4830 u12 12) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5346,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5707 u127 127),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3832,Z7056,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4249 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z4946,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R Z5459 u102 102),Z1897,Z1897⟩,⟨(R u121 Z3060 121),(R Z5857 u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4527 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5032 u109 109) u117 117),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5556 u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3415,Z6216,Z3415,Z3415⟩⟩,⟨⟨Z525,(R Z4772 u12 12),Z525,Z525⟩,⟨Z1392,(R Z5261 u102 102),Z1392,Z1392⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z5643 u117 117),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3620,(R Z6568 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z774,(R Z4847 u12 12),Z774,Z774⟩,⟨(R Z1655 u80 80),(R Z5367 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5732 u102 102),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3882,(R Z7322 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4309 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z4965 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z5488,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3231,Z5964,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z364 71),(R Z4624 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,Z5054,Z1228,Z1228⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5577 u93 93) u117 117),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3475,(R Z6296 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4792 u12 12),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1435 84),(R Z5299 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5661 u102 102),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3697,Z6708,Z3697,Z3697⟩⟩,⟨⟨(R u65 Z847 65),(R Z4873 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5395 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z4020 u12 12) u109 109),(R Z7439 u80 80),(R (R Z4020 u12 12) u109 109),(R (R Z4020 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4392 u93 93) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4985,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2036,Z5506,Z2036,Z2036⟩,⟨Z3322,Z6040,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4671 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,Z5213,Z1296,Z1296⟩,⟨Z2401,Z5595,Z2401,Z2401⟩,⟨Z3528,Z6384,Z3528,Z3528⟩⟩,⟨⟨(R u46 Z656 46),(R Z4810 u12 12),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1546 126),(R Z5323 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R (R Z5686 u109 109) u127 127),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3783,Z6920,Z3783,Z3783⟩⟩,⟨⟨(R u84 Z892 84),(R Z4891 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5420 u93 93) u102 102),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2924,(R (R Z5813 u117 117) u127 127),Z2924,Z2924⟩,⟨Z4072,(R Z7591 u28 28),Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4092 u109 109),Z7604,(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z4896 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,(R (R Z5427 u93 93) u117 117),Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R Z5820 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R (R Z4408 u93 93) u117 117),Z247,Z247⟩,⟨Z1109,(R Z4991 u102 102),Z1109,Z1109⟩,⟨Z2047,(R Z5512 u93 93),Z2047,Z2047⟩,⟨Z3327,Z6060,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z431 65),(R Z4693 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R Z5222 u93 93),Z1317,Z1317⟩,⟨Z2413,(R Z5601 u102 102),Z2413,Z2413⟩,⟨Z3546,(R Z6412 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4815 u12 12) u93 93) u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1563,(R (R Z5329 u93 93) u102 102),Z1563,Z1563⟩,⟨(R u116 Z2693 116),(R Z5692 u127 127),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3803,(R Z6961 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4204,(R (R Z7765 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),Z4932,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1860 116),Z5447,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3021 57),(R (R Z5837 u109 109) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4467 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1172 71),(R Z5009 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z5530 u93 93),Z2083,Z2083⟩,⟨Z3376,Z6160,Z3376,Z3376⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4740 u12 12) u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1363 u28 28),Z5245,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2456 46),(R (R Z5628 u109 109) u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3595,(R Z6496 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z4835 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5352 u102 102),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5721 u102 102) u117 117),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3858,(R Z7134 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4265,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4953,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1925,Z5475,Z1925,Z1925⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5863 u117 117),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4537 u102 102) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),Z5037,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2213 u35 35),(R (R Z5563 u93 93) u109 109),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3428,Z6244,Z3428,Z3428⟩⟩,⟨⟨(R Z541 u67 67),(R Z4779 u12 12),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1424,Z5279,Z1424,Z1424⟩,⟨(R u57 Z2512 57),(R Z5648 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,Z6592,Z3653,Z3653⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4853 u12 12) u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5372 u102 102) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2830,(R (R Z5737 u102 102) u127 127),Z2830,Z2830⟩,⟨(R Z3976 u12 12),(R (R Z7358 u28 28) u108 108),(R Z3976 u12 12),(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4320,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1070 u93 93),(R Z4972 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5494,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3302 126),Z5984,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,(R (R Z4633 u109 109) u117 117),Z387,Z387⟩,⟨(R u57 Z1244 57),(R Z5197 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2304 46),(R (R Z5582 u93 93) u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3498,(R Z6316 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z621,(R (R Z4798 u12 12) u127 127),Z621,Z621⟩,⟨Z1461,Z5305,Z1461,Z1461⟩,⟨(R u116 Z2602 116),Z5675,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3729,(R Z6808 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z864,(R (R (R Z4879 u12 12) u109 109) u117 117),Z864,Z864⟩,⟨(R Z1734 u42 42),Z5405,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5793 u109 109),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4039 u12 12),(R (R Z7464 u80 80) u108 108),(R Z4039 u12 12),(R Z4039 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4100,(R (R Z7648 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),(R (R (R Z4900 u12 12) u117 117) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,(R Z5432 u102 102),Z1836,Z1836⟩,⟨(R u121 Z2956 121),(R Z5825 u109 109),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R (R Z4419 u93 93) u127 127),Z269,Z269⟩,⟨Z1124,Z4996,Z1124,Z1124⟩,⟨Z2055,(R Z5516 u93 93),Z2055,Z2055⟩,⟨Z3335,Z6084,Z3335,Z3335⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4719 u117 117) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1331,(R Z5228 u93 93),Z1331,Z1331⟩,⟨Z2423,(R Z5605 u102 102),Z2423,Z2423⟩,⟨Z3563,(R Z6436 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4820 u12 12) u93 93),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1577 u23 23),(R Z5334 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u116 Z2697 116),(R Z5698 u117 117),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3823,Z6986,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4225,Z35,Z35⟩,⟨(R u84 Z997 84),Z4937,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,Z5451,Z1876,Z1876⟩,⟨(R u57 Z3031 57),(R Z5843 u117 117),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4485,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5023,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5535 u93 93) u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3384,Z6180,Z3384,Z3384⟩⟩,⟨⟨Z509,(R Z4745 u12 12),Z509,Z509⟩,⟨Z1373,(R Z5250 u109 109),Z1373,Z1373⟩,⟨Z2463,Z5633,Z2463,Z2463⟩,⟨Z3611,Z6524,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R Z4840 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5357,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5725 u102 102) u109 109),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,(R Z7217 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4284 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R Z4958 u109 109),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R Z5481 u109 109),Z1931,Z1931⟩,⟨(R u126 Z3197 126),(R Z5868 u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4547 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R Z5041 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z2233 99),(R (R Z5568 u93 93) u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3446,Z6260,Z3446,Z3446⟩⟩,⟨⟨Z575,(R Z4784 u12 12),Z575,Z575⟩,⟨(R u84 Z1428 84),(R (R Z5288 u109 109) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2535 121),(R Z5654 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z6660 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4857 u12 12) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5387,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2837,(R (R Z5742 u102 102) u127 127),Z2837,Z2837⟩,⟨(R (R Z3996 u12 12) u93 93),Z7391,(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4359,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4976 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5499 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),Z6008,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4640 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5203,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5587 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3505,(R Z6348 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4802 u12 12) u102 102),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5312 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2631,(R Z5679 u127 127),Z2631,Z2631⟩,⟨Z3754,(R (R Z6844 u28 28) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z883,(R Z4883 u12 12),Z883,Z883⟩,⟨(R u106 Z1753 106),(R Z5411 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2911 116),(R Z5798 u117 117),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4055,(R Z7518 u108 108),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4112,(R (R Z7693 u28 28) u108 108),(R u1 Z18 1)⟩,⟨Z909,Z4922,Z909,Z909⟩,⟨(R u99 Z1845 99),Z5437,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2960 121),(R Z5829 u109 109),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R Z4428 u102 102),Z294,Z294⟩,⟨Z1128,Z5000,Z1128,Z1128⟩,⟨Z2074,(R (R Z5520 u93 93) u127 127),Z2074,Z2074⟩,⟨Z3352,Z6108,Z3352,Z3352⟩⟩,⟨⟨(R u106 Z476 106),(R Z4729 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1339 u122 122),(R Z5233 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2434,Z5619,Z2434,Z2434⟩,⟨Z3570,(R Z6456 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z705,(R Z4826 u12 12),Z705,Z705⟩,⟨(R Z1600 u93 93),(R Z5341 u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5704 u117 117) u127 127),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3828,Z7003,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4243,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),(R Z4941 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,(R (R Z5456 u102 102) u109 109),Z1893,Z1893⟩,⟨(R u121 Z3048 121),(R Z5851 u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4523 u102 102) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,(R Z5029 u109 109),Z1202,Z1202⟩,⟨(R u106 Z2171 106),(R (R Z5539 u93 93) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3390,(R Z6196 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4750 u12 12) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,(R Z5257 u127 127),Z1389,Z1389⟩,⟨Z2488,Z5640,Z2488,Z2488⟩,⟨Z3616,(R Z6552 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R Z4844 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R Z5364 u102 102),Z1643,Z1643⟩,⟨(R u126 Z2809 126),(R (R Z5729 u102 102) u109 109),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3875,Z7286,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R Z4962 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,(R Z5485 u109 109),Z1977,Z1977⟩,⟨(R u126 Z3208 126),(R Z5872 u127 127),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4620 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5051 u117 117),Z1224,Z1224⟩,⟨Z2248,(R Z5574 u93 93),Z2248,Z2248⟩,⟨Z3471,(R Z6280 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4788 u12 12) u102 102),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1432,Z5292,Z1432,Z1432⟩,⟨(R u121 Z2548 121),(R Z5658 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,Z6688,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z840 65),(R Z4870 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5392 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2850 u23 23),(R (R Z5746 u102 102) u127 127),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨(R (R Z4008 u12 12) u102 102),(R Z7418 u80 80),(R (R Z4008 u12 12) u102 102),(R (R Z4008 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z4982,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z5503 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z6028,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4647 u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5209,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5592,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3522,(R Z6364 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z652,(R Z4807 u12 12),Z652,Z652⟩,⟨(R u126 Z1542 126),(R Z5319 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2640 116),(R (R Z5683 u109 109) u117 117),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3776,Z6877,Z3776,Z3776⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4888 u12 12) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1799 99),(R Z5417 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2920,(R Z5806 u127 127),Z2920,Z2920⟩,⟨(R Z4067 u93 93),(R Z7578 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4191,(R Z7740 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z4928,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u99 Z1851 99),Z5441,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z5833 u109 109) u117 117),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4455 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5005 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u102 102),(R Z5526 u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3359,Z6124,Z3359,Z3359⟩⟩,⟨⟨Z480,(R Z4735 u12 12),Z480,Z480⟩,⟨Z1355,Z5238,Z1355,Z1355⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5624 u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3589,Z6476,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z4831 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),Z5347,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z5717 u102 102) u109 109),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3833,(R Z7070 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4251 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4949,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5460 u102 102) u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z3069 u127 127),(R (R Z5859 u117 117) u127 127),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4528 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1206 u23 23),(R Z5033 u109 109),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5559 u93 93) u109 109),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3417,Z6224,Z3417,Z3417⟩⟩,⟨⟨Z529,(R Z4775 u12 12),Z529,Z529⟩,⟨Z1393,(R Z5262 u102 102),Z1393,Z1393⟩,⟨(R (R Z2504 u80 80) u110 110),Z5644,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3632,Z6572,Z3632,Z3632⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4848 u12 12) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1656 u80 80),(R Z5368 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2825,(R Z5733 u102 102),Z2825,Z2825⟩,⟨Z3883,(R Z7333 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z141,(R Z4311 u127 127),Z141,Z141⟩,⟨(R Z1044 u23 23),(R Z4966 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1992 7),Z5489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5968,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4627 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R Z5055 u127 127),Z1232,Z1232⟩,⟨(R u46 Z2297 46),(R Z5578 u93 93),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3488,(R Z6300 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z599,(R Z4793 u12 12),Z599,Z599⟩,⟨(R u84 Z1437 84),Z5300,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5662 u102 102) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3703,Z6750,Z3703,Z3703⟩⟩,⟨⟨(R u65 Z849 65),(R Z4874 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5396 u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2876 u127 127),(R Z5750 u102 102),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4024 u12 12),(R (R Z7440 u80 80) u108 108),(R Z4024 u12 12),(R Z4024 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z4986,Z1103,Z1103⟩,⟨Z2041,(R Z5507 u127 127),Z2041,Z2041⟩,⟨Z3323,(R Z6044 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4679 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5215,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z5596,Z2402,Z2402⟩,⟨Z3530,Z6392,Z3530,Z3530⟩⟩,⟨⟨Z657,(R Z4811 u12 12),Z657,Z657⟩,⟨Z1553,Z5324,Z1553,Z1553⟩,⟨(R u116 Z2646 116),Z5687,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3784,Z6926,Z3784,Z3784⟩⟩,⟨⟨(R u84 Z894 84),(R Z4892 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5423 u93 93) u109 109),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2928,(R Z5815 u127 127),Z2928,Z2928⟩,⟨(R Z4080 u102 102),(R Z7592 u28 28),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34469 ok34469)
