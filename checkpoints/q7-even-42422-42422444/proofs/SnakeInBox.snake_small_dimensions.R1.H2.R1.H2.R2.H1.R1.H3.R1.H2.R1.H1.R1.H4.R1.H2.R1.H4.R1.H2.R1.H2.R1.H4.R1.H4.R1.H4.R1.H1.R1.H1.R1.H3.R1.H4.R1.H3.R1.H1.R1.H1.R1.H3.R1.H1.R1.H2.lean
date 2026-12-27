import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s21574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 1026926275271098432) (lf 1450151) (lf 1450151)) (node (lf 103367511432038939215151126) (lf 5682263784414951669772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408193)) (node (node (lf 1695889) (lf 1026906484061798428) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 131956697071716) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 747678907909849108) (lf 15504023779) (lf 15504023779)) (lf 83572212318232)) (node (node (lf 13745439023113) (lf 7896071253637961613364) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466718) (lf 1130500274633703462) (lf 12886466718) (lf 12886466718)) (node (lf 16108085478) (lf 6272640667264605274138) (lf 16108085478) (lf 16108085478)) (lf 117657073008698)) (node (node (lf 53328528777241) (lf 125356540198966) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101460473106039078920) (lf 7010438362724686807048) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941693) (lf 1044957170481479718) (lf 1941693) (lf 1941693)) (lf 702645111867277336))) (node (node (node (lf 1597603) (lf 810733700873879580) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 123158724870216) (lf 58827831861283) (lf 58827831861283)) (node (lf 53332287234073) (lf 693631313126834188) (lf 53332287234073) (lf 53332287234073)) (lf 3260747)) (node (node (lf 14027202705) (lf 8264961094718503436332) (lf 14027202705) (lf 14027202705)) (node (lf 12148170901) (lf 1130511267736879112) (lf 12148170901) (lf 12148170901)) (node (lf 1062977070778040484) (lf 936830092259754004) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 810733703893778460)) (node (node (lf 10268876937) (lf 1026919677798596660) (lf 10268876937) (lf 10268876937)) (node (lf 17248559281) (lf 1130534359763107882) (lf 17248559281) (lf 17248559281)) (node (lf 141303419314385) (lf 738678305724858400) (lf 141303419314385) (lf 141303419314385)) (lf 109960223342664)) (node (node (lf 8265006124671624741008) (lf 117653784674362) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027366541) (lf 7674566185375712411656) (lf 14027366541) (lf 14027366541)) (node (lf 3514795) (lf 936845485422542896) (lf 3514795) (lf 3514795)) (lf 8264952076524132401176))) (node (node (node (lf 11074117765) (lf 900805692213379100) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 125358687682646) (lf 97318390243469) (lf 97318390243469)) (node (lf 123710025162911) (lf 7010555458514021908492) (lf 123710025162911) (lf 123710025162911)) (lf 3539301)) (node (node (lf 7748434236364146507923) (lf 900814489514475564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499317) (lf 1130507970007253012) (lf 1499317) (lf 1499317)) (node (lf 128108608659657) (lf 747680006213517334) (lf 128108608659657) (lf 128108608659657)) (lf 963864887317676076)) (node (node (lf 2214830107) (lf 7379562420672666271798) (lf 2214830107) (lf 2214830107)) (node (lf 1459205866317692932) (lf 138004280098878) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2056403) (lf 747687702794911780) (lf 2056403) (lf 2056403)) (lf 1138778)) (node (node (lf 29140078338053) (lf 1080989262411497530) (lf 29140078338053) (lf 29140078338053)) (node (lf 184725470322760) (lf 7231916385199915925512) (lf 184725470322760) (lf 184725470322760)) (node (lf 3211543) (lf 1071961172301512766) (lf 3211543) (lf 3211543)) (lf 864774697379168280))) (node (node (node (lf 1400971) (lf 9150449837458353291292) (lf 1400971) (lf 1400971)) (node (lf 516135) (lf 16107044954) (lf 516135) (lf 516135)) (node (lf 141302345490641) (lf 7453160227091591118868) (lf 141302345490641) (lf 141302345490641)) (lf 3449251)) (node (node (lf 6641530511650192507012) (lf 8855464070661142249516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 1130525562596212762) (lf 34638576050203) (lf 34638576050203)) (node (lf 16712016073) (lf 127553415725078) (lf 16712016073) (lf 16712016073)) (lf 1008905281906409524)) (node (node (lf 846764701413228684) (lf 8486466144289054965814) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1468220762355195970) (lf 630578720528236552) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16577781943) (lf 792724798580326438) (lf 16577781943) (lf 16577781943)) (lf 1106026)) (node (node (lf 99517413499013) (lf 963875880487796800) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8191237149027105013768) (lf 1728707) (lf 1728707)) (node (lf 3309861) (lf 130849266401350) (lf 3309861) (lf 3309861)) (lf 963853890255241240)))) (node (node (node (node (lf 1138821) (lf 136349643374616) (lf 1138821) (lf 1138821)) (node (lf 1351817) (lf 126456722931776) (lf 1351817) (lf 1351817)) (node (lf 122060220809366) (lf 5682272791614206427148) (lf 122060220809366) (lf 122060220809366)) (lf 3547567)) (node (node (lf 1695879) (lf 1080949679992946716) (lf 1695879) (lf 1695879)) (node (lf 3691405331) (lf 16107044970) (lf 3691405331) (lf 3691405331)) (node (lf 15504007331) (lf 765693306419363860) (lf 15504007331) (lf 15504007331)) (lf 83572212580376)) (node (node (lf 48929945346057) (lf 105565196386356) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356162593) (lf 1130514568285077542) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040902862) (lf 7010528444612839030810) (lf 16040902862) (lf 16040902862)) (lf 136348502523962)) (node (node (lf 1297089471455658008) (lf 131953610063926) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 114362699776136) (lf 7674521149379438624776) (lf 114362699776136) (lf 114362699776136)) (node (lf 17248952545) (lf 855777393594843178) (lf 17248952545) (lf 17248952545)) (lf 6715389545532692463640))) (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (node (lf 6376087635) (lf 720652910891106316) (lf 6376087635) (lf 6376087635)) (lf 3178841)) (node (node (lf 5570207763) (lf 100067101294636) (lf 5570207763) (lf 5570207763)) (node (lf 846776247694688404) (lf 137997836812296) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892455) (lf 693636810684973078) (lf 1892455) (lf 1892455)) (lf 963856091224653852)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1130514568956166192) (lf 1597507) (lf 1597507)) (node (lf 9445818464107209818288) (lf 765699903489130528) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 13422878792)) (node (node (lf 2886000675) (lf 14362001466) (lf 2886000675) (lf 2886000675)) (node (lf 114362766885004) (lf 6272631650169745866760) (lf 114362766885004) (lf 114362766885004)) (node (lf 3211529) (lf 882809985267433534) (lf 3211529) (lf 3211529)) (lf 7084369463003828371480))) (node (node (node (lf 13221798021) (lf 1026906483658801180) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 9150666042126304673878) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123160269275294) (lf 855760900920426508) (lf 123160269275294) (lf 123160269275294)) (lf 3285391)) (node (node (lf 10182728842672787832836) (lf 8265105209906579554348) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711688375) (lf 1130496975025029142) (lf 16711688375) (lf 16711688375)) (node (lf 16175145191) (lf 765694405930991638) (lf 16175145191) (lf 16175145191)) (lf 1008900883859898412)) (node (node (lf 2214830101) (lf 8412580088802280210486) (lf 2214830101) (lf 2214830101)) (node (lf 15369543875) (lf 1130525565817438282) (lf 15369543875) (lf 15369543875)) (node (lf 1728691) (lf 1044928583044513828) (lf 1728691) (lf 1728691)) (lf 1117015861950873696)) (node (node (lf 10773348923200854310916) (lf 131948912394298) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16174948553) (lf 8191147077034557440008) (lf 16174948553) (lf 16174948553)) (node (lf 3326231) (lf 999906875724578884) (lf 3326231) (lf 3326231)) (lf 9150449835259330035736))) (node (node (node (lf 147336437276676) (lf 109961632350236) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362477613) (lf 9150612004428334268512) (lf 4362477613) (lf 4362477613)) (node (lf 140752589668560) (lf 6493947549655459119124) (lf 140752589668560) (lf 140752589668560)) (lf 3187075)) (node (node (lf 1252047977019793426) (lf 131952938975276) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12953559213) (lf 1130494776672829472) (lf 12953559213) (lf 12953559213)) (node (lf 1630363545429098538) (lf 127553415872534) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116991672963498036)) (node (node (lf 10805829783) (lf 100062672404534) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 6493920521460625080328) (lf 1646665) (lf 1646665)) (node (lf 206716307161176) (lf 8781505954281794551846) (lf 206716307161176) (lf 206716307161176)) (lf 16644104312)) (node (node (lf 8412526040113556504708) (lf 1008911876090445888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584277) (lf 74772696842248) (lf 14161584277) (lf 14161584277)) (node (lf 3244337) (lf 127556905533514) (lf 3244337) (lf 3244337)) (lf 1008889885857890328)))) (node (node (node (node (lf 1204359) (lf 8486276978811053899804) (lf 1204359) (lf 1204359)) (node (lf 15637815433) (lf 963880277460566088) (lf 15637815433) (lf 15637815433)) (node (lf 1108007568553951382) (lf 675616914617319436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293509)) (node (node (lf 10805715085) (lf 136349911810076) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1130485978969063432) (lf 12282388643) (lf 12282388643)) (node (lf 195719848542276) (lf 855765298966937620) (lf 195719848542276) (lf 195719848542276)) (lf 1026904287253135384)) (node (node (lf 48930482233353) (lf 9150485879449511854132) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575613) (lf 138004279902246) (lf 12953575613) (lf 12953575613)) (node (lf 202317723713584) (lf 1044931880908357658) (lf 202317723713584) (lf 202317723713584)) (lf 1026926277485690944)) (node (node (lf 106113677893777) (lf 105559156588602) (lf 106113677893777) (lf 106113677893777)) (node (lf 181425458995266) (lf 5903651732698609958920) (lf 181425458995266) (lf 181425458995266)) (node (lf 3162371) (lf 855780690921766960) (lf 3162371) (lf 3162371)) (lf 9150359763266782461976))) (node (node (node (lf 2483134469) (lf 819740900128636956) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1026938369496268886) (lf 26941055082509) (lf 26941055082509)) (node (lf 794715) (lf 6272640659568023879692) (lf 794715) (lf 794715)) (lf 3342687)) (node (node (lf 10403094675) (lf 1116987273641410604) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1130493675819008012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131407277777063) (lf 7010483406417541988374) (lf 131407277777063) (lf 131407277777063)) (lf 85771235967004)) (node (node (lf 87421711769747) (lf 12080463924) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 138004279984176) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 855771896036704288) (lf 811059) (lf 811059)) (lf 1035945571099918422)) (node (node (lf 15235063971) (lf 7114276922) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 7231871349203642138632) (lf 14027448523) (lf 14027448523)) (node (lf 3178765) (lf 999903577189695550) (lf 3178765) (lf 3178765)) (lf 8264961083723387158552))) (node (node (node (lf 145137145552900) (lf 10469457948) (lf 145137145552900) (lf 145137145552900)) (node (lf 8707709976289488437388) (lf 15033172058) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332690018385) (lf 127552744783884) (lf 53332690018385) (lf 53332690018385)) (lf 3482023)) (node (node (lf 12147925139) (lf 1080958476085837868) (lf 12147925139) (lf 12147925139)) (node (lf 1482905) (lf 1130534358420930582) (lf 1482905) (lf 1482905)) (node (lf 132506789388489) (lf 855766398478565398) (lf 132506789388489) (lf 132506789388489)) (lf 1116987274916986924)) (node (node (lf 86322065875085) (lf 105565330604086) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576645) (lf 5534653800828964536328) (lf 15369576645) (lf 15369576645)) (node (lf 8121147479) (lf 8781505953182282924068) (lf 8121147479) (lf 8121147479)) (lf 1080989263955099748)) (node (node (lf 125905692565667) (lf 8265042170506912530496) (lf 125905692565667) (lf 125905692565667)) (node (lf 132506252353737) (lf 7674701293364533772296) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195163) (lf 127556502880324) (lf 3195163) (lf 3195163)) (lf 8265042148516679974936))) (node (node (node (lf 11611021453) (lf 117658213859356) (lf 11611021453) (lf 11611021453)) (node (lf 12953460909) (lf 9150666047623862812768) (lf 12953460909) (lf 12953460909)) (node (lf 140752589553824) (lf 6272613642368306118676) (lf 140752589553824) (lf 140752589553824)) (lf 702645113813434392)) (node (node (lf 118209782210711) (lf 819754094268170292) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1130534359092019232) (lf 12684992669) (lf 12684992669)) (node (lf 16175177901) (lf 6272613645666841002010) (lf 16175177901) (lf 16175177901)) (lf 100064618561590)) (node (node (lf 12819095707) (lf 8486511180285328752694) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 666607517547266056) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712130793) (lf 91265371258918) (lf 16712130793) (lf 16712130793)) (lf 6715317487938654404632)) (node (node (lf 1324114369164140578) (lf 1080969471202115648) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14094467220) (lf 936823495189987336) (lf 14094467220) (lf 14094467220)) (node (lf 3473717) (lf 130857453863000) (lf 3473717) (lf 3473717)) (lf 8412724187497681911832)))) (node (node (node (node (lf 1335435) (lf 6715425576528734748700) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 117661166649416) (lf 3959791659) (lf 3959791659)) (node (lf 66526426882121) (lf 6051225687487578062860) (lf 66526426882121) (lf 66526426882121)) (lf 3457353)) (node (node (lf 11879456905) (lf 98967589650476) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856916) (lf 1130494775062216712) (lf 169328347856916) (lf 169328347856916)) (node (lf 195719848296484) (lf 81369766608916) (lf 195719848296484) (lf 195719848296484)) (lf 1116976279532273688)) (node (node (lf 10268893333) (lf 8412679166894570913844) (lf 10268893333) (lf 10268893333)) (node (lf 12953559217) (lf 138000118366250) (lf 12953559217) (lf 12953559217)) (node (lf 141303419363537) (lf 84668301492250) (lf 141303419363537) (lf 141303419363537)) (lf 1008916276754251848)) (node (node (lf 7084274890716363292816) (lf 963880277192015930) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15906463941) (lf 1044919785072312328) (lf 15906463941) (lf 15906463941)) (node (lf 3260675) (lf 936845484885590064) (lf 3260675) (lf 3260675)) (lf 7084360455804573614104))) (node (node (node (lf 9463472261) (lf 819740901202378780) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 8855446079352376918102) (lf 97318390292621) (lf 97318390292621)) (node (lf 1826911) (lf 7010528436916257636364) (lf 1826911) (lf 1826911)) (lf 3375461)) (node (node (lf 12013723795) (lf 864785693569187884) (lf 12013723795) (lf 12013723795)) (node (lf 12819292311) (lf 1130507969470382092) (lf 12819292311) (lf 12819292311)) (node (lf 1108013067185963174) (lf 6272631657866327261206) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 810742500255236140)) (node (node (lf 86871821664394) (lf 100061598400566) (lf 86871821664394) (lf 86871821664394)) (node (lf 1017928978064244931) (lf 1130514569895690302) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2023651) (lf 999887084515426336) (lf 2023651) (lf 2023651)) (lf 123154631229530)) (node (node (lf 8338730055520019054755) (lf 1080987063388209210) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 8191102041038283653128) (lf 16040714443) (lf 16040714443)) (node (lf 3178773) (lf 936853182003937342) (lf 3178773) (lf 3178773)) (lf 83568923983896))) (node (node (node (lf 13490135177) (lf 8412580074508629049372) (lf 13490135177) (lf 13490135177)) (node (lf 909361) (lf 131948912394330) (lf 909361) (lf 909361)) (node (lf 6510288929) (lf 6124994653782087483412) (lf 6510288929) (lf 6510288929)) (lf 3252619)) (node (node (lf 12147957909) (lf 8486511174787770613804) (lf 12147957909) (lf 12147957909)) (node (lf 16711688345) (lf 1130496975293464602) (lf 16711688345) (lf 16711688345)) (node (lf 15638241481) (lf 8191237156723686408214) (lf 15638241481) (lf 15638241481)) (lf 963869285364187188)) (node (node (lf 103914654638221) (lf 109963377180726) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543813) (lf 6272523563778688778248) (lf 15369543813) (lf 15369543813)) (node (lf 7986667575) (lf 999889283538681892) (lf 7986667575) (lf 7986667575)) (lf 1117019160485757030)) (node (node (lf 15369347237) (lf 963875879414054976) (lf 15369347237) (lf 15369347237)) (node (lf 6107619411) (lf 8781505937789120135176) (lf 6107619411) (lf 6107619411)) (node (lf 3211553) (lf 999913472794427462) (lf 3211553) (lf 3211553)) (lf 963853889181499416))) (node (node (node (lf 6346382602072256233604) (lf 8412724189696705167388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 8855473108646722584676) (lf 16174686353) (lf 16174686353)) (node (lf 6778806339) (lf 6272631656766815633428) (lf 6778806339) (lf 6778806339)) (lf 810731504870522904)) (node (node (lf 7896026205551489900678) (lf 963869282075623476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592315) (lf 1130507971080994852) (lf 4362592315) (lf 4362592315)) (node (lf 1957999) (lf 720660608680460314) (lf 1957999) (lf 1957999)) (lf 1116992772206690358)) (node (node (lf 14966841503) (lf 123157516910646) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 5903633718300100444168) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056429) (lf 936839987864404006) (lf 2056429) (lf 2056429)) (lf 7895909108658213191704)) (node (node (lf 127005875298467) (lf 1008911876761583680) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232775720983) (lf 127552476348424) (lf 52232775720983) (lf 52232775720983)) (lf 3359035) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 1035911484293300248) (lf 286725) (lf 286725)) (node (lf 1368201) (lf 8855464081656258527296) (lf 1368201) (lf 1368201)) (node (lf 103367511405016791359471638) (lf 6272559594774731063308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440961)) (node (node (lf 1302667) (lf 125354795368476) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 136354743648356) (lf 3557187603) (lf 3557187603)) (node (lf 15369789635) (lf 8781397857995132813332) (lf 15369789635) (lf 15369789635)) (lf 900803497418096664)) (node (node (lf 48929945346069) (lf 864790090541957172) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565935550622) (lf 1130507971215212582) (lf 105565935550622) (lf 105565935550622)) (node (lf 131957436235982) (lf 747682205236772890) (lf 131957436235982) (lf 131957436235982)) (lf 9328869434)) (node (node (lf 53330676293661) (lf 8855473083357955145782) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035269) (lf 7231799291609604079624) (lf 128107132035269) (lf 128107132035269)) (node (lf 140754267504828) (lf 7010555475006696325162) (lf 140754267504828) (lf 140754267504828)) (lf 9150287705672744402968))) (node (node (node (lf 7158066364012550996100) (lf 8264952078723155656732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11544125578) (lf 8855464086054305038408) (lf 11544125578) (lf 11544125578)) (node (lf 66526963769369) (lf 693631314334793740) (lf 66526963769369) (lf 66526963769369)) (lf 3178833)) (node (node (lf 1204243) (lf 8412535047308448284716) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 137997836664840) (lf 99517816152213) (lf 99517816152213)) (node (lf 1044961022799544484) (lf 999880487445659668) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 819740903416971292)) (node (node (lf 10805780617) (lf 1116991671688183860) (lf 10805780617) (lf 10805780617)) (node (lf 17248559265) (lf 1130507971886301232) (lf 17248559265) (lf 17248559265)) (node (lf 132506789224625) (lf 747685503771656224) (lf 132506789224625) (lf 132506789224625)) (lf 1080973870792310856)) (node (node (lf 8265006124671490523280) (lf 1008923970718318650) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906513037) (lf 720650713075810312) (lf 15906513037) (lf 15906513037)) (node (lf 3547567) (lf 999895880608448560) (lf 3547567) (lf 3547567)) (lf 8412526029114077249560))) (node (node (node (lf 13221601413) (lf 963856087936090140) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1035945569153761366) (lf 103915728511117) (lf 103915728511117)) (node (lf 123160269340878) (lf 792710504929165324) (lf 123160269340878) (lf 123160269340878)) (lf 3457383)) (node (node (lf 1220629) (lf 8412616112101741101100) (lf 1220629) (lf 1220629)) (node (lf 12282405017) (lf 1130488178931875862) (lf 12282405017) (lf 12282405017)) (node (lf 15638257893) (lf 747680007421476886) (lf 15638257893) (lf 15638257893)) (lf 963864887586111532)) (node (node (lf 15944730714125) (lf 7896071254737473241142) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495683) (lf 1130534361105285182) (lf 13490495683) (lf 13490495683)) (node (lf 2056371) (lf 747687704002871332) (lf 2056371) (lf 2056371)) (lf 1026943869403299936)) (node (node (lf 55528894341157) (lf 15301640250) (lf 55528894341157) (lf 55528894341157)) (node (lf 1513271053890756680) (lf 792708305905909768) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 3227927) (lf 1071984267414585406) (lf 3227927) (lf 3227927)) (lf 8412580072309605793816))) (node (node (node (lf 1663115) (lf 105563585773596) (lf 1663115) (lf 1663115)) (node (lf 909351) (lf 16643981402) (lf 909351) (lf 909351)) (node (lf 123710025113761) (lf 675621313871790100) (lf 123710025113761) (lf 123710025113761)) (lf 3473785)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 138004279803930) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9150666052579048063176) (lf 8191264178321450680342) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 1026919680415924276)) (node (node (lf 846763051944411276) (lf 117659958689846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468229558448218178) (lf 5534689829625983565832) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16577650871) (lf 792724799788285990) (lf 16577650871) (lf 16577650871)) (lf 1138794)) (node (node (lf 125906229502117) (lf 8855401031261475225664) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728659) (lf 1044942874816839688) (lf 1728659) (lf 1728659)) (node (lf 3260711) (lf 127558247759942) (lf 3260711) (lf 3260711)) (lf 8855401009271242670104)))) (node (node (node (node (lf 1204357) (lf 6641602571436743295004) (lf 1204357) (lf 1204357)) (node (lf 1908901) (lf 1080969471202246720) (lf 1908901) (lf 1908901)) (node (lf 1108007568553951382) (lf 6051207673089068548108) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178821)) (node (node (lf 1695903) (lf 1116978477548781596) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 16643981418) (lf 12282405043) (lf 12282405043)) (node (lf 1035953273856082082) (lf 7010555462912068419604) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1008889888475185176)) (node (node (lf 18143619751945) (lf 7896107282434980642868) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028272) (lf 1130517866820010022) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974385) (lf 765696603746287642) (lf 1974385) (lf 1974385)) (lf 136348770959418)) (node (node (lf 1297089473536073752) (lf 136351656640566) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 127556839309448) (lf 675614716802023432) (lf 127556839309448) (lf 127556839309448)) (node (lf 17248952513) (lf 127554757902378) (lf 17248952513) (lf 17248952513)) (lf 7084324427007554584600))) (node (node (node (lf 2483101701) (lf 819740897981153308) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 13422641224) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376087579) (lf 720652912099065868) (lf 6376087579) (lf 6376087579)) (lf 3178845)) (node (node (lf 1812127763) (lf 864785690750566444) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1130525561388253192) (lf 1499191) (lf 1499191)) (node (lf 61029808136231) (lf 693636811892932630) (lf 61029808136231) (lf 61029808136231)) (lf 963856091493089308)) (node (node (lf 1270046982634954770) (lf 8855464075059188760628) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4765294659) (lf 1130517867491098672) (lf 4765294659) (lf 4765294659)) (node (lf 9445818463007429755056) (lf 792721500045443104) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 13422911560)) (node (node (lf 11208532131) (lf 123151745499194) (lf 11208532131) (lf 11208532131)) (node (lf 129756332376204) (lf 6493992579054663139336) (lf 129756332376204) (lf 129756332376204)) (node (lf 3227913) (lf 882809986475393086) (lf 3227913) (lf 3227913)) (lf 7379517368183718068248))) (node (node (node (lf 1122439) (lf 1035913683047759900) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 136353804124246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008928926440472734) (lf 936825693676290060) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408241)) (node (node (lf 10268876947) (lf 8412679162496524402732) (lf 10268876947) (lf 10268876947)) (node (lf 1499289) (lf 1130500273559961622) (lf 1499289) (lf 1499289)) (node (lf 136904835915977) (lf 792716002487304214) (lf 136904835915977) (lf 136904835915977)) (lf 1026915282369413164)) (node (node (lf 88521223397525) (lf 8486367065097252634678) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646789) (lf 1130534361910591562) (lf 1646789) (lf 1646789)) (node (lf 1126035161941164210) (lf 7010555471708161441828) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1117015862219309152)) (node (node (lf 11611185315) (lf 868410) (lf 11611185315) (lf 11611185315)) (node (lf 16175079633) (lf 1044931879700398088) (lf 16175079633) (lf 16175079633)) (node (lf 3408153) (lf 127556502732868) (lf 3408153) (lf 3408153)) (lf 105563317338136))) (node (node (node (lf 147337511018500) (lf 8412679153700431380508) (lf 147337511018500) (lf 147337511018500)) (node (lf 7583834161) (lf 125359358771296) (lf 7583834161) (lf 7583834161)) (node (lf 123709957996704) (lf 7010456383720266088468) (lf 123709957996704) (lf 123709957996704)) (lf 3219847)) (node (node (lf 1252047979033067543) (lf 136350985551916) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12953559197) (lf 1130496975696117792) (lf 12953559197) (lf 12953559197)) (node (lf 1630361895557480490) (lf 1044957169407737878) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064886734902)) (node (node (lf 12819112095) (lf 1080963973643976758) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 7010429355525432049672) (lf 44535120453701) (lf 44535120453701)) (node (lf 25233924214) (lf 882796791127900198) (lf 25233924214) (lf 25233924214)) (lf 16644137080)) (node (node (lf 1368103) (lf 1026926274868363328) (lf 1368103) (lf 1368103)) (node (lf 1720516) (lf 999873890375745544) (lf 1720516) (lf 1720516)) (node (lf 3375413) (lf 999913472794493008) (lf 3375413) (lf 3375413)) (lf 1035911484024766488)))) (node (node (node (node (lf 1335431) (lf 8855211860285916020764) (lf 1335431) (lf 1335431)) (node (lf 1908873) (lf 8265105225299742343240) (lf 1908873) (lf 1908873)) (node (lf 53332287348809) (lf 675616915825278988) (lf 53332287348809) (lf 53332287348809)) (lf 3342661)) (node (node (lf 11879456909) (lf 7084360466799689891884) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1130488177992351752) (lf 12282388627) (lf 12282388627)) (node (lf 195719848542244) (lf 1044939577087213588) (lf 195719848542244) (lf 195719848542244)) (lf 83571944275992)) (node (node (lf 10330573015638421454868) (lf 109963242962996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953575601) (lf 1130534359494672422) (lf 12953575601) (lf 12953575601)) (node (lf 202317723467824) (lf 855768597501820954) (lf 202317723467824) (lf 202317723467824)) (lf 1116998269764829248)) (node (node (lf 123705863938193) (lf 1008911876090232890) (lf 123705863938193) (lf 123705863938193)) (node (lf 113263322349706) (lf 693629114103578632) (lf 113263322349706) (lf 113263322349706)) (node (lf 3187075) (lf 882802288686039088) (lf 3187075) (lf 3187075)) (lf 94568200896536))) (node (node (node (lf 2483200005) (lf 8264961085922410414108) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458404) (lf 1080981565830021206) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 745501) (lf 747674508655378444) (lf 745501) (lf 745501)) (lf 3490145)) (node (node (lf 12013707411) (lf 11543199788) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 1130494775330652172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108016365787996386) (lf 720658409657204758) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 1116978478555529244)) (node (node (lf 711654513434574986) (lf 131953475846196) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624713411) (lf 1130534360165761072) (lf 13624713411) (lf 13624713411)) (node (lf 679987) (lf 1044939577892519968) (lf 679987) (lf 679987)) (lf 1080981567373705302)) (node (node (lf 11476983971) (lf 131948912263226) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 747672309632122888) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 127556100079678) (lf 3195149) (lf 3195149)) (lf 8412535036313332006936))) (node (node (node (lf 1188989885655097348) (lf 7896071240443822080028) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 401451) (lf 1117018059967332442) (lf 401451) (lf 401451)) (node (lf 53332690018337) (lf 5682272796012252938260) (lf 53332690018337) (lf 53332690018337)) (lf 3539313)) (node (node (lf 99516339658901) (lf 1116987273641672748) (lf 99516339658901) (lf 99516339658901)) (node (lf 2039989) (lf 1130491477735243802) (lf 2039989) (lf 2039989)) (node (lf 16175145189) (lf 8191210135125922136086) (lf 16175145189) (lf 16175145189)) (lf 819754097556504628)) (node (node (lf 103914386186389) (lf 7896107283534492270646) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490495621) (lf 5682227753418909384712) (lf 13490495621) (lf 13490495621)) (node (lf 8121147447) (lf 936838887815823396) (lf 8121147447) (lf 8121147447)) (lf 1080989264223535204)) (node (node (lf 125906229436579) (lf 8412616123096857378880) (lf 125906229436579) (lf 125906229436579)) (node (lf 132506252353681) (lf 855758701897170952) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244315) (lf 111056580591686) (lf 3244315) (lf 3244315)) (lf 8412616101106624823320))) (node (node (node (lf 10537246853) (lf 1026906483659063324) (lf 10537246853) (lf 10537246853)) (node (lf 11879686289) (lf 131956428636256) (lf 11879686289) (lf 11879686289)) (node (lf 1859683) (lf 7010483405318030360596) (lf 1859683) (lf 1859683)) (lf 702645114081869848)) (node (node (lf 6715326495144419672198) (lf 8264961099116549947444) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864795044384964764) (lf 1130494776941264932) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1941733) (lf 6493974574551758274586) (lf 1941733) (lf 1941733)) (lf 100064886997046)) (node (node (lf 14966579355) (lf 1008906379203444790) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 8191020976244990836744) (lf 44535120453641) (lf 44535120453641)) (node (lf 17249018089) (lf 999890383050162214) (lf 17249018089) (lf 17249018089)) (lf 702645108646051864)) (node (node (lf 12282290339) (lf 1116998268757950528) (lf 12282290339) (lf 12282290339)) (node (lf 1605780) (lf 8191291192222633558024) (lf 1605780) (lf 1605780)) (node (lf 3522869) (lf 1071984269562069086) (lf 3522869) (lf 3522869)) (lf 1008889886529028120)))) (node (node (node (node (lf 1597579) (lf 810733698726395932) (lf 1597579) (lf 1597579)) (node (lf 32438613270563) (lf 1117002666804461640) (lf 32438613270563) (lf 32438613270563)) (node (lf 48934106505241) (lf 6272586616372495335436) (lf 48934106505241) (lf 48934106505241)) (lf 3490121)) (node (node (lf 14026940553) (lf 819749694074175532) (lf 14026940553) (lf 14026940553)) (node (lf 1387137825643986964) (lf 1130496974085505032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 128108474425541) (lf 999880487445512212) (lf 128108474425541) (lf 128108474425541)) (lf 1116976279800709144)) (node (node (lf 10805780631) (lf 8855401024664405458996) (lf 10805780631) (lf 10805780631)) (node (lf 12953559201) (lf 1130517867088445482) (lf 12953559201) (lf 12953559201)) (node (lf 132507191877809) (lf 127553684160538) (lf 132507191877809) (lf 132507191877809)) (lf 1008916277022687304)) (node (node (lf 8264866511433774596240) (lf 1008916274136809530) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13624713357) (lf 6493974564656153624584) (lf 13624713357) (lf 13624713357)) (node (lf 3326211) (lf 96762929397808) (lf 3326211) (lf 3326211)) (lf 7379508360984463310872))) (node (node (node (lf 10000343173) (lf 8855256896282189807644) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059301) (lf 9150593984532266614870) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332690034775) (lf 765688907164893196) (lf 53332690034775) (lf 53332690034775)) (lf 3391845)) (node (node (lf 14161207443) (lf 8855301941074556616748) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1130534357749841932) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108016365787996326) (lf 6493992586751244533782) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 819749699509993516)) (node (node (lf 1286173) (lf 1008906378532044854) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1130517868430622782) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 127554086961184) (lf 2023635) (lf 2023635)) (lf 9329000538)) (node (node (lf 1351717) (lf 15033172026) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 1044926382142177288) (lf 16040845519) (lf 16040845519)) (node (lf 3195157) (lf 8781587032269226901566) (lf 3195157) (lf 3195157)) (lf 1026904284635545624))) (node (node (node (lf 7379382255801213173892) (lf 8486367050803601473564) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 352295) (lf 136347495776346) (lf 352295) (lf 352295)) (node (lf 6510223393) (lf 6272568606372032331796) (lf 6510223393) (lf 6510223393)) (lf 3375481)) (node (node (lf 10537312389) (lf 9150593961442522431532) (lf 10537312389) (lf 10537312389)) (node (lf 2039961) (lf 1130500273828397082) (lf 2039961) (lf 2039961)) (node (lf 136905372803273) (lf 936831191234428950) (lf 136905372803273) (lf 136905372803273)) (lf 98965106933812)) (node (node (lf 103914386137229) (lf 963870381855916086) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369543813) (lf 6493884492663606050824) (lf 15369543813) (lf 15369543813)) (node (lf 16712130791) (lf 127554355396644) (lf 16712130791) (lf 16712130791)) (lf 15436144742)) (node (node (lf 12148056197) (lf 8265105220901695832128) (lf 12148056197) (lf 12148056197)) (node (lf 5839151123) (lf 882780298453483528) (lf 5839151123) (lf 5839151123)) (node (lf 3244321) (lf 127557308121158) (lf 3244321) (lf 3244321)) (lf 8265105198911463276568))) (node (node (node (lf 1187979) (lf 1008892085552283676) (lf 1187979) (lf 1187979)) (node (lf 1080969475564863632) (lf 126459138850916) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7181492323) (lf 6272640663966070390804) (lf 7181492323) (lf 7181492323)) (lf 819738704125280280)) (node (node (lf 7896026205551422750854) (lf 98962086772788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 138004279885860) (lf 4362592311) (lf 4362592311)) (node (lf 62129856929895) (lf 6272631660065350516762) (lf 62129856929895) (lf 62129856929895)) (lf 1116992772475125814)) (node (node (lf 8191210140627843104918) (lf 8486529194683838267446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166948361) (lf 6051207670890045292552) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056381) (lf 999890383050309670) (lf 2056381) (lf 2056381)) (lf 8264843990133075312664)) (node (node (lf 1035927981061849222) (lf 8855446067257749012544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 1071931485487562760) (lf 48934106488855) (lf 48934106488855)) (lf 3391803) (lf 8486529178191163850776))))) (node (node (node (node (node (lf 1161964990027153412) (lf 10201415704) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1908903) (lf 125357211287616) (lf 1908903) (lf 1908903)) (node (lf 103367511432038939215052822) (lf 7010429357724455305228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3473729)) (node (node (lf 1695883) (lf 1035913683316555804) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 15435907174) (lf 3959873587) (lf 3959873587)) (node (lf 15369789603) (lf 6494019607249497178132) (lf 15369789603) (lf 15369789603)) (lf 900803497686532120)) (node (node (lf 18143619768329) (lf 8265006135112823734324) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819284126) (lf 1130511269750145062) (lf 12819284126) (lf 12819284126)) (node (lf 16108085454) (lf 747682206444732442) (lf 16108085454) (lf 16108085454)) (lf 123154362794042)) (node (node (lf 53330676293657) (lf 126456051843126) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455598217) (lf 675614715594063880) (lf 114912455598217) (lf 114912455598217)) (node (lf 17249018097) (lf 792726997603581994) (lf 17249018097) (lf 17249018097)) (lf 85772107743256))) (node (node (node (lf 1089541) (lf 8412526031313100505116) (lf 1089541) (lf 1089541)) (node (lf 94569476931722) (lf 9150611991234194735176) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526426767385) (lf 6272613637970259607564) (lf 66526426767385) (lf 66526426767385)) (lf 3277139)) (node (node (lf 1543675923) (lf 8486322023603420708908) (lf 1543675923) (lf 1543675923)) (node (lf 12685058197) (lf 1130514566271811592) (lf 12685058197) (lf 12685058197)) (node (lf 1062975421309026468) (lf 127553281654804) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 85771235573788)) (node (node (lf 720660063086346376) (lf 12080332852) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 141300197630113) (lf 1130511270421233712) (lf 141300197630113) (lf 141300197630113)) (node (lf 141303419117745) (lf 747685504979615776) (lf 141303419117745) (lf 141303419117745)) (lf 1117002667811340360)) (node (node (lf 1335331) (lf 1026938369496236090) (lf 1335331) (lf 1335331)) (node (lf 15906414733) (lf 8191075019440519381000) (lf 15906414733) (lf 15906414733)) (node (lf 3383707) (lf 127555160703024) (lf 3383707) (lf 3383707)) (lf 98966247473176))) (node (node (node (lf 11074183301) (lf 85767947239452) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 126458199326806) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008928926440472734) (lf 792710506137124876) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391851)) (node (node (lf 29139004465171) (lf 109962706092076) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581239) (lf 1130493676490096662) (lf 1581239) (lf 1581239)) (node (lf 136905372803303) (lf 1044926383081701398) (lf 136905372803303) (lf 136905372803303)) (lf 94567328858156)) (node (node (lf 1946378261) (lf 864791190053584950) (lf 1946378261) (lf 1946378261)) (node (lf 1614019) (lf 1130525565414785092) (lf 1614019) (lf 1614019)) (node (lf 1859795) (lf 7010528450110397169700) (lf 1859795) (lf 1859795)) (lf 1035951068658057312)) (node (node (lf 55528357404677) (lf 126450951569466) (lf 55528357404677) (lf 55528357404677)) (node (lf 15101206735) (lf 7674638242969750470664) (lf 15101206735) (lf 15101206735)) (node (lf 3277079) (lf 936856480001867844) (lf 3277079) (lf 3277079)) (lf 864774698452910104))) (node (node (node (lf 1155085) (lf 7896107269240841109532) (lf 1155085) (lf 1155085)) (node (lf 909375) (lf 8486529217773582450784) (lf 909375) (lf 909375)) (node (lf 141302345490593) (lf 6051225691885624573972) (lf 141302345490593) (lf 141302345490593)) (lf 3506553)) (node (node (lf 47832447000599) (lf 1035922479409578028) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814629402) (lf 1130534358689366042) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61030076604459) (lf 936831191771381782) (lf 61030076604459) (lf 61030076604459)) (lf 98965375500340)) (node (node (lf 846764701413179532) (lf 1008906378532306998) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1468229559387750471) (lf 5903624711100845686792) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1117028512710705334) (lf 855775194571587622) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1117024658043895920)) (node (node (lf 125905692565637) (lf 9150548936441364922432) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134467) (lf 909801896486158344) (lf 14430134467) (lf 14430134467)) (node (lf 3309863) (lf 130857453862982) (lf 3309863) (lf 3309863)) (lf 9150548914451132366872)))) (node (node (node (node (lf 1597573) (lf 6715389547731715719196) (lf 1597573) (lf 1597573)) (node (lf 1450121) (lf 12885770304) (lf 1450121) (lf 1450121)) (node (lf 135254360342678) (lf 6272568601973985820684) (lf 135254360342678) (lf 135254360342678)) (lf 3195205)) (node (node (lf 927828394321723526) (lf 10469851164) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (node (lf 1876069) (lf 8781442893991406600212) (lf 1876069) (lf 1876069)) (lf 1008889888743620632)) (node (node (lf 48930482233365) (lf 900818887560986676) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926223028256) (lf 137999850078246) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856716849) (lf 792718201510559770) (lf 62129856716849) (lf 62129856716849)) (lf 900825487650652224)) (node (node (lf 123705863954589) (lf 900825483422728250) (lf 123705863954589) (lf 123705863954589)) (node (lf 127557309112456) (lf 8191029983444245594120) (lf 127557309112456) (lf 127557309112456)) (node (lf 17248821441) (lf 1071950177185087530) (lf 17248821441) (lf 17248821441)) (lf 8412490000317058220056))) (node (node (node (lf 4630585349) (lf 7084369465202851627036) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 131954818023496) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521051) (lf 7010501415318493364236) (lf 6107521051) (lf 6107521051)) (lf 3162463)) (node (node (lf 5570256915) (lf 1026915279751823404) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 138004279656456) (lf 30239992635415) (lf 30239992635415)) (node (lf 13208400242012121219142) (lf 6272613643467817746454) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85771235835932)) (node (node (lf 1270064574820999186) (lf 125356405981236) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 5033730115) (lf 138000521166896) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 792721501253402656) (lf 974947) (lf 974947)) (lf 117656804606038)) (node (node (lf 11476967587) (lf 125351037190202) (lf 11476967587) (lf 11476967587)) (node (lf 129755929673868) (lf 738665111585325064) (lf 129755929673868) (lf 129755929673868)) (node (lf 3260681) (lf 936853181466984510) (lf 3260681) (lf 3260681)) (lf 7896026202248525037592))) (node (node (node (lf 1237127) (lf 85769020981276) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1026943867054456922) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609909481630) (lf 127552744636428) (lf 122609909481630) (lf 122609909481630)) (lf 3441009)) (node (node (lf 99516339626131) (lf 9150548925446248644652) (lf 99516339626131) (lf 99516339626131)) (node (lf 2039991) (lf 1130507970141470742) (lf 2039991) (lf 2039991)) (node (lf 16712016103) (lf 792716003695263766) (lf 16712016103) (lf 16712016103)) (lf 94567328989228)) (node (node (lf 88521223397517) (lf 864791191127326774) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369576645) (lf 1130525566220091472) (lf 15369576645) (lf 15369576645)) (node (lf 2023543) (lf 792723699068698660) (lf 2023543) (lf 2023543)) (lf 15033491552)) (node (node (lf 12148056227) (lf 16643981370) (lf 12148056227) (lf 12148056227)) (node (lf 15101206673) (lf 7231979435594699227144) (lf 15101206673) (lf 15101206673)) (node (lf 3490073) (lf 936856480538820676) (lf 3490073) (lf 3490073)) (lf 7896107267041817853976))) (node (node (node (lf 95118293082253) (lf 8486466129995403804700) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 1117015860944126048) (lf 62126769446957) (lf 62126769446957)) (node (lf 140752589668512) (lf 693635711173345300) (lf 140752589668512) (lf 140752589668512)) (lf 3416479)) (node (node (lf 118209782161559) (lf 7084369478396991160372) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 1130500274231050272) (lf 12685058221) (lf 12685058221)) (node (lf 16175177957) (lf 1071984264730230806) (lf 16175177957) (lf 16175177957)) (lf 900819990092513334)) (node (node (lf 14966595743) (lf 12214550582) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964805) (lf 666607516339306504) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307161176) (lf 882796792335859750) (lf 206716307161176) (lf 206716307161176)) (lf 6346382606463792283672)) (node (node (lf 3691307043) (lf 1035933474257322048) (lf 3691307043) (lf 3691307043)) (node (lf 1720468) (lf 127552476200968) (lf 1720468) (lf 1720468)) (node (lf 3391797) (lf 127557308186704) (lf 3391797) (lf 3391797)) (lf 1080947480969560088)))) (node (node (node (node (lf 1597575) (lf 9150359765465805717532) (lf 1597575) (lf 1597575)) (node (lf 1044931881714614408) (lf 8412679177889687191624) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 66526963769431) (lf 8191029985643268849676) (lf 66526963769431) (lf 66526963769431)) (lf 3162439)) (node (node (lf 14026940557) (lf 7896017206044386557996) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1130491476527284232) (lf 1482805) (lf 1482805)) (node (lf 1603336999258325028) (lf 882786895523250196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 83572212711448)) (node (node (lf 10330573011789929414664) (lf 963869282344288308) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575585) (lf 1130500274902138922) (lf 12953575585) (lf 12953575585)) (node (lf 132507192074449) (lf 882790194058133530) (lf 132507192074449) (lf 132507192074449)) (lf 12886007872)) (node (node (lf 123708011454621) (lf 105560230330426) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027415749) (lf 7674539163777948139528) (lf 14027415749) (lf 14027415749)) (node (lf 3195139) (lf 882802289893998640) (lf 3195139) (lf 3195139)) (lf 6715425574329711493144))) (node (node (node (lf 4630683653) (lf 8412535038512355262492) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 14362034262) (lf 97318390292645) (lf 97318390292645)) (node (lf 794653) (lf 747674509863337996) (lf 794653) (lf 794653)) (lf 3514795)) (node (node (lf 14161191059) (lf 7896071249239915102252) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1130496974353940492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076870068535266394278) (lf 8191075027137100775446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1116978478823964700)) (node (node (lf 86871888846986) (lf 136351522422836) (lf 86871888846986) (lf 86871888846986)) (node (lf 14161584323) (lf 1130511271360757822) (lf 14161584323) (lf 14161584323)) (node (lf 1666396739890462770) (lf 87966836375584) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1117010364392734806)) (node (node (lf 12013887651) (lf 737338) (lf 12013887651) (lf 12013887651)) (node (lf 16040730831) (lf 7674593206973476683784) (lf 16040730831) (lf 16040730831)) (node (lf 3244301) (lf 1071961172301365310) (lf 3244301) (lf 3244301)) (lf 8486322012608304431128))) (node (node (node (lf 145140366778372) (lf 864776896402423836) (lf 145140366778372) (lf 145140366778372)) (node (lf 401447) (lf 15301640282) (lf 401447) (lf 401447)) (node (lf 53332689952801) (lf 5903633724897170210836) (lf 53332689952801) (lf 53332689952801)) (lf 3359091)) (node (node (lf 10537345173) (lf 11543461932) (lf 10537345173) (lf 10537345173)) (node (lf 1581209) (lf 1130493676758532122) (lf 1581209) (lf 1581209)) (node (lf 136904835899593) (lf 1044939577221431318) (lf 136904835899593) (lf 136904835899593)) (lf 98965375107124)) (node (node (lf 88521223348365) (lf 8265042165009354391606) (lf 88521223348365) (lf 88521223348365)) (node (lf 1876165) (lf 5903588682303826657288) (lf 1876165) (lf 1876165)) (node (lf 7986798679) (lf 127554355249188) (lf 7986798679) (lf 7986798679)) (lf 1117018060974129252)) (node (node (lf 12148121765) (lf 900825485704495168) (lf 12148121765) (lf 12148121765)) (node (lf 8855446076609906933904) (lf 8191210127429340741640) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3277083) (lf 127556905418822) (lf 3277083) (lf 3277083)) (lf 9150485864056349065240))) (node (node (node (lf 11610988677) (lf 1116978477548650524) (lf 11610988677) (lf 11610988677)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (node (lf 6913040483) (lf 720657308937617428) (lf 6913040483) (lf 6913040483)) (lf 774702707851493400)) (node (node (lf 7895918115861830975622) (lf 8412535051706494795828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 1130496975964553252) (lf 1564735) (lf 1564735)) (node (lf 15906676909) (lf 7010483408616565243930) (lf 15906676909) (lf 15906676909)) (lf 1008906381418037302)) (node (node (lf 12819095703) (lf 8855446061760190873654) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 1044916486537379848) (lf 48933166964745) (lf 48933166964745)) (node (lf 140754200477928) (lf 127554489466918) (lf 140754200477928) (lf 140754200477928)) (lf 7084252369413516525592)) (node (node (lf 15503515811) (lf 12885639232) (lf 15503515811) (lf 15503515811)) (node (lf 1761367) (lf 1044949471886704648) (lf 1761367) (lf 1761367)) (lf 3359031) (lf 8855446045267516456984)))) (node (node (node (node (lf 1335443) (lf 7084360458003596869660) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 13422510152) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882073) (lf 6493947545257412608012) (lf 66526426882073) (lf 66526426882073)) (lf 3195211)) (node (node (lf 11879587985) (lf 7084369473998944649260) (lf 11879587985) (lf 11879587985)) (node (lf 169328347742228) (lf 1130500272620437512) (lf 169328347742228) (lf 169328347742228)) (node (lf 130307766132933) (lf 127553281507348) (lf 130307766132933) (lf 130307766132933)) (lf 10201653272)) (node (node (lf 88520954912905) (lf 117659824472116) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557105825) (lf 1130525563669954602) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057856721) (lf 909811793030365210) (lf 132507057856721) (lf 132507057856721)) (lf 1026930675263766600)) (node (node (lf 8265006124671624773784) (lf 1026930672914726970) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15906463885) (lf 7010483398720960593928) (lf 15906463885) (lf 15906463885)) (node (lf 3449251) (lf 999895880608301104) (lf 3449251) (lf 3449251)) (lf 7896017195049270280216))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 192420978090074) (lf 765688908372852748) (lf 192420978090074) (lf 192420978090074)) (lf 3424613)) (node (node (lf 12013756563) (lf 105564659515436) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1130493676355878932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108016365720846502) (lf 738672806958759958) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567328596012)) (node (node (lf 18143888236565) (lf 1026920777309962294) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715075) (lf 138001460691006) (lf 55530236715075) (lf 55530236715075)) (node (lf 2023603) (lf 1071984265401319456) (lf 2023603) (lf 2023603)) (lf 136348770959450)) (node (node (lf 55528357404707) (lf 1035953265466703930) (lf 55528357404707) (lf 55528357404707)) (node (lf 1712209) (lf 6494019600652427411464) (lf 1712209) (lf 1712209)) (node (lf 3277077) (lf 999903577189843006) (lf 3277077) (lf 3277077)) (lf 83569997725720))) (node (node (node (lf 1155211) (lf 864776897476165660) (lf 1155211) (lf 1155211)) (node (lf 516139) (lf 868442) (lf 516139) (lf 516139)) (node (lf 53332287299617) (lf 7010438369321756573716) (lf 53332287299617) (lf 53332287299617)) (lf 3408249)) (node (node (lf 12147990677) (lf 123156845821996) (lf 12147990677) (lf 12147990677)) (node (lf 1116998272919437464) (lf 1130507970409906202) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 16712081641) (lf 82469278236694) (lf 16712081641) (lf 16712081641)) (lf 98965375369268)) (node (node (lf 720662262378037388) (lf 8265105215404137693238) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47833655337027) (lf 630578719320277000) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712130775) (lf 6494019617145101828134) (lf 16712130775) (lf 16712130775)) (lf 131950455947370)) (node (node (lf 15369412773) (lf 8412679173491640680512) (lf 15369412773) (lf 15369412773)) (node (lf 12470404365078690807826) (lf 7674728314962298044424) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3277089) (lf 122052099637318) (lf 3277089) (lf 3277089)) (lf 8412679151501408124952))) (node (node (node (lf 1187975) (lf 9150593952646429409308) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1080989262411546724) (lf 1466419) (lf 1466419)) (node (lf 7181459523) (lf 6494001592850987663380) (lf 7181459523) (lf 7181459523)) (lf 819738704393715736)) (node (node (lf 1253401) (lf 1008905279020417076) (lf 1253401) (lf 1253401)) (node (lf 105565935550622) (lf 1130534359360454692) (lf 105565935550622) (lf 105565935550622)) (node (lf 7584211047) (lf 6493992588950267789338) (lf 7584211047) (lf 7584211047)) (lf 109960223064122)) (node (node (lf 1318945) (lf 1026920777712959542) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 6124994647185017716744) (lf 48933703852041) (lf 48933703852041)) (node (lf 2105581) (lf 127554489614374) (lf 2105581) (lf 2105581)) (lf 8412417942723020161048)) (node (node (lf 11879637157) (lf 9150593972437638709312) (lf 11879637157) (lf 11879637157)) (node (lf 52232641372183) (lf 1044957168468213768) (lf 52232641372183) (lf 52232641372183)) (lf 3350935) (lf 1026904285038542872))))) (node (node (node (node (node (lf 1106053) (lf 9150666008041444212760) (lf 1106053) (lf 1106053)) (node (lf 1450149) (lf 1035933474525855808) (lf 1450149) (lf 1450149)) (node (lf 135254830145746) (lf 666609715362562060) (lf 135254830145746) (lf 135254830145746)) (lf 3522881)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (node (lf 15504007363) (lf 7010528441314304147476) (lf 15504007363) (lf 15504007363)) (lf 963853892201398296)) (node (node (lf 48930482233367) (lf 8412580087702768582708) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 137999849930790) (lf 1581121) (lf 1581121)) (node (lf 131957436235982) (lf 6494019610548032061466) (lf 131957436235982) (lf 131957436235982)) (lf 123154631229498)) (node (node (lf 1297071879269613592) (lf 12214681654) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 127557309112516) (lf 7453160220494521352200) (lf 127557309112516) (lf 127557309112516)) (node (lf 17249018081) (lf 1044931881982099498) (lf 17249018081) (lf 17249018081)) (lf 6641602569237720039448))) (node (node (node (lf 872488965) (lf 9150395794262824747036) (lf 872488965) (lf 872488965)) (node (lf 11476942986) (lf 125357748158536) (lf 11476942986) (lf 11476942986)) (node (lf 12691900407449987498008) (lf 7010483400919983849484) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3359063)) (node (node (lf 1812111379) (lf 819749697295401004) (lf 1812111379) (lf 1812111379)) (node (lf 12148056213) (lf 1130517864806744072) (lf 12148056213) (lf 12148056213)) (node (lf 1062977070777794724) (lf 6272586621870053474326) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 900805696441352220)) (node (node (lf 1269787) (lf 8412724202890844700724) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595480224) (lf 138000521019440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445818464107210014928) (lf 1044926383752790048) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1117002668079775816)) (node (node (lf 2617548835) (lf 117654858416186) (lf 2617548835) (lf 2617548835)) (node (lf 129756332376260) (lf 1044923083607244808) (lf 129756332376260) (lf 129756332376260)) (node (lf 3178761) (lf 1071953475720118320) (lf 3178761) (lf 3178761)) (lf 819738698957897752))) (node (node (node (lf 13221666949) (lf 1008892084880883740) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 14362165334) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123160269340830) (lf 1044931879968833548) (lf 123160269340830) (lf 123160269340830)) (lf 3441003)) (node (node (lf 29139004497941) (lf 963864884297777196) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953510041) (lf 1130494776001740822) (lf 12953510041) (lf 12953510041)) (node (lf 132506789404873) (lf 6494019608349008805910) (lf 132506789404873) (lf 132506789404873)) (lf 1008900883591462956)) (node (node (lf 18143888187405) (lf 8265006136212335362102) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 138003608223814) (lf 15369543875) (lf 15369543875)) (node (lf 1859763) (lf 765702101304426532) (lf 1859763) (lf 1859763)) (lf 123154631311456)) (node (node (lf 10773132750418740527108) (lf 15435874362) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15101206729) (lf 792708307113869320) (lf 15101206729) (lf 15101206729)) (node (lf 3293463) (lf 107758045675588) (lf 3293463) (lf 3293463)) (lf 8855301930079440338968))) (node (node (node (lf 1206988891270258692) (lf 9150485866255372320796) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1450033) (lf 8855464099248444571744) (lf 1450033) (lf 1450033)) (node (lf 141302345375905) (lf 6272586620770541846548) (lf 141302345375905) (lf 141302345375905)) (lf 3539321)) (node (node (lf 1252030384833749010) (lf 11543593004) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1414162721943142426) (lf 1130493677161185312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1630363545429098570) (lf 999881586957287446) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116991672695062580)) (node (node (lf 10805829787) (lf 1026920777310224438) (lf 10805829787) (lf 10805829787)) (node (lf 1468229559387742274) (lf 6124985639985762959368) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2039929) (lf 1044939578295173158) (lf 2039929) (lf 2039929)) (lf 16107233392)) (node (node (lf 125906229436549) (lf 117660629778496) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430134419) (lf 936823494653034504) (lf 14430134419) (lf 14430134419)) (node (lf 3440941) (lf 999910174259609674) (lf 3440941) (lf 3440941)) (lf 117657945423896)))) (node (node (node (node (lf 1138823) (lf 7895981168451274506268) (lf 1138823) (lf 1138823)) (node (lf 1908913) (lf 136352327729216) (lf 1908913) (lf 1908913)) (node (lf 135254830145686) (lf 6493929530858903093260) (lf 135254830145686) (lf 135254830145686)) (lf 3227973)) (node (node (lf 9731940489) (lf 9150666010240467468316) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 1130480481410842632) (lf 12148170899) (lf 12148170899)) (node (lf 55531981545509) (lf 855765297758978068) (lf 55531981545509) (lf 55531981545509)) (lf 1026904286984699928)) (node (node (lf 48929945329673) (lf 8412616116499787612212) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926222913568) (lf 1130525563401519142) (lf 175926222913568) (lf 175926222913568)) (node (lf 202317723713616) (lf 792718202718519322) (lf 202317723713616) (lf 202317723713616)) (lf 963875882433953856)) (node (node (lf 123705863938201) (lf 963875879145439290) (lf 123705863938201) (lf 123705863938201)) (node (lf 1663051) (lf 1044917586049024008) (lf 1663051) (lf 1663051)) (node (lf 1157561459784024256) (lf 127554758049834) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 774702705905336344))) (node (node (node (lf 1409392645) (lf 7896026204447548293148) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 136352864600136) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909840411) (lf 738667309400621068) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 10134659219) (lf 94565114003500) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1130488178260787212) (lf 34638307581975) (lf 34638307581975)) (node (lf 13208400242012121219110) (lf 6493974572352735019030) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1008892087766876188)) (node (node (lf 1270064576834265106) (lf 126455917625396) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5570601027) (lf 1130525564072607792) (lf 5570601027) (lf 5570601027)) (node (lf 974899) (lf 1044931881311010848) (lf 974899) (lf 974899)) (lf 1008923973335646294)) (node (node (lf 12013838499) (lf 126450683035706) (lf 12013838499) (lf 12013838499)) (node (lf 129756332327052) (lf 6272640657369000624136) (lf 129756332327052) (lf 129756332327052)) (node (lf 3293449) (lf 104459510792254) (lf 3293449) (lf 3293449)) (lf 819738701105381400))) (node (node (node (lf 1368199) (lf 1080949679992553500) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1117015860944044122) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843297) (lf 999876089399148556) (lf 1843297) (lf 1843297)) (lf 3457393)) (node (node (lf 10537312403) (lf 117659287601196) (lf 10537312403) (lf 10537312403)) (node (lf 1581237) (lf 138004279771158) (lf 1581237) (lf 1581237)) (node (lf 15638257865) (lf 855766397270605846) (lf 15638257865) (lf 15638257865)) (lf 1116987274648551468)) (node (node (lf 103914654638235) (lf 8855301946572114755638) (lf 103914654638235) (lf 103914654638235)) (node (lf 13490495621) (lf 1130534363252768862) (lf 13490495621) (lf 13490495621)) (node (lf 8121147495) (lf 792723700276658212) (lf 8121147495) (lf 8121147495)) (lf 15033524320)) (node (node (lf 15369281699) (lf 7896107289032050409536) (lf 15369281699) (lf 15369281699)) (node (lf 16174948497) (lf 855758700689211400) (lf 16174948497) (lf 16174948497)) (node (lf 3162395) (lf 1044949475913236548) (lf 3162395) (lf 3162395)) (lf 900803494398197784))) (node (node (node (lf 10537279629) (lf 963856089278496796) (lf 10537279629) (lf 10537279629)) (node (lf 1369155863667154988) (lf 15033253984) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1153045214564843680) (lf 693635712381304852) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3383707)) (node (node (lf 118209782145171) (lf 7896026217641687826484) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 1130507970812559392) (lf 12685058205) (lf 12685058205)) (node (lf 1974509) (lf 6051252716781923729434) (lf 1974509) (lf 1974509)) (lf 963870384875814966)) (node (node (lf 10671579287) (lf 8412724203990356328502) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7674512142180183867400) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924184) (lf 936839987327451174) (lf 25233924184) (lf 25233924184)) (lf 6641530511643681980440)) (node (node (lf 6912663591) (lf 105560230543424) (lf 6912663591) (lf 6912663591)) (node (lf 14094467220) (lf 1044946173351772168) (lf 14094467220) (lf 14094467220)) (node (lf 3424565) (lf 127558247759960) (lf 3424565) (lf 3424565)) (lf 10201284632)))) (node (node (node (node (lf 1204363) (lf 94568469331996) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9150548940839411433544) (lf 1400875) (lf 1400875)) (node (lf 53332287348761) (lf 5903651734897633214476) (lf 53332287348761) (lf 53332287348761)) (lf 3211591)) (node (node (lf 10805715081) (lf 8412526040109193527340) (lf 10805715081) (lf 10805715081)) (node (lf 169328347856932) (lf 1130493675550572552) (lf 169328347856932) (lf 169328347856932)) (node (lf 1603336999258325028) (lf 936830091722801172) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1080947482513244184)) (node (node (lf 88520954929301) (lf 8265105214304626065460) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 1130507971483648042) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192074417) (lf 909811792090808346) (lf 132507192074417) (lf 132507192074417)) (lf 963880280480464968)) (node (node (lf 123708011454617) (lf 12885426234) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027415693) (lf 693629115311538184) (lf 14027415693) (lf 14027415693)) (node (lf 3227907) (lf 909823886718713904) (lf 3227907) (lf 3227907)) (lf 810731499703140376))) (node (node (node (lf 4630814725) (lf 8486322014807327686684) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511147) (lf 8412724221582542372950) (lf 103915728511147) (lf 103915728511147)) (node (lf 191321466421276) (lf 6494019602851450667020) (lf 191321466421276) (lf 191321466421276)) (lf 3539297)) (node (node (lf 10403111059) (lf 8265006130714777223212) (lf 10403111059) (lf 10403111059)) (node (lf 12819292327) (lf 1130500272888872972) (lf 12819292327) (lf 12819292327)) (node (lf 1071984270166999206) (lf 1044923084546768918) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 10470121500)) (node (node (lf 85772310036618) (lf 864791188308705334) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235326147) (lf 138001460543550) (lf 15235326147) (lf 15235326147)) (node (lf 2056439) (lf 127554086813728) (lf 2056439) (lf 2056439)) (lf 14362402902)) (node (node (lf 15235113123) (lf 1026943867054456890) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 747672310840082440) (lf 14966972619) (lf 14966972619)) (node (lf 3260685) (lf 909831584239665214) (lf 3260685) (lf 3260685)) (lf 100065759117336))) (node (node (node (lf 145140366901257) (lf 8265006121918684200988) (lf 145140366901257) (lf 145140366901257)) (node (lf 516145) (lf 15435874394) (lf 516145) (lf 516145)) (node (lf 6510288977) (lf 6051207677487115059220) (lf 6510288977) (lf 6510288977)) (lf 3391859)) (node (node (lf 10268876933) (lf 8412724198492798189612) (lf 10268876933) (lf 10268876933)) (node (lf 2040001) (lf 1130494776270176282) (lf 2040001) (lf 2040001)) (node (lf 16712016101) (lf 882787995034877974) (lf 16712016101) (lf 16712016101)) (lf 900818890580885556)) (node (node (lf 103914654638229) (lf 8412616117599299239990) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613957) (lf 6051162634893771505672) (lf 1613957) (lf 1613957)) (node (lf 7986798647) (lf 936838888352776228) (lf 7986798647) (lf 7986798647)) (lf 15301927012)) (node (node (lf 11611185285) (lf 109964048269376) (lf 11611185285) (lf 11611185285)) (node (lf 1728595) (lf 1044939576281907208) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 114355115524166) (lf 3178785) (lf 3178785)) (lf 109961363914776))) (node (node (node (lf 11611119757) (lf 10469720092) (lf 11611119757) (lf 11611119757)) (node (lf 132504104607917) (lf 1035953265735155812) (lf 132504104607917) (lf 132504104607917)) (node (lf 7181475939) (lf 720657310145576980) (lf 7181475939) (lf 7181475939)) (lf 774702708119928856)) (node (node (lf 7896026202252887867526) (lf 100067638165556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738356244535) (lf 1130500274499485732) (lf 35738356244535) (lf 35738356244535)) (node (lf 1941677) (lf 720660607472500762) (lf 1941677) (lf 1941677)) (lf 100064887128118)) (node (node (lf 14966579351) (lf 9150593966940080570422) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 5682272789415183171592) (lf 48933703852101) (lf 48933703852101)) (node (lf 2105595) (lf 1071947978161831974) (lf 2105595) (lf 2105595)) (lf 7379400274593406222360)) (node (node (lf 15503646887) (lf 8412724209487914467392) (lf 15503646887) (lf 15503646887)) (node (lf 52232775721031) (lf 999873890375893000) (lf 52232775721031) (lf 52232775721031)) (lf 3522871) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597587) (lf 7896017197248293535772) (lf 1597587) (lf 1597587)) (node (lf 7181131819) (lf 9150593976835685220424) (lf 7181131819) (lf 7181131819)) (node (lf 66526963769417) (lf 7010456379322219577356) (lf 66526963769417) (lf 66526963769417)) (lf 3244363)) (node (node (lf 14027071633) (lf 7896026213243641315372) (lf 14027071633) (lf 14027071633)) (node (lf 12685058227) (lf 1130507969201946632) (lf 12685058227) (lf 12685058227)) (node (lf 1062977070778040516) (lf 1071938082557181972) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 774704907143184412)) (node (node (lf 10805780629) (lf 1008905279020679220) (lf 10805780629) (lf 10805780629)) (node (lf 12953460897) (lf 138004279935018) (lf 12953460897) (lf 12953460897)) (node (lf 132507057660081) (lf 127553684307994) (lf 132507057660081) (lf 132507057660081)) (lf 1035937874518523976)) (node (node (lf 8265006124671624773776) (lf 13422362682) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906513093) (lf 720650711867850760) (lf 15906513093) (lf 15906513093)) (node (lf 3482023) (lf 127555160555568) (lf 3482023) (lf 3482023)) (lf 810731501850624024))) (node (node (node (lf 10000375941) (lf 864776894657544220) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 8486529212276024311894) (lf 103915460059277) (lf 103915460059277)) (node (lf 192420978090070) (lf 1044928581433901068) (lf 192420978090070) (lf 192420978090070)) (lf 3457381)) (node (node (lf 14161240211) (lf 7896107278036934131756) (lf 14161240211) (lf 14161240211)) (node (lf 12953510069) (lf 1130494775867523092) (lf 12953510069) (lf 12953510069)) (node (lf 132506789404901) (lf 738672808166719510) (lf 132506789404901) (lf 132506789404901)) (lf 900814492534374444)) (node (node (lf 18143888236557) (lf 100062672142390) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715013) (lf 1130525565012131902) (lf 55530236715013) (lf 55530236715013)) (node (lf 2056419) (lf 6272640672762163413028) (lf 2056419) (lf 2056419)) (lf 1106010)) (node (node (lf 55528894275619) (lf 125351439925306) (lf 55528894275619) (lf 55528894275619)) (node (lf 62128917192777) (lf 7674611221371986198536) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162391) (lf 127556100227134) (lf 3162391) (lf 3162391)) (lf 10201022488))) (node (node (node (lf 1269899) (lf 8855301932278463594524) (lf 1269899) (lf 1269899)) (node (lf 909355) (lf 1117024657037197402) (lf 909355) (lf 909355)) (node (lf 12986944728738332016672) (lf 675621312663830548) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424633)) (node (node (lf 12147925125) (lf 1026915280154820652) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115755) (lf 137999044771866) (lf 34638576115755) (lf 34638576115755)) (node (lf 16175145161) (lf 999881586957139990) (lf 16175145161) (lf 16175145161)) (lf 1008905281637974068)) (node (node (lf 846764701413228692) (lf 8412679167994082541622) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630687899719) (lf 7674476113383164837896) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781975) (lf 765703200816054310) (lf 16577781975) (lf 16577781975)) (lf 136348770959466)) (node (node (lf 15369281669) (lf 8486466149786613104704) (lf 15369281669) (lf 15369281669)) (node (lf 1761491) (lf 882780299661443080) (lf 1761491) (lf 1761491)) (node (lf 3178789) (lf 15569977414) (lf 3178789) (lf 3178789)) (lf 8486466127796380549144))) (node (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 15301689444) (lf 3691421747) (lf 3691421747)) (node (lf 7181459491) (lf 747678906701889556) (lf 7181459491) (lf 7181459491)) (lf 83571943882776)) (node (node (lf 18143619768341) (lf 1026919677798334516) (lf 18143619768341) (lf 18143619768341)) (node (lf 12886466742) (lf 1130496976098770982) (lf 12886466742) (lf 12886466742)) (node (lf 7449960551) (lf 738675005982015514) (lf 7449960551) (lf 7449960551)) (lf 117656804573242)) (node (node (lf 35736342732825) (lf 8855464076158700388406) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101460473106039095364) (lf 6493929528659879837704) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2105533) (lf 1071947978161979430) (lf 2105533) (lf 2105533)) (lf 8486204919017992585240)) (node (node (lf 1368229) (lf 123158187999296) (lf 1368229) (lf 1368229)) (node (lf 103367511432038939215151174) (lf 5534689831825006821388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375425) (lf 8855464059666025971736))))))
set_option maxRecDepth 524288 in
private def p21574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ec2a185370af2239c57d8ae705792bee1838afb13953a9612b8ada9d472bec4ca46cd8af615e4030805d049a1b32736ce5515a62b6c12b8adc927f2bec49f4e5595a63abc56d8e551d463a1272acea51cda01742bd857915cf06cc0ff824895a708645738eaf15a52b9e56989cb0a8614dc7298201057a2b9c57d827111cd2bee4c382f714192b9e1078b4095c70c2c2ffc5ff0bf12b4e1078ae2843308644e54ac38c4e0a5a55ec3cb0a510b7e2858500843308641148e570b263a3c7328e5502e22b4c5618ad91d6a2a4c082880484330b7c56e822904312ac6140829684332abc10c8b16955f017c111476382e20c1216fc22905be2abc14282f70ec62834558822315b12ac63b182f50452394c09a82cf1262088c29f857915922bd415781c315fe29fc10284a0955f0b7c17a8aaf1ca63ada557c2291cae2b6216fc2df15620bd429f8579130e3adc5578ad504562b6c10782c1126212840e18a7e955f15dc2bc820b040e0b141658adb141a08b41368309155e2a2456980910a5605a41e581a095630b7c17a82290af614fc2bb857905560bdc3b08a0d156207fc1058207059e0b5456b8adb064e0abc1168ac3155e05a40798041003a39440f44ab18a7e15e456a82cf045624c456d81c314fe083c25042df85be0bd42bd853f0aee15e475c82f7141a04d416789311562059c193820f094229fc0e18afa95630b5440282cf1262394c02f857b0a7e15dc2bc813901622ac4193820f094229fc0e18abd15cd2ac610b831f1cde2ac455b822f15ed04d60dd805f0af615dc10382d7059e0b541938a8b126220140b38135052e06542f98a6f0c12199c7064eb99ca60bd475bc5430a7e14dc2bc8987057a0b3416081ff040a07dc545893109422a142a78a7f038611d47034eb5841a082456d822b15a9394e0b78e529d63017c7584eb380be009c0148ab915823ac60588151026d3abe0b885928c9f02443274ead876a14542824eab85020b942fc866f0cb615aa223c44715253aa61298ea784aa2bfa752ce5704ce3a142c9808b0a1214142648253163d2b160588e60957b2af407f8ac49d4714fc29b85930116142428284c909712ad6026817515693a761338e84956b0ae40794ab19d3a2ac455a4ea1820a014274fc02700d13a76118822d15e93a6e2ed8e998cb216aa749c0a301563a4a742c1fd04b23a1274bc66f0bf13a5619983ae9d27398456b4e9181160c12747c2d505960bfa746c6270ad52ac61158ab0823b00ec08e4e8b80520142724ce490ad5396633585b28c7314d472c86389d130cec1f54e87808201e272ac1751ca92cb61fb8b2c86cf0cc41fe83669d0b07f47318e8384c62c02731c1fd04be398c7368e571ccd3a06028800101cd39fe32c85c2868f0d1c24f464f80ba05543274e7d8cd216fa733c205163d398e02e81b303fa097c12c8b1483fb15ec2bc8e6303fa01747338e751cfa09240d9c1b3044d39f67398e749cf712a41b34e73862639ca73acb131cea2ccc73181fd0472096c5904e79855639de18982fe9ceb09545894e6783fa398c11e82411cce2c82739c2b705fd39c615b83049cdf05347344593860a0b1418041fd83fa020c73741fd9cc639b42bd85790b262c84127825b03fa2c4a737ce631cda2d2e1898300957719ac2e845939576398c736831715e208a411a822715fa007401080311cc22b9409f80670b62164c2e78e6f0602022c0bc817507262d3c5688b4b015610bc0964e6f9cc60c4c736c57b0af209341288e6b80c206b411346218cd2185218bc16b062e0c022eac5d50c921882734c05f0269399e1298b329cc7395c5908e6316660c4c17f82b704b62c4a732c16b062a0c02731ce5704a62c82730c1710bed397e05780f29cbb16fc33485a69cb719ac2dd4e598cde195272bc0610445395615c83049c37018c70d46458cda1912729c05f016e04e2327c03f00f1167e2cf864e9ca30d5424f4e4f86a20faa726c3bd074d17de02f81388b47168c2fb4e2f9c5e17e2265c4cb0ae901be03783ae9c5738ac2fc4e4b8ada392614c86278cba17b633685ec8b3b197c2ce86030615169631385a50cb615b2723c2ef0b0539162aa835f07fd390e1a583ea9c83030c14c4e3f81860fb2262c585098938f60d780228bff16942ff4e3b87be03741f64e398b4a17fc1864e378bfe17d633785f49c6b03540af4e3387be38c606a83ec9c5f19bc2f54e2d84fe0a622e6c0e5056516862d085cc9c5719bc32d44c5898a15d226dc4db0ae938a60ca84709c4f19bc31345ef8cc217ba712c4f306aa0e9a305c5870ae90a8e1a080050c1619a42c840b3854602cc0704e23822e02bc0704e2185d2160a70fc37117d904760258097023a016a70ec6490b8906c60b68448835f06bc0d8854a9c370edc1c9462d877602320d1c6690c5906760d1807f033938661d983d49c2f0c7404e827a8c4718543348622881f103c29d84089c2b119c2c14e1388c2160a223caa5085e2aaa221c4470116110a708c04b01360e1402d4e0f83ce074c0114e0d8aa6108c2b64e0b85e2160a704c2eb0b05381e2b584931c0b197431dc66d0c75380e2a08e0189ee160a6ffc5530ad937f61f083e3004537ee13685129bf30a1417b82e29bef06cc0fd49d19bee105420c89d09bef273c20f89da9beb37d44a9841f12b937d620a841912a9) (ReplayFast.packedGroup 6 0x2c2c5698b128007015c0bc80250002022c74285090a0a2c44587817d01c614dc2bb85411d5a131c585846f160e104422a83fd06e6284a000c179020a000c09585db0cb216ac2e18051020a00040748255165e0ff4593412b800605e4082818b025616fc33485a700a2009c0168255165e115455b8b2507422caa095c1050316000c0bc80eb02562b842298ade825705e405580e9025605ee12a8b2e825710ec74787ee800739e40014057804a04140758057025609540bd8add164602ac7368e390b7e04ec09f86690b662ae42d38053048200ac57c417b84c204ae0be80e301d604ac0bd405782fa038c075817b00ae04ae581812b15663afc12e8afe825703ac56b8025020a020c09f818702561774170864915fe16dc1118229004e019a095c0ab043e04aa02bc17d01d615ec2bb82af034a058402b83270472096c58b41a5855e069407185b3047900960718307004a0aac17f81eb055e015c2d981a5047b08f42e2802700562ae457c824104aa39da2e2c0eb15ba02ac0be80e302f604142bb80530b4e19a42df80e907ea11c4221423d8b6603ac56e80ab02fa038c0bd81050116020c11e80530b4e19a42c885bf000a03a419483f50726110c59c844f0b8908f6013802d047a2ae22e2c0eb15ba014c2d385ab0cd219642c885db000a062419685c51669069604181a503522b9a2d9c5c7167616cc59a837b1679171e1be8b3c8b6703ac56e80ab020a16cc07485bf0cd216c42e283a11d3e2ae22e2c13f07422ae202bc0eb05560bfc1578add0156041409d80570312176c32c85c301d216ce59e83fb166d015e2bd817d01d6058415582ff055e2b7405580e302f60414227844307ea03a42df86690b4e015c59e845d16760dec11ec3a11669015e0828056843f174c2e886590cd6170c2ec80e903120fd4227844283d70c1c01282ab05fe04140be80eb0af62c0c17b87bf1c6a03ac56b817d0aee214409f8183156626ec586847107420f1c582837b133d009608280eb03d6000c56b8e6d0b7e19a42d3802515e607c60158050804b01fc0418051004a009c559824100f22c0411e8ea8800703ac12a800315b607c456a823504b62b620f8c10501d6022c0d385c704c618bc57285e503e1000e12a821f020a39b42df86690b4e000c55b8367804e0142001c1051cda171432485e30b7e19a42d3808b04b60144131800300560d9c0f8c1f1095214221b3cb21046a2bf20f5c1eb0af605f40758161043f041410f8e6d0b7e19a42d385c50c92178c082808b00a2095412d8263000600ac57b81f1047212a42848b20843f03ac12a825b15b608e456c41eb8af605f407581610276041456b80ab1cda16fc2e186690cb2169c2e9812b025a07ac584839707362c1c5858b0506e600b402941eb885e2c3c0bc82f9160503ae04185430a6e394c0b8817302ce07ac75c8367043e0af45818b0f15d22bd47508aff155e089c114801d026e04ec2d9830912da2c0407582390c922acc2db80668b67041457a81871c72177475a8649157e16dc75880671565087e2d98eaf1d72059c0b981711ca6087c58b8eaf15d6022c29b85770a82099412b8b21162a141428d846f1636104458c845507fa28f210fc171043e2bbe12e82531645087e2d98eb9024e04d40b3817302e2394c04585370aee150412e825f043e2bbc5a185050a3611bc59d8411166e11541fe89a28b673abc0b981710b662cfa1b3c1eb02e605c41b38b0f167e3abc2d9c25d16390d9e75c81eb02ce05c4041836716062ba40828af51d422bfc55782270452007409b813b1d7619ac2d9806715663afe11c8ebd84ae2c0275dc5d905f6061a750c1eb02e239ee12e8b0295eb009c0148ab31d622afa1b3ceb902ce05c41b386150cd2169c57a802b1cf63a845774e7b95ea00ac1b386150cd2169c7578eb902ce09747508aea9ccf09945904af582e207fc57a825d15f12bd675781ff15e90d9e75c817105560d9c73d8eaf04ba399a73dc08b010e020c59c8393166e008419483fd1cf607ea1b3ceaf024e04d40b8836709ca099458b43679d5e3ae40b8808b1d76142475784a906ce2cdc12e8b189d772d0c12e8b209d7307ac0b88e53158e2b34757825d15913a0604584b10a1107ae0b88e531d7609840f545c78b5e171c74041eb9d72394c0b885430a6e07ac15e816702e63acc5778b3f020a01442d6864912da03ae2ee85c50106041407380eb014610ec09b813b03113ae675c81711ca63aee1308acc9d73059c0b88083055e3acc577810500a216a433585b304aa096c5918b17155e08e4113822915720074033813b026d39de59182af159539ae05582e1055e04ac7368e7f0ba52bde57b8e6b16290ae615c8e76846b06b411a460f8cb2183a75bc1ad049908e602e823904453ad605380a515ae394c5634eaf80c206ca751cafb061d08d6030823504493a1e74d81869cdf3a642da4e6d8156039a72ac171060117ee33685fa9c73061c0738e7f0bb5090602e809304823a1a57dc65f0c052b4e28d85048bf338e42fc465f8cc2197a366cadd1ca62b3210cc281053104d610c8ad31caa1b3473681351646094c58b81b304aa2c0a573c227162d04d6729857b0aee15e45738afb11ce3a8c19382cf02ce39bc12889cb1262261c140813495f71b342bd85430a6e15e415e81b303fe09244734ae78d9a)) (q (ReplayFast.packedGroup 6 0x2a5c54780ab006204fc033812d0b6206ce33485ce835b08340008a9904b62a6a02bc0e30572015a071c0e3035a080c1098363168106b60008a9f04ae2a72071c2010002038c106800104c22a620c3c3a107d505ee0008aac827300f4708412b8a6e15041b240e3953e08445a040538c9216f2000c1eb0001000e1898e548003000400180e300a62c0a071c003000216ca029ceaf01c50006000817b1d5e061a000c12b000600042bd805300be39a409c8011016205ec111808d013e02540b2417b80060d8a029c00300a504ae0018001010a014c09c801d044e038e577812a80a7038c75240258b7e19a42dc80c88007080400180e3000215ec0bd802515ba2cec02f8e690272004405881ad01c61b3456e805f000204e40588ac102023acc1dc83bb16722cfc59b833100a500960d9817b043e14140fe8024843f15e415d41fd800209e41e741b38402021400081b302720074113825d04c22bfa0d9c0e304c22b5a0d6c08d012602740b2405386e60ff40298361034b18842d3417b876a2b4a0bac6530c12181c18740e383d6038c0fe81750a2d038e0f581fd164e07f407181b304823abc0bd40e383fa038c59581a502f712c458a40e381c600040bd8305056e07f410f8b2682f7038c59b80e304ae07f459340e3877a07f40d9853f0a6e15dc2bc817b0a52038c7318e75097a06b41e18b0081c705ec1378eaf01c509be0bd8002848314dc29f84bd16020f0c599417b82f60dcc1de81fd036615dc2bc85050a1214ac2638a1c844715dc2bc8276835b1434530417b82f6000473881fd15de05ec757842a82f707f40bd8003085a39d20bdc3bb03fa06b40bd8b0e835b07f40d682171d52096c58041ad8002145c1808307077202141b981fd0b6e089c11181ad0452170c12a8b0915e600ac02a85a70b5619a432c86150bd2090413784a905bd170e0fe8b2915ee0cc401580550b4e19a430a8b2d06c116de7538b148a2f07f428b8b030b670954591451783fa0d8a258c1fd15dd10ae0fe812b82562c521b2c40d08990aee02e8063075507f6100800116960aec1b28b3b036612c45698b3703fa10ac58144b185760d9459d8b03036614fc29b83b509622cda1b2c36500060aec1da8261161510ae29f853708550aee15d8b370576098458342bb85760d960128002857706cc29f853705762c0c1b284b183fa10ae25e83c38956295a1b2c1b307722ce41988365048212a4280851716810d9630b866b0c3a0e4215dc00307720ef42bc825d04c22bfc11c83aa836706cc0f5c0010b2506ce0f581b3166d087e12a8b0683d710ac0d982bb06ca07ac0fe8e6304b22c8a0f5c1eb000211340d985370aee15e42a085050a1212c4295840d043e2d021b2c2bb036616cc1b282bb085614fc29b85050a1212e428a8b0b04aa2caa1b2c2bb03d600042158449089e11341fa81b306e60f0c757836503fa398c12f8b1687870aec0f5800108561124227844d07ea06cc2d9837306c90aee10082ba86cb1414284850b09520d921c9c06307250aee21581b3004a0aec0fe436586ca188c1e142bb84c60aea215c1b303d60eec0fe825f03d60eec0d9842b0b6e3abc7318b168b6f07ac1dd842b036616ce0fe842d84b23a0a215c1b308563abc7398b16885706cc0f583bb03fa0edc1d9842d085608e41318afe885b15e403283aa885706cc0f583bb03fa098c55943cf809e02321e0c5a90cd618341a0427784ee14120d9c25d036509de28484b10a5506ce13281eb04ee2c8403081b305ea000a13bc3bb04ee3abc28484b1163d09de13b836384ae09845804277877600920f5c1eb085609dc12f8b4e84ef07ac2158b4f04ee018c58e81b304c62c3a15dc00116962c0a0fec1fd168508f6013806a83d70004215827700c60ee41c98b4706520ccc5a2836f047a2d3403183b9072600540f58504847b1414284850b09520f04311823c84ef10ac2168b4884830cc411ec37306c507ae03181ea843f0ed429f85371d5a0c1428482bb097107ae1e7808c834b0ed429f853700c206cc28285090a2a12e2071c187162e097c5a1400180020804071418784ba399a071c0e31662081400041759d5e05d2071c0011d5e038c731817595de04ae12b8b1681c70004740825300023abc58f40018116038c282800102ea020c0c3826104aa096c58b812b1645061e04580e30a0a00040ba80831606097412b8aff160204ae13a822281c700040ba800381c6098c00140e3962609845a1400180022b1c071826315a1038e00080830116038c5648ac70446141412a82751595038e000825b158d015e1078ace804b1414284853f0a6e145c25c400180ae009400080e281d719b432b853481c7022c041825504b6098c5918b171686038c1114001804a00040458e6504aa096c1318aed15d62bc472b80e384ea141202bc261004b000407180eb0116020c2a185370a822b5c5748e6502da0af45818b0f004a015c2178b0907262c1c208802107fa089c57f82e11351015e4b682f7136900960008ae902da2c3c7328b0301d62b5c0458083004a2c4c282805715fe089c111802107262c2421789f504ee3af202bc00115d2399473d402580022ba4732800384ca2c0a000c057000639e4001802500ae00040bc8b0f1d2603ac56b8105011639b471c85bf027e19a455985d70472062c57f845504be) (q (ReplayFast.packedGroup 6 0x1a241708aef0cf91a2610e8aed0cfb1bdc37286950e8e2ac43138e0c8ce70b3c16a82290e962b6400480190ce60c7c18a831b0d6e19f43448aed04222ba2344c0170012038402e812905c21a24602822d191519f618d8315063e005c00480e10452017403080190d6a1b4c33e80c718063214118821118f11ad600b800901c20174030805f0e7604a45788689180608c435a46898d12031c36e46b58d6a321c63c82af03fe31ea39dcc1b194e341c68482af046234040ff8cfa8bdf17bc558467385aa0b3c56c873b0ce6087435846738ce6005c00480e100c21d7c6388c5b020e32223afc67300c21d7c65681031a511d7e07f810d19911cee00b82d500120b3c0708ad900ba017c3af821d0e762bcc57a8c09182e03fc34a473b85aa0b3c00b800901c21d7c10e873a95eb08b4117814719e6081c6774af380ba017c600822d045e31a41038c6495e301740308c3702863212577c22f04563102576c05d00be08bc1158c1c95d730b41168d4a95cb018c02e83cb07552b8623b84928ebf0184570875f027e050c638475f95c201740308c03027a30923a5c083060a038a39dc73b0d611cf60ca81608e17351465c82af1a7d1bee06181628d6b1ad437d831518b91bee6298bff027e315235acc5b05c2314a2e6c5590b991a6e385869b0df61ad4094873c8df70bac56981950e9610c439e469b80ba017c34d86b505d61bec57386d115ca0174030805f15d21d7c10e8c1b0462341a574c05d00c2017c60c8cfb045a33f237dc2cf0dd21bec14281bb156217ac74b82e715be1b4410e875e95cf0bac02e806100be091c572c31f02c11a6e5728ae70276017400b800900c2017c16a82cf0d36038437480c7180231941178c6695cf04ec02e80170012018402f82d5040e0b3c34d80e10dd2031c6008c69045a319a572c6d100ba018457286d105d20174030820709ee0932572c271048d2b3e1768ace95bf13dc174805d00c22b7a570c05d00c2017c60d8cf1028e319a39dc1290e752b7e138824c959f075412741b7836e2b3a56cc083002e03ec56c86688b47154c2d14add9922050c62441b7836e31cc0a18c26959f2b3c67a45a3856615b42d1866695b70f541d54ad9802e020c08c80f295af017402f818f02c12b561e3847095a7017402f816095a30d4430a4acf98d6051c60f41b7827a04fc60241b5836a06dc2a541a7834e10b2565c1a7038d05c60b88132959302740b6808c958f37c46be84ab1bbd2b0624c8abf9c0a15aa55cc04d081d13a631884e8956f167c3314ab38c7e37fa557c47508f625f2556c3df08192aae080810f19992aa612a8259190516fe2df805480cf39bc0334aa7806a0322552c54907d92a8e25885a8847b01442d48e5904792a8624385610a952a7e196832b1b2d2a760b780b701f52a6e2f78602953301dc0b24a9788ea124a54ac545093d17ce2c285f2952714c424b4a918b620a5a547c34b07e51b36298849089a3134424f44118ac61042337c3df07dd19b62c485828cd716241e884708cd30f7c1f6466186aa0fca32cc34d07e5195e0c7846a8cab0d542524653816204ca205c56301da102a328c58b0b05190e32182988c930cec2484647890a120c01146438a5e15b20c9c19308dd18fe57d830c8327064c0c6808c8c7b0374154463586aa0faa319c28105cd18c632f86468c5f11dc275462d80ba0244046462b8b020e9a312ce95072506960d280548c4718846cd837b1b2518861b783751b29187627b83ac8c37020428240bd817a04ca30cc2af01cd185e03b81608917122c2a5432585960bf218ec325063a160a30ac3df07d5184e23181a08c1b0c642c1460982320382303c17701e5176601385d88a3f149428f85828bfb11d424b45f389de160a2f4c1790c5917961ef8e428bc702bc07d45e19d3606222eec1b3025917662df805085c70a0417145d7828603222e9c2970bda1804185451d8a4214742c145d180fe0c022e7c0e91cfa16e2029c053098d092e26d85ea843f0f1c10f42478496160412345c78082024412285c582b201e219bce9900a10cd619b83350a95170e0288e5d1cd916fe2d48e5900d116f62a98eaa888f000422345bb86fa387a2dbc6610c79131632c84c4885b19a421645b38c12181a2d8c6090be516ae31a86328b3718d430d45998ca2190a2cbc6510c311656328863e89b719bc26d45918bfa18c229ac5fd0c25145e31785e087bb19241ee450d8c921772258c66b0961136e32a8534886f18ac21b43dd8c4a0f72002c59b0009131e2cc8004898b165c00244b18b2a0012216c591000910ae2c284da8167011405941fb809e07ea113c061044d0896030822481e7013407940f9809a03e207dc04d01f5016e025805a80f3017403c40f7809a03da07ac04d01e904ce02f8132826f017c09b4003871e000a1e7c55b09890f0e0278df686cb0004555436380022aa218bc001154d0c4e0008aa485bf000455142b980022a8215bc001153909e60008a9884ef0004548426f80022a7a120c4f30b0508e67438050846b05a402681171cbd088e74585a90cd616ec064421f8b1214aa108c3230b0613cc16781e883fb163471041eb85da13dc12441ad8b0e15742ba40578b1a0ba4700403182da1132001c0e30006015c0718313060205e418b81ad046a08e472b8229041a00045498a95088e) (ReplayFast.packedGroup 6 0x8e41b4808900fa013c02584bb07aa0e04292851b042914961b484bb15da022403e83d50b36149458b83150b06013c25b804b054a09d433d841f17f6098c5db467b837601343ac8b1506be128439a85398a8a14e4206459b809e06ec02582148703022403e8369047212ec1ea81b1162e0c5400880070b36147433d833b06aa0e0415280e08703037417883811629166e11c81b1062a035416a867b06761cec1c0c41f0ade0e042cd86648e771acc0c187128cf70224043804b07d60f7c2228bf706da2f8225dc1b1062a021c027804d00962ed45c48bf1083e104c39a867b0ac61cec37c4239955206c41b484bb06ea2c6c2b786650cce16ac2d9845f086a082c59782390d12148c594804f04aa09646bf4b29809e358c1318da68473013c0268ce51af2355c082802b04722ca4130830a965f022403e83d5165b2ca4595c20f1b412ca602782551af12c6e18a8768897712ec18a8b1b164f107c210869901aa2c8e21a86b296372aa40d88369009e375c6b8868904c63782583c735160b157c33d4aa98cfe022404384491bc519fe1ba8af11bdd12ee33f84bb06ea32923aec5ed053912ee33f8c9c896f12ec29c84b68cff06c41b4867f192e1a2464f804f04c631fa33fc1b106d20dd4650808900fa0f5434485230cfe013c5548c7c8cff098c12a8c8c88bb117467b8143185111760a3813d184106c60d8845d06fa0224043844b160d06c622e837906fa0efc0d880fd160a2c5c18a808700fa066c0d08323048219fa349c10518c519fe2c184ef0eba1d943a884770cf31bac2b741b188ba0df433c867f011201340258b070362049233fc37906fa0c5434c856f0cba18ec1ef83f106aa1a3c24884770d2519e622e837d16360c540618b230d3215bc32e85ed086a19c406e8679043219fa591c04f1ae2021c33d856304c20b541818dae88bb2c6c18a804b1646107c210845d08261cd434c8b9f164b047c3344b239636012c5f44b2189ee01dc1d74b1f80962fe21c8c33107212c7604380110bed0c46043831096370dc45788b069633083c294431186220c0a58bc089010e012c2248364962b1b3c37381c30ea92c4e2f68296962311d424846778cee15ba587cb0f16aa050c5c84b0f828e04f45a94b0d838612623aec4ef0eb92c2e276849e961313743994b0780962fdc1b98ddc960b01341b98cdd020a34d22e9c27f0ba52c0e2ae867a9603013c025837106fa2eca125c24b052d2bfe35d8a9695fb012c5fd84ab17d10c56578831495f332fc5d681051a412bde027804d00962edc66181051a491c66027804d00961c645be810f18b11c66027804b0212040c5b3470d8e1a1c6439784210e2d1c6620b841b0e311c36345868308261a1a33dc04d15590c5616b804f062a35ec0268ce715e60b64043807d05b6068469c8105059a19ec15783031b790c56579831505ae0b6c16c804d19be0dd4043807d034232d4386804b09c22ba61a5838a862b0b5c57983fb05b2042416d82cd010e013c6b9867b055e0c0c6d842d9809a012c5fb8b8d07f62faa164c04d00962e3416c82c90d0e1bbc0838ae9062a2e9257ac50509752bce026840f0e6d2bc604480870891066e043807d03420bac0cd4aed811201f427783d495d301340258b8d055e2f52573cd811bc612ac6f94ae5800e004c27984f703d12a661788a9895bf099c10a470d8e321a0c0c2870c9523120425c4689811201f4344475f9c6e0c323a5c5450a9206e201cc039011e016a30fc00d002a006c01083ef9bfa0fba307c3910682183c30f4747845208b41128bbe825f10bc0974117822e03d239ec13b025239a45ca473b85560abc1828bd08e170d6c02284a48e0f18fc2b7415382a6194a381c2f102c2059405885f68e0318941d546fb871e139a37bc5890de70f2c23846eb8cba18ec24846e587be158c2a546d588ee124214dc6d50b2a124c29685310ad6189c14d46d58be2198c14d852f0ad51b3636682988d930a3c06882a88d8b13ec23d84e68c9b0bc427b8077049916de2db864c8d8711dc24986bb9522190235cc05d00c213d40f1824e8d6f0754123469f86a20e2a344c51507a91a060ee84a08cef19742f6821888032b64200868115be1aec36286770d1210c436446778d8a0b3c35c82d50cee017c34f86b7018e04a462980e50cd21b0a35ec4ef15c91a96249869b8b2a17c2340c2d70d361bac2a986810d2b19742b5468188021af416b869b0dd61a5435285ed05aa0b3c34086d50da709fc06382988d6f005c00486b585aa0b3c07046958d122b9c38381bb0d2a030c15386d504fe0a6c2d886671c1a0b54340469585d219ce02e805f02c5100616b869b15b219cc20086ea8d130bac02e805f0e7919f62af840c8803154c03180170012018416a82cf0d021b5413f867d01c21a9406382990bd6389c38186690e02107407283d90802316c630842f15e519f636a827f0d02017402f82eb15a606543838e0d0cba17b437d82988ce70b5c34d874b15b219cc1758ad3032a19f437a84310de519f616a82cf05d62b4c18f8315032a19f402e80610d121ad434a86b7046230341578c308d6f331c1578d5c8d2b081434a46b580ba01846c1823118711a5661f82311b0d1a2616a82cf05d62b4c18f8315032a19f403086890e1608146a446898452002400c82eb04222b4a33ec05d043a)))) (q (q (ReplayFast.packedGroup 6 0xe095800306fe090a229c45317410dfe1bf857f08722ae41b4808900fa013c0268b2908da083c1ea851b096e2aa41ba8d7d19d237c41fe84ab0e612aa60278de504c635d21bfc57f08722ae41b4808900fa01340258b2908da083c1ea851b06fe2fa42e1cb85173e0fe4229872e86ff013c25b843915720134025831917162edc57e83fd0e610c6602583f70e5e114c5d340038006090a0c5c04b04722c7c1b88bf4800704ac0c5832100060da4044807d009a147c10783d5040e09ec233822906fe170c16c8375074234ec6748d5b063231422e1c12b08722ae40258bf90a1b04ac24ec3f70e6d0dfe0258bed06220e840268d371aaa33846268319820a00ac0f88e6f00d50c466e5837b1bbd0b661b783751ba1062e001843906d2160c0c5846d15da090a11cc3750471090e133804b041e090c2dd82d9093a2f9a16cc37517e9090e58f849d04730dcc6f6418b8006160c043807d023e0c7c0d084690a3e054e27b827a825708e41bf8aa902560c441b983750316054c1078dec82a70dbc1ba82d900020c1c1cf85831652021c03e804f009a0c64103820f1ab634ec6be8ce90056041402885ad0a1a06240a9827b0a36098c6f841538486054c628813f1a3d0c1e1078dd0831704ac188837f15520b6456f818b165211c20c5c12b06220dd41b7804f0e8e04ac1888375009e062c6be82551b49062e554812b06220dd456f804f009a062c66682551985062e1bf812b06220dd45948239010e062c696820b020a353c0f885ad0a1a06240a98d0f027e0e84622418b86fe04ac1888375165208e402782551a4a2bdc1058d43005601442d6850d03160c1c1848d65010e013c0a982fd1a0a0aac2e14b1b83860a7424cc69b09312b7e16c862306ea0dbc000804f0b060e7c3a3cd6d0c430954310462386ea0dcc0278d7904aa3682188c37f155204ac16c8001009a0c441c0862306f60df46e28cdb041604242388d53023e2ca42c1820f1b3213dc1d286750462312a311c5970c460e02188c3111bbe0c440278d710c47083c189c2551b350c46095837b15520dfc16c80010626372c311839f0b061d1c1888db28e8f013c1308d748c47013c6ba800100fa004400382551b3e0b2c311839f0b060a9418c80e105e209ea311c04f1aea146c192c2631bc90c4e0958aa906fe0c9423186f702560dec1898747041e188a3a3c04f04aa35aa189caa906fe04ac1928369062511863b2826d0e2508f60278d41186600ac118823c864b0b640008ddd06f60df46e48dd908da2ca400a42d985b20c9424e84611b3a083c6f1449d8702083c6cc837d1b350c961b98375064a11845958dec864b37bc1078da285b3013c16c837306ea09546bd84611af10b6602782551ae611842cb412b95520dfc0258adf0256165c16c8bec86070c945e742d98096083c12a8bc28257012c027812b16350b26027804b163504ae02582c902560da4026837106da2e245fa8bdd07f60b642c68465041e2e845e281070d3a021c025871506120b2c1818bd085b3012c00984711652160c277849d041e0b645e283a509ee1b043a38b5e9653047c0088007054a055c0704b0196022fb256fc04f00962b7c58dcbb717f2083c12a8bc695bf2b7c58d804b17da083c5e1804f04aa2eca58dc04f00960db45d88be3041e09545e04b0186da2f8a56fcb0115be081c5948b2e95bf0dfc55482c907420e7c5808b1b0256384c15283cb00fa00440038adf165e09ec17880e1010e0b2c17e804f00962eec1308bd6965f012c5e54adf9602013c0258ade9653013c025825517752c6e0958b29165e2c6a095c089010e01340954b2f854e00440038e1305d60b540704b2980962c9c709831917952c9e0258003056d2c6e1338b1b05d2094258dc013044a013c025825504a62eba58bc55316073a347164b0186fe0da455482c907960c4a399c22d04622ea21b2c7330e1e09b43604313810e02241aa844d05b32c1458184e28593012c5fb8beb15720b641b8836d17e62ff45f0820b059215f42bf858d0b12083c387873317920e8413682510d810b260258beb17ee0db45f0837117e60b6455c804f17720d94043807d08da047c34384250e6a0b240cc8157002b0e7c2c140038112013c02580150726000c1894aa984721d323a2c65d0bda38b22cbc04f1ae22c046b743819bb60df46ef437f8702012c5b6837f0977325c1be8c9886ff012c1c08b6d1936013462f837f08c63264092810906f6325458e83a118da31d40ae84bb180d0dfe11c8381193a0ef41b4808900fa0c543a483d509921d141bf84190cd21cba1bfc3150e92153c2b486630cb6165c713837f06760fc41eb83df1c8a1cba39dc37506e632821c0c38106ea19a465185258112021c22644bb827e19c21c0c66900962dcc1b4838109761c345b844bb809601345b184bb16ca14945b8467b8ad2166e26d865a8a4b041c1fd86868977118c224cb7106e22dba1c0c04b16e601345b1823907022d945b8837107f62dbc231872e8703012c026817d024908e6025844f047211245b88449089e08e4025838117d1112622783150112021c026841f08261cd4224840e87030c5459383810472012c5d6820b17f10e0611c8315164e2c7c11c831503620e045938369162e022403e804b17e22e8c1ea8aed0a4212ec0cd85828977047c5d143818376) (ReplayFast.packedGroup 6 0x1c1432e82810bda0a5c0e18452835300d4012802f0cfe039a017c43907fa2ae43974025828600d407383750006040401282d90742314421a85d8804b022403e836902860f54073803506de0dd402785230e8e00d407383750ade19942d580890286000c08083730186021c02783a10cd21114012835d07fa35ec627802f08bd050e0a18171809a2bc42074143806a039c1b983750112021c01283fd088a37aa012c00301ce040401a837300520dd405280c3009a012c39786870ade0494332817d0b56117c03584350049039e01a800301860b241fd80e70cd21cbc20f8369029e1c32073c03505920dc4073800302060fec06186690186021c026804b0d0e1cb4092818f0d521cf437f40e780060b24081803507f6030c073814302e2118c0c78ab90d5210cc39641718cd21cbc20f814f85b61cd20a1c04d0d0e103c21c8463029d039e08183fb01860134025812501ce0e8458e8142829f1a2c18a841f0d31050e061804b161e057433840e78d0e030c337402f805e02941cd85b51cfe13140f680e680d70ff4074406995f615ba01ac1a9006a000c026814f044601ac5558d9b06fa36641d08c43005201a42d4805080d3013c6b080291cb201a409d814302e23432035c223000600d403583a104aa165a035c04f00d609546ba406b80d604041058255047901ae014804d19ba0df40878cdb00a233842d48e59074230440358231041632f2111c1f10005054e136830e829f053c18f81528337372c1bc8dda82a701f42778152829f083c18f804b05be0da4043807d009e0e040cd814f033e0f2c70b82371aea096c6c5414f85e2053a0cdc08900fa385428f83d4829f04ec1c0831f00960b7c043807d009e0134009827b0a3e0f2c0a7819b01fa0b2c11282fd1aea33846c58d1b1cd636ca0d8c1590b0506a60d481b11a56083c69b41b18352013c12a8d22835306a412280350006042c014804d0362336c0528222836300d4001810b00520c6422781b0848b004409d8087000604cc12241718022095413081711b21091609e804f1a06346c10782551a1908fe2d283fe835308fc0d48245011201f41b483d515da012c16f85830a3a14641924245811201f41b483d500960b7c027851d1ae906a61b4808900fa08fc1ea80350006042c02781a9048a148c12c8d61041608f212cc523021600a402885a91cb20e6c12a8c42848b06a401a8003021600a402885a91cb20e6c62641a9811201f41b4823f07aa00d4001810b00520134003801307420e5c0d480510b4e16a472d8259048a01e4177822503d2134c12f8cd7014a032212fc029009e01346ba8ce11baa362c05284b084b3004c12c82750a36089412f826304b6363212cc029009e012c10a8515066e095412c8d7684bf013c6af825f1aed0cde027804d1ac2332c6c98d4d014a2a7c0d3423f806a000c0858029047e0cdc2ed423f889e00d4001810b010e00440c4813b047e04cc22e423f874207c606183f2835301f409d800700f204f40858029010e013c0268011047e09140998d1719fe342c68a8d0319520cb40f880a5035216a201ac04b0006149401a8be8836311540d844b1865a06a21cdc14700d106a60d484b0806b012c0268b850206030c04380110a1a2d7401a8b93026605342e74035818600d41cd86690e5a04a437f439b8cd21aa201ac04b009a2e1408180a501d2170472d8abb0a1a2d74061813b019204b401a8bdb07362f942178beb0b86173e09286690d0d170e1d2804b05be022404381590b06119433484448a1b012c0268b85014a2c745c985cf0a191496025804d170a0fd45f483f90a4a2faa286c02f0bad12ee29d83ec893b15141f8445389a61d0a228c41308320c543a443218afa0eba18cc5e100a10c4e331856e86130c84306430385e20662121c21d1bf1084621d8736825715442b640038256013c02580030422090c1818309178e09545db43098626062c21c8ab906d2012c1b883f706121c34397811f08a50c2655c83088627012c21c8ab9009a2f9c5f48b8517da11441fc872f061311a42358573023e1cd42128686860710e455c804d0c460c0c1be8cdb02120fe434382db023e1cd4235841f0e5d0c0e18985968423000c095804d04220c0c1ba830906320d9612a8ccc863304ac18183fd08722bca184c4391572013c0268cc307fa1cda181c12b08722ae4027804d061235c41818cc08613000c026830904aa332a184c12b000610e455c82551b360c0e1fc8736856f09546b84211897604ac21c8ab906d2084415b870d023e0c0c1fb844906310c0e026804b0b850ade1b4804b17f2012c0278bb70d12098c5fd4211825610e4026804b04222fa45c583fd15e5084609584390976000c55c82110a1a012c5f6421188721cc402582110a2a14740718e9d056d084621c87311572013402580070026127416f8bc3170a0fe4181858308da13dc1d186c106ca08941088b5c8607021c02585730b1a119c39a870f173e109418483030d0d127621c8ab90939084610887328e6315fc594846c8977000c027804b16d209545b3444986d2022403e83d50e5e142c20f8b090e690dfe55c808900fa0134025837f07aa1c3428e831b02490dfe2c68583063611b2001c04b00060dfc1078b7486ff000c1bf8375041e32921bfc20f1939090e121873b0975090e025844916d9)) (q (ReplayFast.packedGroup 6 0x20404581a095e30a0413f893a80db01b40b045c38386170a312c62507552bbe48e8e330f49092e2a9824a95d70f5c71f46078abe12d224cc499052d101e2068607080d2b7e4a687c501ca27824c4c55313112b761a583c71c860fcc1f08add0afa0ebc1d381551c3611aa56ec47108d2055470d83a895b7000435f44eb842e0e3c27544e788ee139a565c3d107192b0e1e38388957f0cec014430789f60c1a55dc4dd0ae918961db86248997156c2c384ca878b0204226408d879a0f1404647f18fe2107451b4ab3882a108c3ee46a58d4a124a555c54509712aa62af854b00cf121c033474789121d1a36fc33b0dbd2a7e20e87f8892f157c05f43138626124a125c1c304960f5c0e1827f052e17c42ca8e89092d2a6e1f083ec952b0d141f84a69839a076c0114a5389de0eba189c5950625284e509856e8b77154c2dd4a4f8ad2284e7028ae0849709fc125491f80e6059248bc1c3104523be19d861491cb0d141f5487d84fe21d60e186c282eb05d4289460584da37ec302830a90c310c448145cb8bda172a42bc0dd151d21561a5867e8b231644002482384fe2bfa410c081089518162cf86048fb702ec07b47d1871e39323e6c38f06760e9a3a4c26d0a21134627684d08e8f07d425c474589da129a3a1c185061d1cf626981df094d13a6274856a86b313cc006807306b210fa204c2350811021602e806300f6021456d473b80021a0a399c485039e1292398c0cf07e11cbe2a9855111dd1cb628284b28e430fac2be8a948e271c4c3d0841d122d1c4e21184150f391c3e2118415083e1f32386c07b0106068456947098e1210742128a128e131f4420c87da88c311843674705877e37ea21fc43f07591bfe136830a8dd715442a9895c8daf15840fb8481098612d2299c3d70a661b5a36fc3d707d51b5e72083f08d8f0f7c31a46c580522392360c553130d174e13681c30ba51116222829c8d73381c32e853116250a6e0e1829b01861ae435dc33b07e51ae60e18ac1161a1a9629786ba8d1700fc03c46898a8a0faa33fc0d507e519ee21a88388ceb2234338c43514dd194e529843114d118de31b8a4f086621f231bc431086a21d2319c07306ae0eba318c631104610cc48f4631886210d4410462792de10c44b3462393d610c44fb462190aa10c442b46199bfa0faa306c33b0b81178670285688bb3030c71645d793fa10d443045cf890a073c25044bf89da120425f849e8b9311ec2da45c58abe152a2e1c6a5053916762ce856a8b832afc36a459784ce165a2ddc27f0cf516d61af84190ada198c2cc84ac8b5711d42a78e06864b0f2c192435d89f20d7429445a98d360a722d3c4d30a5516960e184c5898a37fa2cdc3cb08dd165e0be830e8a4b0f2c29345238a9e15aa290c1c30a3b09fc14b451984fe06ec14b45158abe12ca286c3b90a11131613f8ac289630e541d883eb08bf0f841c9445588321f4a229c3b107a9114604083928893086414c827f12790c0e1748302888b189c2b7443f87260ec41d743ff83061e021cdc2f715650e5e000872487030004390437f824e18ca1b2c5870b050d76133830e866f3a8c2b643258b1211a2171ce2f05c5066e2a7819b0d890c6e04f83d486332b0c2b7406980d20c3a188ca9b061d0c1e1af84ac860709c412842fd8986128216cc5b105310b263a28dfe83cb0d640f284a484f3059c046427380021b5a131c1d9094d097e00086a684b7133c25b425980b20492122c07f044e0074099423d84e6094211ccaef15d5051e1de814684470b6418841fb80562b2a08bc169022d07b60258b27009e095413c41ab82e601aa0d4c2ed0d71069e04885c4833718c42b6418b8a262adc2b7414f95ba344a0a3c3730335050e0a18bf50b762fe20a1c23907010146013805081cf05cc32940bf8a960cd4033c48900450146033805080d702fc2fb4043835607ea01ac04300f100a62a784750dd615aa001c4750b3615aa000c04d009e000401a800300520dd46618ce9041e0d92014c04d009609dc0618369010e01f45c5837106da2e245c18b8f072a0e7c1d0820f170e2d445bf802900d62ae41bf8b8d07ee039c39a858708da160c1058b7b04621b0416d830281cf01340258b8b010e004421286870e5a0494217818f02662dda035c04d00962e2c13b80c308c6384c0928b79041604340a38b7b0ce208c41788674805319a422483f708a100960618668800300d4073837306ea0004596818a8003039c01a836f06ea013c01280350006039c0008375009e0e840148d3b1a4a083c017c2551a5900a60808b1d0096030c026812502ba19c40a3813d1845000600080e7006a0dbc1ba804f004b35b418386208003000c0008463089e00d40738101014a0e5401283fd00d617242c8843e804b00d4001802906ea013c6f78d7b1bce0cc474585a7034e082c6ac40018006039c0808035004a000421c83fd1572053c3434001806a009401780e706ea000c0808373014a030c027804d00960c5434c812502fa117c31b85b3028600046bc82d50e263a2c2d38e7d0c320c32000c3690002022403e83d50a3a19fa0a1c17d06361c4c186870905ee0b2c37c402f8e9200bc18a402586d200d407383750006040400080c30112021c03e804d0096050c57683d5004a1a2c09281a90a42147418d819f1c8e0bc42b786df0d8e) (q (ReplayFast.packedGroup 6 0x1034057840698170a140754ab78a9e2adc28744938b3e17c214bc1c30c7617b414b8492981328bc510841514312d86082810716c112661408498980f0d345d7406580ca26a465c8231198d0cc617b89d6834b0694198419f80f6020c0cf4b278c8e078c5ef45cb85da078c5934113818e044c2e58e2c980b0b344bc4c038862249202bc53700ad3006277866c97ff0bdc0bf863e97f70d5c1f84bf782fe031c188470782fe1c1a5f9c2f102bd2eee2b781130b42199239fc3cb0a550d865f989250aa625b42a88a350a5e0b2c3f783610ade19742f68bba86c3153c52b855312da07dc3a08551146a1cfc2a68425143a133c1ef8bb3155a03bc1b04bf38aa60b044b647018b021c025f5c01f001a03825f2c3c7075d05ce0b985f697c70d2c1d7437997560de45f441c188ea0702346c27f0d192f8627d850e97bf13d4252463d85de18f20f0c1e101be0aa2591cb230e992ef61d383ad012a01e2587c4f7161d0bf627a81d905f916be175832688bf146c13d41778a2e16ba07ac17701e90ede1db845e97572eac5ef83731b992eae1b5836f17e12ea6441843314a9271e2198862850713c413a8282930b28244e382f713092e864c08a0505ee270a5adc8bd11520bdc4594b098f6e2c243e54b559bfe2602567c109021e044462a49a9935208bc1158c0e9353302c1168cba8e7323cc45081c312dd1b8604d8b548dbb26a44b182f713cd1abe1b9836b17c517161ef85c48d0313cc34046ad89e62d6a066cdff1c5637e2007c05d00c22b3a004c00f00ba006c00480190e721b7406686ad08621aba36ec6dd08621af437046af8d7a1aba39cc43508661af439c4b9580ba017c5ca4b5b86aa2d2a0f4c009003207a2339c2ef01ba19ca0f4c27503d12d5e2bf870c88bb11745d04847908e2ea45ab822b16b52ea6116822f17552d660728c5680c7018c02e83a8831304fc0c449ab858a1002423cb59175208c45de449d86aa127432a42d98daa1704320852f05b117862f086d4908b211c4d584351089211e2198431108d27a643b843514a118863108435086627a25e5c0d515312f2624281d10ca92f1e1aa8bc5964212c430e428385da075412440c58506031414c4b13871e139a549c63b15262c4a5e1c5531d1a147214bc531052d2b260ca846c8c7318e4248463f8aa618fa293cac90a4d104620887f89783158415e4bbf8502087417344e988f613ec2744bbb804a0a625dcc4770ad6197432d85c106762da228ac4cf0a292ed62798e508943076427a84a095930eec56443a5874a06c2076c3df0ac603b420642c787be19a41f58047058d102e1ef840a976719a45d8c04707d52ebe27984a6975b0f2c1d343618abe1d1c1b0802295c737e417b8ae2974b11a404f846c9743301c63a813f18d92e7e55b851296ff2dfc088810519992dfe5bf8107178d03a605580e8802b00542384b9585d605825c9c1b504492dde334817707da0f8c07a4125824a2e5c0828caa8c13347c1ba8b98858f02bc30441258222041c5bb40fb8cd21634236812507da0b1c0bb80bb817603ea172c28505c92e460bb80f88093012401183490b6d2e262c38470970f025c0d04b8581f203dc03f800b00b52df65be89ff0f9606044314b7d96fa21fc0bf87f896fb06140c1878485fb120417e411982321ae605780f68d4b1ae429686a48d731ae42b545b7809207a21b0c4870971070628785b7092105360e08ab0826705340b38133002218b2052c3f901490cc6198836085f30be4185425b809e096a18acb7d0e9908461088314895f0c542ae821083df07bc2574b838ace0b725bec4310e7d2dee19d83bd07112dd61b78dce96e7137c10a4b718a222ade55b856a96df0a0426d4b698bda0a0429984da96cf030c7244aa395460152158c28505ee0ac25afc4f5093a12925aec1b5044d187603b861c83cb13dc0f2465589e619525a0c4f51681045e057811686230c4410c4b558076016a5a9c2ed1c012d461768582969f0bc4700463f8c7e15aa5a6c2810d1b031c725468189021a022e7c08b0a0914361aa84ed0b120f2c29384bf0a1a0e9a24fc68d09da134c2e78355068e127c2a283f1019e2d2c5a280229697017403183ac9693088c5fc473d81de10321c8c42f07211c6e2b081f709710d1e24183468d1b13b41ad873c8d0b1a3420f84230d091a3634684250e352d1e175819502c92d160008728968719cc06a870c968312140e884a0967b059c2fb4b3b87761422598cb31141d2ce6113824e966b03540c7846d02ba06ac1f640cd85de05940b080cd166908ce10e8232892f0f7c24b4b3784560c2a30fc3490c3d2cd602f80228ba305ac2e881a0866715fc0b242398472360c61c82311a8905be0318332816f05bc05b80f2958b05840b28ac501c50cce19980228d272cd463b869316e1029605280e8966b2ccc5c5810b19652cce07f810117450f1600e8e6101c504c603f83c4818304c40af816901812cb659688ea9663273417b898a95f72bec6484b2f8ac22ca42a5470f85ee272a384c70f0e112cb6545821d13992cae146828f00452ca6148829300450b866c78dbf05c2347a593c6c905520a3401142118e9a084439f4b1f8ac60f9c149854a963b37f401180cf07d92c3e03b83aa95f72bec6684b0985ee1efa57dc10117a510463f7843b0fcd03c6078841095e7) (ReplayFast.packedGroup 6 0x61469d469780020d5438e454d80962b2a291c00100961c8c3a884d90d3d142e23a85230cba18ec28586970a9a2afc37e8766956f0bdc59b8df88dfb0b04291865d08ea153c37e8a698096137c1c5454d957e1c543508001010e01f4026804b0022001c534872304e60a6c35f8ab71642097e0cc825f01c2031c2a68692956f0f2c18a49c7878e0c5237ec0010dda0fac1eb8c0b0df91d8606e83f28d2f1a84025873b0d2e137c324838a8a17148c32e863b08ea12342b384a9009e012c2858a97092206ec19d89c704ce08542718389077a2adc27d8760958f013c0258afd176d271e2a78001138e1ca2534c31500962b0a350c2cb0d4129362a784fb16e11a863508b44907b030c24e46f1907a334a36dc04b15d11a8642a82d105b61bc40258a8f01860d2c1c483c71646154c2b5865d0bda38b436d86a0942f013c0258b7293e70bc403b84f704a1271e025802916f62e7a378c6f1078e26be025834b07111bc63a684310de11b6e21986da9353013c5634191907a3342036c19100d9248e2a885530ddd051e0a38bf516ea376a357cc0d1b85051e0a386af17d91c86142828111e5135626a83510e4215d2490c53b1c9d0926757824884f3017c13c49079ba2377c1b58dec90f734bc623813f1a2120fe2a88ac8843f13c410f483d907a0ff41fc8dae907b36c41fd8dbc904f13dc5f2481d9a7a34dc2558d268fc711c40b6846889d3153c27d84e904a62dc2274c54f09d11f5621284190fc50f4e1e9852888bb0d7c22e405180a221421fac3f50e12287c20b87d48fe716241e5852b0756024c01a479f8a920f841f18a690c791dbe38487e5142e108451d40e78356039c1f6454787ee0fe466744b58a7a151c25a4035875600d41d3474580ee13dc21f464387c60382204c3e31865009e31a85450ca900961788027004a1dbc31b41a588662482012c409034a0a0401286431c9210cc1b04643804e0bc443f802705e210c44f4460388662932204c02705e20bb431841a585e22114013c025004e069420482f7050a1dbc17882ed0c86180c14c85eb1d2e30441724643804e069420482f105da06242a982f70ad619742fd82e5105204a449244ed83b209d43a28b4109da0e844d441898aa6190a013c02705e206223b7c55d05e20bb41ef87f28c870a147244441888203c2304cb6b02123172092c10716c5009e1658409004e0bc417682cd0249180e4918433104d176e3b784330f3d049609285ad974a20a2092c669018616b409287848b5b08642d68891084a179443445ad8b62199c2198a6306c215aa2a6c17f159e2d92204c2f106cf26d42198850858f10cc4d741a5858e0ba417682f1034a19a40618367107e10cc4c843678502271c4f983611c910b1e17682e905e209762a6881c834b0f7c43d411b8daa2812057c46d023605a432f4027815e009c2bf8b2508e106264b68121886620f2074c1cb03ae008a028c90710c5009e05782f105da0ba411482c70c2a0e542bf840908c619a4227812107420f7c07e83f5004e19f407682ff034a06240748b8b196604fc02841899cfe38742ed85ad03120d9c5d141a59892098412e8c35078630f2013c3a101ce34746118b97004e2e5c1fa80ed1a320bfc6898261034a341410286088a9b10cc48140af85e20ba42bf8643187e153417882ed05d215fc2208e690c0611c46228bf7015e049621987ee815f05fc06389f5025231bc1ef83eb176604e407080af02492fde622860305e211047348c3f0a9a0ba467c812913ea1fbc6258bf6988b31142a64c4b84ae0c0469846038a9a0ba417682f1187e180c622c4331369180e22083011cd2180c21989f48c0705f41ef8bb30cd2030c7118c451a2604a4301887b14c5311617b843312da31062b18aac987f15341768ba5886624922a6c2f105da1534414465f974a0664236454d85e20bb44288281176619a406180e1053202bc2d88667155a15342ae856d1121190e5d2846d033205a42074603861a180430185ed0cbe190a61cc091033130de17b82e4920f0bdc41e4183924e20940c18906986701d4070487b8aba1fce163840c848b09141234181830227e443d817f0fe530c629e85430a922d7211fc55107b210ec11f4ac98aa6258a309c5511469169e06580d7004513b627685a6832f05b430940fb832e03ea22fc58d1591098e27b826283c30bb40f040a18142117a5d6c4ef1759029608180a497670f7c5d94be78a6e14fc25c850097bb13c459c4abb8b0a2aea5edc5510b69000e2a78002958b15ec5624b3382062cca5d5c0451c791b8609086e086f30de45d5837506e20db45ee437986f22f6c1bd837717cd2f6e6e2837d17b50de61bc8dc68f8b161c23443ff81b6033c033418187fe06040c2885c87ff0ffc3e24c2d81b219a2288c26b09fa1442289c267077a144a614c4f11c15309e17b85e2984b390c29d842a97770d5433f444b81ca2eea1d9ce19076601fc22541f983f206e2610c4cd0c15178e14285cc817702ec2f183ec983f120432a44ad86d612b2131c34d09b2098a60ec4d9180d1026205866907be102260dc3e117d62a522cdc5890b3512b623a84ac86f30de46eb4c198a9e00a419d85230cba2da432d4c1783862bfa608ca6302522242606ca87151a13ec54549a9844e091a293c5270a55019603289a918191026204846c981f))))) (q (q (q (ReplayFast.packedGroup 6 0x1a661ef842a8d2f09cc1f6468f82fe054a344c841086a266a343c38f043a18ba1f7c3ef143d1a0e136887a8ca305a407c464b8102022c0cc464987da0f8c0174647850221d2017c02f02c518f6488879b083a242a31cca250fa6107450a462d868a008a289c5131641186628e8e2d0376030c2a645e9867614ce29985ba8b97199c0dd80c30b6615322deca1b0f9e107450845a796fe34b22cbc2f7030a1d7c2f1454d9532165c4f9408985e202220f6c99d144a288c4e9895703da243a293c5450e35148e2a284bc8a372cd406a818f07e60e8423843ef886a219a000c00107dd09e600082788a1f00045d5450b80021e7a074c00101d112a600085a687ff00041ff44978002149a230c0010b95112e0008b26832700040c940678002019a215c00115510fd60008b2e87ab00043234049800201221cbc0010c310d36000849682df00040b7431f80022c7218ac00116550236000808c8613000459440bf800202fa183c0010c590c0e00085e885eb000470740238002008a139c0011bf906ce0dd8170825b13e427340ab850a30dc17b85a3061a02ac0a0812d036610da12fc4f9162507b617b8553050239242de859d0c7e030c093826d02fa2fcc46140d381a62a62048c1bb060500d61e584ef064a11c43128091034e00d40068e1a82e309c44f9412b8536230207dc18f1531022627b8077049d021e03b8162809f11d431c404d8c961d22025c3f50edd00be59e8164802b059c0a58198802701dc54c816317ba007459e4001805e0b5c000401188f60c1a000c0110002004c025820f071500461a58000800f16347144001800200bc003804d032a16341cb82eb0d4207b429180150c29000601782cf04e6000416286ed072e004c1388adb03da001c175804d0b1a00442c1404d872e00bc00982710d4207b43a682cf058a0c24000873b15b609cc37684230023169412f4007805e0b3c00380110d420384334800700221a842a680e1009a2a3c39d404d810e00bc162892300260c7c00380110d421534070804d009e1bba026c04d0096013c35486d90d1a031c215404f883a013a043c00700221a842a680e1002600bc138804d0d321acc39a86e7018e021c10782c5072e301c37c8b1516b1021e103801280fb1074225404f805e0134025831f0d25004e350807d010e1534025804f042a0e2c5728013069a142c2db408780fa153417a802f03da013c0258011000e08540dd82c500020e5c13986ed098a148c0b88ab90cd21854070839f05d6384a03ec02f05aa0bd44e38089005e021c175854d05ea07b4105807d0b1a04ac2c180270a3502261cb854d010e00bc26784d9058a082c3aa86f9095227cc58a40878a9a0bd41de802f009a012c008800701121acc37386a101c21a6406382c5041600041cb84610df2021c50b86d30eb21d942f8859f0a1e12ac5b68c990212317a044c54d05ea004400386a101c20c5407d838307e501f601781ed011201f41ea8aed0ca10bd64d782f48a1700bc0f681fd062912a63ac88230dcd0bd618a850b072e03ee334804b005e03ec2a6812b8a4600bc000873b04e61c5c09582c50dd904ae095865b0bea1544000802f0b1a09fc34680e50b9a1a9c25482f50b5d1536167802e8a170c54017858d08e2065428545238a46109420c86868a471a0c20e87168a372c1427784e28a1700bc00880070d69141e0dd84c484230844154425b81ba096a25dc0dd154a18f2257caa5055112a6017817d032a044c3534461809e1c64640442b959e04943474417973632bc0848d2c871b12ec305438189f61d2212fc4f30e39096e31e82118a920fc2043c4cd099e1c92017c001042200bc3ad84cf0e5100be0178087009e12dc0448504810f08443ad402f842200bc00084c909be1c7a017c2110d420004025825f0e521d6c34e838d0a9a096c28d80870d4201f40d0874d0e2a06140178423082e2c1a017c02f15ed097e00083cf0e3e153421542118002097c1c084610b0a15d42ae87290a9a0842230c50b08c2097c1c084a90112141c350808700fa013c026881d135206840d684af0a4633142558cec8a470fec39b44af809a012c5f6810919c1118612f84a90112141c026804b0a1611842578111171d142e350869c88c3041c0828ac687030e043b4425f8a160e043508715009a012c12f86490d321d5426f820f08ea1d9434486cf08c2148a344c71507021924105820f0d421a64344817f13e61aca344c3810c92097c105820f0d111a3e026804b159e2de40818b648d131a8434c808700fa01340258011000e27cc0cc8a8f01c20d2c2f282c107121cd437c83c701ca1d3420b8cb28c93138412f45238d2e2dfc0ba8601077a18ec324838884bf142c1c08001072e1c7416982cd041e082c13986ed04fe2bfc0e186bf13e609cc350873b0e2a021c03e804d00960044003825e8a170e0428584d909ae0e5a285c04b0d3e2d12257c04d19d110ae257842a87031a84000854f0a161a24291856b0cce16cc36d873b0e3a1bf41c0820703b21a5c56d4381809e012c10a868f07011bf61058001004e1c7236dc6db09b2142c3ab46978e2a0134025826d16fe054a347c26714991a2628580010d1e29a438e86fd0d122c2a347c50b0d42000437e86970e760d4434746fd89be134c38e46978d421c54043807d0d2e15343a681a10846) (ReplayFast.packedGroup 6 0xe3c1d3885909790f4641f856b0cba18ec19d8ba90daa0e6e402888d130e28345ff89ca869b2ea4317888d0866297219cc43310990a362a4828c838f040458441a181c6152a066c2cf0012033412484f7001e0bb40ea81a105820bf42b386cf0d92071c10880df00ce0fac29d84b884930754757820103d5071e27b800f05da075436482c105fa0cec1a28357062a008c03381f5038e0d345f38606838f03dc41f81c7084a10643ee85c10fc1071e17f8ce91afa36fc1578ba10bc224fa0d0c4f104ea092401c8250819b0b3c0048567043a03341e4858e819b2d4c2a08e4280130024261868080130b0416882cf001203342b3882103421b3c35484c9038d076e2198968838f20fc3b385690cce16cc32e86450b1213bc29287f30db213e41c78267038e1f4c3ab41c7861e071c18541a18d5216241e8866b08d200c632580308013033414a80090d3a208406684c9034206745be8d3a83430f24384400980f6020c0d08008838f0ce458440cd85a20b0416781c71312159c2b5865d0c7620840ed81e703661f543af80cd0ce6037428583f106761b5454440cd931215ac32e85fb102610cc06641db9042071c4c4856b0cb617d432e85fb0d52076a066ca5913e225ac4d980cd11a1079e267821c83b7079c21a8812839b07340ed82a70d2d079e3fa8a3913f625d461389b8838f0b04168870f038e159c0d98767059e20fc2b486670b661d5c0f389870f6e22a44a885e1149e09b419d81bb0616054c12d833982fe01420f3c5690cce16cc32d85f507360ce42f08a4f067606ec12d87f10f96265c0f389e68fe303340a9885102fe1efa3b3c419084a1f9a19cca0d0cce16cc32d85f506720e6a387cc2d10411bd64f48431086621fa376c8350866259a0f3c28503cd1a8e21989ee8cf71bb442446758ef210cc3ec46118aa615a4331859f019a37ec1df89b68bc7203421a88a08a2f19ec4b9428d851a0a3c1508bfb152a008a1cdc8bd11661e4c61388ce867309b4387830a838f215c16781c68653085c0dc41c785a2133c0e3821d878e1d9a0e3c2c110e60d2c1948581104215bc32d85f50cba19142fd863b052a188433a8845118205043138ae103761b2410880df0672019c0e3828d0439071e13981c686731a8c21a86f4838f00dc1b48067038e008a194c873104215bc32d85f50cba17ec31d86210cea21140a0862715c206ec3f8828d0443122410ec1f50e45071e194833906820e3c308862f0a2e087411081c68283033461b82f70736050440785e30ed9230633a86d50b9921ce1608821026d1fc61a58e43151e2d2c1f086ee8c072acc3f845cd8c0621e42188872856b212421a89b683cf17d407285cd04c20ad20e9c0dd04b60fc40f381d2909f03dc35c83e307d9204e41d88891026217c121884e8c0710d4301489d886210d4439487b8aa2154c4af4875869613dc7218a8f07c20f8c619843e90cf14ec2a2872c90b30ed428248419562147449e4249849208522e2c54f0b891cc62a2873107a91d5e3ab898090470d4c1a183149043157c1ef881d981e19a2203c4c512090f9600f83e5080d1fa62a4828f080d1dbe3b788f68fa7139c50647cf82fe1ec23cfc89d038625223b7c8a9038626023b4c55f15210f261e4876786960e1a2e2c5510aa6258228cc51913e5074e0e982728977037430f84bb07da0f8c17a44878b8a122424347658ace1b3a3afca7d12fe23844e080cd14051d6e41a843512dd0c162e783048eb30e8456287508eaf281453f88e31386033610e80cc85930b244c043e787ce1ca20eec1dd004d077e1f181de8eab0d241f547518b1a38220efc1df039e008a38bc2730e2d1d3624184850ddd1cfe325846e8e7b0bbc336473b8dde118239bc3df08811cd61a8867e8e53158c39e46fb8a4a13bc37d87f28e4b162428d46fb89f21bea03fc07f10411c8e72b81b88e2b1c5401144878a8a121c37783ec8e3f107421289988ddf037c377471d8e320fb41f5834509511c661f0827309520d5c1f9471789520fb238acbb107d914962c484ef0a491bf62128a18843f09d410f46f988661fa209bc137147a108c3f34137882a2a7a058c0b1026d1bce2a283ff07d91bbe06880228dcf1b9c43546ed886626b2373c43314611b6e42c843313d5176606d831e83db176433441b38d9e07b436786db0366168e36785a30db7287c2188a1a8b471b3c2d181ec8db313bc39f46cf8d6606260c486b5944210c450e4189831206ce0d985a58b1606543794189866206cc0c489588b471ad40d94189933e289c4eb81891442168c2118c091c661f5a2d1cdff073619740be81850bf61f5c17280d5024e057c5f982ef118a16944894189933e162428d87d70b46107450c8e3b0cd2244c06181888b470a142a985a30736039407f8a191c9638ec48946bf85e2185a35ac5890a361a9e35482dc83db219c2198a1a836728bc35986b503da289c489829b0d4a06cc46241ed8d6a0cc40f686a70cba17ec4cf8959050a0b9409385531226275c724829b0c7e030c462817d17e51ad635486b390d210cc50e46a98ce61a7606e869c8c9301dc32445af8b1a06542d746a78ad6154c4ac43318d4e2504353833113191a9e4cf82f712b11a866688bd3020a34c2089c17f02251a7e23a8c18806b00d4600469d8a160fb2125c477049501960328109108d)) (q (ReplayFast.packedGroup 6 0x12e42b441bd818200242e285690cba18ec3d4894b129a252455786d5067606f43b0882d086625120dec5690cba18ec4a48ae103761b5432288ed0f3e06f44168b4d126d030606082fb8022159c42b82dc855f232c12189a48513142c46f40c180220304143c4d906a20e2c1048bae84bf10cc3e0424988661ee20f7c81f0866245208ac91910d61b4c3ee40c18012030408a85c50ad2198c2cc847b09fe07ba0d4c9a10866210a08ac66b018211d400485c50ad21974014833b07d60f5c60583391361030600880090b8a15a432d85f50352030442d843313d903062b482490cb617d406085690cba18ec57084770daa00dc19d83690ad219741f583f307ae030c0758289050e04543bf84330fd504562b486650b42196c71380e5080604541958aa28493277c43682fb0fbd06a60d48a0683d7257c14d889e837b0cec19e40f989ea07645ef8b5f0e66120c2ec40118022159c35340c18ff628fc61389bc817303dc07c80b9018106a65218803184e2712008c56700220b720c0c4d3175d05260a48152828306ec41e409389a61432008c1dd002101f632a86ad0e9a1272008c009002201f40498435025b10cc4b240938eca06744178837105a07ac1af8d3480fb0044310801100fa06a400485c50ad2196c2fa865d0bf60504422407d833a06a400485c50ad2199c2d981811a76083c1028d2d1a4a094c694807d19662b7c18682af0a2d01f607b801d044900460d480090b8a15a432e864500fa261c0088589012625044a4894b128611dc2da84f9079613bc58c86fa812717142b489870126199c2d9865d0c8a18ec096876508f616240de87b312be0f2c277817f06ba2f6a0dec6d5067606f43c48bad0d0e1e9a0dec58902fe0c3c13383cb09de2eb40d1c25f0a5104b63da89850e0d024e2e285690cba19144068837106a00a41e584ef067620ac34383a6802317142b486630b3e166432e863b0eca1a3436a80110126252c256894e812717142b486630b32167c32e863b0daa199c2d98433012612b44b54093914a1ed43478982802320ec4178011106d01f60d4800900fa06f412481a3140a17142b4865d0c761b5419d84770c8a10cc4c88c0b07ae0fc406f84ef0c0e2eb403c838f012604b41e942c78f1a090c3dd42498b8a15a432e865b0bea068c2fd843302820bec3dc41a390c617142b4865d04921d942b4865d0bf6068c3b682430ee5068e2b4865b1c4e17d432e844f0bf60504421835f01ca10142018429087a068c21b42498bf62044121884a837b113c2e285690cc6167c2cc865d0c761d941a382c714121a0436a81bd095a1f1a0dec5690cb6389c331859f0b32197431d8ae10daa092419f84ad13c622ec219835f01ca06f42028403087a0f6c2c842c78eca17142b486630b3e10cc16382fb06921e341c087fe869315a4331859f0b32197431d86d5095a1fb217dc2fb0e0d0b1e2e285690cb617d432e85fb02820b1a1a3c34710b613a442f43478b8a15a43318887068e167c2cc84fb00221d2440743478ad219742fd881280fb06a400485c50ad2196c713834700fa27544f08a0714022b7c1af8029080a100c19d843907ae181c2cd864f07e101f62e285690692199c2d9865d0bf601f4401878f0ffa16ac55b87bc80fb17142b4865b1c4e159c5ff817f036627144df89a700520d7c072807d0676100c06183d707e10d2632d85f510ba1e044378c2710990d1e0d480090b8a15a433385b3068e28344028bff02fe22bc0a989c8868f15a4331859f10ba222428888848353159c16e8009035209d414183c3062a06745be8d2d04aa349218ac4f105da19b4156c2ff01c506a62b382dd055a00242b381d9068e06a42b2821106920d6c24d8461062a0fa42a5821306c5084617686c90896037c1084347835213d41a38b41094e0d6c39d42ad8ace0ab416e448f898a0cec2478532855b1d9400485c50ad2198c2cc82ad0ce61a364bf897b12fa00444af467385da07543b2856709c617142b4865d0c76261c36a833b0422037c038805b16910ab60ea82ed0d9203dc3b280090ace138c2e285690cba18ec3398ce90d1a11dc36a833b07d60f5c07582ad1692080c6be468d8ace138c17686c901ee33a43b28a4701ca200c1af8dde8ce719cc3354681940600444ee46738b8a15a4331859914822a040088a7a8cd722043fe8a0117fe26fa256c4fb095a2f82276c4d309d9004e178801287a716241e9406d85d201b211fc415047d074e33981d2898313043b444bb8ce612ea10fc4df043d181e1e58a52832f027c0cb4461835211822aac5530d19112e0d4844a8023155400845e98c760a6c23b86d5113e226c19d855116d1148e35c80f707c60fc2285cab7137d13ae3c382430f2d12e632e86450c7611dc36a8ae108f30cec0dd833c801300245c143d192fa0a6c453434d8a9a06ec420433d811213ac30e4249867a11e4248423d83d610d43e741eb906606143b841e18ade19742f6863b08ee17a436a41a58d761b520d0c1a51049033629d852280130b44004407189ee01c411e400d801a01d4023843e801f23943774009859e002406682c105fe0f7c2af82ed03aa1b2427b800f051a078403381a0819b03342648009058213dc00782fd03aa092410782ed0d9213dc128807500ce20fc2b5865d0c8a07ac4f983d1042e13dc1f5853b069a) (q (ReplayFast.packedGroup 6 0x8443ab821d8aa615ac32e84770bc2078419d83eb07ae302c47e843111f5084617880d50c91078e42a800883a71ab45e487190c6900a60048029034b13cc35683550c6a1ccc38c41a381b2198208dc33b034500a608d8029001203641f985530349068e27b858904ea2eb41e581a2823700a408d41bf88ee124436f84da8237154c08d80c307e6069619d85c10db5046e2a9856b0cba17b4716825c805300245dd8028815315fc28d402980120b44004802901aa031407d80a9023610643b2411b8aa603542b4865d0c760fcc19d811a818b063c12c8a9d02be15fc56a40538bba16e2014c5530012014c4e880290d29014e004805301aa03141aa849d03a606ec20340c581aa0d5424e81d30376131443040538aa615a432e86450bda18ec02989f708ee1b54570833b0376096c19e823c80a728142a981e1149e17040dd833b0862096c48140298cfe0cec31d86d50e6a188a004c053100a0314004842500a628ac30a833b10422b4401440eb9262030c58140c580121074523805380a61b1c0d2405380a603143d981a5037e0f7c354866907d603ac3ca41a580a603140d281bf8ee210cc3d741a5818a014c00487ad082a1ec420c8add0f5503160628009084a014c0d285e512b1069620e882f0866256a062c00900a610742128423018a06fc36381a4837f25745688954818b00243548053084a031433480c30c2a0cec0d485e512ad06a616c88f6818b10742128423018a069656e895281d7030c19d82d8818b25bc4ae88210c2a2afc4b8407d83763072029c00901d6014c0d286c700fa0774062407d8aa615ac32e85ed06a20fac32c80b507c2078c356807c834b014c07580090976069456e86c7018b031408acbc30376009a062c79d08321e6a029c0eb00a6154c08a856b0cba18ec2fd80c507be0fac19d86d5058d031607580090352031400480eb035206fc0f7c34b0439078e54780c31c5a176a0d4c11501d6014c00486a9034a2b740d484550fb906a62a9856b0cba17ec00284ea822b03ac3e180eb00a61e2c43e87990d52097c3ba40eb81d61b1c004811505661c7c0048053083a108c0758115056606a42a9856b0cce16cc32e85ed0cb20d4406183eb1c5a151405a83e109a22b740f181ef042205fc219815314650846355807d85ea01f20f7c8c70866203a0f1c81f12361a3c44a41a98d8e268a08ac0eb0012109420e811515a2275a08ac553139e196406189d90ad619742f68e2d12021aa4219885281d7002421280eb0bca1d92075c00901d61aa408a82b3083a06a2075c5530ad619742f6863b01d61854334833b01861b540d9ce2d125903ae0048425083a014c2b380eb117e18f41258a1481d70024075841d15ba06ca075c347001102a648088b510fa2772029c05301d602a2062c2630ace10cc2de84190fb102a606280a9100203142a98339050a0922054c0c50152154c3be8339050a1dca0dfc1bf086a1be20dfc77b082a1de2062c009084a014c0df82b303c603144cf41e3801210943b285e503c606fc00482b3083a10cc4d041e3837e0024159841d0152179442141bf80a603ac08ac009084a1d942f28009083a154c4ee8339050a263a075c1e300f903160f183510421014e054800903de0452002c5530ad619742f68e2d178600cc13f84770b8206fc02980eb018a10cc19784c7000a0f7429a8419068104562a9856b0cba18ec08a88750f3610643ce86150d8e0d7208ac5530ad6197431d827f1c92030c33483f306761b541aa811484c71de420c8776822b17b42b38115083221d431c41ef8012109420e80a90aa6159c2b5865d0bda07bc36382630c7a1b4c43241ef8aa615ac32e85ed0c7606cc30a86690676030c36a8e2d10ea243a0d9c5530ad619742f681150b820cec1f980c31c5a07ba054c6a9067e06cc1c04053806615ac32e84770b8206fc07580a9065e014c55343818aa615ac33385b30cba17b430c87a486b715ac32e864506b506962a9856b0cba18ec0d287a10e26107c1ef879b07d60d441aec33b0daa1e8a0d2c5530ad619742f6863b1c5a030c1f986690e1206941a886028567154c2b5865b0bea0a1417b82b3020e18fa1adc4770b8211e470343498aa615ac33385b30cba17b430c41b3978e00242128567068e2b740d943478846154c2b5865d0bda18ec1a383df0cd20fac061833b1c5a1b544934347884610742a9856b0cba17b431d8713146e38b406181a4867f0cfc3cc827f0aa62f1c19c87c2867f0024212833f04c6275a19fc009084a159c0d98add0012108c20e8553120a264c39089db16ce19a219cc56b0cba11dc2e086df01d50cae21980aa861f036c06783d4837b2c840b78b0e801306f4004898685f7144c4f941ed8676030c366400980121b1c0de81ed001215bc32e863b0c2a0cec36a86ec850f1d6c2f1829b067107b60048e3b170500a6542802914fd06f60de839b001238ec2a981bd0ad219742f6800903da24c20dec1bd0d8e002211ec9050a4222da0decb83001237fc32e863b037a185419d86d5175106f671d80088183154c195401191de1b52004c011050e03044c380c105f61bb417d81bd0182004400485c50ad2197431d86d5067608f410ec21d078e084c1c4430d878e0fac2bf862b076e11a211ec5c50ad2199c2d9823d061e095e12b830c8673206421a88f28657) (ReplayFast.packedGroup 6 0x37c001824b166209bc21542598462205421988d284ab12c41d64253807a016a05dc169017509263f1819908e1090e00188eb00062a2c4e68a0f0486262a0e4c25304920722108c50100060bfc10842539b522f341ba8daa8497000c3b5424986f60db45e7423d88a60eb20d9c2ff0365084659882108447014419886dd08ba261210fc9bb13fe0bdc4bc421d920e08746e783711b9508761bb836d1bb5084627186ae83f729540f5c43114d5078e6db8d8909ca37020f0cdb917a60dcc6d741db800620220d9cb09036507265e9836f1b5d06ce22184111b7906a641183f0834b13ec53d41a3886229c20d0ca7514c610ec5254189885e2fba0a2c1451691060e6098b61185505de42c84b6829b15241f0812d8dde0aa2075c0eb1115012e0258709025905260bb81fa820b34ec5fc810519d105161118b00827b1e4420d88cc82630c5c15c836b05bd04b6096842108261f92096c7f7083628ea07dc0e512ed03ae2198a5a81a70f5418486e481971ab41aa87308083010424e4095826211aa020c6ad06aa13cc30f843f008200045e48079010202541c98e248067162437b83cb00661f8c61c40c9884a10643ee405980b22b0a060ca27084a2002053c63b0c8a1b543e684e6806b0d2c18640338796189419240299542019c1fa40138aa22bba008cb5d01110026317832d0c1d00162a885c88007000c002800903b620e2004c00917760024168800500060044004818f12622f2c1e84011800600144b9843112d10016014800905a2000c4c08003000a19a430a80c3067606a2002c0030022001432e863b0ede2b82008c83f0006004400480ab0ad6197432d863b037e0d9c14088f68023004400481a3000600240098011000615bc32e85ed001200d40198435086220c2029c6ad093a195406580d707a900d606a849d037600d421888f3156224ea01ac8f1156224e2008c00905a2000c00480130022000c004856f0cba196c1438053027603f4719803480a710c43138739142500d62fd85ed006a23d4451893d08922efc0a680a700a6032201ac5e911e1004600180090022004e0098033086210d4418801390aa38cc6fa401180260044019c12d1065004e009856f0cce16cc32e85ed01aa03040194011886a004c2b786670b66197431d80350aa203043ad8011105d03062a88e3301aa1534397895f03761a9201ac431086a004c2b786670b6619742f6883101aa00ce1ad834d11e9004e2b7865d0c8a18ec4a38949086a11dc18986d508f220b2002c56b0aa207ac3974003800600240d180051262154c2b5865d0bda14740dd827f1c92030c24e800380660014001801312622f0c2a9856b0cce16cc32e85fb0512154c2b5865d0bf60a6c45782f71bf2094c2ce4013800a28040198005000622e414d8930800700cc00481d3000a004c00480350aa615ac32e85fb126209fc72480030866051461b89b0800709fc2a98e49018615ac32e85fb178606ec358888107da0f5c2a285490e32000c442884d03ea0ca46fc40358d462172009c0050aa60024009856b0cba199c2f685b30c320b444984013801238cc00285530012278400989f9031e00d40758a988027105400280131416154c2b4865d0bda002442a82d113aa24c41df8b9f04ce1462009c0091c66001400489e10e4a001400489f9082a035416880130a0e24c2002c0050d8e002400280c1185a154c2b5865d0bda0f7c1f6861501860cec71685c103410316030805d049d03060028e33001100d60c780d2800b0014019c2d1001100160028029834a0022002c009005200cc06080050342154c2b5865d0bda38b40618a8f0eca10643734005801200a401980c10aa615ac32e863b0cb603f400281bf050a00d2060c55301aa03141f98765067610642e08a408067154c2b5865d0bda03f4019823d151e030c71686308067154c06a83f3067617041a58210805300cc3ab8033005200245d480ab81aa03ea019c0090aa615ac32e85ed08ee17840f1833b07e603542d640298066154c014856b0cce16cc055821d018204f449588970306054a09ec5530ad6199c2d9865d0bda38b444e887914ce052446b40c1843a00a401980ab0aa615ac32d85f500121d7c42a87650c22235c45683bf056209540c540ab818224b401480c10692154c2b5865d0cce16cc2fd889d10f210cc05582b48183154c2b5865d0bda178424780c10c61046e322833c806b206c21988fa8067154c2b5865d0bda06240f08589006604f408d8035018638b4371891909de0f2c37b83250832125c26f890e823716242a9811b0b8104f62a9856b0cba17b409e8035018606ca01ac589006a0fb209ec5890aa6178408dc33b07d600d62a080348067078400481890aa600a42b5865d0bf617b407e821f0eca00cc20c811b10d624644d28e2d05ee30dc09e863e8237154c2b5865d0c76196c00281bf050a23e2019c229089e154c2b586670b6619742fd811b0066209419588fe8067154c2b5865d0bf617b45e18e2d03c600cc23e847f039219ec2ef8c37014e10b208dc5530ad61974322811b0bc1078e7168aeb0b7507860c4800903c6173407e823d03c218c211ec211000a18c2108c211146e107c50a42118832289a0f1c4df079106262a980290ad619742fd80090ace03540f18211031208f420c83f30c1a0aba11ec0090e4a)))) (q (q (ReplayFast.packedGroup 6 0x40e17f810303c3106c36e410f95f6040e304810f02062e020efcaf3063507760808cdc83b715fc199816302ce2e1a0e8c1d103b60faa0e8c4f5090a074425241db8a8a079413941d58e2e09cc3aa403d8ad2198c2cf803c839b063401381df0c6907261178d84838b0f2c38041a9831a0c7c1ab80db07e5066e46281c3122506660548ad682a7018402e824c828b01d41a788268117022c28441359c86190c5474059801e0d2c7218a8f104e016420440cd800602460078121019a01dc27b8091032a2b140fe4091838a19740a98145067618ec36a8121019a13dc03b82eb0d8202440b18127026a0c744f981bb15810246061809082a7048406681c50cba18ec54c80c3028a0cec36a809189ee01dc49880910eb905160908bc5019b0484066819503360fcc09080cd032a0662066c12102a616940668007073e1d62066c12105d606a45ca81c9019a0fc40e680010a7615142e781d4819b07240a9858d024204a42468765019a16340948144819b081410785af060a03341f541c982a61634090851b05d604a424687650352159c27181c903b62d1c01c83a3028d07263a881c902f5076e246856702a61634090812909c61d940a2c0070dc205120e4c1c900b5066e0e2833b0cba18ec36a819a8353036c48f415382422e5417581c50cba18ec0a98199123e066c57086d503760cec1f880010a9208820cdc1a91261054e0e2865d0c76066435d81528333030c0cd8199162e300a0e6c1cd02bd07560fa84bc839b01ac1f841c58ade15ac2a981c48393026c0374199833224a20cdc19b11ed07164bc841f082a25642f28962836736cc2558d668243000c007812082530f1c1a5846907d60fcc23883b70c9e0ea2090c1290b5a0d9c5dc855302420d82094c1b309ee22344e5867103fa04d40948a5c836724c40d7c29b102e10cc46a41a98536239a0cdc29b1151066614d88dc81e71224079418d87c223920c1c92109a905de178864882a71b545888a84829b1a6c586414981da03aa09ec13d083a10643eb413d8dfa1f9a096c3d916dd03fe2a2830f07e103de0fb84c081a3034420a841f143103460688a2081eb002c06d802e81e70a440fc40eb8cd22ecc06fc3df0e520382068c4191479026604c8250815b1b74198835f1309028619a8064812f152c0dc827280cf03d415e4065835e122a007c2c1001d012e0858152800b29fc53d8005148100f65f087d1033500ae1e58b190a49003e167800f05a6000c598400f80560b3c0078315029a00f4007802b059e0bfc02582d305a22024167889102fe17e4121404b89de162439e826f0796084c106852a807b0b3c169814d141d00ae16782d300062cc400782d1007a29d4015821705062cb201ec2cf05a6000c35485d680572734404898b030a17e46fc400f83ba0b3c169800316620bfc0078c0d0a0200f41b48295009608a40ea8d511b8608141098d6917b200ac0a480548097000c1b4804b00ca1aa444740658866297a025cb31139a2a1c54188eb141e262c23a826d0aae2b8c185821b0c0218ec2fd8c0b152e2c44172832f038a02b4151400f807a079c16782d300062cc417f804b001e163c1768e010886068459f404b807a003c0ea82ed099e157c3a382d101420f9404b8ad90259003e00782a700c9003e16782d3049600f40078549054206a2007c2cf05a6092c01e800f054a012c0fa83ed07e60d4c139404b84960fb41f9854507c20f8c1a9813c801f0b3c169824b007a133c154800f03ea080c025838a801f0aa416782d30496395c06880df00ce06e400740bd817a04440838b80817b2e740848cb08143133c33e840f0a7214541dd8866812f14f43f44065951e00f2025c3430ddd00f616982cf0422012c16880650072082401e82ef01ba05940b182a9031a0a3c2fb403d80ca082410682d1007203ac01e82ed01421ada01ec2cf05a60b440328213041a0824101800301d62cc417f8039007a0aa414784b50b9e186c05e819901e603dc0c1403d85a2012c032857f01fe00f409c805b012e11c207fc06501d60b44109858100720eb41d783b110ce0fc207bcc9319aa03fc69940eb85a201941098203036501963548064814330c4154406581ee07240ed83a100ca028417681d5073e093a050ceaf02ed01960e480f7039a0fb40ed81c901ee05340f082d307420e5416782d1145e0a9c35c80a103ea080442c82ff166203ac032880883c30b4c167866905420bfc598824b04de121a0edc1c901ee0fac0e6c53b0a8a219c1da84b28393053407b82d3028628ba0c1c783100e1f243418790829b0b3c00140a1842a028425b40f7840a082c16782d301ee12bc14f83ed07c60f842a284af05da0fcc1ab824b027b1c8c01140f78416083c02582d105a60b3c15082a501ed019611281e300ca04f207bc5a305fe1b240018b3104de092c24380f7029a0ef40e4839f0742202470a82510306106c09e8a490c0a27920a6c14d03c1060e0c18af904b2169a0a6c8090836292a007c14d001d012e16982cf0422012c1098203039a0a941f6853b15550736168804b0426082410184af036700ec02d861b096d012e35482cf05a60b440ce804b059e0b4c16881db04960732025c2a50cd20fb402583e3036603dc34941db85fe067400181db04962cc414682a904b6012c35c86a084b70f7c17f82a101a2) (q (ReplayFast.packedGroup 6 0x11416586990576054c28f80850cd2119c569824a80eb0b2c2b18aad07ce01d2014c20f02f5008e076866909ee008c620401f87be1b9401483ff003d008e01280c5008a158c1ef80ef0c2a011c03a8335004606d4044800f01bd01d655a80e280932ecc02280490dca120c01284f503b203141f380d2808b03b4057807505260a4414583df008a19bc07080a90d7d02be0578291052602c402e862c816302bc03a829305160f7c05884410cd21c0c16580e081630a441458293004a0f7c2f284f704b21ab459c808503d2054a057c291008901d614880af008b00941ef84f700ea2fec0228b38815f150c0128e0105260a4414580af0cd2119c232840b037a0382057c2930522009419180b1015e008a058cb43033d02be0578345064603b430e819c815f0a44149816f0c2902a6149817301e217da04cc0390132016a051c0230e1a038204ec0251c01007e00f800f01d501e6082810700f1007e00e8017003e12a201dc3f3007602d204bc651172211b2041c36304ee0fec16f4079971e044465b4065829a1482021c7a504421efa01ac24d0a050036006857f0b0215ec70582e9033a00d41f683e107c6010c124807b01d1010e174819d0afe118c32f808301d100d600685c70afe16042bd8e0b05d2192c0ce8b51004a045c02280b500f20ef423181390cbe05ac01a857f0b0215ec7058b5117d60e4c05881c50afe15ec2c08b511c16011405a81d905d2197c1f4833b01662fac11d80250b9e025c13782cd00ca010c10580d6812f082c02280e1014603540ff84b680f315fc2bd858116a2382c00682e90c962fac1c985c7075500ce1078146801b00cc2bf85810af6382c5a8800c8067025c2bf85810af6382c174864b00f2067404e84630cbe05a40b580d100660e5401a857f0b0215ec70582e90cbe02a4041802502722d4460d835506ae046c0c0826f041e15c41238227036a0fa40e680af02062c2436e898506be33745f481011931040e087814f0f0902be0e6857f020604ac057411b86122f0416684e2815315fc2c0857b1c160ba432f8083004a04e41de833b16a202a411b827518360d541ab80d70aea07d40c040d78a7614f41f680e10146046c16680d7024204ae58481e10661048612e825a823706045e080d581aa002406bc2e1025d03565468a87181a070454140d19d5e080412340a9848e3abc10a409d812e15fc2c0857b1c160ba4120819c812f15fc2c0857b1c160ba4325830702da067403a8097074211a204bc57f0b0215ec7058b51016900361f9800d016901e613c8133013a0912004c0d10012010456e813c808319fc0c78165015238c406a83a102be06ac32b40378376046a004c04101a201e42a88419001222342e0833b10d20fcc02c8094801310cc52e84330aa215ac32e86450c76106420e85c115c200dc00482170fde04842a885c106760fcc20c82c3012e0254095890c812f15442e0833b07e6035c2b5865d0c762b840dd83eb0a8a150429d865b037e09f427b8b4b0e3a07cc04b407990e210cc51a4041975201e40078040826f08644dd40d18dea04dc42a80d083f3003c49441f787be303a0f3cab1137507465708930839b0bfc11487d6825f347c6f48def1bbe04bc2ea839080830d54020825f004d060600782dc815f02bc0c88674816b02d41f941498b52079a0a0c35103a100ae277802a81271ab40e6403389de00ca015c589005501262bb822e807b289c4ac82cd030207dc0498a2d052a28ac01e8141009100f60ec82fd09ea014c514814906aa04f42a7803c83ef024c5168295178e0b140fb86d7183e13e40dd89d7118a07f4249874883ef024c51681f90cc6167c4eb88c5145213f43a44049852a15ac0fc872b0aa2130c36b81f70902307c50c852717ce2c7c0e7804907d5050632e85ed0282267a0c0c7270399024e04982cd093e0d5425f818103760fbc0fc865d0bda2ac43444095869617941e3812906421a2c327809483db0bec0f6854c84e7087c17f8cd483a713640e940fb81f628ea137c55b1841098e162809084bf011405a425d97ae0dd46d9425b8322286212cc18d0e2902e635c87db0171074e5da83550d5a03fa037c3cd00dd01e6020835509e6035c0c681d3087e01e42288bbc82630da460083cb0c0e00e4098416385e201dc0b18088849b0ed41c3424b801e0382121c32d078106860d080cd03f502d607080b507d5049603b84f7024908ce11985ef0bcd058e0b1821706fd062e140856f0cee172c18c40698316116c22b80688317062c22c817482fb08642f58e9705020bc404489f3042e099c1738311024e05f430b42418c4a1cfc380422f8a7e0bf427684a10a02038c1078e84828308640a08ab083c7162c614419183c60642114c331021d042e072822919ba084c328811917d234d40858c9884530da407e8cdd0ca204645c28d37193a042c5f64225884a1c4c2f2891284430b8c10c421b89ae06b2026c297009908461fb83fd19d107f64898ab1133d07e62b5854f145107d618482bc8213033427781090a8a07d45a583ff07e107d606681090a8a38c41a5833b019a042423986f30d7a1a1433c410989921c6a083c10702122e9a0f3c1c30bf907962c6824082cb0354054818f02c904961e38be2821b1a4c5678125166604345bc4125959e04945b240bd817a1a820f1c5470de1) (ReplayFast.packedGroup 6 0x6c00b86308047005c31b801b802e016404a401795ba0d2c1f981d301ba030c1a5867f004e002c2f28017019a008a00bc34b0cfe202401680dd0bca002c0d08443002e00840618523004e1d1421f815500e632d40348b8d0222006a016c34b0cfe03742f2800b0342110c0618523004e0da402a8073005a01a61098cea80ab0024034402d82762e3466c802d0b7e30541ce8ce304860152011c60310f615b4011865c80e701cc40440178696005c5a581a8803701a401f401781b603741a5867f001616040d4801b0802005a039c43101f5008e21885ed004500fe01f89cc80d303342b7865d0bda1124496403f926a2a0c47586471515002e165800f00e60d2c01f800b016900fe039800f151e0d2c03480e1007e0242039cadd069601a4043806d0cba17ec2f680b11696003c4948023011226ec06181bb07e22a6c0b185450a9210fc039800103e61c8a043c2cb001e021c05482cd0c6d021e1668add004e10c453a406989ee0b342be812900d213cc3298069059a009c00784f70afa04a427781a30862236c49481c3058a021c13689fc80d313cc27b857d025202c4034409184aa2f8a001c09300060b540598091006e025c212809d0f66030c58b409785aa031c04b80b30122270c4718b55018a0b2432e82eb032a030c2fd815f024e2efc53f40c7812207ea062c981110615544004097812207ec2c682e9016602444c0827f0aa639240618096818310cc01340b7816224a2059c2cf012224b2058c431004d02be2108036808b2ac410c81bb0089014e029817c815302540a28134812f380c1f64095812a2a3a041ca650026236202fca7f09f62a0201eca77034a29e201bc0370d6a09bc01e8a2880a7030c029403d815200dc01e872b004e10cc2188869144201dc17880110b0e05dc0d480f502ca0d9450c83c5059a017c04b8082807b02bc4cf88c5001e244c14082ab182e00f2057c959118a003c48989170126289a054c0a9016213dc46280af13ae02cc4ac80b7145a0cc42e940b78b0215e42f9803681670b3401b40b189e6289a057c2d7006f003c4898a2f015e1acc51380cd00da197431d8a2b0daa0cec23b800f0d4a00dc0cd40af945e02a42468115007902a60078912811b02340c9846f077206c41d540a19bd237bc2178d1e813b19a4064408f832229140d98dc28113079c4944087925229b446d8085846626ea036c06d001215ba036c615067619a4061801f0ad614bc29686c700da238c24886410b62003c00f8299113101b6363856f0bca003c0368e3300fb16b414d8ba880db01b414d80c080db1e94212891280d329ac00988dc804b166c181802480af2dfc20b405382c617fc2a64027804e287402985e51469014e0348a5100a6298c16b89f500ae25b4036808f0fdd01b6029808680d3014c5318027143a060c52a800f124a015c4b684cb14ae01a4305838d0a76030c1f58e2d067617c42ca8b1080d3014c531802709c2287202bc053059a298a029c05700a62354034829b14a901a60138a1d06a207c40348bc312da009c50e829d0b62199c2b5854f0c2603dc52b4069804e01f450e405380a629540138a1d0e820502029c027143a014c092805880a72944352826313ea06ec37a89f304ce09d40348a60804f009c04380270596003c4928567004e25b40368bc314aa06ec0294027801e249401387ef010a298c0448877018e15bc32e85ed043226d2044c09d13ea0214531800f124a02840dd808914aa0a6c0b888d481430214531800f124a009c2b784450632197406185310c760fcc19d849506aa295204ec08514c61fbc01383610ada199c2d9809d10ee05fc12b8336813b0214531800f004e0d842b6865d0bda249404e8a55011206ec55889b4813b0214531802706c215b432e800f124a0a5c46a818b136902261ac80cb0ca9021616b89f5010a28d43f7808914a20b344b6808f8b2e26d2044c08504de0b3451a8a5706be1fbc013810b12d902160078925004e1b1c52a80850b0e06b416684cd042625b452b836304fe305c04e88d4810b1fbc2ae8a5105ae27d40c28abb14c20efc0ba826d11aa004437a4027810a295401387ef084a108420d8a6314a2086c51a4027804e021e16d8a62804f021452a8741083228d40138bb3039e0752042c0850fde109420d8a63146a157433482cd03ed021616582db00db03345314057801e2492024c22d0462351a022c0c302c5004e0668013057e0a6c494829b1805004e02280cd0536012407e82c31c662154009892912122474489856b0cc6167c3828933021224bc1af823f1249012614d800f12521e9448482250ade199c2d982690e850116022829b001e20a2022c29b086a07e2012c4ef1579008e09b89288023009401180871c66011400f8181031a26ac1ef8049019e015c287801080af015c011801f00da08d435f406d881e0214011806d0bca386c70c8b0e810b38cc0248045003e078c0c0405f823a016c0478160809338cc00f83df0a6e303a022ce33003e0f7c2ae881c804738cc00f83df016e008c2ae840c804738cc00f81810cd20544138814b00be00943b183270afa008c06783df04b1008e75b8250802f006400b80a2803f1794011820b003e008c02480450ac60f7c30a80a100eb08240bd401f8046075c0228075010a005c00f8668810b01d40128e0109ee))) (q (ReplayFast.packedGroup 6 0x15d400040538ae60002026c587000101262b88000807b156c000403b8b0a000201ac01b05fd00ce00d819c8063006c6508bf11b72071c672401d80020b6c000801b003a00c419d8007147a1fe416684dd12f2148c072827280630004003800f125200740168031180a000400d87f9000e28f40498a6b0b0a27fc155806501ca237408984f110fe382c178821f05fe02e4566401d801e24a4019803514d6007400d833b13fe00ec0dd81c311ba014c4dd403b893226ea00ec01b14e600d453589ff1252007446e804d04da0a5c300826506150076019874f003a072c0eb8396806b00cc4948a730e9e0d5407f8035178e237401084a314de06ec0424035803627fc3a7826d01f22372019c0c110fd00c601887e700921fe2018c05b015e28f2016c2db000100ae00d803080530b34000402589c20002010c4d70001007e09c809b0479006e16b80008033006400d8bcf00c236ba00dc05f00d22f4a00ccdab179a018c6d44017899a0002004c4dd0001001600082cd044606dc00d400181260002001c17908990006004800300020a5401d40018042005c000828100a606ec0024017804a01b401e401180ce3262001c00f0005001e0038009000e003c3638011007500163618004800f19a4003855d05b607da009cba1005a36d46dd80371b81001e363800f059a19a40618563003e0f7c0008009019e036c003800508ee006401486150e6e0cec1a283090daa19042d8802b006a000c00b8012805702fc18080e28053000433480c3000a11dc00f80b70b8600aa00cc0290b8600ca003c0270cd20024067801905d6185439b8195000e0e842fb8160803310c400c406d80da117c039806d0b5e05e42c9407385ae0024138800f05ae0bac107820d02f6079401d40138432004a038cbfd03122e62037c3f308e211b409c8b77021901b616b8008806f0dc401b406986de00da033c373006d018e1ba803680c30dec01b405f86da00da02ec37d006d016e20d803680b30d7c01b4049882600da01fc03f009230ec1158c42809301240e44009804e10cc00440559b7e0fec66a404f842233841fc8dde80970e1c10e8036808b050c01b403f9a8e30bc1168d4c807b02c400c400180022a0a01dc001007d00d60008a8680670004374402f8002109a015c00111d500a600086d0804b000450740218002273200cc00114e9004e00088b080130004448400580022a2a001c9350003024c00080131751000600182f109ee01dc000864d040e093a000c02500060bc427b80ab00020d5c0058005005e27cc04c8028800b000c0028001068a0d5c00481b507d205da004c061063d000e72b800b000600041ab834500120c24027802500da19742f68019006a2ac410c81bb01861a5c2c484ef03e603cc0dc853f0056022c59d808c8033024c0098a81009e024c0108013140a002c001806d0cce16cc01d4009809e009400083570126002c001806d0cce16cc32e85ed0042003c009801900c2017403d87110dc61b2c0cc86bd0b6e09ec02d82190d221d4c0258846800b0094004802b0026024c00580030ac2158c01b84f90009002600580030ac600242b080930026159c27185011be200b602f803c800318540008025804e024c00981ea803b0bc427b807713e62c840388275047900065e2867f0016000c01b8045005a162427783cb0c0e04c403786330072056c0ac800100660fc4012859b003a07cc148853b00cd00b601680550126004c47140558126004c0108a050016000c03686670b66198c2cf8058809f024c00989c2805b024c01640458126002c001806d0cc6167c010801300c61c4436586bd077a37ec3a940358126003c009892c805f082c03a402d80262a02010c2c50059004e02780cd00da19742f680210bf6004c02280270cb610cc0178035019a01b432e804f0bf617b40098045003e21c2017c027086611dc4464021809e004c066806d0cba198c2cf86670b660d9c27b82f100ee008454d802f087e007419d8b3903762a4a010c07705e217b431d84f701861d740dd8b39004210fc19d86d5037627cc13a8271139207b44ca404f819a01b432e863b001e07440dd86451262004c23b86d506760cf42d6401384c6003c02a804f00260334036829b0cc6199c499859f0b6601663a482650dfd015602a800f1211015614d804f809e003c44988ab019a01b432e85ed0432030c32d80270cd2279c01a84771171013e00980cd00da199c2d988b311d200ee13582f8806b15440964013806a00ec277800f009e004c14b83cb1262029c27c802a809f002c01b84ef021200ec31d805500820f2c319804f0676181c5d68131034e056c2cd8a9b1c350156007810911321234013843113761a7c041404f8daa1b1201dc65d00da033201ac1af001e1234013843300fa202a016c00b0005008e1bc8389006d006e3bc83d90ee21de43be877f04fe1564027401783860522005c00f03de005c16b8e430a760d2c00d867f09c215d45ab80171c8614ec00d84e103521d1c00b84e100160d2c2f2867f0a46110c16b8027184a0e2c101803505fe023c36e821f130a10ec573401b802e0b6c00b834b007613841c54017801e00b4005801b0046033400b85cc805b13cc016801706960fac54780b50a8a1c2a016ca8f0186006c00585e5004600b40588af10dd63922016ca8f01b2) (q (ReplayFast.packedGroup 5 0x1f8c00f800f07e61134040801d005a021c01a807d00b6003401881dd0021003e10980030045002601a8007001e002c00a8a3d009e002404f84630032009c1f983ed072a0084015801d021e006a015cdb71b7a10bc689402182ce01aa00dc02f0c5239f400d80631b62333c0528c8e80372f545c080a516d500660018018802b002c01a801b002a001400c86e100722f5c6df80631b65001601a8001000a0fca00dc073002b001c51e800f8016005401a800f0026001c02f853b00660fb2007c049000e003c01a802d109e01a41d98190801f00d400d802b006e00e4002c06707da06ac01380070706003c19d8013005a005c010806f0f4a0e840ae80048073001c1c1800f006a030c08c86e1017a00b4107820b0086085c1d08239048e1e4a01bc007000200ce6d9811900a900ae01a801307e60fac29d805f004a006637080188037118c0278190802b00d400a801b0013002400fc0010096002c001401b802a00d4027801a803b048c129401b800e110c0c8401580e6002c00e40138016013401d857d005a005401c801f002a00b410180070052213c029804d0076012c129808100fe14140368012802b001c014802d109e0054029804d00f2009c21887f8802b014c026803b005a02340458044801b016402d8be880130094109801a80070474006804500a6047c00183990012160c0ab801480130d8c18b803705bd000e006811f000613bc00a81550755000e0328007023a003402280530052024c105820f031a003c1f48047022e047c19d8015169e0e940ab80cf0a02000c04280950122395c004400380ca011402480030036025c03d8b93007d0056003803300560212006c11d001e047c04f8395073e01d400a802700e2111c029858302ae0034030405d80ba374a038c0a100e2018c0474065802e0192036c03d15e90196016803d00be0134019806d00ee1bcc032872c811701340198039023a022a047cdd51bc610bc68d4067809a11b2001ce91000501766ee842f1a31013e00380ba802700d4009401b809e006c02e8037179d013e5e88dad00c636e200dcbd300ce36ba009c08f0106021c0278ae68013003c004801b004200a4003820b040a1d2c1f680c3004e004c218892901122c6c0c888c8803700f400b8746800b006c00240138036004a04bc01b0159025600d80a28127006c156409180361742046c01b03bd022e00d81da8113006c10f408780361b7200ac01b002900061c6800080a3006c02840858f8a0002041c01b130901f600d8b0880f7006c5ad407780362d5a03ac01b032d01ce5c4800080db006c579406995760002032c3cf0001018600d82f280bf) (ReplayFast.packedGroup 3 0x5202c400380090112000c0398001000a0464370800b010e00b400b820f040a01f404b805b056e015a005c0090112000c0398001000e0014370811900ce004c02f853b007a025c69b807900fa01040c3805101ce313409f8d1a80030024044800300e6004c003802500be000429d811907d60e1403c800e8007002c00480890026003402f80010a76000c1f5400d80ca00240038097010e003408f807d040a016c1308d70801b0024044800d08c601940038097010e009c1f983ed072a008402e805b001f00b403e400d80ca00240448007012e020c027801308d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21574 : (runProg 6 (evenMask 217) (s21574,get4 s21574 0) p21574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h23 h28 h30 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s21574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4893 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5639 u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2212,Z6885,Z2212,Z2212⟩,Z3615⟩,⟨⟨(R u71 Z322 71),(R Z5043 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R Z5861 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),(R Z7103 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3996 u93 93)⟩,⟨⟨Z548,Z5343,Z548,Z548⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6408,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7320,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4388 u93 93)⟩,⟨⟨Z771,(R (R Z5498 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1844 u52 52),Z6755,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z3208 126),(R Z7630 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4944 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,(R (R Z5692 u63 63) u127 127),Z1041,Z1041⟩,⟨Z2260,(R Z6925 u99 99),Z2260,Z2260⟩,Z3666⟩,⟨⟨(R u71 Z370 71),Z5215,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1317 92),Z6000,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2608 u122 122),(R Z7163 u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z4058⟩,⟨⟨(R u92 Z586 92),(R Z5391 u109 109),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1650 92),Z6492,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2921,(R Z7407 u108 108),Z2921,Z2921⟩,(R Z4498 u117 117)⟩,⟨⟨Z809,(R (R Z5551 u93 93) u109 109),Z809,Z809⟩,⟨(R u102 Z1963 102),Z6788,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3337,(R Z7723 u108 108),Z3337,Z3337⟩,Z4792⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4967 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5806 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2434,Z6983,Z2434,Z2434⟩,Z3783⟩,⟨⟨Z436,(R Z5250 u109 109),Z436,Z436⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6136,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2695,(R Z7220 u99 99),Z2695,Z2695⟩,Z4218⟩,⟨⟨(R u46 Z656 46),Z5431,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6596 u52 52),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2959 121),(R Z7494 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z881,(R Z5574 u93 93),Z881,Z881⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z6831,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨Z3424,(R Z7793 u108 108),Z3424,Z3424⟩,(R Z4830 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4989,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2488,Z7047,Z2488,Z2488⟩,Z3861⟩,⟨⟨Z487,Z5300,Z487,Z487⟩,⟨Z1461,Z6284,Z1461,Z1461⟩,⟨(R u84 Z2712 84),(R (R Z7276 u52 52) u99 99),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4288⟩,⟨⟨(R Z702 u110 110),Z5476,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6727 u108 108),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z3059 121),(R Z7581 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨Z907,(R Z5621 u117 117),Z907,Z907⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6860,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3495,(R (R Z7829 u99 99) u108 108),Z3495,Z3495⟩,(R Z4872 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4903 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5646 u63 63) u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6901,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3620⟩,⟨⟨(R u71 Z329 71),(R Z5051 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2548 121),(R Z7114 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4020 u109 109)⟩,⟨⟨Z555,(R (R Z5351 u63 63) u127 127),Z555,Z555⟩,⟨Z1614,Z6428,Z1614,Z1614⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7334,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4414 u93 93)⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5507 u63 63) u127 127),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6759,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 Z3304 126),(R Z7656 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4951 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z5701 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u46 Z2296 46),(R Z6939 u99 99),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3725⟩,⟨⟨(R u1 Z396 1),(R (R Z5221 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1339 u122 122),(R Z6016 u108 108),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2613,(R Z7181 u99 99),Z2613,Z2613⟩,Z4086⟩,⟨⟨Z609,(R (R Z5402 u63 63) u127 127),Z609,Z609⟩,⟨Z1659,Z6512,Z1659,Z1659⟩,⟨Z2928,(R Z7430 u108 108),Z2928,Z2928⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6794,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z3352,(R Z7769 u99 99),Z3352,Z3352⟩,Z4800⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4973 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,Z5814,Z1124,Z1124⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7005 u108 108),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3823⟩,⟨⟨(R Z462 u42 42),Z5278,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u92 Z1427 92),Z6188,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u84 Z2699 84),(R Z7234 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4228⟩,⟨⟨(R u46 Z665 46),Z5437,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u106 Z1746 106),Z6664,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2963 121),(R Z7510 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4666⟩,⟨⟨(R Z887 u20 20),(R (R Z5581 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z2068 102),Z6836,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3430,(R Z7800 u99 99),Z3430,Z3430⟩,Z4836⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z5001 u63 63) u127 127),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u23 Z1184 23),Z5841,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7057,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3866⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5311 u63 63) u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u126 Z1541 126),Z6300,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7288 u52 52) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4308⟩,⟨⟨(R u71 Z736 71),(R (R Z5484 u109 109) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,Z6737,Z1818,Z1818⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7604,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z915,(R Z5625 u109 109),Z915,Z915⟩,⟨(R u106 Z2171 106),(R (R Z6865 u99 99) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3547,(R (R Z7838 u52 52) u108 108),Z3547,Z3547⟩,(R Z4876 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4932,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1015 84),(R Z5672 u109 109),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2241 u99 99),(R Z6910 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3639⟩,⟨⟨(R u71 Z362 71),(R (R Z5056 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7141 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4028⟩,⟨⟨Z564,Z5361,Z564,Z564⟩,⟨(R u92 Z1633 92),(R Z6444 u52 52),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7351 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4448⟩,⟨⟨Z798,(R (R Z5513 u93 93) u109 109),Z798,Z798⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),Z6764,(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨Z3317,(R Z7698 u99 99),Z3317,Z3317⟩,Z4782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4958 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5790 u109 109),Z1088,Z1088⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6959,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3757⟩,⟨⟨(R u65 Z418 65),(R Z5233 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z6048,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2646,Z7193,Z2646,Z2646⟩,(R Z4108 u117 117)⟩,⟨⟨Z626,(R (R (R Z5414 u63 63) u117 117) u127 127),Z626,Z626⟩,⟨(R u1 Z1672 1),(R Z6528 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2946 57),(R Z7457 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4602⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z6810,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3372,(R Z7779 u99 99),Z3372,Z3372⟩,Z4806⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1128,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1128,Z1128⟩,⟨Z2459,(R (R Z7032 u52 52) u108 108),Z2459,Z2459⟩,Z3830⟩,⟨⟨(R u106 Z476 106),(R Z5289 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6232,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2704,(R Z7261 u108 108),Z2704,Z2704⟩,Z4248⟩,⟨⟨Z683,(R (R Z5442 u63 63) u127 127),Z683,Z683⟩,⟨(R u106 Z1752 106),Z6714,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z3021 57),Z7538,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4682⟩,⟨⟨Z897,Z5591,Z897,Z897⟩,⟨Z2073,Z6851,Z2073,Z2073⟩,⟨Z3443,(R (R Z7813 u52 52) u108 108),Z3443,Z3443⟩,Z4842⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5028 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1219 84),Z5850,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7070,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3974⟩,⟨⟨Z538,(R Z5319 u109 109),Z538,Z538⟩,⟨(R u126 Z1546 126),Z6348,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2813 126),Z7295,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4338 u109 109)⟩,⟨⟨(R u71 Z745 71),Z5489,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z6744 u108 108),Z1823,Z1823⟩,⟨(R u92 Z3106 92),(R (R Z7614 u99 99) u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩,Z4736⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5629 u109 109),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6874 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3568,(R (R Z7851 u52 52) u108 108),Z3568,Z3568⟩,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4937,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1025 23),(R (R Z5679 u63 63) u127 127),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z2250,Z6918,Z2250,Z2250⟩,Z3656⟩,⟨⟨(R u71 Z366 71),(R (R Z5207 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5980,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7154 u99 99) u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4042⟩,⟨⟨(R u92 Z575 92),Z5384,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1643 92),(R Z6468 u99 99),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2912,(R (R Z7379 u99 99) u108 108),Z2912,Z2912⟩,Z4486⟩,⟨⟨Z805,(R Z5523 u93 93),Z805,Z805⟩,⟨(R u102 Z1956 102),(R Z6777 u52 52),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3323,(R Z7713 u99 99),Z3323,Z3323⟩,Z4786⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4962 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5799,Z1105,Z1105⟩,⟨Z2401,Z6973,Z2401,Z2401⟩,Z3775⟩,⟨⟨(R u65 Z427 65),(R Z5243 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1373 92),Z6068,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2663 u99 99),Z7203,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z4192⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5423 u93 93) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1706 u99 99),Z6580,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2955 121),(R Z7483 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4624 u109 109)⟩,⟨⟨Z859,(R Z5569 u93 93),Z859,Z859⟩,⟨(R u71 Z2019 71),Z6815,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3412,(R Z7787 u108 108),Z3412,Z3412⟩,(R (R Z4818 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4985,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5832 u109 109) u117 117),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u46 Z2467 46),Z7040,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3854⟩,⟨⟨(R u106 Z482 106),Z5293,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u92 Z1439 92),Z6248,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u84 Z2708 84),Z7269,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4278⟩,⟨⟨Z692,(R (R Z5453 u63 63) u127 127),Z692,Z692⟩,⟨(R u102 Z1757 102),Z6719,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z3034 57),(R Z7561 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4702⟩,⟨⟨(R u84 Z903 84),(R Z5617 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2095 57),Z6855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3470,(R Z7824 u99 99),Z3470,Z3470⟩,(R Z4868 u109 109)⟩⟩,⟨⟨⟨Z294,Z5036,Z294,Z294⟩,⟨(R u84 Z1227 84),Z5854,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2515 57),Z7083,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3986⟩,⟨⟨Z544,(R Z5331 u93 93),Z544,Z544⟩,⟨(R u23 Z1555 23),Z6368,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2825,(R Z7303 u108 108),Z2825,Z2825⟩,Z4362⟩,⟨⟨(R u71 Z751 71),(R (R Z5493 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z6749,Z1831,Z1831⟩,⟨(R u126 Z3197 126),(R Z7623 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4742⟩,⟨⟨Z958,(R Z5634 u117 117),Z958,Z958⟩,⟨Z2196,(R (R Z6879 u52 52) u108 108),Z2196,Z2196⟩,Z3589,(R (R Z4888 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4894 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5640,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2213,Z6889,Z2213,Z2213⟩,Z3616⟩,⟨⟨(R u71 Z324 71),(R (R Z5046 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R (R Z5862 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2541 121),Z7106,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4002⟩,⟨⟨Z550,(R Z5344 u109 109),Z550,Z550⟩,⟨(R (R Z1604 u87 87) u127 127),Z6416,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7325 u99 99),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z774,Z5500,Z774,Z774⟩,⟨Z1856,Z6756,Z1856,Z1856⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7634,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4945,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5695,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2261,(R Z6928 u108 108),Z2261,Z2261⟩,Z3689⟩,⟨⟨Z387,Z5216,Z387,Z387⟩,⟨Z1322,(R Z6004 u99 99),Z1322,Z1322⟩,⟨(R Z2610 u122 122),(R Z7167 u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z4064⟩,⟨⟨(R u92 Z589 92),(R Z5395 u109 109),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1651 92),Z6500,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2923,(R Z7416 u99 99),Z2923,Z2923⟩,Z4502⟩,⟨⟨Z810,(R Z5552 u93 93),Z810,Z810⟩,⟨(R u102 Z1966 102),(R Z6789 u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3339,(R Z7727 u108 108),Z3339,Z3339⟩,Z4793⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4970 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R Z5807 u117 117),Z1116,Z1116⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6985 u99 99),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3789⟩,⟨⟨Z440,Z5252,Z440,Z440⟩,⟨(R u92 Z1423 92),Z6172,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u84 Z2696 84),(R Z7223 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4220⟩,⟨⟨Z657,Z5434,Z657,Z657⟩,⟨(R u106 Z1740 106),Z6600,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2960 121),(R Z7497 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4650⟩,⟨⟨Z882,(R (R (R Z5576 u63 63) u93 93) u127 127),Z882,Z882⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6832 u99 99),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3425,(R Z7796 u52 52),Z3425,Z3425⟩,Z4832⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4990 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2489,(R Z7049 u108 108),Z2489,Z2489⟩,Z3862⟩,⟨⟨Z493,(R (R Z5302 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6288 u52 52),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2713,Z7280,Z2713,Z2713⟩,Z4292⟩,⟨⟨(R Z703 u110 110),(R (R Z5480 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6731,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z3060 121),(R Z7584 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨Z908,Z5622,Z908,Z908⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6861 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3503,(R (R Z7830 u52 52) u99 99),Z3503,Z3503⟩,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4921,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5647 u117 117),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z2238 u108 108),Z6903,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3632⟩,⟨⟨(R u71 Z331 71),(R Z5052 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2556 u117 117),Z7119,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4022⟩,⟨⟨Z557,Z5354,Z557,Z557⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6432,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2878,(R Z7336 u99 99),Z2878,Z2878⟩,(R Z4416 u93 93)⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R Z5508 u63 63) u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6760 u108 108),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u126 Z3305 126),(R (R Z7671 u52 52) u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4771⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4952 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1077,Z1077⟩,⟨(R u46 Z2299 46),(R Z6942 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3742⟩,⟨⟨(R u1 Z398 1),(R Z5222 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨Z2632,(R Z7184 u108 108),Z2632,Z2632⟩,Z4088⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5405,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u1 Z1663 1),Z6516,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2930,(R Z7437 u99 99),Z2930,Z2930⟩,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5559 u93 93) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6795,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z3353,(R Z7772 u108 108),Z3353,Z3353⟩,Z4801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4974 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R (R Z5816 u63 63) u127 127),Z1125,Z1125⟩,⟨(R Z2452 u127 127),(R Z7017 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3827⟩,⟨⟨(R u106 Z470 106),Z5279,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6192,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2700,(R Z7241 u99 99),Z2700,Z2700⟩,Z4232⟩,⟨⟨Z679,Z5438,Z679,Z679⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6672,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7513,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4668⟩,⟨⟨(R u84 Z891 84),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z2070 102),(R Z6837 u52 52),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3433,(R (R Z7801 u52 52) u99 99),Z3433,Z3433⟩,(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5023,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u23 Z1191 23),(R (R Z5842 u63 63) u127 127),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7059,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3868⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5312 u63 63) u127 127),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u126 Z1542 126),Z6304,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7290 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5485 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z6739,Z1819,Z1819⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7605 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z917,(R Z5626 u109 109),Z917,Z917⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6866 u99 99),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3563,(R Z7843 u108 108),Z3563,Z3563⟩,(R Z4878 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4934,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5673,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2247,(R Z6913 u108 108),Z2247,Z2247⟩,Z3641⟩,⟨⟨(R u71 Z363 71),Z5195,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5968,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7143 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4034 u117 117)⟩,⟨⟨(R Z569 u28 28),(R (R Z5362 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1637 92),Z6448,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7366 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4462⟩,⟨⟨Z799,(R Z5514 u93 93),Z799,Z799⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6772 u99 99),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3318,(R Z7705 u99 99),Z3318,Z3318⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4959,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5793 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6964 u99 99),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3762⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z6052,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2660 u99 99),(R Z7198 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z4114⟩,⟨⟨(R Z646 u93 93),(R (R Z5416 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1692 65),Z6532,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2947 57),(R Z7459 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4610⟩,⟨⟨(R u65 Z849 65),(R (R Z5563 u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z6811 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,(R (R Z7780 u52 52) u99 99),Z3373,Z3373⟩,Z4807⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4982,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5826 u109 109),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2461,Z7037,Z2461,Z2461⟩,Z3832⟩,⟨⟨Z478,(R Z5290 u109 109),Z478,Z478⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6236,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u84 Z2705 84),Z7262,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4256⟩,⟨⟨Z684,Z5445,Z684,Z684⟩,⟨(R u106 Z1753 106),Z6715,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z3022 57),(R Z7547 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4684⟩,⟨⟨Z899,Z5592,Z899,Z899⟩,⟨Z2076,(R Z6852 u108 108),Z2076,Z2076⟩,⟨Z3445,(R (R Z7819 u99 99) u108 108),Z3445,Z3445⟩,Z4843⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5030 u109 109),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1220 84),(R (R Z5851 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2507,Z7073,Z2507,Z2507⟩,Z3976⟩,⟨⟨Z540,Z5320,Z540,Z540⟩,⟨(R Z1547 u93 93),Z6352,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7296,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R Z4340 u109 109)⟩,⟨⟨(R u71 Z746 71),(R Z5490 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z6745,Z1825,Z1825⟩,⟨(R u92 Z3115 92),(R Z7615 u99 99),(R u92 Z3115 92),(R u92 Z3115 92)⟩,(R Z4737 u93 93)⟩,⟨⟨(R u84 Z945 84),(R Z5630 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6875,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3570,(R Z7852 u52 52),Z3570,Z3570⟩,(R Z4885 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4938 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,(R Z5685 u109 109),Z1028,Z1028⟩,⟨Z2251,Z6920,Z2251,Z2251⟩,Z3658⟩,⟨⟨(R u71 Z367 71),(R Z5208 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5984,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2589,(R Z7155 u99 99),Z2589,Z2589⟩,Z4044⟩,⟨⟨(R u92 Z578 92),Z5387,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1644 92),Z6476,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2914,(R (R Z7381 u52 52) u99 99),Z2914,Z2914⟩,Z4488⟩,⟨⟨Z806,(R Z5525 u93 93),Z806,Z806⟩,⟨(R u102 Z1957 102),Z6782,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3327,(R (R Z7714 u99 99) u108 108),Z3327,Z3327⟩,Z4787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4963,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5800,Z1107,Z1107⟩,⟨Z2402,(R Z6975 u99 99),Z2402,Z2402⟩,Z3776⟩,⟨⟨(R u65 Z428 65),Z5244,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z6100,Z1384,Z1384⟩,⟨(R Z2664 u99 99),Z7204,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z4196⟩,⟨⟨Z652,(R Z5424 u93 93),Z652,Z652⟩,⟨Z1712,Z6584,Z1712,Z1712⟩,⟨(R u121 Z2956 121),(R (R Z7484 u52 52) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z864,(R (R (R Z5571 u63 63) u93 93) u127 127),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z6816 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3413,Z7790,Z3413,Z3413⟩,(R Z4820 u93 93)⟩⟩,⟨⟨⟨Z189,Z4986,Z189,Z189⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5833 u109 109) u117 117),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u46 Z2469 46),Z7041,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3858⟩,⟨⟨(R u106 Z484 106),Z5296,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6252,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2709,(R Z7273 u99 99),Z2709,Z2709⟩,(R Z4282 u109 109)⟩,⟨⟨Z695,(R Z5473 u109 109),Z695,Z695⟩,⟨(R u106 Z1758 106),Z6720,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z3046 121),(R (R Z7562 u52 52) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u84 Z904 84),Z5618,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z2099 57),(R Z6856 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3471,(R (R Z7825 u52 52) u99 99),Z3471,Z3471⟩,Z4869⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5038 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1232 u87 87),(R (R Z5856 u63 63) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u57 Z2518 57),Z7095,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3990⟩,⟨⟨Z545,(R (R Z5332 u93 93) u109 109),Z545,Z545⟩,⟨(R u23 Z1558 23),(R Z6396 u52 52),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2826,Z7308,Z2826,Z2826⟩,Z4364⟩,⟨⟨Z754,Z5494,Z754,Z754⟩,⟨Z1833,Z6750,Z1833,Z1833⟩,⟨(R u126 Z3199 126),(R Z7627 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4744⟩,⟨⟨(R Z969 u87 87),Z5635,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2198,(R Z6880 u108 108),Z2198,Z2198⟩,Z3591,Z4889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4900 u63 63) u117 117) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5642 u63 63) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2214,Z6892,Z2214,Z2214⟩,Z3617⟩,⟨⟨(R u71 Z326 71),(R Z5047 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2542 121),Z7107,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4004⟩,⟨⟨Z551,Z5345,Z551,Z551⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6420,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7328 u108 108),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4394 u93 93)⟩,⟨⟨Z777,(R (R Z5502 u63 63) u127 127),Z777,Z777⟩,⟨Z1857,(R Z6757 u99 99),Z1857,Z1857⟩,⟨(R u126 Z3301 126),(R Z7636 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z4946,Z35,Z35⟩,⟨(R (R Z1074 u93 93) u117 117),Z5696,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2262,Z6934,Z2262,Z2262⟩,Z3703⟩,⟨⟨(R u1 Z389 1),Z5217,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1326 92),Z6008,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2611 u122 122),(R (R Z7168 u52 52) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1652,Z6504,Z1652,Z1652⟩,⟨Z2924,(R Z7419 u108 108),Z2924,Z2924⟩,Z4506⟩,⟨⟨Z811,(R Z5553 u93 93),Z811,Z811⟩,⟨(R u102 Z1969 102),Z6790,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3341,(R (R Z7728 u52 52) u108 108),Z3341,Z3341⟩,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4971 u93 93) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5810 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z2449 u109 109),(R Z6988 u108 108),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3803⟩,⟨⟨Z446,(R (R Z5257 u63 63) u127 127),Z446,Z446⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6180,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2697,(R Z7225 u52 52),Z2697,Z2697⟩,(R Z4224 u109 109)⟩,⟨⟨(R u46 Z659 46),(R Z5435 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6620,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u121 Z2961 121),Z7503,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4654⟩,⟨⟨Z883,(R (R Z5577 u93 93) u117 117),Z883,Z883⟩,⟨(R u102 Z2058 102),Z6834,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3427,(R Z7798 u99 99),Z3427,Z3427⟩,(R Z4834 u117 117)⟩⟩,⟨⟨⟨Z247,Z4993,Z247,Z247⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5838,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2490,Z7054,Z2490,Z2490⟩,Z3863⟩,⟨⟨Z503,(R Z5303 u117 117),Z503,Z503⟩,⟨(R (R Z1470 u30 30) u61 61),Z6292,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2735,(R Z7283 u108 108),Z2735,Z2735⟩,(R Z4300 u117 117)⟩,⟨⟨(R Z704 u110 110),(R Z5481 u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1790 u3 3) u39 39),Z6733,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R Z3069 u127 127),(R Z7601 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4722⟩,⟨⟨Z909,Z5623,Z909,Z909⟩,⟨(R u121 Z2123 121),(R Z6863 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3505,(R (R Z7832 u52 52) u99 99),Z3505,Z3505⟩,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4922,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6905,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3633⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1270 121),(R (R Z5872 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2560,Z7127,Z2560,Z2560⟩,Z4024⟩,⟨⟨Z559,(R Z5355 u109 109),Z559,Z559⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6436 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2888,(R Z7346 u99 99),Z2888,Z2888⟩,Z4422⟩,⟨⟨Z788,(R Z5509 u93 93),Z788,Z788⟩,⟨(R (R Z1869 u99 99) u108 108),Z6761,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u126 Z3306 126),(R Z7672 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4778⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4953,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5706 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u46 Z2304 46),Z6950,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3750⟩,⟨⟨(R u1 Z405 1),(R Z5229 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1355,(R Z6024 u52 52),Z1355,Z1355⟩,⟨(R Z2634 u52 52),Z7190,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4092 u109 109)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5407 u63 63) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u1 Z1666 1),(R Z6520 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R Z7440 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4590 u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R Z5560 u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6802 u108 108),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3355,(R Z7777 u99 99),Z3355,Z3355⟩,Z4804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4975 u93 93) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R Z5817 u109 109),Z1126,Z1126⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z7020 u52 52) u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3828⟩,⟨⟨Z472,Z5283,Z472,Z472⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6200,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u84 Z2701 84),(R Z7244 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4240 u117 117)⟩,⟨⟨Z680,(R Z5439 u117 117),Z680,Z680⟩,⟨(R u102 Z1750 102),Z6680,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z3018,(R Z7515 u99 99),Z3018,Z3018⟩,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z2071 102),Z6848,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3437,(R Z7808 u108 108),Z3437,Z3437⟩,Z4840⟩⟩,⟨⟨⟨Z287,Z5024,Z287,Z287⟩,⟨Z1197,(R Z5848 u117 117),Z1197,Z1197⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7061 u99 99),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3875⟩,⟨⟨Z529,Z5314,Z529,Z529⟩,⟨(R u126 Z1544 126),Z6308,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2809 126),(R Z7292 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4322⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1820,(R Z6741 u99 99),Z1820,Z1820⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7608 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4734⟩,⟨⟨(R u23 Z928 23),(R Z5627 u109 109),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z6867 u52 52) u99 99),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3564,(R (R Z7844 u52 52) u108 108),Z3564,Z3564⟩,(R Z4880 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4935,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),Z5674,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2248,Z6914,Z2248,Z2248⟩,Z3642⟩,⟨⟨(R u71 Z364 71),Z5199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,Z5972,Z1288,Z1288⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7145 u99 99),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4036 u117 117)⟩,⟨⟨(R Z570 u28 28),(R Z5382 u109 109),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 Z1638 92),Z6452,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2910,(R Z7370 u99 99),Z2910,Z2910⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z800,(R (R Z5517 u93 93) u117 117),Z800,Z800⟩,⟨(R u102 Z1951 102),Z6774,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3319,(R Z7708 u108 108),Z3319,Z3319⟩,Z4784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4960,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1103,Z1103⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6967 u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3763⟩,⟨⟨(R u65 Z422 65),Z5238,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z6056,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2661,Z7199,Z2661,Z2661⟩,Z4116⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5417 u63 63) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),Z6572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7470 u99 99) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4614⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2013 71),Z6813,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3375,(R Z7781 u99 99),Z3375,Z3375⟩,Z4808⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4983 u109 109),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2463,Z7038,Z2463,Z2463⟩,Z3833⟩,⟨⟨(R u106 Z479 106),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6240,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2706,(R Z7263 u52 52),Z2706,Z2706⟩,(R Z4260 u93 93)⟩,⟨⟨Z689,Z5447,Z689,Z689⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6716,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u57 Z3032 57),(R (R Z7550 u52 52) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4686⟩,⟨⟨(R u84 Z901 84),(R Z5594 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2081,Z6853,Z2081,Z2081⟩,⟨Z3446,(R (R Z7821 u52 52) u99 99),Z3446,Z3446⟩,Z4847⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5034 u109 109),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1221 84),(R (R Z5852 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2509 57),(R Z7075 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3982⟩,⟨⟨Z541,Z5321,Z541,Z541⟩,⟨Z1553,Z6356,Z1553,Z1553⟩,⟨(R u126 Z2816 126),Z7298,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4344⟩,⟨⟨(R u71 Z748 71),Z5491,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R Z6746 u52 52),Z1827,Z1827⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7616 u52 52) u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,Z4738⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2189,(R Z6876 u52 52),Z2189,Z2189⟩,Z3572,Z4886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4939,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1032,Z1032⟩,⟨Z2252,Z6921,Z2252,Z2252⟩,Z3663⟩,⟨⟨(R u71 Z368 71),Z5209,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5988,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2598,(R (R Z7156 u52 52) u99 99),Z2598,Z2598⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z583,(R (R Z5389 u63 63) u127 127),Z583,Z583⟩,⟨Z1646,Z6484,Z1646,Z1646⟩,⟨Z2916,(R Z7384 u108 108),Z2916,Z2916⟩,Z4490⟩,⟨⟨Z807,(R Z5526 u93 93),Z807,Z807⟩,⟨(R u102 Z1960 102),Z6784,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3333,(R Z7715 u99 99),Z3333,Z3333⟩,Z4790⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4965 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5801 u63 63) u127 127),Z1108,Z1108⟩,⟨(R (R (R Z2425 u15 15) u39 39) u63 63),(R Z6978 u108 108),(R (R (R Z2425 u15 15) u39 39) u63 63),(R (R (R Z2425 u15 15) u39 39) u63 63)⟩,Z3778⟩,⟨⟨(R u65 Z430 65),(R (R Z5246 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z6116,Z1393,Z1393⟩,⟨(R Z2665 u99 99),(R Z7208 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4200 u93 93)⟩,⟨⟨Z653,(R Z5425 u93 93),Z653,Z653⟩,⟨Z1715,(R Z6588 u108 108),Z1715,Z1715⟩,⟨(R u121 Z2957 121),(R Z7488 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4644 u109 109)⟩,⟨⟨Z871,(R Z5572 u93 93),Z871,Z871⟩,⟨Z2030,Z6818,Z2030,Z2030⟩,⟨Z3417,(R Z7791 u108 108),Z3417,Z3417⟩,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2472,Z7044,Z2472,Z2472⟩,Z3859⟩,⟨⟨(R u106 Z485 106),(R (R Z5297 u63 63) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u92 Z1443 92),Z6260,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u84 Z2710 84),(R (R Z7274 u99 99) u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R Z4284 u109 109)⟩,⟨⟨(R Z700 u110 110),Z5474,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1767,(R Z6724 u99 99),Z1767,Z1767⟩,⟨(R u121 Z3047 121),Z7567,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4710 u117 117)⟩,⟨⟨(R u84 Z905 84),Z5619,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z2105 u42 42),Z6858,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3472,(R (R Z7827 u99 99) u108 108),Z3472,Z3472⟩,Z4870⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5040,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5857 u117 117),Z1235,Z1235⟩,⟨(R u57 Z2524 57),Z7096,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3992⟩,⟨⟨Z546,(R Z5333 u93 93),Z546,Z546⟩,⟨(R (R Z1600 u87 87) u93 93),Z6400,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u23 Z2832 23),Z7309,(R u23 Z2832 23),(R u23 Z2832 23)⟩,(R Z4374 u93 93)⟩,⟨⟨Z758,(R Z5495 u117 117),Z758,Z758⟩,⟨Z1836,Z6751,Z1836,Z1836⟩,⟨(R u126 Z3201 126),(R (R Z7628 u52 52) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4745⟩,⟨⟨(R u84 Z997 84),Z5636,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2207,(R Z6881 u52 52),Z2207,Z2207⟩,Z3613,(R Z4890 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4901,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5643 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6894 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3619⟩,⟨⟨(R u71 Z327 71),(R (R Z5050 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R (R Z5868 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2547 121),Z7109,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4014⟩,⟨⟨Z553,Z5346,Z553,Z553⟩,⟨Z1606,(R Z6424 u99 99),Z1606,Z1606⟩,⟨(R (R Z2876 u87 87) u127 127),Z7332,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4396 u93 93)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6758,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7641 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4768⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4950,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5697 u63 63) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2265 u42 42),Z6937,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3716⟩,⟨⟨(R u1 Z392 1),(R Z5218 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1328 92),Z6012,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2612 u122 122),Z7176,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z4074⟩,⟨⟨Z599,Z5397,Z599,Z599⟩,⟨Z1656,(R Z6508 u99 99),Z1656,Z1656⟩,⟨Z2925,(R Z7421 u52 52),Z2925,Z2925⟩,Z4508⟩,⟨⟨(R u1 Z814 1),(R (R Z5555 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6791 u52 52),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z3351,(R Z7729 u108 108),Z3351,Z3351⟩,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4972 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1123,Z1123⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6990 u52 52),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3805⟩,⟨⟨Z452,(R Z5277 u109 109),Z452,Z452⟩,⟨(R u92 Z1426 92),Z6184,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2698,Z7227,Z2698,Z2698⟩,Z4226⟩,⟨⟨Z663,Z5436,Z663,Z663⟩,⟨(R u102 Z1744 102),(R Z6644 u99 99),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2962 121),(R Z7505 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4660 u117 117)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z2067 102),(R Z6835 u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3428,(R (R Z7799 u99 99) u108 108),Z3428,Z3428⟩,Z4835⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5000,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1182,Z5840,Z1182,Z1182⟩,⟨Z2500,Z7056,Z2500,Z2500⟩,Z3864⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6296,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7287 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4306⟩,⟨⟨(R u71 Z733 71),(R Z5482 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6735,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z3071,(R Z7603 u52 52),Z3071,Z3071⟩,(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z910,(R (R Z5624 u63 63) u127 127),Z910,Z910⟩,⟨(R u121 Z2125 121),(R Z6864 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3530,(R Z7837 u108 108),Z3530,Z3530⟩,(R (R Z4875 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4928,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5652 u63 63) u127 127),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6906,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3635⟩,⟨⟨(R u71 Z361 71),Z5054,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z5956,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2570,(R Z7138 u99 99),Z2570,Z2570⟩,Z4026⟩,⟨⟨Z561,Z5357,Z561,Z561⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6440,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7349 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4434⟩,⟨⟨Z797,(R Z5512 u93 93),Z797,Z797⟩,⟨Z1871,(R Z6762 u52 52),Z1871,Z1871⟩,⟨(R Z3315 u127 127),(R (R Z7683 u52 52) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4957,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5707 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2310,(R Z6952 u99 99),Z2310,Z2310⟩,Z3756⟩,⟨⟨(R u65 Z415 65),(R (R Z5231 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6040,Z1358,Z1358⟩,⟨(R Z2635 u52 52),Z7191,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4096⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5411 u63 63) u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u1 Z1668 1),Z6524,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2941 57),(R Z7442 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4594⟩,⟨⟨(R u65 Z845 65),(R (R Z5561 u93 93) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6806,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z3357,(R (R Z7778 u99 99) u108 108),Z3357,Z3357⟩,(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4976 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R Z5821 u109 109),Z1127,Z1127⟩,⟨Z2454,(R Z7031 u108 108),Z2454,Z2454⟩,Z3829⟩,⟨⟨(R u106 Z473 106),(R (R Z5284 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z6228 u52 52),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u84 Z2702 84),(R Z7258 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4246⟩,⟨⟨Z681,Z5440,Z681,Z681⟩,⟨(R u102 Z1751 102),Z6708,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u57 Z3020 57),(R Z7518 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u84 Z894 84),Z5589,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z2072 102),(R Z6849 u99 99),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3441,(R Z7810 u52 52),Z3441,Z3441⟩,(R Z4841 u109 109)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5025 u117 117),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R Z2504 u110 110),(R Z7064 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3881⟩,⟨⟨Z535,Z5318,Z535,Z535⟩,⟨(R u126 Z1545 126),Z6316,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7293,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4334⟩,⟨⟨(R u71 Z742 71),Z5488,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z6743,Z1822,Z1822⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7613 u99 99),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4735⟩,⟨⟨(R u23 Z935 23),(R (R Z5628 u109 109) u117 117),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6872 u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3566,(R (R Z7849 u52 52) u108 108),Z3566,Z3566⟩,(R (R (R Z4882 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4936 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5678,Z1023,Z1023⟩,⟨Z2249,Z6917,Z2249,Z2249⟩,Z3644⟩,⟨⟨(R u71 Z365 71),Z5202,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5976,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7153 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4038⟩,⟨⟨Z573,Z5383,Z573,Z573⟩,⟨Z1640,Z6460,Z1640,Z1640⟩,⟨Z2911,(R Z7377 u99 99),Z2911,Z2911⟩,Z4478⟩,⟨⟨Z803,(R (R (R Z5520 u63 63) u93 93) u127 127),Z803,Z803⟩,⟨(R u102 Z1954 102),(R Z6775 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3321,(R Z7712 u99 99),Z3321,Z3321⟩,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4961,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,Z5796,Z1104,Z1104⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6971,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3764⟩,⟨⟨(R u65 Z424 65),Z5240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1372 92),Z6060,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2662 u99 99),(R Z7200 u52 52),(R Z2662 u99 99),(R Z2662 u99 99)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5418 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R Z6576 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2954 121),(R (R Z7472 u52 52) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5566 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z6814 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3376,(R Z7783 u108 108),Z3376,Z3376⟩,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4984,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u46 Z2465 46),Z7039,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3835⟩,⟨⟨(R u106 Z481 106),Z5292,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6244,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u84 Z2707 84),(R Z7265 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4266⟩,⟨⟨Z690,Z5448,Z690,Z690⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6717,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u57 Z3033 57),(R Z7557 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z5597 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2083,(R Z6854 u52 52),Z2083,Z2083⟩,⟨Z3469,(R (R Z7823 u99 99) u108 108),Z3469,Z3469⟩,(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1223,(R Z5853 u117 117),Z1223,Z1223⟩,⟨(R u57 Z2512 57),(R Z7078 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3984⟩,⟨⟨Z543,(R (R Z5326 u63 63) u127 127),Z543,Z543⟩,⟨Z1554,Z6360,Z1554,Z1554⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7300 u99 99),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u71 Z749 71),Z5492,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z6748,Z1829,Z1829⟩,⟨(R u126 Z3195 126),(R Z7617 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4739⟩,⟨⟨(R u84 Z952 84),Z5632,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2194,(R Z6878 u108 108),Z2194,Z2194⟩,Z3579,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4943,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1038 23),Z5691,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2259,Z6923,Z2259,Z2259⟩,Z3665⟩,⟨⟨(R u71 Z369 71),Z5213,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1315 92),Z5996,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2607 u122 122),(R Z7157 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z4056⟩,⟨⟨(R u92 Z584 92),(R Z5390 u109 109),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1649 92),(R Z6488 u52 52),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2920,(R (R Z7393 u52 52) u108 108),Z2920,Z2920⟩,Z4494⟩,⟨⟨Z808,(R (R (R Z5531 u63 63) u93 93) u127 127),Z808,Z808⟩,⟨(R u102 Z1962 102),(R Z6786 u99 99),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z3335,(R (R Z7716 u52 52) u99 99),Z3335,Z3335⟩,(R Z4791 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4966 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z5802,Z1110,Z1110⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),(R Z6980 u52 52),(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,Z3780⟩,⟨⟨(R u65 Z431 65),Z5249,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1421 92),Z6120,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2693,(R Z7211 u108 108),Z2693,Z2693⟩,Z4206⟩,⟨⟨Z654,(R (R Z5427 u93 93) u117 117),Z654,Z654⟩,⟨Z1728,Z6592,Z1728,Z1728⟩,⟨(R u121 Z2958 121),Z7489,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z873,(R (R Z5573 u93 93) u117 117),Z873,Z873⟩,⟨Z2047,Z6824,Z2047,Z2047⟩,⟨Z3422,(R (R Z7792 u52 52) u108 108),Z3422,Z3422⟩,(R (R (R Z4825 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4988,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5835 u109 109),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R Z2479 u64 64),(R Z7046 u99 99),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3860⟩,⟨⟨(R u106 Z486 106),(R Z5299 u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1458,(R Z6280 u108 108),Z1458,Z1458⟩,⟨(R u84 Z2711 84),(R Z7275 u99 99),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z4286⟩,⟨⟨(R Z701 u110 110),Z5475,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1773,Z6726,Z1773,Z1773⟩,⟨(R u121 Z3058 121),(R Z7571 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4716 u117 117)⟩,⟨⟨(R u84 Z906 84),Z5620,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6859 u108 108),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3488,(R (R (R Z7828 u52 52) u99 99) u108 108),Z3488,Z3488⟩,Z4871⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5041 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2525 57),(R Z7100 u99 99),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z3994 u93 93)⟩,⟨⟨Z547,(R Z5334 u93 93),Z547,Z547⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6404,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u23 Z2838 23),(R Z7313 u99 99),(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R Z4386 u93 93)⟩,⟨⟨Z770,Z5496,Z770,Z770⟩,⟨(R Z1839 u52 52),Z6753,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z3203 126),(R Z7629 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4746⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5637 u63 63) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2210,Z6884,Z2210,Z2210⟩,Z3614,Z4891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21574 ok21574)
