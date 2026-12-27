import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483354682) (lf 936856486444400708) (lf 90117)) (node (lf 6778429477) (lf 1026926274868150324) (lf 6778429477) (lf 6778429477)) (node (lf 119311039013063) (lf 134702523645972) (lf 119311039013063) (lf 119311039013063)) (node (lf 909391) (lf 130854232637448) (lf 909391) (lf 909391))) (node (node (lf 1663115) (lf 125355869110316) (lf 1044949476047454278) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1008906378532306998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 1130534359092019232) (lf 14027448519) (lf 14027448519)) (node (lf 141303956054201) (lf 7231799298206673846292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 15301640278) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 109957203263560) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007624) (lf 138002266783818) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293463) (lf 7231871356900223533078) (lf 3293463) (lf 3293463))) (node (node (lf 846764701413228684) (lf 864785690750517292) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6644359235) (lf 1035953265735155812) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425541) (lf 747678904554258440) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244363) (lf 101166882258980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138823) (lf 1116987274916986924) (lf 936853188446388286) (lf 1138823)) (node (lf 127005875298467) (lf 126450683002932) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 1130491477466808342) (lf 50032947060803) (lf 50032947060803)) (node (lf 3014736) (lf 127557845057544) (lf 3014736) (lf 3014736))) (node (node (lf 7527046286980775231620) (lf 12214501430) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 900822185693216826) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573325) (lf 1130496976098770982) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941693) (lf 1044925283435839508) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 774704901304713244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244527) (lf 1117004865827668044) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7305766419586253045782) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 837764094731173932) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 134701583253512) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 882787994900283400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 7969876235535350530084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 125353386082390) (lf 127556637884486) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8486340043499488362550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448843) (lf 134705744887830) (lf 5436448843) (lf 5436448843)) (node (lf 2056371) (lf 7969660049559096819724) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 112163071557696) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1035930175722438714) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933445) (lf 138001058709546) (lf 5704933445) (lf 5704933445)) (node (lf 3252619) (lf 936849887495585812) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 8412535038512355262492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583390) (lf 125351037190228) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510223393) (lf 134705745281094) (lf 6510223393) (lf 6510223393)) (node (lf 3424565) (lf 792723704705744922) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454623) (lf 94564040474668) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 16443572232) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 127554086502408) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441009) (lf 891813892429758502) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 109961632350236) (lf 7674737351848366751806) (lf 319495)) (node (lf 130304007577771) (lf 900819988146356278) (lf 130304007577771) (lf 130304007577771)) (node (lf 936861435992506508) (lf 1103472079396962336) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 136352864600136) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 105560230494272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 138001998282822) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 7969930269934786052116) (lf 3260685) (lf 3260685))) (node (node (lf 1946378253) (lf 8486421093999130017820) (lf 1946378253) (lf 1946378253)) (node (lf 141300197744801) (lf 7114276950) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214162190496) (lf 1130534363252768862) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440961) (lf 891809493980594208) (lf 3440961) (lf 3440961))) (node (node (lf 6644097059) (lf 1035922479409578028) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 1130512367516958732) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 891806189405683720) (lf 136355080077512) (lf 136355080077512)) (node (lf 3219847) (lf 891809494651682858) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 1138772) (lf 936857585956028486) (lf 155659)) (node (lf 94569074278532) (lf 1117002666804314164) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 1103489670777962516) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076833839) (lf 127556100014088) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 13422362676) (lf 1044953874765119568) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8412724203990356328502) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 138000521789476) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812229816) (lf 7969687075554907602964) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182836931262867980292) (lf 15033172058) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 1008916274136924232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 138003608961118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 882802294054748182) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 1008900880973856812) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 134700106678280) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 882786895388639240) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211601) (lf 972874287541846052) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 918836587893719098) (lf 1071961177267748926) (lf 1204363)) (node (lf 126456052375686) (lf 7114276916) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979607107) (lf 134701986791446) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385035) (lf 125356540198966) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 918836584202731578) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 138001058676774) (lf 123709085524113) (lf 123709085524113)) (node (lf 210014640652350) (lf 7674593213570546450452) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 819742003734659206) (lf 8486276978811053899804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148527) (lf 1035940071327088716) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087639) (lf 1103500669115629636) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 7969876227838769135638) (lf 3457321) (lf 3457321))) (node (node (lf 14966579355) (lf 8265006130714777223212) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 16443179016) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400238163494748198) (lf 972859988789870600) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 1044943976207532068) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 126452897726554) (lf 972891881070067792) (lf 4630683653)) (node (lf 837764100167843978) (lf 7527136373262611120182) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448781) (lf 1130494776270176282) (lf 5436448781) (lf 5436448781)) (node (lf 9224480056518695862450) (lf 792716007184711692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 123158187999296) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1035930175990972474) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704818709) (lf 1130514568553513002) (lf 5704818709) (lf 5704818709)) (node (lf 3350935) (lf 1044939577087213588) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 837755298235498524) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369022) (lf 1026943867054456916) (lf 21475369022) (lf 21475369022)) (node (lf 123710025179297) (lf 1130525565817438282) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 891813891624452122) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454609) (lf 94565114216492) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 1130484879725854732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 882795691481792520) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359091) (lf 999900283486847014) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1044949475510583358) (lf 1630343)) (node (lf 103915460059277) (lf 918834386655871030) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 134701986873376) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 972874285931233292) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 125358016593996) (lf 5570207763) (lf 5570207763)) (node (lf 12886417590) (lf 1008911876090445888) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769431) (lf 138002669371472) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 1044957169273520148) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 1008892084881096732) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 1035953265466703958) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 693631310173929480) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 882806692772347936) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 100061598367796) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1130525561656688652) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545428901930) (lf 108863462883336) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408255) (lf 891813892698193962) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 15436144742) (lf 1071965574777389126) (lf 548883)) (node (lf 1026915284114751620) (lf 6040485940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819716) (lf 1130514567077117972) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040902862) (lf 972885277557686280) (lf 16040902862) (lf 16040902862))) (node (node (lf 112710479126669) (lf 737332) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995944592) (lf 864793388674187322) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040845519) (lf 1130507971080994852) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 7969714097152671875092) (lf 2105595) (lf 2105595))) (node (node (lf 85771907383428) (lf 125359358771296) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 1035937872572366920) (lf 12953559227) (lf 12953559227)) (node (lf 745501) (lf 1130511271360757822) (lf 745501) (lf 745501)) (node (lf 3178785) (lf 999895884366594070) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 7379517379178834346028) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 134700509380616) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 972858889278226440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490133) (lf 891813892295540772) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 102263910383674) (lf 972885284000301124) (lf 1597587)) (node (lf 19864535048) (lf 1117018059967332404) (lf 19864535048) (lf 19864535048)) (node (lf 99740291233317385788735498) (lf 1103489670912180246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 6272559594774731063308) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 105565599039546) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856932) (lf 102260353433658) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322190992) (lf 1130512369261789222) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 101166882127892) (lf 17249018049) (lf 17249018049))) (node (node (lf 819742003734659206) (lf 1026906483658752028) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341791) (lf 1026932872340865100) (lf 4228341791) (lf 4228341791)) (node (lf 15034212510) (lf 138004280148036) (lf 15034212510) (lf 15034212510)) (node (lf 3260715) (lf 8191246163922941165590) (lf 3260715) (lf 3260715))) (node (node (lf 8191210140627843104918) (lf 900814489246040108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 138001863180296) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726957799) (lf 101165404733448) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359083) (lf 1071984265669754916) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 9329000538) (lf 127557845844056) (lf 13221601413)) (node (lf 102266058326154) (lf 8265006136212335362102) (lf 102266058326154) (lf 102266058326154)) (node (lf 114912724082829) (lf 1130507970409906202) (lf 114912724082829) (lf 114912724082829)) (node (lf 991351) (lf 7969687071156861091852) (lf 991351) (lf 991351))) (node (node (lf 5435957257) (lf 136352327729216) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 900825485704495168) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 1130534359763107882) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 8191237155624174780436) (lf 3178761) (lf 3178761))) (node (node (lf 837756402579759242) (lf 864776896402423836) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691421881) (lf 1035953265466703956) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441489) (lf 1130525566220091472) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473723) (lf 1044949473094664218) (lf 3473723) (lf 3473723))) (node (node (lf 8265006124671624773776) (lf 1035922479141011500) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113812943986883) (lf 1130493675819008012) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870067985174806694) (lf 127554354970632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 7969876236634862157862) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1138699) (lf 11543150636) (lf 1044943978355015748) (lf 1138699)) (node (lf 130304007577741) (lf 1026920777310175286) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1130507970812559392) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 909828289194442764) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 737364) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 1116998268757950528) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 16443572400) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 1044923084546768918) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 1116978477548601372) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 1026943867054456922) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007363) (lf 882782497342062600) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 7305766425083811184672) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 1116992771199516724) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1130488178797658132) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 104465953177608) (lf 15906480301) (lf 15906480301)) (node (lf 3539327) (lf 108864000622662) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 85771235835932) (lf 1071975470382039128) (lf 1138821)) (node (lf 3691307043) (lf 7114227764) (lf 3691307043) (lf 3691307043)) (node (lf 1044953874766045380) (lf 134705744871444) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040902862) (lf 127556636950536) (lf 16040902862) (lf 16040902862))) (node (node (lf 6346382602072256233604) (lf 16643981364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12886352016) (lf 8412580091001303466042) (lf 12886352016) (lf 12886352016)) (node (lf 6510223437) (lf 1130514568150859812) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 7305649324896429572116) (lf 2105581) (lf 2105581))) (node (node (lf 10470203524) (lf 15301689444) (lf 10470203524) (lf 10470203524)) (node (lf 12953559197) (lf 1008918473160163404) (lf 12953559197) (lf 12953559197)) (node (lf 696397) (lf 1130522266477199422) (lf 696397) (lf 696397)) (node (lf 3326241) (lf 936849887629803542) (lf 3326241) (lf 3326241))) (node (node (lf 6375596055) (lf 8264961094718503436332) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 134701180551176) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074085041038983332) (lf 693636807732150280) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277145) (lf 127555698196516) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 123154362794068) (lf 909835988728627270) (lf 872488965)) (node (lf 58827026571307) (lf 837769591886659638) (lf 58827026571307) (lf 58827026571307)) (node (lf 112163810721930) (lf 1130514567211335702) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 12482986042) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 102260621885498) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 134705745018918) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 127555161194516) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 7379517370382741323804) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 125351037157460) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338137) (lf 1103500669249847366) (lf 6510338137) (lf 6510338137)) (node (lf 3457325) (lf 1044957169407737878) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820304) (lf 918828887621337132) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 138002668584968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 882793492458504200) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539307) (lf 972874287676063782) (lf 3539307) (lf 3539307)))) (node (node (node (lf 882795696851353733) (lf 1117018060974129252) (lf 7305793463174249873470) (lf 882795696851353733)) (node (lf 164929764409356) (lf 9150449851752004452406) (lf 164929764409356) (lf 164929764409356)) (node (lf 114912724033677) (lf 1130517866014703642) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 7969714092754625363980) (lf 974951) (lf 974951))) (node (node (lf 14026940557) (lf 13422510152) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 105558888316992) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 138001461411902) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 8191246162823429537812) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 918820091528314908) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 136347495776340) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564909264) (lf 134705745428568) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309887) (lf 7305658338692754096160) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 94565114265644) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 138000521592844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 972868784883023880) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473785) (lf 1044943976341749798) (lf 3473785) (lf 3473785)))) (node (node (node (lf 614411) (lf 112161729380396) (lf 8191327254005001420868) (lf 614411)) (node (lf 8707709976289488486564) (lf 1008906378532274230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1130514567882424352) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456473) (lf 1071957875780075532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 868436) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 918844280784126024) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354476007624) (lf 138001461477438) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 7674584207470803320854) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638221) (lf 1116978477548650524) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 1117018059967332442) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 675621309442588680) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342663) (lf 1044943975939096608) (lf 3342663) (lf 3342663))) (node (node (lf 3557072931) (lf 1116994970222805044) (lf 3557072931) (lf 3557072931)) (node (lf 12101460473106039078920) (lf 1130494775867523092) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 909419) (lf 114361557975048) (lf 909419) (lf 909419)) (node (lf 10470088732) (lf 15570763952) (lf 10470088732) (lf 10470088732)))))) (node (node (node (node (node (lf 155653) (lf 12886007872) (lf 972885283463430212) (lf 155653)) (node (lf 55528894341157) (lf 105560230330420) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 138001058529300) (lf 128107132035271) (lf 128107132035271)) (node (lf 909359) (lf 882809985133166600) (lf 909359) (lf 909359))) (node (node (lf 1155085) (lf 126455380754476) (lf 1044953874094030918) (lf 1155085)) (node (lf 3154468903) (lf 1035927976699183158) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1130494776941264932) (lf 14966989007) (lf 14966989007)) (node (lf 136904835801273) (lf 7305586274501646270484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 15435874390) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1008916274136907848) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087627) (lf 134704134553680) (lf 6376087627) (lf 6376087627)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231))) (node (node (lf 846763051944411276) (lf 94563637559340) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 1117019159479009382) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 96766955520008) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260747) (lf 882802294994272292) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 9060401204) (lf 972881985465417790) (lf 1204359)) (node (lf 100066766635142) (lf 7114244148) (lf 100066766635142) (lf 100066766635142)) (node (lf 58829040083011) (lf 1130493676490096662) (lf 58829040083011) (lf 58829040083011)) (node (lf 974947) (lf 127558247759880) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 12214517814) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 900822185827434554) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 134701986922534) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058959936815292) (lf 792724803814735892) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10256777044239291965446) (lf 774704903452196892) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592315) (lf 1035940071327055948) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 1130512371275055172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 7969849206241004863510) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 837764095804915756) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 138000118136840) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427854647335) (lf 891795194289242120) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 1044942876695887908) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 126450683002891) (lf 1071965575314260038) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 837769593363054646) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1130534358420930582) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 12885590080) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 102261695660090) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385285) (lf 1130507971483648042) (lf 5973385285) (lf 5973385285)) (node (lf 3260675) (lf 999900282278887444) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 8486322014807327686684) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 126450683035732) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332287299617) (lf 138004280164422) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717))) (node (node (lf 106113677893777) (lf 1008900880974118956) (lf 106113677893777) (lf 106113677893777)) (node (lf 56629748359235) (lf 16846225416) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 96768029392904) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457393) (lf 909828290939273254) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 10469670940) (lf 7969885257028256448574) (lf 581639)) (node (lf 103915460059301) (lf 9150485880549023481910) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963875027697804) (lf 1130493677161185312) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986667575) (lf 101166882062348) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 13690896460) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1116998268757901376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 134703731834954) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 1044949472692011028) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 918820093004709916) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 136347495645270) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 138004683096174) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 972874287273410592) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 1116987273641803820) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1130514566540247052) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 972870983906312200) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 972874287944499242) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 1106006) (lf 972886382975057990) (lf 286731)) (node (lf 125355869642914) (lf 112156226453556) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 1130511268542185492) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960527) (lf 891820483057057800) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000834017446539126980612) (lf 13690830900) (lf 1044957173300052048) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1116992771199942710) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 134702523777060) (lf 16040714443) (lf 16040714443)) (node (lf 9187586568371679461560) (lf 1044919785877618708) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10182981046450943836164) (lf 15301640282) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 109958277021768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794715) (lf 16443572408) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 891809493309505558) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 1116987273641361452) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 137998641561608) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 891794094777597960) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244369) (lf 127555161325604) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 102263910203450) (lf 891820490707484740) (lf 1335435)) (node (lf 1035927981061849222) (lf 136347495645236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 138000521674774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 5903624713299868942348) (lf 2023669) (lf 2023669))) (node (node (lf 385031) (lf 126456051843126) (lf 385031) (lf 385031)) (node (lf 12550824099) (lf 918836584605384762) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 1130507971215212582) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 210014640521278) (lf 7969741118750436147220) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86871553228934) (lf 774704904928591900) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576148511) (lf 112157300310092) (lf 34638576148511) (lf 34638576148511)) (node (lf 6376054863) (lf 1130522266879852612) (lf 6376054863) (lf 6376054863)) (node (lf 3162411) (lf 1044942875756363798) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 8412580083304722071596) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 16845832200) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777123) (lf 999881586956746760) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539301) (lf 1044946175230820388) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 126453166162010) (lf 127557308973136) (lf 4630814725)) (node (lf 94569476931722) (lf 864791189650931766) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167947789) (lf 1130496975293464602) (lf 5167947789) (lf 5167947789)) (node (lf 2040053) (lf 1044917586317459468) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 125357211287616) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 900825484228100160) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544182333624451366932) (lf 1130517867088445482) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023))) (node (node (lf 102814874558611) (lf 837755298369716252) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1035951066443415636) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490641) (lf 138004280197194) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 936849887898239002) (lf 3359035) (lf 3359035))) (node (node (lf 864779649745649808) (lf 1116987273641623596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217785703672605851654) (lf 1130485979237498892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 891802890870751240) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424627) (lf 127555698212902) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4899020805) (lf 126454307012636) (lf 8191327250706466537534) (lf 4899020805)) (node (lf 103915728511141) (lf 100061330178102) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 138000521756704) (lf 5436465227) (lf 5436465227)) (node (lf 136356019617974) (lf 127555161128972) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1812127763) (lf 126457528238156) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1026926274868363328) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 134704671359064) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 7305604289999667413014) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 1026906483659014172) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 125351439925334) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 720652908340805640) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 891813892027105312) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 1008906378532012084) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1130534357749841932) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630361895557480490) (lf 114361021104136) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 127555698245674) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 1106026) (lf 972891880533196880) (lf 548899)) (node (lf 125355869642884) (lf 123151745450036) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044949476249747652) (lf 1103500665894404116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958118) (lf 127556502716424) (lf 1958118) (lf 1958118))) (node (node (lf 112710479093893) (lf 15301640244) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886352044) (lf 864793388808405050) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125297862) (lf 1130511269615927332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056429) (lf 1044923084412551188) (lf 2056429) (lf 2056429))) (node (node (lf 10470203538) (lf 15033253984) (lf 10470203538) (lf 10470203538)) (node (lf 12685107373) (lf 1117002666804592712) (lf 12685107373) (lf 12685107373)) (node (lf 794709) (lf 1130512370872401982) (lf 794709) (lf 794709)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 819749695819005996) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 137999044263944) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 999880487445102600) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359063) (lf 936849888569327652) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 1117002667811340360) (lf 999906881764573252) (lf 1597603)) (node (lf 19864518664) (lf 136347495776308) (lf 19864518664) (lf 19864518664)) (node (lf 927853687049044106) (lf 1130511268676403222) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 792714907673067532) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 112162668904506) (lf 1187979) (lf 1187979)) (node (lf 169328347856916) (lf 102260621869114) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322158224) (lf 1130514568285077542) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 891809493175287828) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 1035913683047710748) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 1035940071595622476) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269275294) (lf 1130534361507938372) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 1044943975268007958) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 900814489514475564) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 134703462531080) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777095) (lf 891797393312530440) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391851) (lf 828755801064947750) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 1035951068658057312) (lf 1071975470918910040) (lf 11074183301)) (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130511268944838682) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 112163608428616) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 9150485886046581620800) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 16443179184) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 1044942875622146068) (lf 3211529) (lf 3211529))) (node (node (lf 837755303000948874) (lf 9150449837458353291292) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691421873) (lf 125351439925332) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709622460577) (lf 138004280246352) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 7305649331493499338784) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453079184) (lf 1008900880974168108) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007083520195) (lf 1130494775330652172) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835916005) (lf 101166210138120) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408249) (lf 8191237165519779430438) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106507) (lf 102266124582956) (lf 1044946177378304068) (lf 106507)) (node (lf 103915460010125) (lf 1035927976699134006) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1130511269347491872) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 936849886958714892) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 15033172052) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1008911876761583680) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565960) (lf 16846225584) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178773) (lf 792723704437309462) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186381) (lf 85767947468828) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595480224) (lf 123152416637018) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 891789696731021320) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7305793446681575456800) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 102260219002932) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1103469879568367636) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307430383788) (lf 107764488110088) (lf 130307430383788) (lf 130307430383788)) (node (lf 1105931) (lf 114361558761552) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 130857454403694) (lf 1204357)) (node (lf 3691372583) (lf 136347495596084) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 138004279754772) (lf 1663051) (lf 1663051)) (node (lf 24696963152) (lf 127556905418760) (lf 24696963152) (lf 24696963152))) (node (node (lf 7526974222789667537028) (lf 102266795671606) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 8486367067296275890234) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 1130525563267301412) (lf 6510223433) (lf 6510223433)) (node (lf 2105533) (lf 7674584206371291693076) (lf 2105533) (lf 2105533))) (node (node (lf 1237015) (lf 15435907174) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 1026932871938080844) (lf 12684992669) (lf 12684992669)) (node (lf 696349) (lf 1130525565012131902) (lf 696349) (lf 696349)) (node (lf 3162407) (lf 972878684648833046) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 8412535047308448284716) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 137999715434504) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 720658405899026440) (lf 1892455) (lf 1892455)) (node (lf 3178845) (lf 7231979450987862016036) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1409359877) (lf 7114227723) (lf 936857586492899398) (lf 1409359877)) (node (lf 58827831877675) (lf 837769592020877366) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 1130517865746268182) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 123157785346106) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 1008908577555529786) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 1130534359494672422) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 855785094202769428) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 7527091322972686172188) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 7114244180) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 1130522267014070342) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7231844337501482516506) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516225552) (lf 918828888023990316) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026930679425286276) (lf 134704670638088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 891800691847462920) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 127555161341990) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 7969876249829001691198) (lf 1105927)) (node (lf 164929764360204) (lf 7527172402059630149686) (lf 164929764360204) (lf 164929764360204)) (node (lf 130306155323533) (lf 1130525562596212762) (lf 130306155323533) (lf 130306155323533)) (node (lf 974935) (lf 1044925282898968588) (lf 974935) (lf 974935))) (node (node (lf 11879587985) (lf 123158724870216) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 105559156752448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 134703329181764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 1044943975133790228) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 918820091930968092) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744825) (lf 123151745499222) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013431976446263456) (lf 1130534362850115672) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 7305676353091263610912) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 1116987273641672748) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 138001058463756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093924) (lf 96768432095240) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506553) (lf 7969930279830390702118) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155211) (lf 11543412780) (lf 1044953873959813188) (lf 1155211)) (node (lf 8707655931444491223180) (lf 1026920777310191670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 1130517866417356832) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 6051207677487115059220) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 16643981396) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 8265060189303468556360) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15034163400) (lf 134703329247300) (lf 15034163400) (lf 15034163400)) (node (lf 3211543) (lf 1044925283570057238) (lf 3211543) (lf 3211543))) (node (node (lf 103914386137229) (lf 8486529180390187106332) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 126450951569498) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 693635708220506120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 1044953871543894048) (lf 3457353) (lf 3457353))) (node (node (lf 6778298403) (lf 105558753935412) (lf 6778298403) (lf 6778298403)) (node (lf 114912455614661) (lf 1130496974890811412) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960527) (lf 118759604551688) (lf 7449960527) (lf 7449960527)) (node (lf 10470121500) (lf 130854233178222) (lf 10470121500) (lf 10470121500)))))) (node (node (node (node (node (lf 548869) (lf 13422878792) (lf 999906881227702340) (lf 548869)) (node (lf 125905692565667) (lf 1116998268757737524) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906183) (lf 1103486372243030036) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960551) (lf 891817184522125320) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217805837) (lf 11543593004) (lf 1044949476315889738) (lf 42334217805837)) (node (lf 4228243499) (lf 100062672404534) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 1130496975964553252) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360920) (lf 7674521155976508391444) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220629) (lf 868438) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 109958277005384) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087579) (lf 138002669437008) (lf 6376087579) (lf 6376087579)) (node (lf 3162395) (lf 7674593214670058078230) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413179532) (lf 94563771777068) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 134699569741832) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681061) (lf 101165002031112) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342667) (lf 891809494249029668) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 864791188308672523) (lf 999903583229689918) (lf 1335431)) (node (lf 126455045701766) (lf 136347495612468) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979623499) (lf 1130494776001740822) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 130857453862920) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 12214550582) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 900822186095870010) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 138000521805862) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449862207) (lf 828753600833699860) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517546408279781031942) (lf 774704903854850076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 1008918473160212556) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338139) (lf 1103496271069052996) (lf 6510338139) (lf 6510338139)) (node (lf 3408169) (lf 8191210135125922136086) (lf 3408169) (lf 3408169))) (node (node (lf 10671579287) (lf 864785692092792876) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 16443113480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 909809593067159560) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 7674737337554715590692) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 136348502523990) (lf 936859785516154954) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 9150422830154240180278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1130491477735243802) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 1044916486805815308) (lf 1859763) (lf 1859763))) (node (node (lf 927828394321723526) (lf 12885606464) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107957927) (lf 1116994970223067194) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385237) (lf 1130511270018580522) (lf 5973385237) (lf 5973385237)) (node (lf 3293443) (lf 127555698065428) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 819740901202378780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 7114276948) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738332016672) (lf 1130534361642156102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522869) (lf 101166882177050) (lf 3522869) (lf 3522869))) (node (node (lf 123705863938193) (lf 1026915279752036396) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834058006599) (lf 138004682096648) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 101166075904008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 936849888703545382) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 10469687324) (lf 8191246185913173721150) (lf 1237127)) (node (lf 95119232770189) (lf 918834385179476022) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1130494776672829472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 882802293383659532) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 13690912844) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 105559156768832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 138002266718282) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 8781587009179482718228) (lf 3326221) (lf 3326221))) (node (node (lf 2214830101) (lf 85767679016988) (lf 2214830101) (lf 2214830101)) (node (lf 106115557171361) (lf 1026943867054456918) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040483) (lf 666609712007053320) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 127555161292832) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 100061195714612) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1130517865075179532) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 12349472776) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 127555161374762) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548875) (lf 1106010) (lf 999907980739330118) (lf 548875)) (node (lf 1026915284114751620) (lf 1117004865827602484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 1103490770289606676) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960495) (lf 909834881834975240) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017453136398098442) (lf 688180) (lf 1044957173836922968) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 7379562422871689527354) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 138001058660388) (lf 14966972615) (lf 14966972615)) (node (lf 9445854496202495295672) (lf 828750302298767380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10182981059645083369476) (lf 868442) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224218816401005428890) (lf 1117002666804428872) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 745557) (lf 16846225592) (lf 745557) (lf 745557)) (node (lf 3293467) (lf 936845489583292438) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 6863008545114027376684) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 134700240912392) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 909808493555515400) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 855785095276511268) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 102263910252602) (lf 909834889216999492) (lf 1597579)) (node (lf 2617548809) (lf 123152416636980) (lf 2617548809) (lf 2617548809)) (node (lf 99740291179273090748661770) (lf 138001058545686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 6051198665889813790732) (lf 2056437) (lf 2056437))) (node (node (lf 647199) (lf 12214681654) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 8486421110491804434490) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 1130511269750145062) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 210014103650366) (lf 8191102047635353419796) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 100065692762246) (lf 9150359765465805717532) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228341815) (lf 1117004865827717196) (lf 4228341815) (lf 4228341815)) (node (lf 15034212558) (lf 1130525565414785092) (lf 15034212558) (lf 15034212558)) (node (lf 3195179) (lf 7674737329858134196246) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 864785693569187884) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 134702925594632) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643271) (lf 127553415331848) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 7969930278730879074340) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 7114276871) (lf 1071971072872398928) (lf 10000375941)) (node (lf 102266125508746) (lf 864791189785149494) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912724082885) (lf 138000521707546) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 7231817308207136849932) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 126456722931776) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 900825484362317888) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 1130525563669954602) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 837755298638151708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 123152416637012) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 1130534361910591562) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 127555698114586) (lf 3391803) (lf 3391803))) (node (node (lf 1008894837821505680) (lf 94564040491052) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 1130488178260787212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 936838887815544840) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506547) (lf 1071957877524906022) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4899086345) (lf 10469851164) (lf 7674737355146901635140) (lf 4899086345)) (node (lf 97318390243469) (lf 100061598613558) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 134702523744288) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 882806691430170636) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 13691076684) (lf 3422740499) (lf 3422740499)) (node (lf 16644513974) (lf 1035933474257322048) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332425) (lf 134705074012254) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 792721505414021142) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638235) (lf 1035913683047972892) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695649) (lf 126450951569494) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789635) (lf 96766418583560) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 936849888300892192) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 1026920777309929524) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1103464382010146836) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676941) (lf 118759067680776) (lf 15906676941) (lf 15906676941)) (node (lf 3473791) (lf 104465954111550) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 868363) (lf 999917876343980120) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 125351037141044) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 1103503964429336596) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958094) (lf 936857579513495560) (lf 1958094) (lf 1958094))) (node (node (lf 112711552835717) (lf 15435874356) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879678096) (lf 864793389076840506) (lf 11879678096) (lf 11879678096)) (node (lf 1712209) (lf 1103490771363348516) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 792723704303091732) (lf 2056381) (lf 2056381))) (node (node (lf 10000416900) (lf 136354475212896) (lf 10000416900) (lf 10000416900)) (node (lf 12685107357) (lf 112155958083660) (lf 12685107357) (lf 12685107357)) (node (lf 794701) (lf 1130514569895690302) (lf 794701) (lf 794701)) (node (lf 3244321) (lf 882806692101259286) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 819749695953223724) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 134700912082952) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 127553281097736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424599) (lf 972878685588357156) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 112159246434380) (lf 127556503666756) (lf 7158066364012550996100)) (node (lf 1400875) (lf 7379535399074901999670) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1103490770423824406) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 828743704692031500) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 12482936890) (lf 1187975) (lf 1187975)) (node (lf 1387137825643986964) (lf 1008908577555513402) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229187940496) (lf 1130517866820010022) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303889002688) (lf 936845489449074708) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 32437539397651) (lf 1116978477548339228) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405495) (lf 1117004865827848268) (lf 106115691405495) (lf 106115691405495)) (node (lf 14966964382) (lf 1130514570432561222) (lf 14966964382) (lf 14966964382)) (node (lf 3391789) (lf 7969930271034297679894) (lf 3391789) (lf 3391789))) (node (node (lf 10625612834976808796176) (lf 900814490588217388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026932878649893058) (lf 138001997414408) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407277777063) (lf 127553683800072) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441003) (lf 101166882275366) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 123154362876000) (lf 1071978769453793374) (lf 13221666949)) (node (lf 24741897609229) (lf 8486367065097252634678) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1130512368456482842) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147479) (lf 7231844329804901122060) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 13422461000) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 918839882737614912) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 16845832368) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 7674737328758622568468) (lf 3227913) (lf 3227913))) (node (node (lf 837756402512576650) (lf 900805693421453340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691421857) (lf 1117018059967332436) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345441441) (lf 1130534362313244752) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244351) (lf 1044925284241145888) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453062800) (lf 1026915279752085548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127007486189767) (lf 1130496974353940492) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 882796790993436680) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424633) (lf 7674737338654227218470) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221195) (lf 105564659515436) (lf 7969930296323065118788) (lf 221195)) (node (lf 130303739076749) (lf 100062672355382) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1103490771094913056) (lf 6375989323) (lf 6375989323)) (node (lf 25233924184) (lf 972878683977744396) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013707411) (lf 15301640276) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1035933474525855808) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481672) (lf 134706147754094) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195157) (lf 828752501456273430) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 1035913683047989276) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602263833815416992) (lf 1117015860944044122) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876069) (lf 972854491231649800) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 1044942876427452448) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 1008908577555300404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1130491477332590612) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 108863999754248) (lf 1957999) (lf 1957999)) (node (lf 112159246352395) (lf 118759605272664) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1335429) (lf 864785695783780396) (lf 882809992917844030) (lf 1335429)) (node (lf 6912663591) (lf 6040502324) (lf 6912663591) (lf 6912663591)) (node (lf 50033081294923) (lf 1130534358286712852) (lf 50033081294923) (lf 50033081294923)) (node (lf 3014766) (lf 972891874627551240) (lf 3014766) (lf 3014766))) (node (node (lf 7527046280383705464964) (lf 105565330604086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 864793390150582330) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 134705745002532) (lf 5436416017) (lf 5436416017)) (node (lf 2007277) (lf 7969732111551181389844) (lf 2007277) (lf 2007277))) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 1035940071327039564) (lf 1564735) (lf 1564735)) (node (lf 630813) (lf 134705745215550) (lf 630813) (lf 630813)) (node (lf 3211559) (lf 127555698081814) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 7084387488397454164012) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 134701314785288) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365639) (lf 96767089754120) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 7305766427282834440228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 9060434006) (lf 972886383511928902) (lf 2483101701)) (node (lf 58827831894059) (lf 837769592289312822) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 1103500666028621846) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 7453151215494289850380) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 12483117114) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1008908577555562554) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 134701986955306) (lf 5839151123) (lf 5839151123)) (node (lf 3219847) (lf 882806691967041556) (lf 3219847) (lf 3219847))) (node (node (lf 50031738707987) (lf 819740899725983772) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299327646) (lf 136347495612500) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690018337) (lf 1103503967784779846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 7305631313796454940698) (lf 3375413) (lf 3375413))) (node (node (lf 106113677910173) (lf 918828889097732140) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878448541828) (lf 138003205521416) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 936836688792256520) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375473) (lf 855785095410728998) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 100066027552796) (lf 8191237178713918963774) (lf 73735)) (node (lf 97318390292645) (lf 900819986669961270) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 138004279803930) (lf 130305886822541) (lf 130305886822541)) (node (lf 974903) (lf 828753600296828940) (lf 974903) (lf 974903))) (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 1008911876090396736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 138001864065092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 7674755343157132083220) (lf 3195149) (lf 3195149))) (node (node (lf 2214830107) (lf 8265060165114212745244) (lf 2214830107) (lf 2214830107)) (node (lf 106115691323553) (lf 125351037190230) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564909216) (lf 134705745477726) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375425) (lf 101166882226208) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 1008900881645305900) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 1130507969470382092) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108541542600) (lf 101166478606344) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539321) (lf 1071984265803972646) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1269899) (lf 11543429164) (lf 1044957172494745668) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1035927976699150390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1130525562998865952) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185305) (lf 792716007721582612) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161207443) (lf 737366) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 918844282260521032) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644833497) (lf 134703463465030) (lf 16644833497) (lf 16644833497)) (node (lf 3227927) (lf 792724803948953622) (lf 3227927) (lf 3227927))) (node (node (lf 720662262378037388) (lf 1035913683316555804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 136347495776346) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 720657306387382280) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 828753601907441700) (lf 3162443) (lf 3162443))) (node (node (lf 3557138469) (lf 105559156588596) (lf 3557138469) (lf 3557138469)) (node (lf 119310502125765) (lf 134701986775060) (lf 119310502125765) (lf 119310502125765)) (node (lf 909415) (lf 122058139484168) (lf 909415) (lf 909415)) (node (lf 11543830572) (lf 127556100948030) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 155655) (lf 1106004) (lf 127556503601220) (lf 155655)) (node (lf 125905692565637) (lf 109957203165236) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013061) (lf 1130507970007253012) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076833871) (lf 972881979022753800) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 80999653353768227677749252) (lf 12214255668) (lf 8191327260602071187536) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1116992771199811638) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 134701986906148) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360888) (lf 7231817312605183361044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801187861) (lf 16643981398) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 109957203279944) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107521051) (lf 134704671424600) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 101166882144278) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 94564040212524) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 137998104625160) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 855765297221763080) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 936845490522816548) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 1008906381149601846) (lf 127556101013566) (lf 1597575)) (node (lf 1035927981061849222) (lf 123151745499188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1130496975025029142) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 123157516910646) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 8486403096093294919738) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 134702523793446) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640652382) (lf 7305658332095684329492) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 100615985488019) (lf 8412490002516081475612) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 1026932871938129996) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1130517868833275972) (lf 6510338135) (lf 6510338135)) (node (lf 3424553) (lf 7674728322658879438870) (lf 3424553) (lf 3424553))) (node (node (lf 12819095707) (lf 864785692495446060) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 16845766664) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13208400242012121219110) (lf 936831191234035720) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 7969885242734605287460) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 123154362794074) (lf 127556906319946) (lf 2483200005)) (node (lf 102815948431523) (lf 7379562420672666271798) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1130493676758532122) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 8781316788803793485836) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 12885639232) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1008908578226700346) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 1130512369530224682) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769747) (lf 7527109337371195686940) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 136347495645268) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 1130517869235929162) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 882806692369694746) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454621) (lf 1035922479140995116) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 1103463281961631756) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 855774093314916360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539313) (lf 972878685722574886) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 10469720092) (lf 1044943977952362558) (lf 1368199)) (node (lf 130303739125925) (lf 918834385313693750) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027648652) (lf 1130496975696117792) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130743) (lf 891809492638416908) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 13690945612) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 1008911876090413120) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348809) (lf 134704134488144) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 1044953870738587668) (lf 3162383) (lf 3162383))) (node (node (lf 1946329101) (lf 85767947452444) (lf 1946329101) (lf 1946329101)) (node (lf 106115557105825) (lf 1035951066443415638) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 675616911396012040) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 855785095008075808) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 100061329932340) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1103500665357533196) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 107763951239176) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 882806693443436586) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 15033491552) (lf 127556637818950) (lf 286739)) (node (lf 125355399856260) (lf 5772050484) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443769540) (lf 1130512368053829652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927759) (lf 936856480001851400) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 704564) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 7527136375461634375738) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 1103486373316771876) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 7231844334202947633172) (lf 2056379) (lf 2056379))) (node (node (lf 85771907383428) (lf 16643981402) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 109958277054536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 745549) (lf 138004682702958) (lf 745549) (lf 745549)) (node (lf 3326235) (lf 972874286602321942) (lf 3326235) (lf 3326235))) (node (node (lf 6375612447) (lf 7084369473998944649260) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 137998775795720) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 936830091722391560) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 882806693040783396) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 1035930177937129530) (lf 936856486981271620) (lf 1335443)) (node (lf 19864535076) (lf 1117015860944044084) (lf 19864535076) (lf 19864535076)) (node (lf 99740291233317385855918090) (lf 1130507970141470742) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 136351656640566) (lf 647215) (lf 647215)) (node (lf 837769598262853778) (lf 918836585679126586) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 941365585509941392) (lf 1103490771497566246) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018081) (lf 1044926382947483668) (lf 17249018081) (lf 17249018081))) (node (node (lf 100066162565254) (lf 819740897712701468) (lf 100066162565254) (lf 100066162565254)) (node (lf 4228341807) (lf 1008918473831350348) (lf 4228341807) (lf 4228341807)) (node (lf 123160269275294) (lf 134705745264708) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 7969885235038023893014) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 900814489111822380) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 138001460477960) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643239) (lf 720660604922314760) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 1044949473765752868) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 7114276875) (lf 999917876880851032) (lf 11074117765)) (node (lf 837764100167843978) (lf 864791190053584950) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 138001058578458) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 7305604284502109274124) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 12885770304) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 900825484630753344) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 138004279935018) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 7969876226739257507860) (lf 3383707) (lf 3383707))) (node (node (lf 711654513434574986) (lf 864776895999770652) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 21475368992) (lf 1117015860944044116) (lf 21475368992) (lf 21475368992)) (node (lf 141302345490593) (lf 1130522267685158992) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440955) (lf 1044942876024799258) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453079196) (lf 1008900880974135340) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821735768159698950) (lf 1130491476795719692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 972867685371379720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 136349911810076) (lf 7969885260326791331908) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 1008906378532257846) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 138001058627616) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 891813890684928012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 704596) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261814) (lf 105560230543424) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 138003608895582) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7305631311597431685142) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 85769021194268) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 136347495776342) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 101164465094664) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 127555698163744) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 100062672109620) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1130485979774369812) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 15570698248) (lf 15906676909) (lf 15906676909)) (node (lf 3506559) (lf 107764488994884) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 127557845778520) (lf 1106053)) (node (lf 3154436131) (lf 126450682986548) (lf 3154436131) (lf 3154436131)) (node (lf 1044953874766045382) (lf 1130525562193559572) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040902862) (lf 972886377069330440) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552966797) (lf 868404) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944592) (lf 8265006138411358617658) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448841) (lf 1130512369127571492) (lf 5436448841) (lf 5436448841)) (node (lf 2105589) (lf 828752501322055700) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 126459138850916) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 112156226519116) (lf 12953559213) (lf 12953559213)) (node (lf 794653) (lf 1130517868430622782) (lf 794653) (lf 794653)) (node (lf 3277089) (lf 891813891356016662) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 819749696221659180) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181763) (lf 137999446966280) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074083391570215076) (lf 1071938082556772360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 999900283352629284) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 9060401236) (lf 1071964475802632260) (lf 1089541)) (node (lf 32438747504683) (lf 7527109351664846848054) (lf 32438747504683) (lf 32438747504683)) (node (lf 113263389532298) (lf 1130512368188047382) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 12482953274) (lf 1302673) (lf 1302673)) (node (lf 169328347742228) (lf 102261695610938) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839167571) (lf 1130525563401519142) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 972874286468104212) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442067) (lf 7084369465202851627036) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 6040502356) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 1044949472826228758) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884652048) (lf 9150485875051465343020) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 918844288368394372) (lf 138002265882632) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288199) (lf 101165807435784) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457387) (lf 891809494383247398) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 1117015861950873696) (lf 130857454469230) (lf 13221798021)) (node (lf 164929764409380) (lf 864791191127326774) (lf 164929764409380) (lf 164929764409380)) (node (lf 130306155323589) (lf 1130514567479771162) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 7305631306099873546252) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 13422477384) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 918839883140268096) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 134702926528574) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 7969885233938512265236) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 8486403079600620503068) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 126450951569492) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 1103503968992739416) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277119) (lf 828753601639006240) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 1035922479141044268) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 134701986709516) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835915977) (lf 891803990382395400) (lf 136904835915977) (lf 136904835915977)) (node (lf 3449251) (lf 7969885243834116915238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352267) (lf 109962706092076) (lf 1044949475913236548) (lf 352267)) (node (lf 6936768500368374268044) (lf 1116992771199762486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1130512368859136032) (lf 7449731147) (lf 7449731147)) (node (lf 141303956300009) (lf 127555697999884) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161191059) (lf 15435874388) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1116998268758081600) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 138004682637422) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 7231862349700968775702) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638229) (lf 1008892084881145884) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 125351439925338) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 127552744161288) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293511) (lf 7674737335355692335136) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 102261695397940) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095304) (lf 1103472078591655956) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449960551) (lf 111063023042568) (lf 7449960551) (lf 7449960551)) (node (lf 9060401163) (lf 122058140155998) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1597573) (lf 94567060389932) (lf 891817192172601406) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 123151745466420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 1130488178931875862) (lf 58829174317131) (lf 58829174317131)) (node (lf 24696963152) (lf 127557308121096) (lf 24696963152) (lf 24696963152))) (node (node (lf 7527046286980976582794) (lf 112162400469046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 9150449853951027707962) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1130534359360454692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007229) (lf 8191093040436098662420) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 16643981418) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 112157300260940) (lf 35738356244535) (lf 35738356244535)) (node (lf 12839366270349736509468) (lf 138004280098878) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3227943) (lf 1071957876451164182) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 837764094328520748) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 137999849668616) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 101165136265224) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 7969849213937586257956) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 123151745466379) (lf 999907981276201030) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8412553067204515938358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1130525562327777302) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 136351925076026) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 1026922976333479994) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161559698) (lf 138000521838634) (lf 14161559698) (lf 14161559698)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 819740900128636956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583414) (lf 123151745499220) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332689952801) (lf 1130525565549002822) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 7969714100451206758426) (lf 3391797) (lf 3391797))) (node (node (lf 123705863954589) (lf 94563772039212) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878649892996) (lf 138003608223752) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 127008828350631) (lf 972865486348091400) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408241) (lf 882806693175001126) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 105563585773596) (lf 1044942878440718398) (lf 188423)) (node (lf 97318390292621) (lf 900819987072614454) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 1130534358689366042) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986798679) (lf 1044926382410612748) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 13422641224) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1035933474257272896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 134703463399494) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 1044946174157078548) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 8412634117704157593628) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 126450683035734) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564843680) (lf 138004280361054) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 882802294725836832) (lf 3408193) (lf 3408193))) (node (node (lf 3422871587) (lf 9150611975841031946284) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 1130511268005314572) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093896) (lf 882798990016725000) (lf 136355080093896) (lf 136355080093896)) (node (lf 3187075) (lf 101166882308138) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1400971) (lf 11543461932) (lf 7969930297422576746566) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1116992771199778870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 134705744969760) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 828744804740546580) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 15033172054) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 109956934828104) (lf 105016045559963) (lf 105016045559963)) (node (lf 16644776136) (lf 138001998348358) (lf 16644776136) (lf 16644776136)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228692) (lf 819749693805723692) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5570617411) (lf 9150612004428334268512) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 738671705165299720) (lf 195719848296484) (lf 195719848296484)) (node (lf 3195211) (lf 792727003911766052) (lf 3195211) (lf 3195211))) (node (node (lf 6778363941) (lf 1008911876090232884) (lf 6778363941) (lf 6778363941)) (node (lf 128106595147973) (lf 138000521658388) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927727) (lf 15570763784) (lf 7449927727) (lf 7449927727)) (node (lf 1105972) (lf 891820490170613828) (lf 1105972) (lf 1105972)))))))
set_option maxRecDepth 524288 in
private def p39208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438462a51c1a1261e8a8dfcd3722023542899c62922661e8a8dec04f013146ee3f0872ca373071c1ba51b78312056c0588089236b1b9c3ef86da925324a4499820312f546ce34785f91591431e23f90c6a36311dc23d8d348d931de405886c90de146be37580b0a35b02c41e586eb23571f3c3b951a980c2018c65851a783ae0942863c07b218d46961be91a389ae0f3a8d0c5a10795467e882919d805e09428cdc71b18d5466623b847b232f33948708ce0a32b178c1be85090861084e03e8212a327438469f51918dfa047a8a2c0e101d644f4625512fa28a44bc66a518f810245be23f80c4a25f458489780670d2a1a3c1639143068a088c05d80c3035e069c01981e3030210ec6358c4d17b2322465f8cef19ca056c284825512494516033914503c645ba8c6d187016146168c280b0a3171f3c37e518989ae30b28c3c6fd0f9e1baa8c2c6ed2307434c08f5181a2fe316c0cc8c1ea2ff06440ca8c3ea2fb178c61c517b80ea01dc6255179809e08228bbc07b02ea446a8bac7df0df145168a2806722df45bc111514180be45028b9c0b1223f447c368517189ae04928a2c6950d2601ec89882790d7200740199171016e030c0c381af013a026421d843d02ae32fc017913d00ee45146268cef19ca03ac23e85090bc610bc3c181408e171eec38551718d1e0d148b7c2c719a945163479145068a0b1c16a8c2ca28b06ac61549e18bfa2782649cc9317360f9c64b51318d1e45c235cc6950d261a3c8a286b900f644c48b1916f04f245c60f58250a2df458c8b48d0e8097076c03b845908a234cc6a6804b06f600528b6c59b079d45ae1a381b4a2d31a3c1ab9167858e0cfa8b1d131193e32ec1168bc4a2af0d1c15c833ea2631ae48a2826d19ed449e0c8811e8e3705ac8a546bd8fbe1c6a35cc6b9017644c235ccbeb228a45848a88c81019601cc8b18cd122ae44c405f81af0356069c6b08c4318be056c075805f2232449c89f80b1050632ec11182b9023e1be437d86b90d7a1c4438381b70a4a0502898d14522c21a3c8985157a28a45843479157226344c41a0515797d645148b09151190200bc89e8c5f02b6458c66886950d2609fc0f18cbb0506018401980cb224e01cc06181af035610ec6b08c431a9a4464075850922ad45963f08706a2c72fac8a2916122a23204065912700e6094c347825d04a2327c0178033008644f462f815b010e1b6c35c870522c60d0406181af035610ec6b08c431a9a03ac2848140a2c7451489891618d2a1a4c347827d0502457603f915ca2bf0a048aec1e504a1456e2448534a2b31f7c3b746c188da018c0ca80b10dce1bac35c86c10f0e1dcc24f85230791455e0a080b122ab1c1c8a9c7e10dd145460d0868f06ba0d028a2d1451a1d1e0e38587bb0f05453e38881b6a27f03ac02f913ea29b1a3c1a080c5068e11a40da80b1223e1c428a5c68f229301f40a8511da23a056c03d8beaa28f1a3c1a251158c8218d4032806705c244528a2c68f19ee0d5c1a080b70521450e34781a106b20d028a0c0eb016244fe37386e90dd61ae435e86c10e221c1c37e81b70282148c090513d834e441289dc6ff0f761c8289cc6f90fbe1b4289bc713226b1f8437a51338fce1f22898c3571a1d44be347912d80fe0932863c451086d1c8e04090c68d8f1b1c391512b8fd21ece3f187b2a2530b24094512181ae0a52109c68f2241082e105801d0425449e0c3868f0312062c62f8c43224b01f489051238a6a3582890c0f902a9447e3ef86e6a23b055c0ac815b183a2fac88dc04d0131446623c8475222f35148708d4ca22b1a3c05f8344a227327c888c1e30445443e3f687c38c3a1b2e36587c2a21b194436786a8a21701a41c183daa213007c883c03304114416347910380fa0552880c48d0a6942563289094a1ff030c1a050eda1da1d2a873c1ed03de19223edc31921cd1b3636687da8d9f1b3c3f250fd8ca21aaa87dc7d321f31f8c39f46cf8d9e1f4433950f78cce192c35882e70d1143d6367875ca1e70794027820ca1e3197435547478fce1d1a877c7e521db1f9c39e47cb8f9618a2875c1c70ac11e4e3f38792a1d31a3c184830b0556092a3a0c7d70e81439e0e18091030112d6353861b0fca1f9c3de44ab895602e425a50e58cba0c9c16050e3803600c41db41e783ce079486e4263a1ba01fc0f2824a84930794131824888670e2c21950e18102121c1c5843a8d1b1abc34650df821e00bc107430d8d1e0c4c18650dd8d1e0c3286dc3170d4543661f48e18a1af01a41eb50d58eea434e3dd86fea1a30f64867c5ad0b6e1922866c0bd018200d20f4c1e703d21922865c069090e0f5a864c081177e431e244843aa18b01a4342866507bd430e3418500a183124406250bf81ee12fa297c1a30a5d42f6332868a83ab00c408b41cf83aa02dc0e750bb8c961a3285cc54d216f120c25950b581b642ce1b48298886702042438432a163155c35150af8a961a8a856cbb70a122efa855c1a303960734853c6b30d4514c60408385214d14b629880c30a5942a60d1854d090614ca853c44d08fe10ca852c31b0d45428e18c86a2a14319c42bc909f8fa61e963f187a48c6318fc318909d8be21a8a84dc6470c7206940d382dea13303dc080817ea12f128c25480c4a12b19c435487d121271f9c3f250918202053a847c6570ce5) (ReplayFast.packedGroup 6 0x1cc63a682c10faa1f5c3b081f705f6084c03e82a30366067439891050e3600bc48f9223134607f41a78a03243e0da465f49a385f601f40fb819d0e364414017891f11091d360fb82fb042601f4151868f02a206cc0ce91050e3600bc398874d03fa247c4d189e321ea0b9c4d6491f8d2a1a4c347825104fd1d36151868f146627dc51182e714060d3c191875f0eca1f8c3b3874d0fe20be431286aa8e63190431a82df22a23352316cc7d0d4a0cc630a8c8082a30bec0a881a9034e061c15183310c5a0b9c1a38213121a225c48f873121fa48d461f85250d4a244c91e8c42a1fb1a3c45e90fd01c6496a87ec0cf121a1a3c02e82fb00fa0a8c15c811f0df21f7c38888150376055c292815301e6492460b4731921a31c463e85250d4a244c91e8c8082a30a8c198862d05ce0d1c02e82fb00fa0ae43478151220a055c07080f3117a243444b891f053e1cc440a8bf521fa485c08f50fd8332065c87e82f90fd249763f1874ca42f00ec37c87df0de61434085481580ba033c0c581b5023e1d2e8c587148e630cc431682fb112e205434788bd042630840678c2b05f6084c610807d0d1e05440ab82a3068e190431a83570e9e0b9491a8c23031a0cbc0fc81fd226206d461387310e2d18b619882fb042601f415186950c8218d4348868f06ea0b7c90381a702a21d3c0c280d70c8218d417d821305460b7c88a82e1227a00bc1128031003601f434781a702a218b418e8691117a225c14f82f90e961f9c3e882c1123e1a1c2eb85d30b76237c48c82950402025c1dc8c9286630cc446783490d1e22f43af87650fc61d9c3a687f105f2189491d86aa97e302dc14c42fb989a2e4c90b922b242e0bec15186410c6a1a3c5f882df05ce22f448f889724b70a7c15987450ece1f741604bf1a42e0bec5f880f105461a54320863524b60b746248369045a311c029810f0302035c920525b85460b2c62752598eb61b9290bc68f24b2485c1a0525998a20cc63478330a4af01a4240925587060f5a929c05302294946623924f81ae49361368290a3ff036c14c47318f761cc412050f5853e0c8c87a51bd80f6035c13691bc8e7f454462642fb912e1cfc17d91fb8d1e22f4467832323fd1cfe17d868f189e2e4c1168c4d189245a46288331917a0c8c46742fb97260a8c62782e7020a1a3c45e8815112e247c17d87e30fa60b0217dc29f00ba0a8c15c873f0e9a0ac417c82fb03f207f4116832f06620904624872f05961f3c60f86fd23f5492e44b924991f2041c43652478a6e14b2362c733002a1e743625245987e490e3528c42a48309b414a511f8e861ca63e287288f2302c488f806e85471e44151832d115948f634892150abd476e35291478c2a310a3c8c68f1586143455b46cd8d9a1e42151c68f054622f23a4c695016e06743a4829096d71a3c1ab833e93df0a7c0fe91da85470a8c45642c18ca219c2151c9ef05460b040fb8b6b23b6280a5b5cb6b19f2451c0d38c4e96d71a3c5b5834516d6069c90bc1af2476316a5b5c2c118a233641b48b6b0e9f01f434781550e9e05425b5c1a92476346a3a7c695005e006c07982090e9309b40c242c18cba0a8c920921705f21d2c3a787530fce1f5c3b3873d0e921fc415882c1040208745b5923d0d552dae878862d0c7a1a4c5b5924316f614a45b64b6b96ee14a45b552438ba6164a90bca2321e2485c3f44a23945214a451152418cba19c43e992178fc61d3490b523f880612ba4f7c9ef054643d291ecb7d0a522dba91dc90d0a5224124f7c9ef053e43d291cc7d70fa948de37780b0a46b31441098c2ea2c345448b05233985a48c61098c4ea45f0a7c159522d88763452914c2511985295e1a3868f14ae48a254ec68f14ae2a72915c357189d295e196832314ad43d617c834921ea1d2a914c3271485489e14f82b0a44b345423b8d20a44701f4347824ca443069c1a2521f86d21c6c5ec8255191148760ce871a84270694109521980fa1a3c90c521b80fa1a3c01c803b17ba301c90cc0f302de054a90bc2a3065a0be28bbc0d522ed485624286148fcb1f9c3f290fc8deb1bd43f086d2a427312c2f18c56a15b42b45c95211893210946a3520f89221852906c485018945c62488532a28b017c6668cc7228a06648b8520ba4060d128f0c47908ea4782904c68f03560b241a2520781e644f288dc0b70176446a902d205240e2f240ac8bcca40f058c0ad8bf0a40b2fd4622815f179d44a603281ab2251480e0618614a40331e40c58c38a3ff0a7c8ed51cfa39e307c0c48c20a3fb061c63381890316312c1098c26a307460c30751fb823e03ac0718bf08c1f018437687210162183c10f5153848202c48a9872c8e571f7c39551f9835e14d28fbccc921c2331a8fac43723a610f48f9c039011147c60ee85a1043d47be3e7871ea3db047c61351eb8e2a47a63e786d4a3cf0194097519f976e43845da40718d1e01c403a8077189232840d3919ea3cb178c65951e388ee11ec8f0ccb321c232c28efc05f0162461c09251d781c203ac8eb51dd89ae14d465b51db856243b417c51d981ba154c0e951d7a27a31228eac0c30689474e04090e1086e2f842288d36a3a30ac487d8670a39f062c0c88c44a39b133c5b051cb8e7e0ac28e4c68f0c8218d40d0914305c20d128e3ccb30b4234d28e2c7e10db9470e6248c570b42)) (q (ReplayFast.packedGroup 6 0x2ec02e868f1a3631f466680cf00ee0a1495980b10dce1bac3ef87cf0db61c4437e8749023e0d1c070800301c633bc0a98c170522055c90c8253010e2fa2959c1a901864ac46a490e11a7e11ec30a8d60a563030c23984771a7e35846afc5c30c310c9619281a90572108c65b9263199a04cc0a880c3017e02ec1118d5f0066181c21d8d610edf178c6a44325884606740d38187018602ec02e868f0ede48746558c6523c24aac9488ca124460944129802f0066054c21d8157196601e419287e10dba021c5e992ada4f23292192c6e90e2602c419281b4a523108c8f081a7195648740998151030e030c02e8077050a02c437587cf0ee64a4465985e324e94aae01c803b17a648645fc5291884647848ed80c301760174870843b19620ddc1c284d707920f9c656476f81861dbc6a1c47d0c2a44623b7d26323b6069c6a1876f0ee61dd43ef87cf0f761b6c37586ff2556330c94882871a42181c68f52ab9a861dcc3e786eb24c606740c3805d255a319c06792ab199e01e430380b1255f0a3466852ad9a861dcc3e786eb026605440ce81870186017403b82850162033c95583318bc60cc28b6c0c30176017464c90e10876325c1bb838509ae324c1e44d439a864aaa115c0c3017e02ec68a90e10876344c019837709ae45b411552aba4c60ae40ce81a7030e030c05f80bb00ba1a3c111802f0066054c21d815718f2345466480cf00ee0a1405886e70fbe1c4419381b49a87498c15c91db0266054405f805d1a86178c1148ccf0b3616ec8d28cc6a55302fc8884d438572350c8ed5113857202fc8894d43817e0174114859b234a350c6a285bb1ac5350e2e186071a854a5e1f383caa487166c11251db842606a461f81a7185e030c8ed462d868e0a62303c0c30b6a1862211c19d0352069c1098187018601742118607184230bc61f80cf05124a54316929701621bac3e7871f045a308c92f8c2703ba087c2cd8619248518b61098c2b0c0f06743168607254f033c63546078c5a108c10981a70c8218d410a82e5026605440ce81a9030e030c02e822d19b233bc6358c890c0e1eec37f871723464a8c3a452a588fa4462951c68f064628f2950cc7921c231da8d1c7170dfe061c05d805d0d1e047c09180e10a46054c0ab81b68c5b02dc14c819d045a4a4c0d480c3068e468c31692a1193618543528c9ea54306a492f8ccd24be030c30a929f8d4a334294ecc6724be318a949c0b7019e03246319241179d18b6211813302a206740d481870186017430387bb0dfe1c5c3168749830e02ec02e868f0e91468e211813302a206740d481a7030e030c05d805d0d1e31c464880cf24be330c30387bb0dfe1c5c3a4c11f036a03849494423826605440ce81a9034e061c06180bb00ba108c15e8c711a3608b410d821d019e3364648925f198601dc30a8d2108fa178c0588d150dd6438421d87cf1a260ddc3b991a28847069c109916b04261d245e58039035230fc94a81a7185e0a240ce8c21019e061c02e929701621ba43f086bb0dce1f7c38886db0266054405b80bb0d1e0864211815302ae06d4043929b868e4a6612982908847084c0ce8c21018602ec01880e101e610ec00a8bef1872108c0b180888e93084c0d48c3f252a069c6178289033a3084067818700ba4a5c05886e70fbe1c4490c822d18461d248de529780ee01cc613927917954a5623a84791872438461b529382ae054a948c1a7033a31c406781a91a36061c02e9291180e038c09084d71a26438468a807908ea02c2948c1a7033a31c406781a91a36061c06180bb00ba1a3c90c80f317ba054c0398157016211d4237847923ea34528b5ccd9057a30aa3a4c157033a084c0c38c23184245ac3a4528f830e02dc34a869304fe318c8b582908c0f0a0c0ee80770dda1c84058821f0b36181c30c928ea49b031c06780c9188a2f341b4924ca51f44646b0528d8d1e48828aec0eb032201dc17a82bd027e47ec8c587088e671e743994c898d1e32248ae8cbe8ddf0774377833305ea1a9430a8c5e8ddf1d543ac87cf0f3a1c7c377821f0162166c23e861722314a269448c5ea4bf079492f412d80ca04b2945c065035a04aa944c2f519a14a1e21d8ce48e1b064c03a870ca503019407892808edb1f3c3b6528583ca09f2941c0652503067c095527f8eb61de293ec0d724f232841428cab24f70d5c14c527980f61a3c12f824ca4ef11a48f192758c2a32ea386c333027e1d643ce870ca4e70b0487d9226a4e346d4058526f809e0994936c1e5041149ae37480b0a2ab0bd40589155027d49a61b482f0a43b033c0648c65243a2f4a933c0e501c631241098c24a4cb32fc17a8cd8a2cf1a3c8b3526380fe44c2930c15702b646f45ed525f8d1e01fc12e824ea4b70b1c1b9523d85ea04fa90fc05d0192021c0379217a3d21b7a8fdc0eb023d472e17a823ea1fb1a3c51150f580ce4442511c1a706811f5630a8cf68e6301dc11f415185460bec39887d502a1280e11787290fb11f56109807d0d2a190431a8693033a1c6c8b087d505bd26b63f191ca9347441407981848e63268c3988c8d0e62268c0a882fb033a488c6428897110a487c8fd49a385f60a8c48f82090426190431a802f03c644f4172491f80fa1a54347801b00a6013c0a98155033a06123eac2e5226242d413e47318e6205423a6c3230691) (q (ReplayFast.packedGroup 6 0x1bb43aa837301620ccc30a82f50272108c2fd8a84953b109c0d9811b064a06c4190818700ba312465591fb220e1bf45e987cf0eaa4ab465082850e930bd419944278366046c19281b10c8218d41728321019e01742138c491956441c5e9915d02ae1d2465586950d220dcc54e92030bf232ea8aed10717a60c9462480cf030e1b5417a92ad1941441e1928c4900ea0c84067818701761a3c0ad81b50daa1c5c17a87bb19421b8412682530072021a3a4c075030e030c93c91bd1942320c14282f503b61b540ac8bf92236094c11f86150e5a32ec3f091e324d51b560758075192604fa213c1b3064a033c0c380c3017e017434a8691057a3144883807501d61d240ab8181084e06d41b987150e2e49e43e787bb19861afc36a86fd0dda0a0c09080b122ba01bc00a83e1078a0ddc1eb8d12a2bb02dc01e924119211d2615e91070236349c8ae432182361a3c1a3832105720cfc3a482bd084e349c883915da2ba468c01c803d17ba32448de916aa3470c9462880eb00ea06cc08d81b1019e030c05f80bb00ba1a4403786d10fbe1adc00a8377087614b468a856106f60df46888d1307fa0f5a8aecd27064a314407580750366046c0d880cf018602ec02e91a300de1b443ef86b7002a0ddc21d852d1a2a14dc8ae51a3816e02ec01b8039007e2f746a18d10a2bb0c946288075019e061c02e806f0da21b543ef87cf0d6e1c5400a81b706f64574688510781761a3c0eb81dd2451349e0d9811b064a06c41f091071a2e349c68883f31a32151c2964d27864a314407580750366046c0d880cf030e030c05b805d1a4e048437c87df0db61c448ae81b70a6e12b421e845923e62f728aec0b7017605640ad8c0717ba01346a1c4590135349e06180bf0a5a151c68c84d124aa344a213c3250d1e0ae419f82bd18a203ac0d9811b0362033c0c380c3017e01740ab8d27036e1c543e786d50dfa109c09083e10a5a441c68b85471a3213441f98d42a20f0f8406180bf07d60fc46a1cd1324aa3442693c1b3064a1a3c15c833f0236491c0d844278d2a06cc192818102ae1a3c15c833f057a314408d81b10a42033c02e806f007a109c8b54c938e0e1f843898bf5a48e06da3a4c3470d1e0c8415c833f064e32aa190c347019e0c940c380b700ba0c8448f8c4900ea47ec37c86ff0fbe1eec36d86ed24ee02c45fa8c83007a3294654829124fa094c3a48bd297eb0c946248075068e033c05b8ca5237a0a445e9825314af00e43a4491f864a02dc48f82991899247e0c380cf00ba01d48fd86ff0f761bb43908bf1045a0cc241fc59b0c311d260ad80868847334492f8c9e8663061c0618c8903ba0a0c058821f2332166c30c8cf686430d1c0d983250d2a0604190842300ea1a540d98325030201740c3842323f608b437e87cf0e1203ac0ab8331028204fc2848427191233bc11a81af24c9109e93c924f193632140d7915d1921108e192822d084d0cc60ab80cf064a061c02e83310f761bfc38b91fb024606dc62b853721c214b462a84d718b50cc60d980cf0dae108c1984427a4a23132211c6ed0d2a06cc1928181019e061c06180bb00ba1a3c01f842321c210dc8638453012e348c693824d08da331414180b0884700f421143318d2a0c940c0817f00ba01bc1168331084732649278ce48663013406180bb21c210dc21d84531926025c88343218d2a06cc192818102ae033c08d8187018602ec02e8c4900ea03ac8fd86f90dfe1bf43ef87bb0f9e1b443768709027e05041908cb321c210dc8638453196232d465683eb007e01ba190c075030e190431a8509196e06bc1728cab14ae0c8421380b0864b061c06180bb0c8218d43478213034e06a40ce842323b60c9419882e5243a32ac65b8c6525564a44650922304a2094c017803302a610ec0ab8cb300f21d249518ca5234649e43dd8bd30dc2021a3a4d2ab243a06d440a871724ce1eec5fc86e12432021c5e94331a3b606740d480c324c64acc3a48d4306611d26348807700e601e46338bd5199247dc86384d70abe332c29f883e8663498c19291db033a069c0c3805d0662330c63380cf123e02c437587490f9e000c8c8491fa4c6030c146861519a11d268ed819d24c6319c06792b3064a061c05b80bb00ba1a3c37386eb0fbe1f3c36d87110dfa047c3a480e1068e054c65f815705222fd4129808686630cc419291db034e061c02e891f0006486c08f82852319247e19892b3064a476c0d38187018602fc05d805d0d1e247c0a9802f0062038421d811f0dfe1eec376877501620a1414382251a2a34842cd85c3234a344a198c0c90661247e0ce891f254e069c48f92b702ae4acc19291db033a061c02e80b10dce1bac3ef87cf0e221bf4091928f18d54ade1428cd8923f055c95981a7030e030c02e891f06622fd40588285050e185469052b58a7e135c55d4bf5864a476c0ce818700ba1b9c37587df0f9e1c4437e811f0246038c5fa928f8a4e06da5facbcf24322fd2198c13302a2067406180cf01a231ec5e790c7066231e248fc15724c604cc0a8819d030e017404180c9256a094c11c825501621b9c3ef8711251e078c48f8208a56b0324959832523b6069c0c380c3017e0174043921f0dbe1b741f087cf0fc21bf437481230162135c14282871a2634842e183dca567498c19291db033a06a40d38187016e) (ReplayFast.packedGroup 6 0x1c49318cc3064a45ec06180bb00ba00f40ed801504820ddc2f1922ca3231f3c8c851b1a36235142398d4ca347346c0d68c2ea28f1b9c0585119a18e3452038c0c30c2a01c2412ccf30b663382377c2f51579057623a84791a2a4384689407180e206ac0ae86c18d820a2c1468caa8d8332ec1448d2082bb2094038819f03561bbc05d868f02ba32ec6408d211ac21b04668825103ca08b464f46c1864a317c03a818700ba446405886e90fc21cb438380c3016e02ec17a81dd047e094c88e813f0286004400185091a9a438421b843b1a8a10f41c291b71a662fac1f390c70d8235520aec82500e206ac377832502ba32dc68d8c5b228e333417a91a308ee11ec8c9d1931a91468e8a38ccd03ba0c9462d8075030e030c05d805d01621ba437587e10f9e1cb43b982450bc63524870843b1a7e0ddc1c285a123434a5c696514781761a3c128832183ca08b464d415d86420574883cca5195b08b4644415d86420c940ae8c4c864311f44128325030e030c05d805d064205446248cad22f6312c90980b10bc6438421d86eb238631541bb83850f9e314c3b99296995b0c9452bd25f045a311a190c071033e05741908c65045a4a72190c82502ba01c40d5832108fa061c02e807501621b9c3ef86db01761a3c51d824d24f2497c129822d14ae2f4251dc6a51985057623e8825030e017403a80b10dd61f3c3b986e90fc21dfc38386e70fbe1b6c038819f0356030c05d815d21c210dc21d843d06ee28ec1c28495218e441c656914717c2056c8fa4cad80ea32b45e9803f02b602228a3c07500ba16841e5806b07ce46dc5ef510780ba319463b8c730b424a5a51dc0bb018601c40d5819f08fa061c02e807501621ba43f087070efe057421d837721c21bac3e787731476319463d8c7707d6468251dc071033e02ec06181ab08fa061c02e807501621ba43f087070efe057421b843d21c21b9c3ef87870d4a345c689853f07d6127a0aec07508fa061c19886a51a2a14242f1815c86631a3c1988c70926f178c561482580e2067c0d586ef064a1a3c06780c901a231146388c7d190231ac5e78c7b24f2431c633833198f20bd42f18509158501c603880bb0d1e30941988c2704a207941168c22866301c4061914700e2309414186ef187e4a541928c1f00ea061c02e8331187214242f186a5185e472461080cf01621ba43f087070efe0576218801102ba0502198c331064a307c03a8187018602ec02e90e1087630dc018801f06ee0e142d08c33007e0f9c1e587710ee61f843e786bb0dd6005405880e5019e03245f78c21179605d408846ef80e20c9432086350d1e06bc0d682e5185e307c612822d1856308c92f8c2705ea480c62186ef043a181452146ef80e206b46128c2b24060c9460f81af185e08b4611925f184e0bd419880750512068c61080cf030e01743778c430c7a18d4347824515921cb42e887e121c21ba461c847701611bbe0d68071240617e4621433181761a3c0eb81dd04a2309a038c6410c6a046c0388331220e476c18e82e50ddd1d5623b847b25411bbe15e8289064a061c061805d045a1d5462291a3189e3134623836924be493441286ef18951d5611682bd0512061c061805d00ea24dc6359293253a077417a83330eaa1d5c3e787bb0e3e183c10f883f190124de11682bd034624dc8f98d0906d233ba49bca3b05ea322490c8369084e04e42928937037e294290cccc124be323251dc68f147628f28edc071243231c467c8cd906d2476a90ec5e31985486608d8071239202dc637927b18d5475e0d181af18e1441e883834700e2046c05b91db2392475a8edc0b705323362883c347066201c408d86410c6a0c74172910723b647ce05b829919dd478e0ee82f523c3094c11f51db834602dc8ebc29918d5468e62d81a31889441e15e9106a2bb154c89fc4010965441e951832314771a3c2948a3a953b0c9c51d491f864e4a8a198c0c3066249d2213c68f149e0cb454a433180e231940d18cb702364724190c6a5195501c619084270662247c03882b916d632a2038c91f0642109c19881af196e47848eb8071064a31240678187018601748fd88150dfe056c3dd8bd30dda49e40588ca1050e49d248fc42706420cc465246f987060eda198c1af019e0c940c380c30176017419886f9123e1c5438b87cf0f761afc37e86ed153a086c10c8c4d19de01d407580b1002a11d41bb9286953b033c0c380c300ba000400180390242086c67780b109ae11bc23a91d319c9247e37c8331019e061c0dd891f0dfe1eec37681af019e0c940c3805d0436313467780750a7e02c46749199242a33da48fc187019e06ec37c81af064a01746268cef01d6149c090472180a6043a37cc331057206bc5b58d090df208b464646f9864a313c03a80cf030e030c05d805d24be498466081b5227e0a0c38b80b10f7611bc23a84790dc247d46804331864a0cc46268c4f06ae247a198c187019e017403a80eb23f6205437f815702b61eec48f86ed0e4208b4198835717b646f464644278642033c192818700ba109c54e8c5119b203ac8fd88150df2055c0ad87df1a4e2f74368806f237a00f46484a9d953a109c08d86410c6a0b9419083250186441c0a886150bf2317a883c187019e0a2411681b30186017434a869100ea03ac8fd88150dfe1bf43dd87cf123e)))) (q (q (ReplayFast.packedGroup 6 0x498c8bd8187017e017418e927701621ba43f087070e5a302c3b4819f03462f7c0fd8d43027e444400780e501d608fc5f782531a5a45dc61182551795350e0389263064a4a2417a928697bf45ec5ef814501d649125efd28905ea49f20fdc157064a01c4931917b24ce061c02e920324ee02c460587690346067c0fd86eb0f9e1dcc37487e10e5a1c1c3ea813922222f7c6a1916d1a9e4814129823f193e076c6115205818602dc05d86930132027c00f80510876117a8b6d1bd1a9f4a843528bea9a87020c0af92a10d4a30725efc0bf016e061c038832524c645ec3ea9267240649dc02e80b118161da40cf81a322224a6c0fd86eb0f9e1dcc37487e10e5a0c7406180bb0d2634b46a7928f25724ab464f825322362f7c6a18462993f0c94038926322f608fc12181db193e326c2f1916c9a9f02fc03887d524060c74192926322f6499c0c3805d24ee02c46058769033e34b405b86950d26020c13f8d4f03820a426a7c695017e01c43ea9203063a0c94931917b24ce061c02e92770162302c3b4819f1a5a1a4c041827f03f648141f083ed07d613ec6a75205864a01c4931917b24ce061c02e920324ee02c437687bb0eae1bac3e787730faa02dc05f92a70b360f342949254a22349f46684d2d8c8218d48888c53a16a0b7a605d267240601c419280c3017e02ec94b843b23420e146294769864a01c4931917b24ce061c02e920324ee02c437587cf0dfa1b9c3ef8711181634b4668876918cd34b6605832500e2498c8bd9267030e0174901927701621ba43f0872d0e0e1f5405b82f5027e003c11f82530529302e192807124c645ec933818700ba480c93b80b10dd21f8439687070faa02dc05f80bb02ae1444696920525520bd494d8145001e039411f8c0b04a6014404c52a998ce05645fd4d2d8a22055c0fd832500e2498c8bd9267030e0174901927701621bb43dd87570dd21f8439687070faa02dc05d92bd05ea34b40a292af0022003c947823f04a6026495483eb17c94af60ab81fb064a01c4931917b24ce061c02e920324ee02c437387df0da21f546658c6707d6056c5ea91bd190a00f403752bb887a127a95ccc271796308c88d91e183b64782959c05d02414abe0ad8c6718c6076c12a823ea55b030c05b80bb086e026c5f1850917d14a3e0389263240649dc93387d5064a45ec0c380b7017e01540268bd525362f7a6a1c385087534b6038926324ee061c05b80bf03c64aba0fdc32500e2498c8bd9267030e0174901927701621bac3e786fd0dce1f7c3888d2d252e4ab46688cc9250e319c94781fb0ed30c7c93e41fb86fa1ba43f0877f0d761b9c3ef876924ce1f54192807124c645ec05b80bb00ba055c0ac91bd17f63214026803d1a86026c662843d07ce10ac1d2813703f60052956d2031a5a4a5c192807124c645ec933818700ba49dc05886e90fc21cb417a92b3047e094c95652b3a40634b494b82f5064a01c4931917b24ce061c02e927701621bb43dd87570faa02dc05f81d724c649dc957c223057218b419952ad8faa4aae05b8294a5530c94038926322f6499c0c3805d240649dc05886ed0f761d5c37587cf0ee61f5405b80bf0796166c953c22905220ae41a38332a537017405886ed0f761d5c37587cf0ee61ba43f0872d07ce0de41e5859b044a08a40eb82b9047e4a6c19952a3803a0892950cc3f182e2fa4075815f027d4a7626b8c38a52f01c49318325252b0544949d21318bd4a462f184309a8702dc05d8d42863f0c9403892631896061c02e831ea51f01c49318c67064a312c0c3805d17aa056c3528ccd063f06b461391fb0daa0c7c0da5287834649f63528ccca4ef0a149574d2da4ce480c192807124c645ec0c380c3017e02ec02e841b086e10ec22690c7087a34b46688cc5051a46840584d2d803e00c4019926724060c94038926322f6061c05f805d050a02c469691a10d4a34ca8d0c6eb0f9e1dcc1bb803300ba0f9c92183ca9a5b0c94038926322f6499c0c3805d050a02c437587cf0ee602fc69681a324864682696c32500e2498c8bd9267030e017414280b10dce1f7c36d8695030234b46398bcf007e022408892049a5b0a14933832500e2498c8bd805d24ee06b462d8d2d24fa2fa293bc28524ce0c94038926322f6017493b8c331796307c93ec03f236d49de192807124c645ec933818700ba0a1405886eb0f9e1bf437387df0da202fc93b8c53007e0f9c0375277a3f649d615c8222a4cf480c1e0807124c60c940c3847b08f211b48d88c5f19a21ae46b08d55218e34840d181ad17d60bd46408c4302b61b5292ac05d07960df429691a0a4a310ec664524da3ae346c0d08c7ca48345a46165229a3d21e2a3eac0710faa3364897860719e51f56061922923321f528f9c5e323e548b614282f50022004c0a28429048948a6192807124c645ec65f8285030e01740588cf30dd61f3c37e8325189a01c49318cbf05ea061c02e86950d26181c67b922918d61a9467781ad185603ac08f86d50572055c0ac815b17fe2f649548279223548a60d192198d4a33ba3aac4770ea9468606180bb00ba3524870843b1a7e0ddc1c291a08eab1d5423e9218a44703ac288813ea43311ec0d19192a3eb43846a451f38a0e2b0a115c51d085d05760c3815d01621bac3e787731a2a08ac87082b91a26476e26b91dea387) (q (ReplayFast.packedGroup 6 0x1f5460590e11a86489407582f51586051430587091902445c3e7815b08d6107c35f86fd17d647ec6aa8aab0096444a605cd4518ee46c4238815b23a51f560ab8bef2406030c0388135180e06bc6a781ad03621f54192926322f6061c05b805d01621b9c37487df0fc21b44383872d0efe447460590e122fa03ac0a282f518e234546939291232b0014037517d985e30e491692909817344c17a8c0a97df480c0618071026a301c0d78d4f035a498c64f8bee980f01c49318c072406030c09a8d4f0d720a1c3ea916da2d23302603d20300e21f5409a8d2d03620c94931917b030e01740588c0722d21ae48be916d21c20c94038926322f6061c02e80b10dd21f843bf86e70fbe1b440d89195252234028cac0c3017e01741bb800507ae0f84037517d826a33fa8b6c07122af498c6604c078dd21f843bf872d0e0e45ec0c38c0702860504008914105ea344c69090e125223452603c187016e02ec0ab9141223a455c6898c7121c205640ad8d15180e2f742f1804d085e10f404d51578d1e0bd46058ac321c21dbe352876ea23b3204690911d05ea094c0a2800f047d45068888cc28de31bc405841b1826a0c94038926322f6061c061805d0362067c0d081a30ed2353c0fd8d2d05ea02c437487e10e0e480c3aa90e12446446e61f850918712fd66b08509222d1d566a286a51a7d06c609a8071030e030c0d881af035a14446a78bf52236324c8708d5f244a0bd46a186d50ea9350e62184771871324e0d681af026a0c94038926322f6061c63b8c931a85446e9318cc71abe327a6a7cd4f050a0a1c6898d5f1a41353e9318cc3198e357c93b4bf58a2206c40d681af026a0c94038926322f6061c061805d01621ba43f087070e5a350c8708d5f063e2fd409f800f01d609148be8c4297eb06c4288831f0dce1f7c38881af030e0bd45fa8c70863f1bac3e786fd0dce1f7c38881af00e2498c661831f18cd350e61b8cc71a2603ac91e47558eaa320264fd1f708ee334260bd2772329302e0ab8c7702b2056c6078be1237a446c8f08c9697df0c94038926322f6061c02e80b10dd61f3c37e8135017e331c61391fb057208a42dd8cce836304d4192807124c645ec0c3805d0d1e07ec6968bef0362302c35c828701621b9c37587df0f9e1c4437e8c17193e30fc8ab8c7c993f305c0389263026a07ec1928bef0362302c35c82871a5a45ec0c38509193e438463c91411871327e09a832500e2498c8bd818718ee450461b4c17864a01c4931917b026a34b40c3805d03f62fbc0d88c0b0d720a1c05886e90fc21cb40ab8139193e305c69f4c9f8272055c192807124c645ec3ea81351a5a061c02e81fb17de06c460586b9050e02c437587cf0dfa1dcc37487e10e5a14246a190e118f230e40ac815b18222f8c8de911b04a6327a6a1c137030e30dc29492b298171f540388325036245a409a80c31abe33fa5f7c071026a34b493181fb064a45ec0c3805d03561da417a82850162302c37487e10e0e1cb4901813f001e09145f78d3f1ac243843b74bef826a2fba696c0c30c2a4a9469f92b123e9302e0ab807124c604d40fd81ab0ed20a1417a832522f6061c02e80b10dd21f843969203181634fc6b08c1798fa43840ac815b1a92305c5f485e32236094c1214c0b8ed22fbe28486a5222d1da66898d1b21c2142468a41fba3ee14246664135864a01c4931917b030e01749019267026a317c6258c0b050e02c209ac1fb240601c4931868f1a5a04d43b48ac317de06bc6618d211a8633162f18d1497df34b409a868f0ed22b0c6a79203064a06c42fc86b88ed334b409a8d4f03f6061c3b48bef035e475c36a8c2e97df34b46a7926724060c94038926322f6061c02e81b10d722fbc0588287198a30ce0758c2697df1da46968c328ed334b46a79267240604dc3b481af198a2fba696cd4f03f6480c0389263036606849268cc31a42350c61784d71a2a178c2848b60826b04d46a781fb24ce480c192807124c645ec0c3805d22da468c05891a1036234b435c51a39a9e07ec3ea832500e2498c8bd81870dd21f84383814101d64904617516d826a353c0fd926724060c94038926322f6061c02e813d22da02c466291a1835e465666182871a4133160389263064a061c06180bb00ba06c435c8287184e333426b85092566332437f843b0f760ddc1c2877507920f9c662516d83f6061c37387df0e2230cc5fa91d698671bac3e786fd0dce1f7c3888d4f0faa01c4192818700ba1a3c0d8916918de30cc8abc1b522ae47ea619cd4f24ce01c406180bf017630fc2848c39087646841c28c329a9f07ec9339203064a01c4931917b030e017408d81ab2346330c690828701621ba43f0877f1a86465468a4d43864a01c4931917b24ce061c02e81fb2406348466182870162030c05f80bb02bb10ec8d083851a2104d60fd9203064a01c4931917b00ba04e409a8d430366067c0d0924d185e330c69084d7050e2d842f1815c9a871da40d792030ed21ae40d5807124c62fbc696c287184e333426b860d16c12fbe3b481ab0faa01c48b49267064a498c8bd818700ba02c437587cf0dfa30b495984d71a111da60ab81fb24ce480c3ea832500e2498c8bd818700ba330c6908c71050e05640ad80b1180e2f7437491bd22361f8464882530d761cb48e141fba4ce480c3ea832500e2) (ReplayFast.packedGroup 6 0x108e668807f226232ec1168422a3af475c69a846b242a34da8ebc47308da48546a351d3851232928e6c04b2387124429a517d81d6141615e91de836306c4282917d23861b5468d882f992633ba36ac6d500ea064c17a882e8dab032406886d4905f33bc8708d611a7e11ec143805d01621bac3e787730e3e20bc03386e90fc21cb40258d211aa247345f7859b044a075c3028244a39b0a1c00985f9048920be6b082871a7e012c02e863d0c6a1a3c65b85d103ba168410f882f05720af40978c3ea38714148be8ccd01020c828d1c5d123431684564517d8a0a141c6a44c9380961a3c64983408843327c0438421026f04dc00a51798bee45761f5808100ba2fbc1e683770a46446e95d8438a23334848a88c7aa227344c1a0835719fd350e025868f1a3332ac68c83409a5b0ae41a24d2181023482693c0d708cd348623f80df18e731cc21d4d1986ae32a2662c6b91a41327e01c808a98c7033c6314c9b8d4a3532619c0b90531301e680835719c906c65e592150362185255dc46b00ba0df455d4bef80ba2aee1f583ca836306c46a48d51017a123c69f8bef1a360c846668abb180e45fa55dc68f00960d141f581b11a920df4235805d18662aea649c3571a1130ce15c8d4908d6034403a805d0ee61dd43e787bb0dd61bfc0588283196e0b548fd911a97df06c42478d3f07d60df405e846b01a201d402e81930642333414280b10dd61f3c3b98abb87962aae2cd861286431a3c19041fb81922f620d8d2150c2a07ec0d885090d221a3c247848b1a6a3454555911b09ae149455d8c330abd06c690a81b08fab1a3c03f8251004a1f520d8cbcb03620a146498509032a07ec03a805d2236351c07580d108de02c437386e90dd61f7c3f087cf0f0e1c1c3968773027e18546a3846f01a202f406080b9091e34d41f58bf517de08fa0d8c509026a06c4040848b004e10ea649d21519251f5634a86930d1e01fc1268251018a07943ea4c9380ca07ec0d882851796185403a85091a8e03440ca805d08de02c437587cf0ee61ba43f0872d0e0e1b9c3ef878700ca012c05e80b9091e34d41f58bf5047e2fbc09f80e102552fd602e81d7002607741e5924319652fbe0ab869304a62fbc04c809f00a2117a5f7cd4708de2f8c0428525093d07ee09c813d17de07ec61f804b0d1e2fd468d834506820ae41a3881518fa450c6844c73804e03120fdcbcb03f614245f7813d0272012c347911b1a2a0d141a082b9068e2054631cc791867450c68041fb8a121a3c17a81fb004a008401380c104a249425f7cbef17ea346c603d2091a112fd634782f5199a01fc190d13104a20c8465b4bef80ca07ec2848aab1797122c30a4aab9a2a482468047d581b20a023b4c07f04a200cc245843a83f70bd40fd432581aa03120fdd215036314240258693026a02042458437087600cc1c284670d1e031412880d7197d04d63478cc900fe44c41288cb303ca01c61168c988097030c192804b019203440388bcd18b2431c30a929680e3012c06880c901861a3c0d881a1034604d48e981fb0c2a01c43b48d1b1a92358417a89368ed301c40fd804b01920344061813523a606c40d0868f0ed22b0c3ea86a519891f560fd868f0ed2030c02580d10c2a06c40cf8c431aaa2ae426785271ab6154c55e476980e2030c02580d1026a18540fd80c923a606c40d0819f05ea30bc6908d150bc61da48e68d188ed306c40d080c30096034409a807105ea345c3ea8d1280e3030c03886150362068c0d09263228107ee02580c901a2030c09a91d30362068c0d087690c2a2fd411581350362068c06180710c2a2fd493181fb03421da417a868f0bc622f23eac0b722b9107e2a984b2826b06c40d181a1033e012c06880c900e2498c3479203026a450420f82f515862ae455585e30faa0cc2555cd6109ae310a20fcd1b185e348468b8bdd09ae431c6628b60826b480c0d881a30342012c06880c9083e1f541988509026a33ba3eac6c50d4a1b565f490c71aa11b165f590c71aa90cc66a6822b8d4a352209ac07124c6012c06480d10362068c11581a1083e0bd40cf833101d6480c052832522f60df42848d6117d2178c09a8c9b237a06f4927441f9a36345c5ee850922310cc688d8bcb218e30ea115cccd17aa332c28490c7199106c602580cf00e231ac0d8916918dd06c602580cf01922f3c0688c7b218e31e4038926318ce480c64085e30d1e31c40d882f506f62b0c639842108b22aba0d8c04b019e03245e780d118f6431c63c807124c6319c9018c810bc631ac052832522f631c419882f518fa06b461080eb026a318c0f1826d22f104d602e803d03b61b14122404b80e20c940618135009631548708d5f252d012e09a832500e2498c8bd8187018601740d8804b033e06840d18d4f1a5a02c437487e10e0e1cb43bf86d51abe08ac0a0841f186508ae36a90e122820c7c8be80eb028a0bd468a85e304550c7e621831f1a411b5661b8cc71a260c7e07582f50289012e0d88135064a01c4931917b030e030c02e868f180e06bc0d68d4f2406012c64990e1063e107c38387e10dd202c46a1922505ea2b0c36a860b1901107e0a0814301d60bd4617431f818601c409a81af1a9e0c94931917b030e017464f831f0161012e9018c07035a06bc0d88135064a01c4931917b030e030c02e868f17de))) (q (ReplayFast.packedGroup 6 0x31de2d085f916f52f7e236813700ea01742458d1506fa2f7c611caab15752f7e3b887730fc21f3c3bf86eb085602c422182830ef32f7493c8cc2826b0fac23683c1092a01d4025805d032604d4360849301621b9c37487df0fc21e1c383916d17be308c06080bd02561de401885372235308e0608137009631da5efc0750326017405886e90fc21c1c05e813702662f7c190925f09ae308c1168c24a2db1bac3e787730dce1f7c36883eb08da444e02e9195079104d60c980c1017a11b403a804b00ba1a3c09a911301620a141448cb71942135c1288c25005e04aa3bcc0b90182190431a812f03a60da416e41358916064c05e83eb08da01d402e868f22da02c41428289026a32841be9279049a0f245e982530ef2110c92c8c9ea2db017437486eb0fc21f3c383877303620f22889c48b08da1ba437587e10f9e1c1c3b981b115562fba6a1c0c118ef04ac362c193017a01d4347802f01c203c4128814502820bd495441b1832604dc03a801106fa051417a8134826f012c34781b10d8a04dc06380cf0192034463b9251234645441a0807b18f60d5c241813c9a5b18546624d198162461c09041378362012c09b853498ef345c8548c7098cb04cc3478189239e31c45e8c2d506892abe06b9254884342a48a88d168487020421d413da22a031209bc1b1091a04dc670804b0d1e1b140d8848d222604de0d88483026e33a4025868f0d8a06c424181371a2e0d041ab8d04826f1b140d88491027a04dc8978cd8826f06c4248813d0d8a331409b828709121234234807500ba18f431a85d119ca090c058813b0bfa46ca121c6eb0f9e1dcc5578aba827b1b140d88489084204f468a91691a0104f609e86c5036212446628137050e02e403a868f0bc6090c2fe8ac88487166c55d8771052a1f84129872d048504f621081b109121b14025868f027204f42838d15068a0d048a882b905aa0d1c5e7cc79102a30e2210c6c5036204dc244804b0d1e10845e78d1506820d5c6804bcf8362124431a848d0c7a17443628cc500961a3c2f18ac90b423462210c6c5036212446628137050e1224234807500960174347813b01621bac3e787730e3e350c0ee85a11576087c6968d14826f06c424886c5026e1084931912f198510860d88491026e1b146628489091a11a431e86350ba232fc210813b23662abe2d08ca48843108436ec28b194904de362813724c645b466141378d8a06c42488cc509121234241846900ea017431e86350ba21b749208aaf026e49e46618ca122a20a2c91191fd0d9104de3628bdd026e45440c48bce955f1a4c041844308c61a3c556caaf0c0a2ab236ec6c5036211a403a804b0d1e04ec09c8bd10dba04dc93c8cc306820d5c66041378d8a06c42488cc5091211a45ea813717a52f4636281b1092233142448469199232cc09bc28b026d1b7601c844301121b743f0878923c11b160d8804b17a2033c06886c518ca42a48808c769a570af42f18a4298cb14848df4aa78906123469b46c583622f4406780c901a2468c03d9251249a0bd4063804b0c7a18d434783c1244a14cc92a861518ca1b142e890c7086e31ec65a84530a9216846958411154d495603380c4a44b06c42449224a3472f948548bce98cb0f0431e86350d1e18542e891a3215231e46408c650bc646828d1cd471aaa178c8d1525198d642a4674524da48e42a46339279179d491e5f2927919954916668927917d548965e880d10362120c2838d46a3470f0431e86350d1e468c65a4d2b87da0f9c6954bd18362012c8ad8bd09a4f0fc424f4bf9810210ec1c28027086e1a4c6908d2701892f460d8804b17a211a429a4bd18362012c5e88bf8a2fb064c03a917c97eb12342488d4497a306c4025853517a20a1403a819300ba02c437487e10e5a141c91280670dd61f3c3b982f50362120c6a383eb17ea08fc1298ce5248702e414a5225a44a17d41e08bd105ea18f431a85d10a0e49068e391b2a44b06c4920924300ce2f4414280750326017405886eb0f9e1dcc37487e10e5a1b9c3ef878705ea06c4025868f244a2aec8f0859b087a109422192a31062090c29a82530172124404e8beaa48306c49209243a41e3532920cbd1050a01d40c9805d01621ba43f0872d0dce1f7c3c382f50362489402591e1084a091429a81dd092232ea912c04b0a6a481624184911aa947861f59247093d2f460d88bd10096456a5e8c1b10096473490291e1051a064c0d880750096017405886eb0f9e1dcc5e8926319924894641cc831933012c29a4c83a4c6120c66585fd15752f468f0828d032606c4025923d026e2f445fcc507220234d25e8c28d03261086672807500ba02c41be842100fe1ba43f086bb00ea01743478251003a00bc0eb81e5190600f400a80e5022a2fe2210c05d01621bac3e787730096168455d8535090633a209bc07f00ea017405881b100961a3c92f9279049a094412981d7026e440469a86e90fc21aec37387df0db601d402e8c9717c200f4210413780ea017405886e90fc21aec37387df0db62f4401e822d19662f4c1be813697a31ba43f086bb0dce1f7c36d807500ba32645e8837d007204de09b8086a47b0a3403a819300ba02c437587cf0ee6012c6648ca1244648968808cc6a447012c2d08abb199648262418534a3c306c48e691e0a40b44048d851e199ee) (q (ReplayFast.packedGroup 6 0xc746968be9092a4544348855f17b6324a5f4c04b0d1e0d041ab915118dd2f6e09b853f192d04d6038804b0d1e0d041ab9151026a06246374135826a01c435c868f00960d041ab8ca9009601c4347834106ae0d1c8a8807500ba0a2c05886e7045a1f7c6378c8d0e2249840da4135809601c4347834106ae1214682807122a212445ed848f0d1e012c1a08357026a33fa5edc195031231f209ac0710d1e012c1a08357195201c4245868f00960d041ab8075026a0a0c5558d0106fa2aec347804b06820d5c09b80750ee21f843bf842b0886330493c8bda826b012c34783450572017405886eb0f9e1dcc38f8aab17de004c10f407180e204d468b80df026e012c5f48615198a302c689806921c2326668a80c500fe48744284c0b998a32ac31e86350782446a5f4c071026a345c65581370c7a18d4240848522da344a09ac04b026a11a429a8be8886f11a40258533026e04cc34a91b11a6e020421b90c70a6242a42a384a50302348c6058d3b07e625525f4cbdf254a358423d847723ea1d525efc4690c2904d609a8071193204dc31e8635090612342489205154e446c65a4135826a18548f1819300ea017403881350c2a1b0405881370d1e2f7c1e090e117d2343c17a876f1585343e034804b19371a946a88ccd01be0c825f4c19300ea017405886e90fc21dfc3968707026e1a3c6aa8423222e037c17a81dd245a10ac4168143047e10f4042815704a6027c5f54bdf8d8201c409b863d0c6a17443aa8c770dd21f843968707032604dc03a8d550846037c17a81dd0286051411f911d01ca094c60e816122ee2faa09ac071026a1b045ef875509022f866a886a51aa92f7e31e8635078217448f1819300ea017405886eb0f9e1c7c05e81370d1e2f7c2d08ac105ea0cb43528ccd234e087a5efc19300ea017405886e90fc21dfc3968707026e35846aa842308fe326c17a83d7a45a0dde0a1851d085504d6060819300e204dc03a804b00ba190431a848b090a123c6a38d51196a34dc14480b10dd21bac3f087cf0e0e1dcc55591a51876350c85a82dd025d01c609a807108d23262038c071195604d40258535026e01d424684910912344c6628d150b420df455d8c910ee20cc63f0877e80e301c4234846d08e211ac30a911680e304d402580710a690c8603f80c48457020421b4071832604d409b807500ba123424884890d8202c437386e90fbe1f843c3877f00e232c46598cbb06fa488c8f0407180ea064c02e80b10dd21f843bf872d0e0e18d4248863d091a174424480c1026e01c469a8bdf066210aa038c0750326017405886e90fc21c1c09b804b0d1e01c417a81451582038407585a10256310a038c0750326017405886eb0f9e1dcc211923d0b42497c55d8070826b125409b807500ba04d4190831f0456346c6558d13032a438468a86150d82331405886e90fc21c1c3bf8be119210c7e237846b232508ae19081350c2a1b043aa90e100ea064c02e80b10dd21f843bf81371a1e0ddc5f4822b032601d409b86e90fc21c1c17a814501c201a4025812b063d0dde1f0806906ee0f5a687d0e10dd21f843bf8707032604dc03a91a31ab60bd40a181570456012c3778d111a1d356e8708be98dd21f843bf813700ea2fa42114d1181b6356a190c135026e01d402e80bd08d20c8468d8d13032a43842478d150d82331405886e70dd21f7c3f086db0efe32440028d11198611062f18441085d34463479279049a2f74129844301153246948842b1986110c93c8bdc97c3438468a813700ea1a4c1bb801106f60504688822d02ae347c64883ff0b1a015c8de846307710c862348135026e01d402e819317c21b0405886e90fc21dfc3aa90e123660c845f4822ba52208aa5f4c6a51a923334215927908862fa2190c13500ba04dc5f0846900ea064c36080b10eaa1ba43f0870723c60c841f086eb0f9e1c7c06083770022004c0a283db0b360cb410f51b38dd21f843968707032601d488b8423245a46ca8f1ccb70d4a32ea190d0e10dd21f843bf91a323661a9423480bd026e01d419051b38dd21f843bf8707032611a405c80bd026e01d488b842308560bd421e843f0886050c6998beb02ae014404d4321864235249488ccca3471b9c3ef86d12345356e1b481ca992f17e45b94be1832611a405e80750d1e122c2478d3519620a2405886e70dd21f7c3f086db0e0e1cb43bf8bdf085600149168cc724f209345f0825301152f7e14480b9017a01d421e843f0886348c5f0927900a2331c8f1809c8663064c03a922d198e08b492f8c96826b04dc31e8635078204d430a85d1066232ac63b8cc4866304d430a86c107d611b403a804b00ba064c05886eb0f9e1dcc5ef91b301b60cc4639c08118e50cc637587cf0ee61ba43f0877f078211b409b807506622fbc6ad91c70b4210ac911d29108862f4e650927917a5356e236813706621ba43f0877f07d601d43478d611a9a108c266842b05ea356c21f8d63154a102c699433186fa0cc28d9c46d0c2a1bac3e787730dd21f843bf86e70fbe1b4437791b3010210ec1bb85fd17dd46ce1f5846d078204dc03a91a317de471c2fb84308ddf1254348855f026e1a3c6b08c81084614fc37751a380ba46525efc3c107920f341bb837d0486471c6a64135878204dc31e8635026a346c655819517be45b6662911b8ba2) (ReplayFast.packedGroup 6 0x4dc025823f220210da1bbc14308d20f0423981b11a4218548d841b197f2351a0a1c46908da11c423591171abe2fe469a411180e2012c0a18111032631948a88421109504460a1807124c6019c09b80750266012c02e86950d1e04440d8915106820d141a382b905aa110430a86b90daa0a1c05886eb0f9e1bf41bb80df1a42031403d88510302178c40c8c7902b62f8a36ac04b1996319c61380df01d6031440a807b02b62f52220c07500ba108c306828701621bac3e786fd06ee1204617437780ba47ec61d41b18222050c038926300ce04dc02581b10c2a1bbc22083770da91bbe68b8cc501be348464c43778d1e0dda36aca3b19a106c655381b10c1a1b54352823e8dab345c2408d128c1b06c46aa84811a89108e6658481198d06c6242848f1a6d044609b804b0d1e04441a282b90362185435c86d5084614d441741b1822201c4025868f068a0b5415c91510286498c09b807500ba06c435c86d5084620bc24184891996351c143860c8dab0444038804b0d1e0d1416a814324c604dc03a805d1876309c6908287187218360588c9106621ba2211c07501d6135c5b0860d23bd06c603a8691092212140ae855f199630ec63780eb09ae2d8411e91de8223050c0389263026e01d4025805d0222185460b80b10dd21f843bf81b10dde01c40a181110c2a019c09b804b0d1e302c1bbc2f5105a1a9406280df1aa904460a1807124c601d402e811102ba305c05883771a2e120c68d43778dd21f843bf814302ba01c4931813700ea108c36a8483091248146488d4682bb12442428d508223050c0389263026e01d4025805d02ba305c05886e90fc21dfc08881b19986345c6628d21192234520aec075091612146a38d1719960df414282f501621ba43f087070efe0dda0a1c0710096050c0ae819318ca454429a884a82bb0574038804b0d1e0d1416a82b922d20c740a19263185a34b20aec14300e2012c0ae81b10c2a110468d91011a2511069318137009614d411fc68f1a7e33346b090e105ea24dc6a441b180ea01740a1807102ba353c05886e90fc21dfc9318137036208fc220415d828601c4931813700ea012c02e815d0c2a305c05886e90fc21dfc3778cc3198a32445fc8d148ddf1ba43f0877f00e2498c02585350dab04dc03a8d61199a1b546488d4882bb050c038926300ce04dc03a805d0362305c05886e90fc21dfc11f8cc3198a324468a808102b908fe0a1807124c6019c09b813300961a3c11f80db018a20b43529288847f148435286ee836318540a1c07124c6012c34781b1063a45441a2916918ca0ae416a8143047e30b435c4c2fa3f630da616c07500ba330414380b10dd61f3c37e91fb185908fe2478cfe828706c4038804b0d1e0d1416a8341068e0c748a88c6522d2498c09b807500ba30bc35c8143105e122411f828701621b9c37487df0fc21c443bf852d0a6e32440dd8c7899230df49484c83879200441be8125187108fe038916922ad050e1f5813700ea0174290823f050e02c437587cf0ee646240a14c2f836201c48b484911a1206c4038804b0d1e0d1416a8491092a4544348855f063a3194931813700ea017411f8c2f016231bc11e8b730a4e2d82637c68f157a149c55c4c2f891606c4038804b0d1e0d1416a831d22a2319402e86eb0f9e1bf41eb8c3901d6308e26b812087af1bac3e78773184508fe24a86910abe319c613853f09ae2d6a0d8c23f0362064c425848d1a2506c611f807124c606c460b813700ea017405886e90fc21dfc1eb84419986344c66290e1088234521ebc07124c606c460b807500ba02c411f81370d1e46cc35283d705ea1cb62fc8ac287af33342468cc6847f01c4025823f032606441eb8c2e847f01c493181b1182e04dc03a805d016231bc37487e10efe08fc68d8cc5091234541be8c90847f01c493181b1182e01d402e80b10dda1eec3ab86eb0f9e1dcc37487e10e5a1c1c63780b900ce04dc21182f5028a00440078bef047e166c12992a68847498c66684890dd61f3c3b992630846320c6644c6f87d606c4038813700ea012c02e80b10dd61f3c3b98111198a31bc1ebc3d719f131be61784d702872d8430283cc822301d402e80b10dd21f8438380b900e2019c09b8c0b05ea4a6c0a181450d4a34cc0ab80e101ca307402a811098171a9421143d780ce0b2c111802f026106c60389263026e01d402e84910916123c42581b11a26331c69a82f5050a02c437487e10e0e1cb43bf83d69097064c0ca8d1a836301d402e884b016206c4605828519f1302e038926303623302425c48b026906c62458491017201c4931807500ba06c409a80b1216631c41428c66836312540389263026e01d402e86910366157c09a80b1036214fc68d8285199906c63478abd16e608f41978cc2826b2aac37587cf0ee61ba43f0870715762fbc0d88d1480e3012c038813508d2212c30a86b9254a11ec23b91bf1a4246c45edd1011a91212e234846d0a6a0c7a09ac0710d1e012c1a08357222a04dc09a8bdb109632d406f8d210c2a031465986b900fe21442f18ca0909701c409b813517b6185435c868f00960d041ab9115109633fc68290e101be3404062807f10a2178c660484b97b604d4038868f00960d041ab9115026e18f431a83c10c2a1ae42e885a11a0a212c06f80c497b704d4038804b0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c461b80e10dd61f3c37e811f10320af465841b180e21244220848b08d202f40a192150852012c34781b10c22315c6a48077050a084c0aa8c3901c2135c55c86c9865a477a0d8c6c924c601c4248844108d2030405e92150852012c02e868f0362084c0aa802f01c208942cd8abb026e1dd414287bb199a309c37f8c2283631b2493180710922110423492150852312c14281b08d9301c42488441091611a405e92150852012c34787d51966184462b8d49051201dc36447d580e212442208469017a012c34787d502aa00bc128882d050a20be1448ca0905b4854412c42903611f560388491088211a490a842918920a240d84143a42a10a4038804b0d2a1a3c0a18c511a2e01f48a58155004603cc36e8071246a314490d815100ba11a42458491091e345468d87d51a251cb603e914b02aa008c07986dd904a03120a1d2150852050c30a442980e2012c06780c901a231ec5f2871b18b1050e03884910882123c2458469018202f40a1828500ee4854025805d0d1e02c437587cf0dfa10a440c872d18b2057410981550dba30ea40cc071009601743478c550426055461b802f01c249d408f472d80e2012c02e868f0362315c6a4821302aa30e436ec0e1184510a60a18077050a01c4248844108d2017405886e90fc21aec247848b017a4854214872d0dba351a214c07700e20544025805d0d1e31546588d3502aa077421480e101e6005401d8c0e8e5b01c42488441091611a405e804b0d1e06c462b8d4919661b2610981551872038415e91da82874854038804b0d2a1a3c39686c924c6332c625814300fa452c0aa80f310324954412c0d701b6061240cc0711896084c613868f00fa012c0aa80f317f600ec0a8805d091612442478611199a1b543eac4290edf0fac26b806f07921d568ac86d08c1701c4025868f18a2330c03e860a8d9318543968071017a122c248848f0d921b54308844105121b72396c0c901a2491a36ec07908d201c402e80b10dd61f3c3b981b118b205745558213234a30ea36ac07100961a3c62a860b198d1b26038804b0d1e31243058ca08c2301c4025868f18ae3324305d19d02a911060cb819b187e084c62d41b1955604de02e80790d922aea038c04b026e01c406380cf01a206c422081fb18d633a403d90c718c604f435c860b19c212043ea8cbf0bc601b43968b0e827b12148a1813c888306c403880cf17d106c603880d1019e1b74220813700e21d5436e86d5198a034402580c9036234843088d148dab012c09b80710192034436e81b10daa34843aa80c70d1e0bd4561882d24aa120c3b7804b026e01c406480d10dba06c406386d50d1e20b492a84831ac201c409b868f00da2a942518c6e8dab1d54025813700e2032406886dd03621b545ee8cc5218e34542f1877f0eaa1b74662804b026e01c406480d103622f748638d150bc601b458784031a3d1dfe6558cc50c7a18d42e88d130b422dea3bcc7c70ece1d941a746d58daa1d5603880d10dba033c3aa8441a4a211023aac0710192034436e80cf248a49343bc875524c649f23aac07101922f4c06780d1249a1b74922804b026e1dfc40c875500d2326a40cc63d0c6a0f042d085d11092326a3bfc04b026e01c406480d10dba06c431e86350902174463b875483631a3c6748d171aaa491c17a86a5158635442f18d47091206c2396c40319e51b7690a86dc8ddf45943b846dd80e203440648ce91a2e491c36ac2f5026e1a3c45c4427923e109a18fd19919ed08fe8f28cba822310f42574071822201c409b804b19d208fc18f8cf70c1633848cb84810faa32fc308c5e31219182e8978ca519ee1a5431e86350d261a3c1e085a10ba22dec560822d191208d42f1823b19ca275c863827c847f01c411f831f80e2044490a8ce882230444236847108d60c7c8e6911688430bd415e8a3c82230444038860b0c2244bc8b18ce1084201d4025805d194a1b540588195220233ba36ac6e90fc21dfc65690e119ca04dc03a85e3252210bc1bd849719ba33cc1ff8b0e8c2301c4305823f826e08fc038807f2262329411a8cac8c170444038813599c2123c4128610822301c409b863d0c6a0f0409a8111225e458c2e88c771949044603881350222012c29a844199b20dde90c8cf6826b1854088c071026e04449318135225e08fe34792650e5a33da09ac11100961a3c248813510962f448bf413589161244088926307d601c409b804b00ba1a3c09a834505720b1c16a823f06ee10dc5b0823d15710dde1f5807500ba02c437587cf0ee61bf46418d0906ee4a7221bccef09ae30aa11fc3c1199a3324613837d228a135c381927f079104d6245807100ea017409a811124c601c465f4111878201c409b863d0c6a04442e8823f032606546628ca519de441c2d0848916f6178c672423f80e2044421080750096017434780b1047e1bac3e7871f086e0d148b182b923e2329221bc071022208fc11a8137078218d431e85d10d1e32949328cf70b422b02210c6c10dba458a088c071092204440ca8cee822301c411f811107af0a0c652411180961a3c08883410916301c1bbc07500ba0f5c058423f80e2441a088c48b00e23364038807500ba474c0884135a56e044609a80b080e304dc025807100ce498c088846902860ddc30a823f198a11dc0d880df018a182c428423fa54a) (ReplayFast.packedGroup 6 0x1a3c046804b068201c49158c4c847f08fc046807102a20c7c2fd86b8863f2f7c11fc1b10d1e01f4025815501c200bc8a581570426023402e8341068a472412883470572206403b80b10dce1bac3ef87cf0e221bf40da811f184106c60d88143811a01c402586410c6a1a3c1a0834506ae48c4170408d828633640a1808d17960204025868f03620554018843b09120dda046c07102a2182c18f9263065e084c11f860b063e498c197868f00fa012c0aa80e1005e050c0fd821324ee01740468c39199201dc30680b108d24a9429a8d488c1b019c282c05d10590236305831f24c60cbc347807d0096055407980e1006200bc0a181fb042649dc046805d00f21414058846908ea11dc891450580e20544931806700ba1bac3e786fd0a0a178c93a91ec8a0b1b9c3ef86d100ce017460e8d45007601bc1f08d630b760f6a18fc08d028601c402581b104260c7c0cb8441220230da18fc143011a465c30586c1028606c418f80790d1e01f4025815501c207ec109805d01621bac3e786fd00ba30ac2828ca4811b182c0a1807102a20234931843799ca32fc2f18cf6811b182c0a18071036210dc22086c9011a1b5221bc1430c161b040d8868f00fa012c0aa80e1005e084c0fd86ff0a6a182c3608143036201f410981fb0d1e012c0aa802f01c21bfc1e091b100ba1cb405886eb0f9e1bf4306860b02861b040d882130d1e01f4025815501c207ec1e091b1086d1cb631a83c10c7a174403c8d4d187235248e384d7108510de672916b185610dc03c91de8dff1a3c128876e8c17182c30a46c980e2012c29a844083f7012c067919b03f5183661291dd0241182e0a1848f19c2050c34780bd009606c40aa802f04a21b2407980710922110424280c10c1608942cd85b50c191b2695b8cbe8c1b1bfc6a9460b828612146748ce508d2050c8e98071092211042428824836301c4626414380e20544025805d0d1e050c0d88c51246a331403e8155243600c43058077050e178c68a90e10876344c234847f091210a468b8d1b07d606643c8460b8c1606c60d8804b0a6a050c0d8804b0d92108e34a868f0e590cbe03892948363050c0388151009606c436a8441065e498c93b87d50c1a108c2f187731a6a12046a347d58182050c93187d504261a3c05e804b02aa00bc070914b02ae1b5423486410c6a088c15c82df109234842148d511876332c26b807723bd212605c807102a242d414c8347103221242f18bce9093310c40a8c809033309c40a8c668fab01c40a8804b18b2317c6909212865f06c436a832e8ee743846908d368dab02f4038815100961a3c2419205091231646a381550bc600bc1288cca865f050c0d8804b065e34845f0432f80e211040a186c1017a0544025868f065e084c0aa802f01c209443b780cf019244443ea85e318f21c6c5f1432f80e2054462f8c4914ae484a0d8c469018202f40a180710096017434780d103621b54220877324c649dc197821302aa00bc07082251032106c87091f7186e01dc058882d84461bac15c91909033498c038849502a2124c2dd8ccf1ac6178c6a5477380e206c436a844102861b043b946d5817a01c40a8804b17ea440424486d50bc634d23b9c0d108d202f4025805d0d1e0cbc1098155005e0384128876f083643848fb8cb1186e01dc15e91848edf11a4038815100ba1dbc03b80b10dd61f3c37e87730bc632cc2828c388ee70174621850519751dbe23480bd00ba18446508c2700f20af4058918723d90cbe0688469017a01c40a8805d0d1e315462f90e12426315c92f9279049a01e46238bcd04a602c401e8443236a022a0d8c0c1017a050c038815100961a3c197821302aa00bc079825124ee0234112859b0362122411f86ff87d6034423480bd00ba04dc3088c1100ee00ec3c841b182860cbc04680c10d1e02f40258155005e08942cd825124ee0fac068846900e20174220914100ee02c437386eb0fbe1f3c3688773232a0f2a046c68f017a012c0aa802f04a20384109807102a2023424481b1047f065c6218c390bc6309a0d8d27701a211a4038815100ba06c436e807701621bac3e786fd047e01742d08c430a0b0af408f41b181a211a405e805d026e353465986110a0a30e2046c2130c6a0f0431e85d10d1e02f40258155005e094493b80e10062452c0ab83eb01a21254234807102a201742208493087210f437f81b1228201dc05886e70fbe1b6c3c3849f0a6e14fc637823b011a1dbc2fb87d599021c6c5f5476f8a4e2d7a37fc071088249dc02e8d61199a32dc61f850580ee077415e9182836349dc1f580d100e2054402e81b10dba01dc05886e70dd61f7c3e787870ee6127c8bc85231886141465d46dd99a2168465041b1a4ee034402e929f00ee06c2197c07102a2317c36e9263065d1b760388c5f02a2312436e832fa426122419746dd80e2295a364c07118be0cbe3528c5a836302c437386eb0fbe1f3c3c3877322b9050e038804b0d2a1a3c90a84290286314468b807d2296055401180f30dba01c491a8c5124360174234848b0922123c68a8d1b1a260df43b741438c2a050c90a842900e2012c34780bd08d2122c24884410dfe06c462c815d1a8e084c0aa80791876038426b8ab9065e1b2237fc071092211042478469018202f490a84290096017434786d518aa01dc142821302aa)) (q (ReplayFast.packedGroup 6 0xc7c52441b184024282097c1330546084c03e804b0d1e2e7c5db8b97171e0a240c682bd025e2f142f18ba304a200bc88281a902b904be03c806100961a3c90a8bb9026a11ac05886eb0f9e1c7c555821f03ae07741288ba280e301c493181b1025e184c2da8c5c8363050c0d8842981b610a414c443b833e031221bc033077910a602583691755108e2da861287af078c10742fb816e02e429a41b1811a0f5c0d8807124c6012c3478bc505f62e8a0d8d20f03610cbe0258bc28363012c5d781b100e2498c90a832e8843123c6af432f80962e8c17a832e863f0c8c18f43d780962eda126c07f0d2a1a4c347915f04990dde37680b080e301c40a1c04b174d01c60258b9300962ebc0258bb706ee1b0403886950c8218d41eb82e50842068c0a1925f24f2060403a804b173e2e3c5e28b9717362e1c03082bd08ee010c0ad80cb128a46dc212893e8287190431a83d705ca0ddc0a1442186ee06c21ebc37700e206b40d84377a40601c2197c6910abe012c34790ad177e2ee45cb853f15790c7e3478a43147a109451b42fb85ea47ca0a1c04b02862e8a11ec04b178901c6038815180962e4a038c071011b012c5d7407180ea0234347807100fe0944012824d04a649e492f8193047a08fc0258151176d08fe06f8481018905460258bc508ee2e7c0308150847b1a3c038807f04a2009492f9279049a094c0468075032646c48d4804b176e05440d8823981be07ee24180c48363012c5e2815d8d4a2efa046c04b17261854247804b175e01d4046921500e201fc347824d04a649e492f91a923ae012c5db815180962e7c5dc8b9b170e0a240218443019a04f6938808a80e318f431a868f00e202340978193109634546558cc3198a44042f185d11a261dfc2d0813b159102360468c51241e1102046d20f109501c60258071011a04bc09e815d175e05446a686a517b50546320863502a105760258baf0c6a023431e85d1027a04bc320807105ca1a3c17a815d196630e46a691c7057a29020aec13d011a04bc320863500e20546172814385ea012c3478b9f171e34ac5e2413d811a04bc320863500e20b946618cc91942309c66882bd027a440493e413d8c7a18d466385d10dba141c541408d80962e4c0388129241e190431a82e500961a3c5cf8b8f175e42b42104071825201c4046812fa5260bea046c04b0c7a18d43478b9f175e2edc5e282f50bc62b0c85691010ba246845da407180e2036c03286410c6a04bc85982dc80e34854046813d18b2311406980710c2904f630a9215025202342488071027a05440a18c7d01a605720a8cd4701a631e20a1c2f50d22157c2848c6e827b345c0698c70826b012c5cb80d3177104a60258ba2811b02341428283195502364178cc280e3123c8d4849108d245ec05886e90dd61bb43f087cf0f761c1c38f875700e230cc248804b011a0ae45c9804b175e01940258129215a1b12046c347091e46a409a8749011a312209ac48f235232ac046c1dd1556087a038c6e90fc21c1c6618cc9189633342848d4280971a3c025808d026a01c41a08345068e0ae416a814302a245448e7813d0912108a0a8c14300e208e4046414380e202340a8912f0096050c03e806722961a3c1a086910d2a0d1416383750386031424882d5026a30ac0cc8cee82a3050c046807100961a3c1a282d505720d041a3926322a2108c11e813d09221ae20a1c08d00e2012c347834505aa498c09a9181241e0cba038c08d00961a3c03880810362084c0aa8031087612241a0834523920d1c15c813c80e3012c34781b100fa055401782510362050c038815103f610da11ec13500e205448fe85e3240107ee046804b04261a3c1a0834523920d1c15c91c3027b1a3c03e804b02aa03848a58157042604d409e8815033231f209ecc21031e30fa09ac08d026a04f411f81fb04732f2c89741fb811a04d409e823f00961a3c1a282d505720d041a39263010245441eb914b02aa1414211815701c2122c40c82870d7104f6046804b019e034418f911903f504d6046807102a2012c347837724c60d041a2834705720b5409a842918c60c7c03e914b02aa07ec0ab80e122a2485440c85e30d7104d6046837700961a3c1a282d5058e0d0493186950d2217ec305807d2296481c0ab823d225e0dd438d81c3027a02a4038815117fe32fc5ec813519d200ec11c83eb243d08f6347860b00fa012c0aa80e12296055c0469207068a0ae41a0834700e2054434a869122a2108c40c8185050e08f411c86b9117221cc90a8491012e157c45992111175182e046807102a20cbc625823d189a454490a861518b2311460f86910d1e12442478c5b0abe4ad462a45fb811a0ddc025868f068a0b1c1a0806700ba1a5434883d700fa452c0aa80e10a0a0dd40e180c508d217ec058807700f218422fdc08d00961a3c1a282b900ba1bac3e786fd023e0234025868f068a0b1c03892328a0b1a3c03e804b02aa0384017914b02ae02341a282d505720d041a3926300ce01748a88423103202e42348077229a02c42828c2087af02341bb804b0d1e0d141638071189d0dde04686410c6a08fc18f821303f643f4946835705c10c7e067808d00e21cfc622423f811a012c32086350d1e08fc1a08345068e0ae418f807d0426452c0aa91c905c2055c01780e106ae09441eb8818863f) (q (ReplayFast.packedGroup 6 0x14404d4c5f8456090c1c2846698bb47143b841fb834603740fd4c5b80be135c3eb90d502493166020805f019631540468c57a2ea1b6a62ac163010d314e326820e98a300fc1f383cb189f1d540374c4d9896402c1f98ffe98970f9c1f690029893069407c814c988f17c42324c45817218525ecc08717b206da621c197057a047a61fc0cd008a111c0454c3b809a045261cc5550d451b2620686c88b83037c14a45bd8b7a1704324438f871e0e343244c3780ee0a148aa4c2f8aa612aa616c357183d30ae1c483b6984f0a64612c36f06ce1a8a611c48107b109ee138827a9843036c1ae8290983f037c14c4c1d87fe0f6260bc06503560312608c58d0bc1303e029891f0f6d302e1b186a2980f00e41f8844700de2ffe90b808897f706b40984be586820d0c18a8be48877019421d4bf981be12ba5fac35d23fd2fbe0d081ca97d70a1c8d74be984e21a8a5f2c2a521b92f8e0d7823897c306bc8604bdf86f20f225eec12b0062435a5edc1b701122f668e2871297ab0e241dd4bd38922185a5e8c48d05452f3e24683dc979b1bdc36f4bc5a452127a417c1ab105d2f0e1c18bbf891a435a5dec02f0229212e8f486f72316212c0374bb9853e0bda5dbc44701112ed6019820e9763120486b4baf856243e45d5c75f06912e9e2a181b697470ffc86b4b9f8b660a8a5cdc58d13ed005609090d300292e5e06a81ca85c703541714b938b1a1a0c2f0427584ea09cc3514b8f86b61a8a5c5c38321ad2e1e34184fe96bf135c0924ac98efa453a560c54709652ae6263810a9557079c1044aa787060a8a552c02504112a0e179833c94af1b0c39e4a4385720ba251ec379079528ee24082a284f7116c04e427784f61a8413b49f787060ffc1dd49d7809e0354139894582f2026249fc58d077518a63cb8628926f06ac8f3491f805e045a45dc58d041522ce06c8459013921461c183ba9097042c271812087130e241c386489093013c13a845d0139210e06e84ac905f03c409546c98d06177a171c4b30d9212ba16dc2db0c760b8a0eac01f03a904f6039813c8c1f0a2c307482d819646da412c06921a104de2398136903301dc8e547e781a2349a3f1c07919211f86144917c8fbf018c8f847d788ea46923eac073243d1f3e32590c48f9b014c86f408d8316023211fc069047d1f2e0c592b28f9311b45f747c580e6327a3ddc04b21591ede02982088f630fd486c406f80ba01ba09fc075027d022e039808a848301dc120414180ea05020a2c07502890f2e03183ca810f01cc043442d80f210b21e4c06307910f3e03183ce879b018c1e6421f80c2087a092c05f0249048602f81208247017c091411f80be047a215c079085510be03c842e811301cc044424580ee0912218c07908611e9e3eb87ca8f2b1f5c3ca47278fae1c9a3d0c7d70f4d1cd63f187348d7f1f3c35f46f78f9e1bda3bec7df228d1ade3ef86b68ecf1f7c3be47658ece1d923a9c7670ea51d163b387448e771d9c39d47978f421e5a3d7c7c50f6d1eb63e287ae8ef71f143bd47a98f8a1ea2361c7e70d851e6e3f387b08f1b1f9c3d6475b8eb61e323ccc7bb0f311c5e3dd87168d771f8435d476b8fc21daa314c7cd0c511b0e3e486288a3f1e6c28f40158d86005235fc6bf00291aee35d80148d6f1adc00a479d81d61e4602f91268dd30624374468d8c961a323c2c64b2179092603f82488eff037485c40a180f6028204ec07b0139164e32685928447019c1114435810210d221cc0810871089e0338226844b019c112422980ce08a2128c07f04a1092e03f824a849f01fc12743098d1e0c22342c64b0d090f6603483d882630194098409b80f6026a04cc07b0131027e03d809e8257019409545918c9a16422ccc64d0b31165632685948b2f19342cb46878c961a1a345c64b0d151a263258688861f1a3c187430b8d1e0c2a183c68f060d1dce03e9090829f01f40a7414d80fa05320a9c07d02a50f6e03483da87bb01a41ee476f883604ba18fc07f063d1d66025919e8eaf0e2c865474f80962efa3a4c04b17791cfe0258bb88e73012c5da472d80962ec238fc04b173d1c6e0258b9a8e0f012c5cb470580962e3a37fc04b17151bf60258b868ddb144c0db46eb8bda1a8a374c07501ca056409f46e788b212ba36ec7430dab1f1439c46c988b642c2362d24913ed1b060cf91e68c2317c413c460d8d660c5c84e460b8be2117a2fdc19300c20af48fd4505834642ac18b81ca877316341dc44418aa6073a211c175009a04621efc1a30a920732151c06907bd084e0d1853482bb1e743ac41558eb61e12097c42700e21a3c1ab8bf1068102c63ef870480e301c40a1408d81c6047a038c12f00ce01c4109807d0c8218d4347808d033a05540178c5304450236046812f00ce01c40258bb705462f14058815d026b01f40d482388163012c9318ba308ee0a141098b8f00be2e5c0c68079026a02c437487e10d76012c1098b8f00be01e403e868f0d4a2efc0d4910102aa1d3c5da80e101e62e6c1be8b8b03b6011c00a42a388460cba097c07100fa1a3c097819d02aa00bc151831f8d1e0942151c071025e084c320863505ca012c5d7819d0e3604cc1518213063e109e0258baa863f0da4213804b0d262e7c5db8b8f17460af421285e3063e2f1490a8462825f023403882130c8218d4172812e863f) (ReplayFast.packedGroup 6 0x30405a84ae81df056c79e40ed9b2647b48f880671b0201946bc8d850182016c91e8d7d031649046c885471b1e3b2c6ca846d07c6034c34180ed078e135426c80ef03c2077c03980791aca45fc6c641e180ce360405a82891b0e49ec6c141df83160ddc91b87170d8e077a077cd911b0a1a0c0338d8103b207840778d7f0f461f442c6857b0cde21620efc18b043e0ae41778347037503be0f081df0d8503b60338d8100ca35e402d87f7108a0aec84a8289057a46bc8ef91ab002203b407783cf0b46167c92342bb8b420a2c8d791ab079e00441c0837f23be0afc15d92478cde491636187d0a4831344405523d8a92153491acd9107d2363a919c7752356434c8d78009024148c62b58592a45b17842ef856b0b2d48ae05a85e10bde0a52416c0751059489618c82f0a44715942bb5221845a3eb22e7c4b31dc5172e2e786370b95487e49f921d845a3a6a90dc027002e19341dd8c08a43341441f69040a42f40ec909c3e7205d24fe0138017127d468e8d091a2a423008c00b8171022d465e2c69196a40b1634136820c9e7b01cc01c80890dbe1b6c8c5877d0436047a5e6c1631799393e7278f3d02be395a727c16302b2393a900c6510d4d47f615e8289198947ee2f8809708cd36be1be842a9a6f064469b4d7b935a1f4a6b5c201244d35a66b48d7d1aca056c6bd4d699ad235ac0af8dae9ad3058c0ac8d68a3ef080c2bf4bcd81122f3408547f580e601e43fa8d6f08a637da8fad1151be947ce0328daca3e3203c8f6c513100d47961e38ebe9d9701a48f283eb07e23b2a8f2c0691b160f8c6c4511587d60fc48154eab8cce0b9c88a4e9d9d5608b474e51e38936203a5d7c29d175d31461bc8c50a3c301a40338fb6a3bb01a403383e907ea375a8edc22d1bd9475e65591d3a1660ac28e8c31d05c9473e60f9014a2771dac1d14125843e44ec09251cd8046005c08a51cba07e168482a4c798d1e31e28e4c5fd0d4d471e1a391a8a37f0c9c87891b7869246d63b287f0a367005c01285ed0be20842659c31b196546c68cf83baa35302d414c51a786220dca8d2ceaf045a3652408c811100a0f1c40551a380ce3ed28d0c22d1f01467e0348067233b15ac2e6519b80d237d41168f90a33301a47f85197802e00941075195818202d42594d5f8d3e357a889c6d70eea0fac8895193854a46461898308a31b0694095518986f20f941e447818eda1e028c3d0cd07b1460e24783d8a30302e430c517f88a645f61c28434a2f7439c1115179813245de18a86a2828b14240a2516d872619228b5c283043d45a602a83bca2c706140799102a2bf31dc2af479b8f361cf28aec12b05c932d61888cb4a2af224c434810711e945563fc914f900e041c3ff4e7b9d323a742688e7aa29b019c112802b0189452e34783110d45436e35990da9477105451d8418a28f0e7c8a2c5670aed450e8a187a90af2188c313867121f60ad28a1c7430fb20ad431286708d73184c35c51418f7e1882888c56b22210efe2fc8567077e1792898c5f70ad21792897c31b0be2025c13e512787560ec401a5123864e0d2a88ed0371c020f9c821511b9ba63efc1f38fc0a2333ecc7e185e31f991f063d087c0a22f199488ac6b10d0d44462ea8590a20f07fc2bf5101892e186a87ec2830ef9437e0158222a1b312942b050d1a1f248ba865c317218b19342f786a2a17b195c85050b98af242ce3d48742a15b0a7415950ab80f601f40c14e59863201ec03e8e58a13f07f414e91d0a123159c2bc4e59838e06023fdc7fb0632358e03d8029003201f408a81828ff7202428d87fa9ac3006401582088b5716ac3244d5f98a609fa3a8c7af0ea1356e05982989aab0064015820e9aa709bc14a4d518966118a6a7c03900de485c3e24d4d8f4e1faa6a5c0b3052935260af8e589a8f07ac1124d4580a202720f8c1f103e619226a1c1e3044934fe64d831b013530761c18c1c9a7716841e64d3781d6336269ac07908ea1df2699c04d1a5b035c12f809c9a57069c181814c9a4f19643544d2381b606840624d2186d20a4a68fc0db1a37068c0624d199d820fc475e4d178aa613ea68ac48f07b9344e24084ae8fcb1f943e84d118afe343e84f86708afb159c2be4d0980ae2f52680c443087e38e267fc61d19f31b2c3ec4c4f989e0f2267bc2e90d1133ce01c8443011133be284842a827f0644075813e9573012455c4ce9898e13ca37ac3f3098e1bd40374ce581c603ac71446f58dea042a670c0ff220533761c1805108ba02742f783bc99b3017c68c4cd18b1a083a667c057006933362b88ccb8cd21922664c5970bda17bc0504cc7834a03e40984cc5831646340914cc3834e0c0c19e4cc18bce32fe18e8235060d32ee1388cb781ae02723a0c7410ec132d619a82a5060d32ce04b8184995b32b41ba4cb18bfa1872656cbe30ac132ae2b28578994b1e343d141198d621a8a089c1190036044a650c5f90d510efe2bb87a10f690ed61da801f077d1ee63dc8c9f8e76095a64dc0d9013932660288453070a0eda64bc6b30ab1324e29086a69923190c2c9859100ae0e1c1db45e98bf217a2644c1c706e1320e2b78034990319443394c7d8c9a1baa63dc56f0ada00d263cc3130d4531de0e281bf018931c618e834a98df48e43da4c6b86064882192c07b0649319e00d820898cb0e0c1fe90d698c7)))) (q (q (ReplayFast.packedGroup 6 0x1943828b8d1b420f8c6d38dad0aa21a0c6a947b780ca1edc6bc8dad1d3a1a0c91247b7804a207c4118d950f6e37ba411c69f0d2a1a8400b80250d06082486d82f0903f135c35083e11b1a1a846ca8dd10b323a6440f8823040621026c0c5cf183d21160878067239a3602087c06900ce043c42291cd1d4d354e2bd86a2908b043c0258d9100d2354c4228e7d0aa23a0475f8cfd0d463a7400b8025063608248cd4e8180d247347408c0d0096173c7594e81983e3aca73ec2bb108b21141f8810f00d2473476a4c3982ee30e26c6c6832459354e6a9884507e2043c07783e1018202d40349217095e17c414a8ff09aa7043c6c680b500d208b48078d531f5136366c8884507e2043c1f080690d0648ac804857b818202d42bd4d878aa64652422c10f01de36441f0806920562e1c838477b8ad6164226cc77b102e1f6433a410f81da0f846c880ef07ce0fac26c91dd0096137c06080b500ce019401180171e2a30c47938e811e023cac3418817096619d42a887d321f2043c3ff922f10020c54351822d23663bda26cc3eb07ce03bc07683e1018202d4032880b09ae12bc79343f98aa63da2077c3e1004e005c1db8023002e045407741e180ca063c0cc8d9a81df10f4076923d08f23bd41f08e0d1b2202fc05a806700b61bfc0f084d91b0e066426b83f91b2a3b8c7578ddf089a11642a985511dbe391474986a300f2032407791fd1d163ae476482ff0b9e0a5c659914887f303b491e8d911dea078426c8d8709ae0e5426f86831b1a0fe43bd87d90cea21126c6cd911dea0f8470686831b1a0f842f0858d00ce3a8c6cbc22d1d29363637f8d7e9b0f1bfc1f08e0d00ca3a146ef85510d463a7c73e44d983c23bd41f08d9109b21bfc1f08e0d232a1a0c75a8d7fa456302e8d485cf86d6302a26cc0c1016a173a0f0c0ed247a11e477a83eb1b2a13646c3858d1afe12740f04d8780e601e46b284531b1907860338d8103b207840328d790332016c8d791ef1b2e087c15e8d83243e361a6cbc0c10b3617f430b8d9689b348f41f58ef51b2a364434184d8a47b3bd46c891cd00d23b6c91ac68307c213fa90fc35723511b363668674a42302fc0119103213b0c540a740ef819e03ba77ac3e11c1a364407680c1016a01a40328027002e42746ef83b7087a113422c8ef51d7e3c5c81c8e6f033211d425980691bea03240338fc100ca3c5c213805b0aa615447b586a3242203bc7a44ef5a13a0f840138017076e11346ef84271c1a364407680651dea36146cf8df709ae46542a886a3242236c4284883c9deb03b40328ef523ba3c7277ac3e101da019c032893f243e135c77f822d1de9487e41b850d1079477626b880aa333361475f83eb1d81427684e91cd1d81427684e801700460fac08a8d84a13b01a48e68ebe9daf3b5c6fa83f320553b5e1f683e51be503be07580ee9b2303b46c88ed7213a37b48cc84cd1015466603480651c2e421c6d1509d80d242748cc83f520114666034900aa13b0fb41f590129daf36440328ed7243e0fb47878d911dae487c1f6901701da487c6c88ed723320aec1f68eb709ae0f84290909d23ba312a90fcd9100d2019478580ed1b223b5c8cc82bb0a420f840348eb3189a402c84e84cf23ba403a8f6c0bf0d660d0a8ccced71b223fd41f691989daf01a40328ed71bea367c9208dfa9daf0aec6c88ded01da3b5c6c891ed1bdd486e0348e18a3db01a46f483e10a42427426683e51bce477624a8e0d1bbe47740a186a2a3bb19fc42291cf8c4233e4160509d8d3605dc2ae4ed79b22360a741c6b30d460d942ae4d9187c2030405a806910b2473484e8e831b162e246c883e51b12307c6ef8ecf9dae12ca741d1cd213a21641f080b51d060f9c1f6921b1d9e465460f8ddf1daf436c14a4e8381da01a40328e83210e3b5a84ec069213a473c76b83f51da9473e1f683eb1dc1427603492351b15421e267880a9db301a476c9049a10e0fb41f59048a10f40f41fa903aa107401471083e91c3d418683883f3210541761f383ed20f540161f683eb21110d8e69480c1016a40c460f8363095d3a6601180171d313db6859857e83bf0f840ef4d299c1a34a23dbc26b0f6d377e06080b51bbd0d8e1b1909d05293cf635983eb07da3ba42a591a920253ba68e790869dcf1f9416041778046005c0bb810e9db301a46fa8dfb07d237e2768cdb31d970c4c0a64ead9c320f947094e9f86c6307a74ec023002e043a74cc31b022d383601380170c9a0eea6efc457095d364e236805b1b26377c03b82830efa1b6c2f080c1016a009c00b85ed0bde162c04e84351b9235c470682550886022a6c9c025049617bc2f04ac1816a0a5242cc0c1004e090c09740eda39a03b23fbc027002e0eec2f683b68b473db41f58f6a8b3f417461690048af712bc2f685e089b30f842f044d5857a41821c0c06900ce3f5c8ee8fd485df42041fa908281db03b40348d8b05de3b5476d8ecb00ce3a9c1f0893f045a3a621bfc027002e0eda177c06901da3b6415d85471dae202c15fc4e3100d0aee1f0919481db0f8406080b501da0fac1f682bb1dce3b8c5608ee8857703b41f082bb232a0f9c1f58ecd057e465c74d42bf80ce08b475442bb87c203b41f383ed07d6019c15d82bf1d52487c76642bf8a8e3b3c033893f1d390aee0338ead1da224fc1168e9e83bf) (q (ReplayFast.packedGroup 6 0x2d402d86bb04d2086410b8feb230a09740c5819705223dbc1ae902682bb066426b812081df0f8406080b500d203bc0ae82bb07020ee488a83f6877301a415d83b920810fde20f903a877301a415d80ef00ce3f0400b8025045a33447c8438181de019403482bb1e2e05741f09049207a46542a69087207d0b8e70680c1016a005c17184591a7d0aee15d80ef02ba09cc1c091970dc90e5e0cc811e870309cc034900e85770574077806907c20aec8308d8706650aee077806902ba0e0491a82ba870309cc03483e11b0e3132199d07107e2420215dc2bb07ea0fcc83642bba0de0fc483f427386d246a20bcc1790d45057607780ed00d209cc7b58f6102ba2b04138806918ea1ce4605415d80d2019c7ac803b1cae03240ae82bb0dbe021c12989d7045a3d4a15dc06900ca3bbc07180671eb20f848c5822d18863d4c7b88f79127e30b47b983f11eed05760348e5700ca3bbc07180671eb200ec05f80b50046055c727814d05e60e047b8819705120af46218701045a05747a98333068e0a44129825d05763d6a1c0c023017e053417980b500d20d5c6958f5b25320aee03380691eb2077414180c900e60f8402d8027002e1cc439787330d7e1b8c11687c51ea610f41cb8f7907723dca139c2bb04e601a480480ef07c20fc437280691ffe24fc807427384e603bc07680690e72041405a8067104613541c08cfd1f821edc88a818523362124853924e8703135424d80ef07ea0fdc07680cf07c2016c26c818b07020d5c0db87152316290c046438187c203b407783f709aa0fc415d838107ea136407191c710290e06034873907c2019c425838089b301a439c8065186a3cbc26c8f32902b01a440a82bd045a4164833893f1f3913561fb82bb01de03b4034806700ca40ec7ea8f2d01c646a41a3835709aa2052425ccaf1fb213663418d7e84e703bc07680690e7202d400b86a10d3e13640ab81592422393c04c82731e92302c37244d981de1fe418c831b016a13623dbc2bb00d2478c81d44d98522275c37242ff817e02d4011801702e63b2c04c42bb817e01a403284d9031606240c68f171dd63c8415d835105fe0d0215dc4d903160194034818f1e6230d40768739020a0f8415d90af07ee1edc0c287f889b30f8406080b509b212ca420d18b01c6023410c86be8dcb01a45d944d981de03b408280b5002e1b9438a84d9229e210469f87f9016a01a400b802519660a541048bb29083453c067803b00d21ce41f0806700ca2f347818caf01c6212c4208fd6979b453c0348739020a0f8406080b5045a2f3442087f9095e02d40348cb308b20a546264bcd80d2005c0128c5319291366076810509b20614411c3f70ff1136607780ed019e00ec38991c507c2030405a84d9104604440444bb3a3c22a961168f8493af005c55248458b9e0a42411c69f0d4201a439c8e6f1b02399a26cc0bf016a01a4011815702c6393c0a6831106261362372c53701de033c1fb81b689b30a4473343f7a29e03b2077c0ef1015043e0b1810e84d301dc0ee86ba821f032c04440ef81da01a46fa83e101de043c70a83f71c2e1ec427584e307de382c372856109b2208c7028269242236ca134c06900ca368c07180671bae310c37d9135108a46ec14480b5002e2ecc6b989d7013209a46e582531bc2076440c4bb38082057c085484580d201946d180e302ae05e408580411ae5208e1b28069017e208c6d983410d4201a40328da301c62ecc39c80b5002e0bcc18991791ae601040af813f021620de37b8708904702fc011816d05fe053226cc06917661ce426c46e58cfe205a1fbc3f700d2208c6fa43f780d2043c70a80ef0a6e37d40768dbb01a60fdc0348bb30e720f8427f86830d5e1b9426cc7f70d450fde03480651b46062c07180671bae02fc02d83f7036e1c54389918b22ca023462182b91c0a0d4419e82f305fe1ba46d943f780d2058c6b980bf016a01a4011801702ae05647688098857f058c5ed410fa43601a408782bf1c2d05de02080cb1799043e03484951bea137c34184d907ed03be03483e1232a478c70a40ed87c2030405a80ed0966043c077806902ee37d46f983e31bf105de077810f02ee1b960348e190af7384c1f18e1e82ef364407683e1218503b608780ef1b2203b403488450af61b940bb8dbb104742d46f44177906e0f8403287bb19f236246d08db90332135c2a98c3902ee383c21188231c2635c40668d93008637242c585e099f333e42a991cd1af933e61f18dbd216a37aa372c57b021e03bc6c880691bea37cc6db83e30aa637e22bdc845021e03bc6c880ed07c201a40c7857b084e2ea46c28df51be611e41f183791bf233e43728d6f108205ec74e46e58dca030405a805b004601cc06580450de20a2414184af1be2377421e808902ae056c6a9cd2b1b6133e60348df500ca367c26b8479018249fc1e7859b0b42185c700457b821e01a42bd91cd1b1521062a886a30f6f030405a845b095d15ee076852103663644077810f10821edc1f08065239a35e426b8d95104615ea420c0ed0f763644077810f0f6e20dc351855123ba20f60328da107c6369a3ddc521018202fc032802700461c14121910509ae1eec41e48378046005c08a8b888af71a642bd855e906b33e430d48238c961a0c3578e13065e20dc1cf839b10821bac41a481f87c2) (ReplayFast.packedGroup 6 0x1f16017801b041d1ede06a89448f630b14113478383c6089a397cc6f0ce51b9e32285cc8dcb44e403746e381b2027a30cc48b0c311b3e0ee916a8af714342bd45a3a08e415c2f18fea8af7146c28c895a878b0f146a48f3e8aaf23c4288886286670fac199454b8bfa17e458845338cd215ac2e34381a1ba097413142ef85de387c3d88e2085df4014177437f8afe0d9e3e0861c841b09742c681e5041904f6066847102790d8e324838905ff15cc01a42e38ca2152a16cc37b087e10aa15fc5b3230509ce0f5824a83c32a947db41df891214ca077c0ef1242080449340ef83fa07fc49840ed8102019416c82d321ce19241c980348117014404c405ba48a19c200bc065002e016c077808b07da0f8438283eb1e6a0f9c79483811e1d022e032870507c236a41f483e51b4e36841c08d9c802f016c04580ef07c2005c07690c323e503b61f080c1016a12cc1f083e703c20fac03287051e6e1a0c6bf8f0c802f016c04580ef01da09cc0ef801683c301947068c3083bf151c2a983e100ca077c0f0818f1e720dfc78841e180ca07820efc55300ca0f840ef81e19de20dfc77641df87ce0f8403281df03c23cac1bf8f0883c301941718e4b06fe39220efc0cf007614dc15f843d03bd005e13985470aa6019402d8705011603bc07683e1171a366c6d581e106c60ee400b83671acd005e23c8065016a005c1718d3f05fe368421e84511b320de46d280e502b21424215878302810d9e032805b04e603bc04583630aa6151c6d581e11b3614dc07680410196058c1b3825317b10d9e02d8065171a1c1404580b5108a36721b1c3e10d42377c40f427380ca016c1b183e101161c1407782731c1a47cc3418d7f1b390d8e1f080ef00b609cc032806707d63cdc782893f045a3be2139c065107a0f9c1f58f2680b7016c04580ef0af60f9c1f5855706c641dc34183e104e6012c6bf900086c7016c1f08d8723e203b42bd80ef07ce155c02d80e301160f8403385370aa2151c2d180cf0d9e3f4c1b383628d9f477407745a39eea0dfc7af459f82d6026a2bdd1f10aae016c04580ef0b3e205c341857b1016151c26b8e228b3f016c1f0866d09fd155e02d808b246a016c04580ef07c2009c00b85570cf646c4408455787c213fc02d454b8d9e1a9a26cc041057d13560b281b684930bf412443f98412165a1fbc4b307731544351437f90b2030405a8683183e48ac25985e1052a193486d43638316038c1b1918b0e2a06dc0dd8163068e307c73243678a6e062c067804b016a005c171836323161c540db81bb045a055c1a380990532336c13a8f8286c70574621859e84e738346924217897e192202dc21701de016c1f583ed06c6022c8ee83670ac209cc80943679e7a03ba1b1c21700b603bc8ee83670a960f9c1f6804b07c20d8c077821701da016c1bf91dd06ce0f841f683e71a52012c1718ddf215e0ee440183f7183e3d8a1fbc3f707f2200418a915487f304cc05f802305e6053418d87ff0ffa0c8c4f743f7820a05f43fc83c582c6056472843b9863245521b3c3e101de0fb41f38d290096022c83c8ddf1d060d9a1bfc21707c203bc02d83ed07ce34a4025808b0a9a0dfc6ef8e831016135c1b3437f842e155c02d80ef07ce0fb402583e106c70d8c625436781de0fac1f68ee8842f0f8406080b5096603bc02d83eb07da0f9c83a80671fb6420c1f0893f2441016e02d924101dd016e077805b078a202a02dc0ed042e36fc0338dd9011603bc02d82b9057a381c1b38e1d0936203c8f6856086cf30b46f6405b8fe6062c0338dd901c60f8405a805b011a1bec1b3918501a6032c70e8d751bda0b8c7088379009209a46f1836f84be0a521b3c0671bb20a246f6921f1c0d085e04590b51bd9022e07780ed002e009410b83671bf20f8c6ff8df31bca022c02080471ade48146e2408b86fe10f41fb821707c203b40328d9f01c60d9c6fc80ef07c637cc6f283b90df647141b78dff00ce374c5d48427016a016c3fb893f1b8a076435d837d1bee114c6128d6f019a4a64045437f842e0f841b38df901de0f8c1bf8df287ef085c07783671bf20f8c6f983e10fea10f41bf43b986de085c07783671db203b40328d9f01c605746fe854923e10dbe10b83671bf203bc23680ed00ca367c07180671ba602fc02d8db70fe6062c069849b06de462c621808d1be20ae41dc83770e2e06ec1a383428773019c10d8dd286df01946cf818b00ce374c02d80230e2a46bc0db82890506055c0ac8df11aa637721b3c3e1018202d42598065042e367c0779241101637ec26b85471bf90b8e06080b50dcd085e10b80cf019203bc1f583e7084e0f841b38ff31fde398c1718f5c86cf085c06780c901de0f9c1f683e1018202d41b384af09660dbc22c83f920610dbe72985531ce90d9e03480ef07d6085c0648e73019e168c6818427016a0a6414a836f06ce2fa210bc0ef07d601a40338217242e3f14825822d232e3e4a10bc0ef07ce109c1f080c1016a019c10b8cfb1f7e08b47c78fef052a307c13790db0965085e21383e1042e0e048cb91a28703377c70680c1016a3b3c60f421787c2030405a8217208e0aee22684ae842f03bc07680671f963fe41168f9900ca3c740718069243200ec1f0805b00f211cc1be82170df6361c7b7808d0316210410d91ae842f019478e80671f96))) (q (ReplayFast.packedGroup 6 0x1ad457143f980fa00ac74242639e363f1c81182bd114d009e57185ed004e2d2c35a83f9189a32d43358263100f2034286880680b7215c41c884710aa209c42984b9053a016a131c5ed1b02098c03d80931dda3c02276c4ed1719009e79480269e57243c28688fa9e53144c28588f0804f17b41fc80269def04ac16d40278bda0c546c0807b0126024462680271e023ca4060cef71229009e06080270966117a794c2ab060e0c74489c9151816244a131c3150c86191c25f85970296098a1fcc033003e15b41fc4f27a13212fa787c5f90cba12d2786c5270a4a2872784d12106e50b8e5138a1f145a0b8c5174f0586120c2c03f8ef49e0701f403f830a9e030c5477a80351df3052c7424ef791b613ac47f4ef585560ab401a4ef18ade07d26c0cd8108c93bbe0859137036d3bb6326868f055615bc3244d278bf24802302c5690c0a3304693468b8ba61a2a775c1c306e53ba62fe84b49dbf3acc18e8e0da36e1aa26d9c335054a45726d6c1fd05611fe629487f89b1316446d685989a7717342e48b43891e435a537c1af21d114e67578a6f0a72142c5a14bcb94da36246d94b43a1c2106c5e58b43192a383229cceaf14de106c2858b470bf214e42b58835160217545a584390066007c1c282090b292d2e2f68d3a906b126c41a82c095c719342f68e4a94df0c5434785f9163217b476f81190cda2b8c5a58a6f1ceb357c19391b69697438473a8bcb169539d620d8e75063a3aca58ccb3f0a1e2c6276fcb4f1db317e468cccff05812f2e5e58d189d67199c15283151d651cde2fc865b0d51096618a87370ec20d241a7831d03660c1c0c2823501060962768c5f90bca188c3544c71862a1cdc3b0825704b608d4041830718e20612767c763069134461018d110992450a765c1fd1b353ace18483070292052c139915c9d5f3a74753c5130a162d1274ecb7316990d8e347803505560d8a6d3ccb5066a369a74cc203135b19444d64e93870a10e2745caef13b22ddc5428baf84062eba4d6c2c121421f4c31389ac9a23080c68891f70c4a474a5aec52516b9367e4ed8d9f150d3a1612590dc9b7336e42be4e81a1720ada73ecb430a1e2c7273ac605226244ac6934e658c961a3c15286670c913136626824a9caf29b42858a6e9387270428589c292d307f412b472f897626fa28bc5170a1614444b44517967e145c4b345398ca22cfc5a18e0d226214e43974e5184060c9c5d74d0f9a1e4512727c4bb16793836898912b1c1925de28d8976964f143428c8b26989b15bc6264b738a1a144c5b949778a1a144c4bb4e4b8d1e45da724c0570775383630286590d4d2d962948b649bc707fc8504de18a1a14642898b249bbf18ac31785c68f371e6c1584dbf9c76135c7214dbd846a32d26ddc2a5196a0cd433382e704e60b72638c1b318e1320e2cc85930766320a6dcd0b3056d36ce8db8d5e9b5b19141314dab854a19a41704da989f61a12260c567053a19746cd87430e7a1ea436184c10af935ee1018d7b211d369e13987fe9b4b06cc1a74da1997e1aa26cfc2031b370a741584d99872245b26c9c311054a0cd4184495d92ba364c4ac851512d1364e28b851d1631257628c85130a3625726c8d0b30569363624a85589b1711fc21a4ccd8d1e0a946664d89864e29b26bdc29d1af5361e33285d09b03090c23f84669aff030c1a142e38bf214a41714b5d8a4e2d726bec317023120ce3da87a12289005e00b88329af348b42cc4d75805e09426a4c0c31a9135ce018801f02292b8e5718adb1ace35c62858adc8fdf0ebc8fd4027804e1fba6b3c64b0d5e1a8a6afc65d064e1aa26a9c1050266060a3f7c0c10485194e3f786a680b715a4329805a977343b45dc439387260e142c841f383e607942c94d4984a200cc1214d3f99fa2fa65f487ea961713942788b0a9a770ebc8884d29834a03e40a74d2581ba12ca68cc5d30ad633423bdc5d30ef5344e3d98d038f7e186a67ec659239133ee2b387fc99f30cec16f4cd18cca171a57ac5fd15e9331668c8d84995f17f45ab4c958a4a149c59b4c758a5246fa637c10710bd316e00f820e98ab18ac35147e5833a0dca08cc64b023119ce3f28672989b07942cb4c4b8ba217242eb90d69873129427b8558986f0ebc2cb4c0b8bf244323d7c7af0fda1aa2603c3b3040e165a5f4d23905812f660ce80c4979b0ecc2334bb780be3312586c1eb04a113b627684ef09c22c325d9c4ed09c2235a5c6c8fb162313a447741d1833a0742560c7bb18152a960658bd89487064c61b410d8092043226cc0cb09b127be34e8d5e93af0344889495b819e06da4a2c19918b504de068813686671254199426980c209a249fd05d20c105160ca8144926311ec69d4921819a2eda42cc0df1a25212e0208c54908b03346034819850a20623f1c4730fc51f7e14387de8faf018c3eb47d580721f523d8c1ed0f61083602b820c85b311ac16c41df8352077a420c1a9029d043e020810e907b03e48c64823864e43c240fc1af0685205e06c8d3e84f7036413d408d80be023240ac04b219120463478153006245240618243034e01c23ddc0bf00d21ce406087bb0a6a1d3a405c48d18c9200e31d83069003071c2af47ff854a0b723fec2010af11fe632d86a68feb1fd43d987bf0fef17e430e47f580f201dc2f447f383fe32aa086c4c70219) (q (ReplayFast.packedGroup 6 0x3a9c2b390a093a7080c14e8a56939f0d3413189ce906b17e441a912b0bcd273e1a68847908e2d3a4d4c7670db520ce4198f0c9333143454044c3898613146dc47f9853a0ad23cdc4e511fd19862868b70869b19841a68017122119861a686611d391cde1b390908cc31cdc6dd8567069a1fe4330879b131119861a687371b76159c3308a79143e0a741018c3a8cc30d3439b8dbb0ff2196c2948f35069a1cdc6dd87f903fe19823fcca2713a62d6c54082030cb60a7459f82b58ace12dc36187a30e7a15f426482b48f37273c79789988cc3287c4f386608e6f19ac1a685670ff23acc18e89a913d61cdc3cd89cf0cb614a43558a510fd11e6e10185f90c3e1ab435485030c4a1e6c7684737a36e1cda56fc315005e3be2528c7a50ff926a64d48ae915ce27fc101865b0cc314a433047378e6e287a4f5ca2713a63ce410185f90c3d1fe62b38a510ff226244e989cf133217e425d8d5f0f4e1faa3fccd9b0bf227ac101861f1abe1fe453c461f8ace1fa43f687a50e6a1ecc365857d04b6179456f861e93d727ac63a8a1e9b37289c5408d9b175d29465748ae713fe2944797c65b097614a47974f398e6e2d6a6cdc3271501295e3318a571b353cde28689d2992b198c14e8a56869b005c6d48ea7069a1e7c2898dbb1cae270c64a865d1e6b080c33047a7853a198c3d34f33826605fa797c29d1e5d3cb64c982011e593cc60ff86609e5f353441a4f2d8cba19862fc86a7238242421a6c6610a16144c64a8ea7069a196c59b4adf81060e5420d8ade869b17e435387ed0fe21b2c3b2861f0a820d3418e83271d66144c72b4f298a163c9e28989c09e37208c8778d9a93cf196c32e89e68f5f1ebc786c5670bcd3c062fc85e69bc308046c4473ba1221cec3d54da98a26142c5a046618a2619826c4cd9b216642426a8c29d1997080c660d1d321211de63bc862098e31884626cb8d06912b7e24a84608cc3142c56d45a796ee27642bf87a118e115a62b486610bee08742d3437f95be26942fb81ff06fd30ee85c82b097d3080414e91d697971a3c74290dd005e2f2a5e6c38f05452f2e01984bf03e1236e0bf8c3b03010b8e17188d489cf139c46d4bbd8bf2414a5c6c6cb0ec52dd607e812c963317f468c4b17891208aa537c47f0455244e89a877085570aac3cfc5130a162842273c4e311fd0b8e27388ee8557284c2868a26804f00745de4017802e29bc3cf82ab05c6009c335485395b617e45e54363a24e1642155c2ab0f3e184c2fc829320350aae7538852804f005c332919f0ad60c542f6836d004e164c0a4834305550b8e00b86650ad60c54326868f054a39941b182e302962c5c48986990d0e3acc25f82c7071e173258bc56b1cca199464886991b512c0e13983f9858e0c1a1b1c315054a0fe42b585ed06da16441d683628f3f1e7c3354af986860c223cfc01715c619fc3cf85d30c260a4c2fc8ffa8f3f214c3cf85150a262c7a3cfc853002e174c571867f0a261e7a56ec02f006612fa3cfc61305262d5c2fe8ffa87630ec42ca42e3854a199c74280330f3d009e2f683151b120ebc1d9802705c5214e00b885314df1ac4571866a92271dec1d584be90a7214c286890890af184c7fd4853862a2d3456e85f90c3a1ef48498d5f1cae0a9442988558f7e1ef43d990930d4e1ab43118cc090a70a945a683150bf22cfc281861d0bd31efc3de87b3212617a465f8ed0906b17e432e86a6904f2fa49004813891210d200bc0170cd5203e34c8598901b15ac2ca466b9bc219aa402c17f0306035404e48038bf2186a366c01d00660eda335cb190a2a142c58b45458c9a15ac66544ed95f2145458142e3862a0b8c2f685910b260eb40f38f00892717b40498bcc86db17b400f809307663602155d26d04120aac183435b8d9a132a171c6450ade3a12131c51304c50ab6289850d15d1016e05d8a6e804f01ec04080b3017a354200bc52d004e0ebc06084f915c617b4326868f002e1ad41718f0d209e173c80a4017804e016c00b402180fa008478242638a1a2dd202dc3b3062a016c1318e8502960452131c2ad0229016e1d98bbc802f209c406802707660ebc1d68ae30bda0c5400b835b04c60d84401805a84c7009c00b88270bda14b41d784f907660eb402d80c10c7618dc131859286b707cc1254263862a42ac1d983af075a061422c82631e0201a4177880484c70794183831d122642247bd853f2119016e18a90ab0f3e3c04011919f097e016a00bc3152156209c406852d004e0ecc1d783ad15c6005c1b6835b02fe06140a4809119321164131863b0cd616c42db8307092613b412542638b020d8c2ef4017804e160418a90ab104e20341d783b3075a2b8c060801703660d842a285df06c618ec3278309029605ac13143638f3e3c0401184bf06c51e7e01784bf1dd9151603382730a733bd41834017875e160418a90ab0a5a0ecc1d6817f1e4e06140a4814b0122326422c805b06c616c42db849309da3c0400b880e89db009406243638c9a3bb41b190cd00ce01a430a85d080b719ac7768f0100b6005e00b8813100a17e441a40c189da0302131c027075e13e4413812d0bda098c29c8463092a15143cf92390cde144c423c50b168d15162a288398a26325229cc5130a71209e2f6880d004e0ebc6c98cb50292052c1398db30cd2092c2ef81f2901b) (ReplayFast.packedGroup 6 0x16e0e2805b002e137c35981c70aba1e3c2b084a10a69096618e8ca080b7071402d879f04b20dfc356405b9db2016a1a6c48d082d016e0e2805b054a0d34261861f0a1a272a261c2a5002e0c5432586af0cce3acc5e5831d0676130c43b84a5143e30e40d9816b0a6a12242308395228a1eac3b2850d0696269a261c315099627021a6c05b04b20d321bfc8f909ca24121a6c2a50d52187c50d8b3d0406196c294834c84b3071402d82a504b20dfc1ccc8df11f10dfe1bf85030406130a1bfc31509960e6212cc31500b60a9400b868f0c96199c5e586af1d660cec18e8adf094a287c61c8a2d036605a40b58535091211841ca83a9097e19242b185770f561e943d087650f7e09642d3834b0a1a2b8212cc37f04b214343dc437f84b20dfa2bec8a511f5016e02d857d03891e7e3fb89c88f2b13c4477457d8afa21ec272887c8afb1e542be856711f115f62be8a0f14d6080c85e479589ca24144478d51114515f632a888d0406428228fc51f09e213944d8451f937e13ac4d744c196162c142758b3a89772b2c2758ad880b7016c487879f0a1a1e5202dc05b038a12ec28f89c88977159c25d8877130626fc4c98f2f138112ee2b380170d5e0c543d38a1f187218ec0df852106860c1c11a84bb0ace143441a8996897720d44c9405b838a12ec28f84bb00b6140c28684c109c623f2281c50d140e138c50e405b802e1abc18a864b094a1e9c50f8c390c7606fc290805b02d614d4244834308c20c1c1ca82350afa159c286883513d112ee00b86af09be12ec429829b1996140a429c4bb062a132c429457d840615f464f87aa91bf241427188de91c3052429a487790fa138c43b48a591c2138c48348559eda0ac2419cafd0a1e2c3a2f5c2350bd51e7e5028a2513e231d451545eb883617aa15ac0b70685016e00b83150d1e2be402d81bf05691e4e2458c728d57196c3c946a7854a2b7c00b86b3038e0c5465a833504963c2400e89dc838b071435382a510661e7c42a850d0d5521562868a18906712e40e247e98a1a1464595479f8f3e28a2355c9c91af629d2353c1c50d561fa435347f78a1a27623f4c3150cea1f4c3d985f9181632fc78646ab8972286474c89c88d4f14345148d1113b117a636587f6897317e467f8c80856b17a40c041c5838a12e415a45e98d46116c2af42b5854a0a6c3f488990d4e1aac2f4850d13b62d8c10182b48d4f2cf45ac8b47122214a435347e9854a0a6c41987950fd2159c5b78b7d151631d457b4833940a286c5198a2513e2159c2fc84b70cb621523f4c50d16c612dc4c44795967a272c5ac8a7710662d1a25cc4b90e5d140e4fd879513c912e625c85028a3f225c2868aef150a0c9c74544bb95c2272450c8e5114e912e600b82a5053612e40e38a1f0976147c66589c1137e14a4796451f941e27944c18a110a52198c79844b9802e0a9414d84b90a1a147a3d3c6af09ee33da28fc5670a3e22944e689970fd212dc3d344c18406130452f451f8a3e274a25dc50d0ace279c4e68997097626ca4f3c9d3114b080c6c488a493a7159c50e89e9140e12ee25b86632266451a25cc567054a0a6c42989d3097612e44d289bf13261e9e3d385f90fd6357a25dc56710a6274c10185671b12424453587a30cb612ec36149d3941e27ec4f289e70bf212ec42acd4d1abd20ce25d89d28fdb1e9468147e98a1a269a3dccaed0bee18722d3c5a715dd1e5619391bf18e214846c64399938217e40ff8736838b071439789ea838b07141cc478f862a052402d46a78cb6159c50d85f90d4e1fa43f587b30f4e3c346de8a7687330e64356cb590d5714345be439987321aa6286861f862a276c5b1865b0bf228ac101861f0d520c7418382350f723c322f4c65b0cba29fa1cccb3d1396196c5a3852903fe0d320e2c017038a36ec1cc8503921a143447c43998a060e640e38a1f0d5e0c542fc85e9073e451c41987a30f4a08d484987bf060e186c18e84950d5a148440045e994be2c1c4d9865d140e080c3fc4399938229b46a88a10838b005c1cc850d0a062b844e48b3b0a5212ec0e281ff1676196c2f48a751d660c7435587e90fd61fb43d287950d9615fc26d83e30c4117a678d8a18838b143458281c50bfa29445ab4503862a132e2fc861d0bf2215428185e88733005c1cc8b6113b22bbc5a284b714ae2c3c1cf85a7020a132c3c787a9220d169e4ec85a7040628a252bc1c50bfa29445bd4399802e0e6400b851f0bf2295c1b3914694af2b3c583865b1cea3b7c52f452ba36a1aa228fc5f903890e6618a843d0a6e055c28f8b370ece17e40e28b010c3a1efc42a85e90f4a14ac8a283990855071635784f71872287c0d181c50a6a124414b901894a31994516c6af09ee289e2eb8684943f1abc27b90d893d727ac286850f164127ae5a385191659277608a818493a7159c4e949cf873e441a4c4ca87192a367a397c315002e1a3c2f98d66897312e439749118972393a0d8c4a70942031200bc1b1002e24440d880171b511e7e5428d7b13b11c36072870c85ff15c417f434d8bf2187c35341b1869a1e7c0d889dd040626b44e741b18ace273c1a6865103611e4e3c99093097614a426e86ab023647421a6c79f145a1e7c4c4834d0ca227aa1a6c79f069a28ba3cfc50b0f3d27ae2b38de28ce71944339479f939e19443cf8f270406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x286e028864d143528be3c4833108591f7e15c87de94370e147434a138c960bc460044e9935a192c5aa8a1309c213a450d4a1396aa192c5178a1296ab19343258b55142613941008b7e96ab193432584e109d22d52606cc351a72303469e89ac9e5f123c1514a2f89ca28ba796cd471a8609fa793c38507753c6e00883c89e133e647e5822d1bfd227618681a7060d226e44d889c921f0c9c4874d378632044a5dcc3eb07c6384a58ec3bb00662ee2518c01d00660eea415c51b0a3a2c72414c82b0a3220a21e2c3c51461208e69b88229e0b00b401484be9df30a1456b4eef8be2429276fc02d05453ace32685ef21b5376e03f807d054a0c326b6cddb1ada09546e146e78c761b9a3ebc15b036d0c2e188830a8ddf1f5c37781449d3b0a6413b4c838bda320a157c03300620aba74cc5ed0b2125364a685110a1a25224a6c94d0a362aca1dfc46708c60e5420d83be9d231a3c561498984fe035c04d452b864614ac4c44afb86462bec4c44b398c9a2ce24fbc64d19b627dc66f4887910e2284745c10710b92ed60688ce696ab08045aa4b3d80ae2ed41dd49ad898a26b259cc26d0415283e31382b0935b3a2c507864d1672192c4d68b3c9d1f193432585e09d17193459c8201141d284e3268b490402284a3aac75516593a260e3855c9d0f114c1de4e7788b2318a73ac0d11595223e4478865020e23ba69ec4d1099e34f2734c66905c90e4e1c984349cab447c117473b8e7628b2728c3910485393e16e82e1035623f40954dcd9b9a0fb47d24e4d858e45ea6f5c2011359378e2f785929bbb125c3104dbd8922347a503c1a9140d36ee326817908ba17bc6a24db99bde3eec1168f8a9b47017402f80631b45367e23684712021366e35081808a7300cc0158025003a0c5429c4d8d81c6062c777478186f610b43c083a49b13013c64d4d7b935e0e140384d5f8bda166254dc5fd0cb212d252aca9b065a29526a6c48107b934de8da91229a27344c0af81591ca9344e72681631e7528c67208e8902b63a424f6ce8702b63a3a4cdc1fd03fe28c24bfc97f13da07f44cd497f840207fc4bf4d11a1be0312681c03d00dd06e638b81b8824303ac0904cf781d6050264fc3190301195627586550cde43ec6d64c9583162bda408c58d17710546408815099030fec92b4c7586fa11cc1e54c73807201ba633c0b7018612ba62bc1a90299313e0d691e6987717bc2c84c278d5e15825d3c0d3174d302e2b585d30b25301e0f5822297cb121c1c582a2979b112412d4bcb9866185a21bc3851025084602b843704212ee602b8210976708841044b7b8bf21fb484847c18bfa0d9c65545778c361f042bb4b6f9a2617925b1c05713a52d8635784f70d092d7e18a83090c660c2c03f8e4b0be243a25adc19d00fa03748b74b598be20a4a5a7c03b01ca05640678a77828229dc03747b18f620a8c5e68033059a089a59fc47923112cee23684d123112cb6239837d07912c861fd8bc2961f03940c4814092b714f40c7895a961703e442046f580761bd21aac36106aa1a8a582c19916bd02360878c5701192bee57d875e89bb033c046803b0dc912f607184bd09b92c0681485a1203d2bee92e82f895f3041c85642f9853e0be257bc0cf036a47ac0374ae987ce41da573c6450c6e0b82361c29f0d8525de04b8c4690031acc400451792ee145a56fc5f1180d216620188589097032c4254a598bde29624d8c68f13612b6603091fc95af017c8c24ad581b2309a567c05f24652b360c589b295970fc401f806e93af275c1f590d30f9600440018c4e95470a3c0624a9f80aa30aa2b8c57121ad29d6871879e94d329a428c8a74953b01541db4a8b950a143453a4a8784a209fa540c07b0102119253fc93f1c41040e31c863b0205008618a807d00fe02ec5f28020944b289456b851915b529e68a8807094ef45943694a6d8632071c0c2489b8646226a276c4ed0a26146457d45cd8cd2173252fc43900e129662b782050b2503de07b818283e707cc1284a57833a440a525c185030203cc9294a459f7a08b46f84a33806a052c7824a2d8476095a25dc4bb09ca13c45664a299f3239dc12a8fea944b14342878ad48e8307f43a04a1d80fa01fc86e4a1986461d02508c69b0309274e04089d2940f06bc18449f19fc639a412a8f88931b0c9c191898c93471a8c4d181809243011449049e983ca093a4f3c1a7220527760178c668f771eec0c0818500fa26c4079920700aa01c44e9c3850069273621c856d070a165a4d9c0e3024109062f18240936300cc0179103227a030c4d7c24300e1265e7f38ddd07ce3fa2386c28505ea1c324c9c4d71a6d2626191834a8e830d243a09226930737ac80083e720112446811904f0d4a414a281c23b0a0521de33488a50c911ab63568876921f0c8c51a4909807601ba117c1fd045d23fe0fe922691fb0b8446fc0fd0c91234605b8340914b0a9c45248b380a222ca452c2a9006921de54f832d14b1214e7e38f95045a37ea261c4c311a120e604b8462906b0c8c54e47f789e22a8a3dcc839121214a447f42e397660b8a3d3cfb5234237923cfc05502291e3e548832d14951ab6193832314891aa607a80f70c91187e174868683a702e406181d28b4f0aa416e456383420d02281d22706462ee2265c3232129130e46184e51189071647884e511f9) (ReplayFast.packedGroup 6 0xafc03185fb246e1b1c378927f07d600341b58e271ee638bc3ef91e6857f018c2fd86f124fe0fac0068bc90b360dac713812b23ce0aa407e8f3f0a8a1f147164241850e0902091c59b024638bc1148299052a0c5c79685ef0bb60b9c71a41238b3616847b1400d9aca00340918e3f057e38ec06183f507e23d7c720400d824638fc2fd82bf1c760034717860f08e211bc2358e471c8638f40d681af03520e2c7138e371c520af46b2879d21a6391436b8a410c332b2c71c460f9aca048c71f85fb001a38bc30780750002002471481a5034e389c71b86e51885183e722860f1c56048c71f85fb057e38ec0068e2f018624c472385b3183a38e45c982891c6e06bc30c8e43159634f429f8bc49727030c15f8e3b1262391c2d98c1d1c72048c71f85fb001a38bc0308187161346bc8f48aca9263048c71f85fb057e38ec0068e2f00c2061c061828b235e47a45658e39107f0e0c5d1460f824638fc2fd800d1c5e061c0cf819d0342183c71345fb81a235921e6c4051c890afe0918e3f001a38bc0308187018611b415f8e27035606940d6819f1c6e38a47218e2b051201d406991af235635941f583cd0bf6133472089311c8e20fc1e583791c8a102c71c4931824638fc6b283eb001a38bc03082bf1c4e067c71580d308da06947148075030e06ac71b8289235e47a48d585a10fc301bc00283ca8bf7003471782bf1c4e06ac71b8289030e06947148075024638fc0cf8e2b01a601846b283eb08da46bc8d585fb126216843f08e4692630f2c11683791c5a38d47228b931c711f86061883e879b003471782bf1c4e06ac71b8289030e06947148075024638fc0cf8e2b01a601846b283eb08da46bc8d580c307991c061f18bde8bf7048c71f82bf1c4e067c71581ad1c8614fc720855b07d2133458443cd879a24c479e42bf824638fc236800d1c5e061c15f8e2b01a617ec26b8e43035e06a4307ce371c52339414482bd1f3917ee0918e3f057e38ac23680d308fb275c6b242bf824638fc236800d1c5e06740d181a11aca38a47218e3701a2135c3f041239aca048c71b8e35185a38ca091ce45001a38bc0c380c3016e0a240918e27034a06b40cf8e291c8638ac03a80cf1c66183c15f87110bf50afe0068e2f00c2061c69a877d1c7a11f423c8e471c76100c1c582be8c1f0d1c60f45fb837614dc29e84b3081a3902091c00d1c5e0af40c380c3016e2f245e3860f0bf6048c71481a91c8608b471984cf09ae38d471685c11d3e390471d826f08020fda307c00d1c5e0af40c380c30e02434c363822d1c5a38cc71a85c1216a09747158e31019e01dc0ee86cf0c1e3cf62cd8f3c9f4b09742e04f5f98ca38e2303c1f104a10b4e2008d4c824f3a1c71b40bf8b760892006c1871aca02fc6a18d47045238b43038e3105723cfc7238077050e38cc7138e351f4a0b1c60f800d1c7e38ac7af80d1033a339456b40bf9c8a359402e8187016e166c2da85bb0b72391c71d847b1f6e389c0d581a5033e38dc7148e2b051a01d40678c5124d638e48dd80bf0446301c0eb8e311032094c14a8e32817f02fc05d8bc9178e088479f82d3024e333c7164fb7816e38cc14c8fa59c6a38cc1b48357001a38aa3d8d0d50245181e3038e448c6310043ab436b89ae0f320f7c40d083d00367228d65019e38dc0c380b700ba2f245e3800d057243d41118c07045238d4716801d006607bc0f68e310b3616ec2dc85b50c9238ec7238e3308f63d4c62891e91c72340c1f083eb1c7e307c74f83b706d618c414a400d9c8a35940678e3701862f245e38e350c0e391c0068e3b0b761ec2006c187051a11ec00684d71c8606a47148ce51f3b01d456b400d959e2edc03b800d1c620f3c2cd8d469f33097414a4f958572088a012c1eb1c6201dc0f18e271f2a135c72181af0b360bec012411d9c7e037c71940259c5a389c26b8e4303ae00ac01280c50906122471f8e3d1aca0df4031803d157604dc3b8811d0d753e560f58e3103c638b4019802b004a0a1c7238f9517c2390c26b8e3b0b863cba7cac2871c8e38cc7b68f609ef706ac0984f77851a38cc72380df090a49527b9cd4304523cfc7164f7186f610b2092c19700be0af400591af23be47bc007821e8017002400581249edf062c0c68e2705aa38da7b6c5b51c89237e07d88de9ec3037c71f8f5f1aca08b47178f6d1c763d841124f6d81b638ac6b2818b00ee017406f8e3f018e0fac4eb84d71a06390c368877d050e3d8e5e98e469ec300cc05c82a29ebf11ac2368e3d17ca38ea40fc357103d3d7671f84031c893d6e12e82929eb3055c0a64f5380ee0a148d74f3f845a38d41658e2e999f0e24667462d8c5a06ea79ec6171c8d3cee7138f39907a38a279ac1ed03d6078c13b8313060e2fd40f5831303da0c340178185029d3cc61ab8e349df30da471a4edd859638d2743c2c71c69387615c8e31198638a2708c7571c792a6618a818494ab351c7184a53830e479a2d8c26d116516ae2d885aa94830ffc15f4a3f947e38441f59074947f0f8c1f38e1c933b2674529832d153126761938323147d263e52a8327064629024c6c98d131e0cb44ce489d862622726a7c87b10b6041c4384d3d9a7a3b742228e3e9a7b111c21f8e3c8f0310fc3c043d78c9a0f5a69cc0771df1341e27e8d06986b13444d64b7f80ae0ef25aac0c91a9d)) (q (ReplayFast.packedGroup 6 0x49c7138199000238ec26b80ed1c5202a4070810323be01dc71883031619040e01781028593002c717802f059216ac081c1030b3608922d5ce37000238ec07081271c4e0b240cc84d70152477c11c86a51c8d0b2600582c91c5d002e0938e270b7a000471d85ab1c8e16840938e270332135c05480e10206002c8ef4125824a183c71b45ab8b5608e60188079047238f22d5cbd3024e389c0cc80011c76135c05480e119b108e6245824281db38cc11c8e4701da38bc0938e27032201d40008e3b015203840118029001a2f4c2d580c501be38fc2368e3513262b5c72182b9057a207c71b45ab8472391c0938e27032201d40008e3b00be02a4234848b092212143788e3d1c8638fc93f837d09ae1afc1e44239800238ec0768e2f0b42049c71380e1004600a400682390b56031c2fd8103018a38fc71982bd090611fc71b8e351c8638f41ab8a830ddd16ae71981271c4e03b471785c51c6a0af471b8239001a16aa2e2c0011c7611ec0938e27032202a403a838181c22b5a11cc0011c7611ec0768e2f0b42049c713819100ea02a407082b915ae040e0008e3b024e389c07080230052003406385fb018a38fc241847f1c86251471e40ed870200bc0768e87044503b60938133020600bc07685fb1c7e38cc1118c1f05520b7c6b28369019e38aa076c59b1c8a16d416480011c76391c23d81270266040c713819100ea017c05480e1004600a4017800d0de2477c93f84d709a2390c7208e330472088c71f82a905be35943418abb09fe38f420580ec879b120471f40ff81fe04042df4001824e389c00083cd1c5e16f671a82bd1c6e0ae40068e330b570d5c1a143cd879a16ec72243cd80620a8c0938e2701520384234848d090e12047218e3d1c7e066403c85fb19b2120471f85fb024e389c02f8469091a390c0cc80a9090e38f403c877d0da200c426783db1c820ff471c8acb1ac900060938e2701520384018800108d2123424384811c8638f471f819900f217ec8ef84cf1c8216ac1e683da8b5700042468e43024e389c2348199090238fc2fd80e10152121c71e807923be133c72083d51c6a2e1c72240018062435c6b285ab21a61b5c2de8e33014e00022dece4508060ffc30c8e3e8b5716ac05680011c6516ae0938e2701c2047a000c1271c4e02a40708031004600a40068bc9178e031406380db1aca38ac0c5811f15ae434c03a80010dae38a403780ff02020f844128e44859300bc7ca414585e60512093c029004600342d580c5024e38dc7198e3505920d5c15a45ab8172049c71b8e331e620a62093c0f91c5203ec070802f063a1c24093870b0b5612442458e431c7a051417a85c48b571c2407e80fb17922f1c2de85ab1c8916f630b8708824f1c245e980f91c52064c0938e2f00c201d407e80fb01522f245e38377185a11b42358e3b1c7a16f45f24c2d806203ec07e870901f238a40c980750152049c717806117a60ddc0148023001a30b47218e3f188708e47194c2d97922f1c23784791c7616f47ae918297a7008c014800d018e17ec06284851c7d1c260118029001a391c38480c70bf6031471f848317a517162e28e308e13391c07c8e2903260c740938e2f00c203ec0548031005e171471881dd05ea1c2412285e31c7a1c8c5e9c6a51c851c2603a80a9237649ac23d84771c76438471e45c584a2464412541279dba049a2dfc5bf0b8a19221c0c02f0449049e0178222815302a4017822301520e04723828d024d1afe1f58d64870302a40178f6d04490bf68c88273061d02a6018801b004600a47178289050638dc7198e311aca02a477a830305fa0e04055c22d1c5902a67178e33001a00a405482891c6e008c06282831c6200bc127828f068102a671782831c6200bc128828b1c8e122c71e848f1c760df42488e4300460a0c7188e33051238dc05580a901c200c400d802905e63bd418182fd1c52051438483811c5a076435f803d1ac92f160cd8a53059238da584c199032a3cea517c05d08de17ec584478980660a8c5f28f2f07b611a42468e3d1c8e390c3c48e2f03d638c42f18e45080a0ffc7208d651c72340429d837b145e1f9a3c4c48d1c8611a4722840507fe39046b28e391a0214ec1bd87e70f1208b41988e2d085a07942f18e3094ab100c5d845c38bb63912210c47108f611dc71f8e3b1c7a020411f4011832e017c2fd85c317461b448f4915922ea047c00480111726391c2108e3b08da1f247a9859b14a92e8e2fd8bc9178e2b2c71c838900de0f841f58e3b1c8a16ec1ed45c3832e017c2fd8001000a000c01e811f1c5a1c0c8c58d4324fe166c3e48e3b0b86391c5c9c471051a46ba582c0611c6201dc368877d126338dc0cb8e2703263ce23efc00d025509a63698c2d0806102471b8e3b1c720a241bc8fa51c62077413480e11f4a38c46168e370dae1c5c368872b001a307c2e090b5068e094c7158731103206341798e291eb206d2076c08109121f7c7238e3b1c7200345e48bc71aca24c42cd85a11c5e350c92a8e2d00b2351c11482251c6200bc7b08e5101da389a498c46d0bf631423efce3b1c72359423685fb17a6166c62846e5819e01ba15fc2bf0336063c71b8e2b0c1f3cc48ff42bf87d617ec23d8063050e01dc1bb86f121a649fc15f860f0b4238bc11482b91ee6389c26b8f1b1609183e03b828708f6) (q (ReplayFast.packedGroup 6 0x38ac71d802513ad000e007805f1c4e000406380b91aca01741168e331c8a38b471a80df01b60d5c71f8e2b031600243be91af0da246ac56580691c7200140018ad7043a1f2441f8e3a8013017c713800101b638ac0c5807700ea387400440698002031c05c8d65159601bc71c83f507d639046328e3a801f017c7138001018e02e46b2805d1c6e065c71980df1c7e01a471782bd045a39140078e2c80d338cc0348e370153359487a8e2d007a000410c805f1c4e037c71f8197018e01741118c071c8a07b471885b91ea647a45d1406980d202a4717411d8a920b22054c0a90207047400040ab83c6333a054c1ef1ac901a615c805f1c4e38dc0cb8001018e02e46b2805d045a38b47228e3301be38fc007c0090efa46bc56b86d123de000c0078acb00de087c71c83eb0b36307471d40098002037c71f805f1c4e031c6b28077001238c408f820d21a638e436b8aca80cb0f843ab405988fe049a008c547216d00067198e450002016471f80651c5e16ec008406580ca38cc0008069001a0a643fd80c480cb019471881dd0506359471a80591c7e17ec719800100ba11a42468487091e390c71e8e4701522f140cc8e26815301dc91b8733029901966b2822d04710166719800d1c8a000424080a91c5e019403483211c62077420184b30156391c42c805905262d6412981030e3a46ec1208e1082070a4c6b28bc9045a1b3c71682b904d638d46b382ea815316ec8a640659c8a00042408403178e2f2409a8294800301647228bc9178e38ec00080650156391c14c8103081238e41bc8d65081238e401f83e108f60f2c93f86d9015104d6257860d0965049e20482ba80cb000471d8059001a38fc1348e3d024e38c403f832124aa38bc1c080651c4e359409d8137051204d209dc18b032e08fa093ce3b00b2359471f82691c7a2aec3bb86c70532049c71782830d9e0afc09b82b914a6389a093c299046a38ec02c8d651c7e09a471e8abb0ee20cc40008e45001a019c688812724aa32d4723807d050e178c3f18e29026e04ec41842699c7e09a414c4381801a46a419042698002003404092551c5e38ec13486151c8d0afe2368d650bf6017471a83571c6e24c415e8f5323de1b3a134c46d1aca0fac2fd805900ba0a2c1168e2d1c6a0da41ab8e2b1c6e06347cc8e31160a3d4c8d587e0826b3cc471b400b980e43d413f4001852a11a46b2805d0002003412982690d420a64130826f1c6238b403b81db045a38bc71a90b506ae38ac0c28e37019e06340058285246e088c3998f35103204d2134c29917922f1c2e78e34847f09a471b41238aea177202cc29900b20a52054c6e5015101660918e2f0b363914006823f1c7e0afc1c08e3b00d20164718807705060f34721848d1dbe03121e6c3ff1c7235945848a2e80b339141ff80690002003412e832100b20f443c490cc8703048c717859b07010afe0918e2f0b360afc71d83818b42184c72342bf8b36003415f848d0702123c72343819c863cc43528e36857f01a415f80c4847f166c722800d0156391c2d08e3b090208fc20182bf805a0f62091c59b1c8a350c6a38229024638fc60f8295062e09fc2f785dd0b86103487b41238b3639146a38e31001a184c723914d070238ec6b282bf0246390a1c0c01107990b36873822484d30d7471542399c663e64716414d852a094c1204135829a38a205fc46d07c628f2008ce450f1202fa005ce351c660a1403b8f6f019e0ae4033800d059600447138e3f00162edc69c8ce500fa04d411f8dbe8017037c0068469084249540058e46843308a406f8e3f03df38d4008c2b905960b1c16682c51c4e004471b40ab815638ca093c5b52299049606e848503dd02d61c18a40815739142428bc9178e037c05a80ab020712bc71a80df183e173c076c5f1052902ae2da8e2f1aca0f842048e39007e38d485a8e2b019e1b9413480aa816b121430b40a99df238aa02fc0010fbd00a60c78d348047037c90640139aca004c71980671c5e38d405a8bc7045a38b414a826f1581004e005800d1885002e000802b003200b40408e3d1c8a11cc71d85b30806461a000c00d0052008c01880011c7603b4714800b08d211e4239846d1c8638f471f84350362077a005c0ed1c52008c0058e43002638fc09a8e328027017c723800b1c86008c01480131c5636f471940138016390c0818013000238ec093847d1c4d017e0058e430206004c0768e29000238ec0938e27004638cc09a8e3f00be11f4715405f8016390c7198013024e389c2978e2f020602a40008e3b0b420492009c00b1c86040c0008e3b024e389c2688e410016390c01180290026062c0cb8e2b1c6e15247198d1f06ba074a009c5ab024e389c2978e2f002638d415c85bd1c6e03b4714805f0152003493591bb043238cc1ab8cc3067a38c4179873104a60a4a009c0131c8e08e41c045bd824e389c2978e2f0152038415e80131c8e08e456b4381824e389c0548380802714bc717800b1c8603b471480011c76049c713805f0152008c2d085ab235e46ac8f7821f1c66004c09a83cb0d7e38fa2d5c00b1c86008c014800d00f238f424482fb018914be0768e29020200c400d8023005200bc5e48bc70446089443b85af1c890b26244852e8207008c014800d018e17ec06284831c7d002e017800b1c5e3e540058e2f0592) (ReplayFast.packedGroup 6 0x110c21f8e6c9a6b40b42238e709a4739cc8228445205d295e52b81829a3f440c64f4cada15a04146d28cb291130c6c65641a1855e171205dc0bb0186069c0d08c671a36116c6cd486191122182592c09908c1201e4038b24978b201c5e24363900e0d8a526c80714990d7e403835e8fdb201c3f641ef900e07ba68dc80722bd0bfe40382fe9a23201c8c74b63900e2d8a011c807004521de403887698f7201c63d4aa3900e2a8a5adc80716b5241e403890693a7201c4e941b1900e06c2452c807114934064038ef49907201c6414cff900e449a67cc8071a3d0c86403832099df201c6914325900e0c9263bc80718ed07ee40381fa97c3201c5f04be3900e2f8a062c8070189234e4039096806b201c01a4889820e22221d0c3a111a53396329805a999f201c40080231895319e40380c318ce457a661c5f11af91ede02887b6995b17c404b827e872341f483985091e9d0836106834e81ef091c04b80f7070e0e4462340f7900e0c544838035060603da52bca57030932261638c0698e700bc1238a5698bb037c92a48df91be04aa626d03d1f8e16848294c4b8d660c648dc4c49a206236a621cea31b2e360a61cc22d1df930b67b281631cd5307623683c8902f05fc40b817c973f2e7c7924bd98636025c2f8828097a70c6c2f78d668147028c0374bc9831e06da5dcc6650d112ba65cf8f22901f312407c8cc7034a36ca199c3331c3e2ba4840433386662ee470c48059f021a0c7c4461b820220122cac5d9101e176434286370b2917962f2861a978f15bc0f18592978b01f45ec47b187760edc2f6923086d7066426b87b106d52ede189830697370de45cd4ba389a2133c8064b9f973e135c2679062973f4194268906a9737018c23d91ac971b133478b41ed8be207b24acc57b12b12e1e7f884d11e0d2e0e2b081a30ab12d3e027820e843308641874b3f8e02317461f4b2580fe4302588c4cf0241179621f85e4961f147447148af914222bc27288a296130a4c7f94b05a23e08ca567c4cd099e3c82322c63b0c8a1722045c4630116117a4bcc50d12f12b2e10085fa958312643104aaf8baa48c2411c5590ac214840d98822954f01ec13b4a83a1a21d7a1b1ca5906c5294e02b8b9a913323c4083889090df23ec437810711310b8632282e0949b19141548362850b0a241428fb28c0f18ec3198606948303ec7bd46078c82191c3034a3f8936125c592452f831214ba51ec189169d0dae23c836a94670c6477547bb8d1e1eea02dc57500b528be2398dae912b18bc44a4a0f8d663a22380c46d0e01099613290f28523037c14849d780f62aba4c9c0c918e525162668b3e926305645874021805a008248fc6af1871246e0d29124922b036473b4907862a28ca47ec2a911f923ce18b8a8691af199462547bb8d2a1eea010c019004115f6273857c91631d5c92b84628faf0354631459f81aa167a297c0cb0fad04860c881208437135c10d821d0a5d086e10d8ace857711fc15d435f834e0c821a9c35306be1a8a093c127147e0fb41f483e51c1d049e09388b107e60fbc70a48b1a0da0fd47054127824e41ba44dd1f52075225631b86450c7a0ec242cc5ed094a0ebc22f4855802e211e2f88e4a908715d42ed483f8cca467487a92309073106455384169063175c88b48258ad6483c2e341f5844207d240fc2e7026920662fe87f3a21e33f23f6c6b3063232b409a47e399fe19c23f0c1051e651e5e10a82308ca717c463c44db8cb612dc26d87970ca5049e093907e8fbf174c75547c98406475a3e1c5f90bfa2e0a3cdc5fd12351e560c7818d0ce51e262fc87ed228902ae2fe80aa89cf139c275879489cf235427288d685c70b8c27388f28ea301dc8a947338aa6210a385c2af071d1c2632586b122951bc63e187428ddf080474042e1859a0b8235fc6210d961d0a30cc7a521f2283c2bc408d9d423d5472d8efb1f563ebc221808c8c1f1034255460d831606da2fdc29f10a9179e02a8d73077517161c790d68b87007448f45bd90d623dc0838894813f035404f45ab8d66452a2bbc5f91e1914be23c84d7079d029e3b886d30792029c03744ef974e44dc55c44e181ca1bd2247c47519dd11f60c0804d02fd1086029804f03050f462f3875105ed0f36079814e87630e3c1ed4381906a29321b7c62b0c6a1832127c033049d0d9e6f28ff307e23fba164c5fd06ce1fca15fcfdd1f6208b47124269940619c2131c2a519f108fe2b585d5076108e618d817e843f313430e4219a13a0c1a106cb8d0c3907be04084891a3500160028e6a83db1294233414d829a245447d84e1120d05360a6879b11e505362778b10827718e432382de826b1acc18c8c88824f28fc1f88e168207199c41e82de815f17c425740ab8aca15da033c067015502a62f7859680d30e5420d897680bf17c400b402584c6211a009c5f11071003e2298e92801b226c193832d1161002618c8372800b3f9412a8f8a8007035c1b74001800635940008e2f05120a0c1168e331c6e38c47168e3506ae3d6a000c003015e00040598d65001a001471b8f771c6638fc0f780a8800b000c05780048007000c0048e3b000202e4081847108d6391c71e838b173e3912004c46d08f611e471f8e470026390a001c00f000638bc002ce8700be389c00080c71aca088c1148e331c8a037c06d85bb1c7e)))) (q (q (ReplayFast.packedGroup 6 0xcd465a8d9304e6203c7344e398c9a164c31e86a2939b27340384e09866a09422d3c5a725160b6a6dbc66d0bbe13fc80b4d1f838e25b468f4d7b93e2353c75b4a69a1c61e7c0c24a498816292232bc6571db229a2499c4090816156232bc57b0c9a195c2f784c3139a24cc42c866a926701c42138b6b0285195e6b28657213e3b6449949bb9376143476c89c893773b644ec49b9937626e26b2ced9112d351e2ea880c921f0e0448783c7131d2bd6145813c955b35948c8479b9db21e6c68c47e38cea1f643658aad0ca21f743b287e30e9a3b6457a4aad955a1872522c6750fb2270636589c087f3351c1fc4949948a3e3228ec51d1291344e76c896293db17b44f646e380fe01ec0598e9c813f027c3718560995f13f420b41e183c237a2652c3ad0cdd25660278958972f234c2b04983930638e45cb4b298362118a4f6c2170b2d20e600e8098869b0d3441c40019a2627b400042178712085a54bce7d0a1a146459449c1906a1872492c9250a3614444e04925924614344924a91952e144c54849bb8a1a26ea5a3c5fd10552a4e704905f07e241a2547c5f916690e8646a83a111b92926204856094732e0c0e58560946f274c23149738a1a146c4b9498993120cb41938a8e931328dc1918a48913f36dc6bd8f688b4b228428c889e8af315942d28ca50af120d62fc8cae87030e041968835152525e64c4827892e325e45a3851112e127d643689f48f1f1e3c1918327147138fe35786889af70f9c7b547c38aae146c28688668d731f0c35c422b8d2601c46bd822a9c7b178419742bd9e32408415e8fc49c3715842ae80df090612ba53fc5091c3524fe49f8a7e985b30b475c4d6987e635a271dc21d10d538e61f883eb1ffd38867108e3907e60fbc70f4e399c260fd483b4e2f80620eea05dc1af0175388683d908907e238826ebce2f1ba52ee63588bb886e33b5c1b84dd59bae0f946ea4e2f9f820fac7e24e2b9f72476c7c44df99b9e3eb41f58fa69bb30ed444d4cad9a9a32b452a4dbb8192033c7294b1d8b1a2c726afcd5f1bb136a67f88fef07ce3792115c4670455357e7e883e71fad32de1c790cd0b8932b62db838e990700ec01c8000972f379c1f18de8927f24fc7564b63890615725a4c73f0e5a0f8c39c4aa1a09637fc1f890349137226c55092131bf12cbe255812695f3135c821437186e240c2558c5d3222d25e628d8978954344541f18df286e337ec1f3903c868b0dd41b892ab068929c65c18b9693432684286899e93eb253c2888ada93e72f6489791fb0026079403f8057070a2d8c4838d748fdf12943f749bd8fd22d22499c9bd0a32272228ac5150a3224ca49ec92b0a362722499c513165d21b628d886c8bd7159c68785eb212119865388da90cc113ae55084eb156122be28d8932915b27cc28989f490db14344a84863927a1182337c5ed245a357a261c66f0cda130c457467190c6139443244c38cde195c33887d12126130a337c4b9115a12e432b866f0fa643e44368c83110921b625c88cf195a21b432b866f0fa643e447c8af9112d32b644b88f90cae19bc3ee87650fa643e465687e899073b2c44b4c6f8b1a47ea5b9ccb316cb47fc5ec4b5d98de230a5a6d1fb13a6004a445c88d0a32222a4c0c20103fe260228acb1f0a2a2d325a4cb1f0a1e2d122f5c1f7072a17aa5a0ca4119052cde35990ea948315b471743018602181a168c2d114810c7e34a8693063e09fa10dc4790435040e17381028c3f1abc30f483f8ba620fa593c0d51b7517ae44485eb12ed22de45a84e5116d2c3e00f809500aa36023a3d0671c120f9c82f44c38ca219b4457837f0e8e130a55ac39f073a238a559c485095d25964b28511166d25be4e1896f16e608ec55e496f92de08ec285cab30a162ad24ccce570a262662538cda9169125be7538b4c928329c428d894092db071c53680f3193d186e34986490d52186a4b3c8f50a3621a24b0c6990d3609e24acc26d196d15ee2bd8b0f12b120ae4b6882b12c1258e4b3896f0a32258a4b3c51b0a3a2c7a4acc57b12ce2562322c6470c7645ec3224b1b96ba2d923a8c14b0069178e2f1875094cb2c9c58d850f168125ae5328e2b12d525b6415896c9c6f228428d885c94cb146c28c895e927b007c04c493b9276299428e893c9277146c28c893a884b036413e4085884a08ec0428e608e8f0c9c650473d8e7a1d1c8724e358a32143c4e04e3386364312718c0f31b35270e7948f37138538be1d68e9885bf03f416f4053809e014c0c24b8f8ad646741c18d3a90b31acc851440f875e129442c90e1081d20964068825080e48c434c880d0ac22e3c2af4825a4621a6440685610aba0fec41243638bde0d8a5c7c80b10490d461a88b8e9c5b30942af4e0f9c1e24024b0c51912c138ae28e8b1a96e3006c04e42cd82760b325b2cb6516e111f623e809d193d38a60de83709c4f04bc0a14e258676031270ec383168515c62e585c9091a15c270bc279169e09f255ec50d0a262af24b3c50f12cd385629a855e9c2312042e24e0f89ca23d2705c83d05c936fe11085cc9b7b004c8fd80571e4d36ce76c8deb112d24e649c851b14b936be18d8d97812e0602546c6b3038e00223f6c1c71cb21fb4507490f921e291c487832d1519359669482e49a7b02e406181ca9a730a7c6654d358aca1bba691cd231a6a) (q (ReplayFast.packedGroup 6 0x3cc04b85ef13790d8618d85ef0c9a309431f86350c7a190418f89b110ce00bc3cf818283e702f404b831b0bde29645208b7103e6006c47985991c72241c1b08a44817b020405980bd1cb2354a0f9ca4106362dc40f98cb301e6365a0f9c64d0bde07cc897832f184907ce04b8a41040e29642f7825d03e5354e0098977075e12ca0f9c64d049a07cc1aa890685f30c8c04b874d0ebe43e492e922f1aa60be26a1c44d07692be60678ac89397415457c8f1e915322a4787891890cf19342cb86930c91014e3e2805310ce272c107486790ce082a5f5d1571b6621ba1c9cb4b07252e7e2da8d4295d32e7c7154acf959e2ba24d4c37b088a123c4d48088869b13dc48f84a5069901de03b8bea9693008c248855e93bf014c104499b9ae606123f2c00303091dbe3b7899b0402262a3c9d2ab0fc91dbe4cd89de8d93109c34787931c6a38bc00f863d0c6a00c40198143025e1dbc87089d30eb217445a4872d07ca0cbc36487489c6b00cc1114e2f8066088c3478e2f0f27482c9018c450f2601c2717c63d0c6a08f42a585d10716389a652c66d194a027a345c6650d1538b6123836d03622d3262ac66518a938a62b585d30cca43d469d4df9843a39547654b078c9a31e21fcc2a507f2181257fcb0715fd2ece334856b14823a641d98d3b17661ec2583c50d160d1b760fe8a2d0dba23fa6e6c2b50531372e6fc8dcd07ea0fa46e54db1840e081401a439781c60e5a680c2e90cce0bc2641cc8300dd2806680830e9357018c03c8473235d210e22383e31085160e2c187c490871b7c3b691ab06f202fc1d2859b108526064c08a0103fa26aa004c6b1001128562e98de2938b27140fe8a1499fb01ec0408462984737dc6fe85091b6124fe7108c23127d27a600b89e8953f2a7c67e4a07940e14d261bc5ed186d38463598c7c8343068486b45a98aca16a2705c25d041534562d98d148fcf11ac21f87e69b3b1d9c16c4c3980ee43f25d1d17522b2135c23c8f1b02b9232680a8ba31e22133478548a7914e0c9c4644b9f83c213447798c391b392b3e5678b9e9b6f09bc1494c498b8a38446244d7b9c7621726bcc01b1c5d35c60e98d249adf199c71f4d639cde35bc1f38e6c999f36c47a583eb1e91319e7378d6f07d639ca1c3c3871f1d191e31c864698b717f42de4c558ba61a1a624c48d0abd2f9e60f912e97b7137c3f6814c97770c740384b7194b200d41038b4095fb17e457e456f8bde15bc1028596896b148425a42df85be192217dc5271dd1022e17d808a96df199c357868696c72f946a6910b08bd2d4e12a8fe0939726c446d492d8bda268a412c3ad07662292083c9cb020e24b23c4c66b05563abc2f88097040220941df40698f1201a45b74987840207fc4c34ae78b5e2b9a166c6670c960b3416d487183fe08044384103854a0cd40818d928873366421c4b138bf22c4a5a3c6990d420dd2598c319067238a2323c6430c8e393a579c7571162119254fd1c124450ab61568a9e8117456c0454ae195c2144c5794a8180fa01fc03d8d9b04fd0eee00c802d07762a0209dc34102752a9e03f8aa6948b025c18d8cb3148a060256dc0cb17b52ad604b8aa98636292a54fcd7115b52a5e2e884050b9129e686b8bb1091a2002526c185148b03cc3cf49bd9ae61e7c6c049b9881610348fd497997761f545f3495d8c6a31524a3c0f111b522660198c5a8fc348bc3f082f890cf09d452545018352319a23ec47d0a02440a04ac0950775209624a8b7a903b23a447a839b11b90e8655a83a08fef29e40a146578d2214b42b084a514de01c425191f88437066410d45e58d6638b205dc699017503de03f80f689db396466742a7854e2932275cd1f04e22162260c18501e6279a25ccd651bd6027c26085190971139e6d9809f12d5132e2fc85e489833b6459844b99db22d4a1c3cdc507ce3e420fac22d1781027e27381f50ad612e405485ef155e027c32b864d070e0c6c27684bb09ca132c26043878d9a2a1c028838712f209e4047829889cb13ac27287f690372aa428d894689cf07d42b584b9015217bc55786570cd2027c326868f054a0c4c6158a9f00a20a048ff868f0cd20a9461584e700a2061427647e390360c8c40e44b983ea12e42ea809f0cda0a4c1788ff88973139c25c89bc8f7738d44dc4605854a382c18444cb8bf2132a0fac37f013e07d452285190fc507d60fa8657054a0c5433a87d121261f4c3d98a970c0a26f23cdcb630ac1145644c886683eb2d1c68c409f8cae027c68983190f3615ac6a385d5047e2abc3348de30a2a005c89681f51ac60eac32688a50c3633fa28ac6690baa071c41242e18c8618f4170437f9db20dfa04fc66d0afa027a280cb711a3d027e33684ed013e17bc6bc90e30a0217bc18c864d038e21643dd800f00e244f446d409f8a02027c33684ed0b821acc0e384ff0ac111f60e3831908f9140625c851489db12e44b1409f813e19b432b8db712ba35e462484ab101a140471585bb024e13b2624c6930632312c0e38a8d05860cd419c8545213231224aec09f0c9a195c6db86690cd6438c18c8c4b038e2a3446d82c30f3e44f40c280511855027e32b8db70ad6193404f85ef062e09e414080a900a20e1e36683b704a20e1c666409f92ba195c0898db71c8219b4359912d09fe027c6bd41f5854e07d2720c669054a) (ReplayFast.packedGroup 6 0x16646e940ad82d23d5c0758eff008a055c0128537015a10f404486e10e2e06dc0c6882f1f7902b60b48f5700fa01140ab80250a6e02cc2f480890db61b843b38717036e02b40c7818d1f923ef4246843306be2f847e191191ee103ae0228157004a14dc09084d1099e3f047e480eb02d23d5c3068713238a17fc04440eb891a01140ab80250a6e03ac21e80890dc21c5c30682131ead03ae7a180eb032201140ab844b01121b6c05881410866141c7e14121804a137c3f6804502ae04843ba86e1079202247e085ff887a17a622284331f8504860ab80250a6e434c38b81210c1a3d0c0b48f5687930de41f280450a6e2cec4a283c91f8a3f24056854d1eae2a9412982911f6916664c980c917fd0c16069803913261b4c8e2808919e610f4182458781a61e2c8f489931a0639747be91bd1f69152e14e873d2159145e05982951f69144e73a86d90eb61f9c3ab8fc28a1739d421f837b22761b4a26cc52d0f723f22249c3ed09a211263aa8992887732047e04437881a3f2a214cc251f6909966e980d1194e32a42148355184a3ef45218fb31ff21e9c2c6826488530144059884908ba32ec3d3440589160f462ff8fcc879b10147e543afa19e3f2a1b6c40b1f950d86245843a85ef4a0c77f42d181e21e7c7df803907c2446c1f887571f8a2ec441e8fc303aa3d0c0ab89a8855b03ec94142a1831a062c7de82d11dfd02ce05982f6849b0ffc7e5415b88d63f0a059c2ad016602e40ad8f5719f23ed20adcdd300720ab4150824d1f8a1b9436991c506da3efc1b080c7016e043c0ad808886db374c01c82a10dca1b4c8e2824d1f8a02dc2238921021e056a1b0c43d08860c1621b8fc2855b0ab47e4824d1f8a14fc1b042ad9f920ab41828e5c86c33d5c06d8fb4860f4a0477f43059ba609347e2846f0542031c182878b0892127a182c2a123d2264a17bce5d055b035c7da42ab80ba374a150c24d1f8a02e41f082a11f8e0fbc1f48fbf17163f020adc15b1d490a8615080b9055631947df42ab849a3f141f88dd2854309346eb427f8b1a2cf2126c0df1f69091e1f08d151f9502d61f983ed1f7e3f2c05a8fc082b7055c0ad83cd1e8508ee1818fb283db3d0c0f5c83d1dfd04a660d8c190d4502f60e38097148a07b2034c567012e0efc24a806880bf44244ee84be804b145c33580bd04a6005c012843d02522a4402f85f90c3a08ac45641298252093412381ea825302f409483230e82225a094c0bd047617e419181290c4a3832126c02515c107ae01281ea83e707f43e981f30fb9091e36e80bc825317e417b83d10ea6188c126405f8a2e02f41298017156e144c563402580be0aac05e82530a2e07f40948247004904a605e825304fe145c18c8119002e27a44b7812884ff0aac05e81fd0a2e0c64129827f004a046400b896f225a3212123d273002e091a02fc66b017a145c2f6805f1d5e198412381ff0e7509363f88ca0817b270c28b866b049a02f43c4866084ff3b64757425d8d06402a126c5170cd6270c156801306361984126825d063a0c9c4cc82a5060e3abc11a85770f6a1e8467d82aa84bb3abc2f48ece849b0ab44e185170cd6091c19180130cc20c6c04b85f11d5e17e4126823504fe07dc39b424d8ace1ebc31283d0848f2af4285422b83fa1efc3e381f38e6a43e43b2825b1b5a0adc1a4834f054206340bb851309b107ae4fd851313fd054633284fe825f003c86240f78cca1a12054c86111a9010e8d28ea0801f0cbc007804304ba050a021c68f001e2c3400986950c8218f431a863f087a17bc1298867075a054438d871f00c202a414086fd025e010c2268769102a1cfc11e819515e902a612f8142801f18f456f8695002617bc054827f19921844007812e8153004c05491bd028502a62c68695002610f42f7827d188e119c90a841b047a1bf43ac872d02a204a4031847b008a0a1c41684290e0d004e326831b012e02f40098cb31b2e03cc05488471dde24b44f389b1018608ac1288be68153004c659831b1b2e03cc0549253111102a607b8691002632cc18d8d9701e601f432680a91b620eb44bb8d99060a352467040a9802632cc18d8d9701e601f405e8bd906da31ec05483ad006a091c12640f78d22004c659831b1b2e03cc03e80bd0c9a18e431b8adf01ee07cc5a080a90cee0ebc1d68035048e07ac2ef887718d6130c35682eb129109365f8910283e703dc0098cb30636365c079807d1b620eb44bb81f31a92440a0f9c01319660c6c6cb80f300fa36c4520867701ee02f40a48e2d0d6903de31b8adf002632cc18d8d9701e602f4444912f040a307c5a64013812e0c6c2f7864d002603dc0198031003e2d34858868f06c103de0098097063617bc32680f7094242c48b089ae81ef025c2f784630026124c67e81f3090e122c3f791fb037e193418d80bd0b3223cc2c68587186644bc12689f31aea1bac5e9834301ee1554178887705de152c82b48f3817a2d922ccc0970bde118c2498cfd03e60c6c6d890cd137a2224639818283e717bc62f4013817a074c0098097063619340f986b510aa090c1b6803106c3045452b41f3817a074c00981f314820d82009c01301ba354a1b0c0bd03a6090a0f9c0bd0bb234946378b64817b02f40f983610b1a25dc8fd847f0b32070c0de80c48b332ad41b0c09717b20d84659831b1b2e))) (q (ReplayFast.packedGroup 6 0x100c7e5417b891a0e2c12140599f8e3f0c01c8ea51ba600ec02c8fc507ea14ec237806f0da21b5c36c91590f321d6c24f843d033605ec7df894508663f020cdc53b1f8600e475284871f82133426284f282f73f1c02c8fc50a76374c1fa846f00723a9401d806f0db21d6c24f843d22f901667e38dd3016611fc02c84b100723a9401d80b3194e32a421e8451089a113c72e8fbf07e616640ab816302be3d5c7a1842903a101667e380391d4a374c02c84a5089a3efc039c3f3098e235202ccdd30166066c02c82bb1ff23c241fd89591f8239740bd80731e85066e7e380391d4a00ec7df83f300de1b448ac89451f820e2c52a8fca82d300e4752803b08fe12047e18fc107da1334032c75500dd001e7da81ed0422094c00383e11bae0e0c92190d6800f08441298dd303da0edc02b80391d4a01940728f4300fa038c77f800701c23f140668041016616644c9843d088647a47e1838513a6204c0f28fc91f6611bc0b48f5706c230847e68fbd033601da1dbc7a70a2608466e980391d4a01940718eff01ca3d0c07081ed01061f541f08dd707060f6c86b8cc7250619a49218c33101e0c6c0c2406583da3f1401c8ea5008213d47e38507070a01946e985990faa10f4129844b0a26015c10883b70b1a105a225c0391d4a01047e284f51f8e141c032844b1ba5144e12980b3052a1e9a032c3e900ca3f02283c4f51f8e3f1401c8ea500823f0c2218dd307ea166227ac1ed1f8a033401c8ea50082374c27a8fc3088633cc2cc86df07c2375c37b838310163f2c0848fc9009a294c1ed84f91efa174c1008b1a89eb374c0f680391d4a010420c8dd70b3210f474941ed9f8a00e475280411f7e248436f86f703da132408541ed80723a9407180e503d9112e2cc843d086510661fe875685a3154c1688f568793113412787331ead05a601c8ea502c614fc0b4435f80723a947a1815f1ba603240598fbf108a13847e28fc708fe0c1e2a984b0860b2a6448d424f9ba611fc01c8ea50166033c12786d70e2e0c140ab81631cba026c00f8434860b11fc05984b105a314dc2a381b7031e3f22127c0cf00723a9401d847f016601bc1f084ae846f043c72e421380723a946e980cf09c214c47df417b8a6e05ec7ab819d08fe02047da802319de3f340f5c6a51f7905ee01c8ea50166063c0658163036e1c54688918b034a3bfc26b89b280e700e4752804100e611e40318537032a057c0bd8fc70aa63d5c065852f154a2b24389825322ca1ba417982371b16093c7d9417b80723a9407285311f7e25144898ab882eb135c0f540ed88ba0ed2026cfcb009a294c7e28383049a1d5c7e1817516863f3488590d7091a02cc6538ca91f6a05ec07683b5013e174c54740ed81da2bca0bdccdd0bca0a620bac43d08860edc0288e5c82e300e475281ad034606a477f8f571e860564306404d809a3efc29b8fc51ba6056c7e1816f879a1d5a0adce7524521f9a026c0391d4a013477f80e31f7e3f147e383ef098e14dc6e98e750a261b4c36b86d9083244d43cc875b021a13d43f38fc317ca17546f588f4809b01340cf8fbf1f8a14dc6538ca91ba639d428986d908321d6c3f38fc317ca16dc2d688de809b156c24681ad0a69011601f86e48073044c012853702ae00e472e817502de3d5c7a18189008a3efc0268fc501a606dc090c71523d239d46e9404d808a3efc01c8e5d02ea3d5c0b78f43031205ec01281570a6e02cc6538ca91ba600fc06781b70e2a47a403783e107e6446c7e38481095e116c1dc4045807239740ba8f5702de3d0c0c4817b009a055c01280451902374c7e08537194e32a406781b70e2a47a40908f7d1a060fb47da8fc704f60ee2090c5b11f69011601c8e5d02ea3d5c0b78f430312055c01285371f8a034c0db87150e3247a43ad80451ba6375c68180eb1efa25647da40459ba600e472e81751eae05bc7a18189004a14dc0ab8fc501a606dc38c875b0e2a47a40bd80b3195201146818f7d1092359c07589591ff20ffc60840eb887a114c0ad849e808b0e0c01c8e5d02ea05bc0bd83e1153a365c28b4039804a055c29b8083008a3efc6e980eb1eae00e47e2816907c204846eb8699070622c454e41698192264c18286d71f921c5c5e4403980723d0c0b880eb1eae374c0228fbf004a329c65481691f8e101c1dc8457076a16242c78f0882d301f406481570a6e32047e083ed13261b5c38b81b712b606347e48fbd027f2f8c7da403981d63d5c6e98039019201147df802502ae14dc29787150e2647a48e2899301120f8421e8a74824315842af880b1bad03ae0228fbf02ae00940b481bf038e3d0c183819101d615342a98fc91f8e2c4437d916519ee14242988fc281d7374c064805d00e63f147e580eb015a11b42358fc11f860ffc3ab40eb9f8a374c06486db0da233cc4c98fc307c21d5c6eb40ad832245d4058877d0f3a04fc19482b905e60cf47de4045808a03246e94045804a02b47e380eb1dfe01141ca81570a6e02cc6e988451f8a154c7ab860d0e2a1c4c8f491c51326022488d8fcb087a03c6240923e81d702b47e3802502ae14dc078928b1f92374c4228fc50aa63d5c0c781b70e2a47a41688992815b03ac77f80ad1ba63d0c012853707e6264c36b87170a5e4a047ab40ad82ae02b47e083e5024210f422384451f8a29bc7e14121808a) (q (ReplayFast.packedGroup 6 0x374a066c0751f9a03a47de818d00223f1c7e480591f8601e401c8ea50166374c01d80cf0dca047c36986d7050a471438b8fb5100e03340b881a91cba150c7a1825f1f8a056427088b31f7d03360c680391d4a058c0b7884b036a094c7da8347052101d60748fbd031a01647e1807900723a9414680cd1cba010406580751ba6047e02e817480eb047c7df80111f8e3f241f08dd307da01d2066c11f1f7e00447e480b3194e32a40bb83e1019a3f1424188b3122a116409f417781d23ef4146818d00b23f0c03c80391d4a374c02e803b019e05d68b986e4827f0c6c05790af095903ae0ab80eb18c5047e0748fbd051a06340088fc700b23f0c03c8045808a374a08ec44502ed011602e83f3019e45cc02240e980223f1c7e480591f8600e475280b3035e03a424183211f6604747df8049098e0dec6e9805d07e6033c02286d323d21dac1d184451cba01ec5f08fcd00ee06240c58f431dfe246c07c8e2517f504766e980e900223f1c08e83ed0875047606780391d4a00ec7e480e90dca1b4c8e2811d1cba058c04382530b823ed208ec07b027d03a60088fc71f9201647e180391d4a02cc7e2816f01a6150c72e807b17c23f346e9803b02b60fd43728fbf0da21b64028872b0eb63ed4075809d1a5a25641298fb31efa039e0ed8240819b3f1c1f083ef07d23efc03acbc31f8100467e48075019a375c7e4811d01660042066cfc9023a00e475280b3019a374c01d80cf00de1b4c8e280e70906151c256843d08b208da073c0391d4a3f246e9803b019e01bc36880b122ea01647e180751f8211cc031807902de39740738eff01c6062c08f877d02ea06a40d78f431f7a0ca437440e79f9203340b78e5d00a201ec08e8aff00ea3f0402c8fc308e60df401c8ea51ba600ec067806f0da245641e5865f00c6137c03c80b3194e32a40d6817503120a840c68f431f7a03e46638be105ae3f341c4859d006a075c35b80e701d218a425e417580f601647e1847306fa45641e5806300f202cc3be80c509220f420b7c0391d4a058c0034121819e374a066c0cd0a590476296836d019b3efc02c8fc30a6e151c7e2808182b6374a03ac0b300ea01342964075891a151c89f405980723a9402c811d1eae01d472e8163000e18c403a8e5d023a3d5c01c8ea502c6001c0668fbf00920164127843d1ba6446c2cc4075823a3d5c03a8fc9031e05bc2288fc500ea02040ab816f08a23f1408e8f5700ea3f2429f846f01a610f4108849f0b0e374a03ac07502f63f02040c11d1eae034c7e481210a7e06da03ac11d1eae05bc2288fc500723a941838f4300ea06240ac835f06c205d41098081016603140d78fbd050a3ed412f883904950d8601c8ea5023a3d5c1838f4302b2062403a8175042605bc2288fc5019a020405991fb02fe0c541af80c5035e3ef4896828486bf11b403180d30a822b22183c21302ea0c160d4853482eb05bc2288fc5019a3efc1f1846d023a3d5c069843d00723a947e48121031e14fc0db849f02b21e2c7a191ab02ea1c02109c16f08a23f140668fbf07c611b408e8f5701a610f401c8ea509123f24090818f0a7e06dc24f815702b21e1c7a18ba31a523bfa0b7c11d1eae03347df816f1f8a034c1098469090e122c7e08fcd1ba617f462842f7947a374a109cdd302de3f1408e8f570a8205bc7e280cd1f7e39d436b8717042604747ab80d3010202cc0b880c4842704747ab816f1f8a034c01c8ea51f92063c29f84d5024303340908fbe842303347df83e107c61d5c7e0416f823a3d5c1278058823b0164059811d1cba05bc23f8451060d05be02c8fc5042205bc7e04211819a3efc6e98e750da245648f480d100ba016405f82131dfe077c0cf8f4300ea0bdc0ca821085ef11b404080b3235e1014062421383a203347df8dd31cea1b448ba80b302ba07bc7e441d180723a9407080e305ed0476066811d07c21d5c88d411d80720334752811d1e86057c6e98fbf0092166421e835e823b2d6c02c81df1dfe04747e480391d4a038c0668fbf01663f140e88fc1090e2f120e8c3e308da04360ae84d70e0649fc5ef40cd80b200e4752810d1cba10647e081d11f8a001c066816302be3d5c7a18dd31bae320c36881df1dfe2e8c108c11d1f91077e07c928283a3016423f84070791043602c836d1931016608680591f91043601c8ea503be3d0c07281d11cba3f1c0598ca719522c5c228845308aa3f147df810d012e374c06886f502b214147ab410d8072074472e8b1708a63efc0598ea503be3d0c072843d08a23f14086809902ae08447ab8455194e32a40bc854f0049043601c8ea51f8e131c02483ef009e374c7be8e750da61dac89a83a704020432108c0391d4a3f1c0ef8f4301ca062427782131f8907b62a684b083bf01647e481df02ae2104018872283bf077c7e28fc703a2397402c8fc9091245fc7df80391d4a07b477f80e315721bcc8ac8b3b21c23f020f6c0591f9206a42448081016603e448d8bfb1c4a3bda02cc41b03be3f146e980d100b1077e0e890c71cb907467e380391d4a020c02081d11eae032c0b181ed000e3f241088f430a623efc26383051dfe363429b81de860b0c14585421183a23d5c01c8ea502c6001c1098fc683a3106c0e88fc92152084215dc77f1f91084601c8ea502ce001a0f6c41b03a3374c06480588337) (ReplayFast.packedGroup 6 0x3f047e384cd1f9213640ab80111eae00540cf8ca7195215342a7812b000e10440188e5d164e05e422e83bc802b3bfc7e080591f8600e47528dd30076012400a80731659005602480391d4a374c01d80291dfe038c02c8fc31f820df4239806300223d5c03c83e11bae0fb47e38fcb024a3f3403a8fc90332057400a86fb0e06075c198927f085a0f3c88c860919b203247da8e5d04be092a03ac0110efe3d5a024cdd300523bfc7e080111eae135c2688fc91f8e01241f0877f1bad01260088f570a92068c01c8ea5007601647e18fc106fa11cc03a8fc501a201bc36891590ece31d4024842c80eb00448548f56809317dc8b88fcc805300e47528eff01c601647e18fc108e600447ab80b3087a00a47e280491f7e446c0868fc9090607b2039c77524fe434c36c80a31365012677f80291f8a10f47e080491cba374c02c8fc300e6124c7e34073802201cc7ab40499dfe00a47e280111eae329c65480491f6901ce2038c2e8093014413d8ad4805310f402c8fc300223d5c0598443087e39747df80510fae35142cf81571e8600a4022c0d11ba500a60c880391d4a038c7e080111eae01647e180290df6462c8b289ab028214247e481a3064a12447e682871f6a097c7d94029892a00e475280e300b23f0c7e0847300c600447ab807902ba3f240d18dd31bae00ec0378265015a1b42008c2ab002200a47e2853f01a601647e18475031e01e401c8ea5008a05945644045808a3efc02480731dfe02040578e1d1f9a01d47da40af8052375c8f480291f8a034c04dc0391d4a24246e94081805200447e2853f01a6063c01c8ea50e2a06dc0ab81591a523d0a039c02900223f1429f80d3031e02cc7da80751f9a01cc8c587150c5901ce01c8ea501c601147df804900e6004203ac02902de39740228fbf00a202cc6538ca9051a0a1c7de8fb31a5a097c22e8353052d01ce0ae8e1d1f81012600880291f8a14fc02c8fc3009202047df4049809209347e0404987c200a40b78e5d00223f1429f80d3031e01647e180b306fa01147df836d1f8e133460e877523561c5c3c580eb174d011602c8fc3002200a47e2853f010100a6008818f00b23f0c01c8ea500ea3efc0248073008a00a41f084011ba63f04067806f23d226aa014c07300ea3efc00880591f8600e4752809b1cba032c222810f0db60aac014409b80ea026c7e0911b0199026e04d80af0089033603980391d4a01d47df80490022063c02c8fc3024226ac8f4806f1ba502be0598ca719522ec400f8031090202941fb869b02e6054c63c8098814b116c0578c9a8137026c02c8fc300ea3efc1bd801100723a947a1850912621c3c0aa848f07360bda04dc0391d4a01d47df8049002201647e1809b1e8603940ac8509014a042a04dc121019a026c77f853700e601647e1801108ea063c03c8dd300ba2be40ab8d288137011406685510a6e01cc01c8ea500ea3efc02480591f86004423a818f00f202cc65380e31b1a047466c81571cba135c7e08bb10062007c0a9809b0ca60262066c07300b23f0c03a8fbf06f600e47528049002211d40c78079016612ac259843d09023f040318121235e1db488d83a2808b3f1c02c8fc300f201d47df801108ea063c0398044816b120408840a5906e24c2039cdd3016a0044039819b1f82133421b8fc680e701d46538ca900e6446c7e5848107ba16cc2db8fcd0b8a0a341438fbd06023eca039c07500e6029401c8ea51f7e012403786d70e2e13ec1688157015102d605280391d4a01d47df804900b23f0c05a8eff1ba603340748fc122360192074c0b309022ec41ee802d182e3f2c7de85b3051a3f32039cdd31f7e00e475280731f8d033601c8ea500ea3efc02480591f86004423a83e100de1b4436b91590f322f7c7e084011f8e14f467440b580723a945668dd321a61b5c8c58715014a00e475280751f7e0124008818f016601bc88d83e1090212cc29b80cd037501d6008818f00723a9403a80b51dfe03e4566918b0e2a047c05280e8823f004405a8eff01f200e475280e300b23f0c23a818f00f2048466c40f989ae10ea05ac0b507c201d402c8fc3002211d40c78079194e374c02e80cf023e3d0c03e81a51f9604fc7e38c8101f23f041be8d291236058c57c89ab0a6e148c8d583cf0b36177c33e88550955058e03e80b3018a12147e6828d050e08ec7de413f819e00440598169018903e66408fc1023e3d0c0d980f900b23f0c05a8dd3019e01741f08075002211d40c7807915f249ac29b8331145e10f425540f981f2069403e8039016603142428fcd051a0a1c7da8fbd1f66307c69583190fc9047e6e980cf00723a9403a80591f8600440c78509126202c438880e9836a03361a38c1f1f6902d603a80b51e8601f406681a51ba601647e1801108ea063c01c8ea50166017401d80cf00de1b4436b91590ece00a438b81b7018a12142408fcd1f820df45968c750a46182421840cd802200e47528eff1ba600ec067806f0da22e8c21d40b5802201647e180391d4a142417b407580723a940ab8163122a3972008c0591f863f2403a847308d63f047e2801116423efa008cfc9002201647e1807508e63f0423b8fcd048e3f1c01c8ea51ba600ec37286d30ed611a405984c706f60e8c222841d1cba28f403d8f430352031203ac0751f9a00447e380cd016a))))) (q (q (q (ReplayFast.packedGroup 6 0x9408e87ed0bfa044c2d2836f23ca26540fe81c482cb06540cc8d348247067c0ca81990d621a2431b8bb9217643dc0da85750bb204740e68123078e059435083190b2e303c88483db1d7d073635890bb036a17640ca85fd033e06643448bb921ee29ac2ba811d039a299c24b839b206e40bc8c08ab2839b18dc2f6859703ee07120dac1950bfa06640da81c58de20ada0dad0f7033e06d44bf41b794f608043e041b58d621a2431a90f7198600943f6893a82cb1ac4344863521ee00943f68e111275048e87b86b10d12067c0ca8165024606d431a90ca836b2a243f6894082470f8409141a39abe37541f983ed1f9d067e87b8bb90222065601287ed032a066435890bb177243dc0cf85d9034629cc85689c10e85068e0d1851b12e9068e28d89570c2625f42718bbc833f1fb40ca86b10d12193c5dc90f70346067c415851b06de250c4ba897d12521fe20d1cbb916a206545dc90f714e60a743f686b10d1220ac1b78b571996271a0cfcbb90a3625ea0cac1951772285a0cacbb9032a22ba0ccc199177206542de419b8a42125464b419983322ee487b8111843a0442091cbb90d62048c85d4199a1ee06540cc8e8b21ee22820ccd0f713ca146c87b892f032b1fb401241938d9226ba0c8c97312c9058e0b1816b1a7906263328a2682f722fc0bbced9117905d645c850d116903960b8864b0d5e194c0b781751dde03944a68acb1ad60fc435f4175809603920b9c2e7084d05c6438816f02e215fc1cf887a82e321c40b787ab0f4a1d143df922710e605c42fc888482e31abc325910110f2339449241558f461e342d4404d809a05520b7c8d50a1a23620b4c20100b1057e2ec815e82cb126c32d82fa82c70674192415f94a20d320aec061187104fe31b813e82b715cc6df41558ad628520a9c31b1501051632689ec82831a8430d413f8c5e0b8209cc057163904be2e9880c824b1b2452f404d8ba638a4520804d2211047e18a8a1d0ea23a1208ec11d11ba24e4009899103fa17b408f8a47143228d434783150986298c6b38024823f004c4c881fd0bda193408f8a6324e600942d58a34823f1ac408f412182263b1208fc01315c6264451a86dd14c1047652d851914b904461148002821f0eac888410d96061812085cee307e23b4a084cc3317f103e60fe8b051b5903de1008d910afd03ae76086831dc103a66f286831bdd039610082330c321c92069cbc11a820f9c69740cd9ef23dd41f38dc0816b10f427340b3966e283c24a84b48163148440c405980b22232057c5d301ed02b627b80248153294401240a7815216f41e3888e814b396c72f822d1aed028e1528aac81371d2c306408189760c8c272407984d604ba03bc56d0b2d01d66338ccf02be4662039c337234d00e6438803880d317e42f8806880cb036405240598a1a2242026c5ef0ef6302c41f80570df1012619185f90cb63832022c3ff221500a6014887104160a4c1788f81007322040fe88928053082c14982f11f0100560c98f52802301ec03f8d4b000a2082003c295168d000e0018007002209347df401180223f1c00183e100723a946e9803b000e01647e184c70a16066c7e2401180060f34003400380223d5c0148fc50006011415d400380523f1400a80031f7e374c0088f5701660fcc20f8fc6808b00a47e28007002a435c00f8dd300223d5c0598ca7195201144c98e5d1f6a029456a404595fe01647e18475008a000c7df837b0da21d9c294842a808b00a47e28007016602d2014c0591f86000c7df8dd31cea056c36885370ece14b416c85251f9100560018fbf1ba6001c02c8fc3090212347e28fc907e239d40ad8aff0da2148c6ce4003800e0e0c00a90d71686442c0088f57194e32a40e88003055a1b0432383ae8007001c2468fc919023f142348eff0052000c7da40298332374c0688fcd00ba01647e1807900723a947d9911900ee0a1c8f4926b12120cc42948497085d000e003848d1f923bfc0cc8dd301a23f34061805d00223d5c02c8fc300f200e475280030da247a48ba80b117260e5c7de82b906ba31ac19e81451e85000e003848d1f923bfc0cc8dd301a200e4752803b00ba00447ab890917ea3ef414684972486000c129813d1cb9005601480151f8a374c57f83f509f63f1a014c015009a001a00acc81000f01140088f57002a067c7e08ca71952374c00383ed22363f1c7e5855323b204947e6802908ae14b41aa81eb1f9100a60088f57008a374c0038fc107da3f1c7e585530c1d001e01c8ea5007601140148157000e01647e18fc106fa018c0088f5700f2329c6548449014e397489a816b1e86039435d81091f6a07e456a8f7d009e09ea022cdd71f8a011402c8fc3000e3f04596927f0db2026a014c0071f8201647e180391d4a00a47e28dd31bae00ec0688064805300447ab80290aa60122014c0111eae00540cf80b30399001e01480070093005401c8fc700223d5c0cf8ea50166072c8f3883d1b2643dc7a1886f0ce2071409c88b68053001c0088f57002a01647e180391d4a02cc0ef83df1e863f242848514800f00447ab801500b23f0c01c8ea502ae374c01d800703a2077c7a184d90a92154c7e48fc51bae065428480d114ed001e00a8fc11f8e13347e4800700364a2a003cfc700223d5c00a819f000e00a48f38d6f0af900a61718fc6800f) (ReplayFast.packedGroup 6 0x3774310849d011108be117821f941226dc3348da7052607f47c082650ba62b4c589821f1ff60c745cf87fe845f35943348da705823b643ec87dd0e521d94117831d06922b42117c6690ffe085411789b484cb0a4c7fc425d8cd218542e341539aaa054a12ac5b31135093e2f7800f1399093662a86991815091e341889a84830974807423b8bde2c1a11bcdeb16ed02f64f580bd12e1087611a8968815b02b400040e981d237b2109c3151acd08466438255197907e67ef82551f0107b64e590371cf2413459f9042829330dc04f407386320cdc0a4807302fe06045af8d330615078e0e386b3193e140468f41df812e29b20edd22702e9021644b8a0d126a28ac4fc808513150736350845d149a366a0d1c7f5034506de1628b02836b07f402c41af8d1e19241848d990353040425f41a390761434427419b89f600020b8c059245e05d20b2d2850501057e5518b4682ab307c21240b3a4b60dd2055cc0118061a8a021c843187d00260f18b4e8003009400480430d62071c3cd8319141e000470d91f906e5010e000857a80131ac405985610aba195c0af800904160c5c6be826f06e606bc904400982be010c35880b30aba1584004879b21ee066c52880ab02ca2ba43fd815502e22a8c0d48c9f022505c6955920882cb43dc11440ab94a243dc11480ab02be010c35880b30aba002432b90f7033600043258ae90b9e09c42f9415f8d6202cc2ae86571d6617640af8561095243dc0558a510002192c51d8d4502ca2774929858f14da1c241a885cf02ea3ff4616812282cb000435880b30ac212a42ae86571d6617640af8a5114763514342863702e205940894171800229b42bd415f8086057c2ec83ab0829057e00f86b101661584055800921ee066c0218a510066089c44c8ae90c96157432b85cf04f635cc0aac6b10aba14842b0849521ee066c536800921ee05540ef8e7a82ab016410088a880871ac405985610952157432b879b21ee02ac52880010c96057c11480f10062007c08a8155113236e42e7861704f60afc5368c5b0085055635880b30ac232040af855d0cae3acc88485948167294405586b121ee0da41b280b30bb21a1431a90c502aa057c11491091b71055635880ab016617641b4835921ee00240cd8a51082e153456788c90c261764352901a816743dc528822921ee02ac00486b103360da40aa80b315d10556055817100b2071c1b48a51001243dc1e0822902be226462188870b7a455c331821d04020554655415f94a21ac40af4171838e02ac1b490f70d6200240cd8a5103aa170c3e6822715d236e40da8a55192d057e0da82a30946325a059c7fb0382000444c8b7f11a61042000c00100b102666a781ff22ad000600486b121ee00940cd8001198602cc2528099039a1b245df40b381561ac464b8561170614d41ac848900e1000687b86b1001200940cd800102be02cc0b88a51123e287c25281c9036e068c5f28bd1003e0ea459241a38226076c73d4171804a068c059815f000243dc35880090336044c0db8e7b110e455c14e817083d717ec0ba41b7840203bc28d89c4834702cc01286b10eae068c64b8561091a2efc0e48b8b10c5068e059815f004a43dc3258d4d17621994364838f053600e44b3817185621d0c3d4816f02e233044e788f88167009487b864b01662cdc0d18a790d9235cc42c845b14d9068e35890f7001200940cd800102be02cc5078b370c961254290809910b200e40b788a9036e33940b883991a7205d20afd0f70d6200940af819b8d82066a0afc0ab004a00042f686b102be00240578b6321ee192c04c85cf04522ba2000c0090d6243dc325820b13ba02bc0af85ed025a2d8c04c8859000102663a4870509a21ce2000c0ab0e4243dc0f5858d0bda1c240af86b1015e2d8c3c1864b1c223a0c1b28c570ac202640b78001034507ae055815f0bda1ac40578b630c961a1431a819f10b2173c80780a71d71077e54d85bc83b7455c44381d19bc2492a0e6c74f0e92133c38241b79b9e372c7d3845707ce3e820dac48d17a2175c3e7419f8226494c4ee87c5001e3bba0cdcc4f0ab9002600486b10cca1a142eb90f715fe01640cd820111460a7415887430f5215fc1cf88ee8337002435886650d0a174c480418980b20804474409981b2013c6be8098800305bc6bd80011ad20f12091c32d10b9002602c90f71146002485687430f5a240c2b489048013002444740b3838e287a004c1230d6200240598189144102ce00481230336067c2ec85d716d208040598b2300d22db2059d0f714fa1974059419f8336048c358864b0d0a18d432786651dde2c8c0cf8b69040202ce5b685f916f602cc24c8b66833f2f4c012419b82461ac487b819b0d0a199453e89d11d961d0c3658621092a2cdc012419b8012048c87b85d90bae2da453e89d1053a332c5b64009804a02ac18c86b121ee071c3cd80091ace1b240a18357135d002600490f70be217b402c88a310fa24046a8890480131ac401281c7141e1e6c70d91f900110666177910b1c4106560e3802482cb35cc51d91690f3e38c42c941238bfa19640598024815702ac02c411d8f8a494a055c19f032a17f409186b1217643dc05585d9036e05943f985210a4e24cc54440ab82460e540ca8025023a2a7c0cd80aa823b43dc3588689033206540918bb92216)) (q (ReplayFast.packedGroup 6 0x3060e481c103622ca40f78c9681230c640e187db0122458a051c7c50971022e18c84c1193d02060a98aa280bf109c5b581248097094c04040359a1e159c26540218ba6199430f40118cd219342b5804b0d1e0a94324802104a6004402f809e802319a4025802104a6028c00885ed0d1e19342b582a50c9200d42cb8ca50766030415282c10fba1d9478284bf020243745008315063a022a060cd6500420b043e98735043900d6025802104a6047a010c081006a00445d986690096028c33682f1004100d604087ba804319b40108034814704346d340818cd215ac025864d062617bc1bf868f05821f743b280810026009470880f90182376c189868f054a19240d79191176e028c080926f00ce119207cc013054a1a3c326864905821f743b281450202464c060c31d032219cc84a8529011e146c1a48950811f17e45a240818022359404f81f7010208d404782c10fa61ecc87c82b10c4e3c04419408f8cd215ac07e804b0c9a0a9404f82050d1e004461585ef0c9219b40478d93020232dc2d580f8811f19a42b580fd00961934152868f002230ac2f7864919220c4c336808f0b7603e417880c081f313e4597408f813e49bc334856b00961934189857b0c0a19a4152868f0c920c0c0c18d73217d0206334856b00960a94326868f01fa027c1028439002230ac2f78649062619b465a830d176e22740808773196e0204619827d04ea1ad40b780c1058e023a060c89b07720dc2047c5d1242a260a040c313054a2edc65a8ddb0cd218545038e250ba2023c0aa82c705aa226c0f68d2315f9012e6b282c10fa643e4060922703fa0b043e98d650096020406085ed0ad643e491381f70b2e009408380130fba1d9407c850d0e9a269207cc2c10fa635940258081018217b42b590f9244e07dc2cb802501f2041e87c922f020a497418c8e1114da071c2298bbb0fc103e604082c10182012c00987dd0eca1d344d340c18102012c00989a1018207f46b240c19aca0b043e990f903b502066b282c10fa643e4083809e8097359416087d321f2012c04f81f7244e206c28c851c809700446b282c10fba1d94336810f009603040fe851f001e12ec040834880973594087804b01f1003e0078eb281f317b432682c10fba1d94012814101f207f4491800f21b61d344a741419db22ada07cc51111e1012e28d82c10a1a05043ee87650292359414f804b02c20642025c04b001e03e44924161804a359414f80111d66249432a895482931d3443641418bda15ac08781f70b2e0e5428d894b096e0d6c76c86c4821f359416087d321f2489c4a64011802215ac0a48d65021e047e34782a500be1512086c2a5066a0c44086410f85821f4c87c810783ee489c0bb40119aca0b043e990f90ad605240fb9227169600446ed8828802317542f7832f0ad6043c0a480fd1aca0b043e990f903ee489c008864d10ee0d8c080866d05e2364c0bd40fd840e2b7c04f40e1869e0d2412d818d15b502860fb825324e6344c0e383191db2277c3f481e5196a2ada044c1a315f102160d18b9a80fb068c56c407583462b5a031c1a306ed01060d1926a802b068c8d740118baa2d2c2b5864d0cd23434020807502b6173400a824d1a8e2abc11f8de307561a84139801119fe229443b81010d5205047428ec5014210e40428a29020d00562ea807500c60054242856b04b900562b585d500ea17348208063082e0054209407580c60f5430a4063808217542b586690a66018c1fd8c3b0b823fe2031c5d5209615ac2e48b4b086601d41fe806280eb17548238b4b0ad630ec2c8903504e61a6421f85a318aa2cd2031c5d50f0a3caa00ac5d51bfe101c2c7904b002a411c2458392802b034423685d500c60f842cd8c750eea46ac8698075054a0a9c30382cf00fa3fac81380151e9901d62ea8d0d0ad619343348545042e0ae407080fd02023c743c88f4c808301042fa8d18808315ac2ea8b4b07c215d433490570b9214cc1ea83d3008237fc825847106fe41441fe8c3b206a09cc21a803f0b461e04823404188020dfc82840358cd215ac152868f0c9a393a010c6691b4e0a9474785bb0bc20a4c11780890bc208bc3348da700820a9401a807d00fe0084187831d00ea13c440440758cea1f743b2808a806b1784020809f0cde0ecc2d78ca50d1e0a943348e8f0c9208bc2dd8221006a040416f86a900e9022e1a489f480eb0cec18e809f076617b43348da705260884152827306fe047c74286750d361f4c3e887b3212600940d8807501161edc2af407583622ca46338075083607e4768892a8113358404440418bc2087c3348da7052605843348da70b763fc410a8167063a0104502834918e21d841f587270461059e2f08cd5054a15143348cd30ad60b7c152827305fa426c10c416185260584152829319aa00a432681670b1a0d9c6568da882cf0a4c3d341619ff216d47fd85f913c5022666a89dd00ce36a2020c293008207f411085bb1f0220446d4404185260224020859b0bbe3fe2020c003054a2474334804105b90226001802905260a9415c82f303fa3e047fc858d0bbe166c33482dd01120a0c36781dd0e3a46ec12285f91ff6485412a40899f023f7c937926d04920c0c73184211e8a05844a94041863a07f41a4875f21f21d8c36587350572095c12d82b70d9e059c020871d238a) (q (ReplayFast.packedGroup 6 0x102039c06100df3b645bb406193d600543e1806116f2004c2f6806f0d1e005c42c8af116fa17e44ed843d0c3a08ac515406f93b62df456286dd1455018603787c300e6018456289db14560a7c6658b7c80c31efc3e18061012e016a030c08300c21a641df8b7c810712544018b7c80e701a45be406f807a28aa030c0150f8633945718b7880bb125c0b74047873e05ba021c5d90cce2d8201fc0150ca500f61008618807740cc6fe83e7207d00a61f7816e802b00f434e803b0d3e193400a80290416385c0eb801d04fa22643e280610b36011c3258ce7174a32f46518cd3176a33c42f083e1007e336c4fb8a1b16fe338c04b8abb022e49fc5fe86d9121100fe2cd803b0c9600fc0218cdf017e1ddc36382ed05721b3a021c3e10506193410582530f8a166c01d864b0b6633d4238806f0da21cac35e815d0e621b3c0c3832b057204c466b82eb18520d640c58c68807b011c01d864d007a082c0f2926f04a6314c02b8ce7174a2f5c66d844707e22d5201ec015005300ec0558ba4802b00ec326864b002a176c67840158b36011c01d869f0d3a33c46738ba50b7616d40688cdf19ea0fac021802917ae005413c8c0719a632241658cd718520a340cb8085026e028c66d40158076011c2cd8ba519e216ec66f85b519ea339c0148bd70086321c6cf864d0c961dbc25c8cd3087a00f400a8cdb1436338c55d82730ee232f48dd80e6802b0174068803b0c9602fc8d582ed058e0b2c3018cd71852065c00a403d80762e9401e804719ce337c1f5816f0b3601cc2058cdb06f202fc3b8876b03fe0e92039c0470076339c5d28cdf07d605bc2cd84111436338c55d837d0ee20cc476c842c805300ec6788ce70086321c1f5816f0c9a1a7c34b864b0d3a020c14080290ede12e421e8cfd08ce102c5aa8211180e009406080b2808700ec326864b00e60f5c004820b19b600dc5eb82530085028e50d8ce280e7015c1eb404780e6011c20680a28157321c01d822d194501ce01d864d0c9617846784047808e00ec643803b174a02ac01d8cdf016a00ec039840919e101ce03080ab016a032401d841519b600f41f0859b00760de41168ca30b6a33d423d83cb24fe1b643728c6901a601cc2118bfd09d226b42a684cd19d9034e23d8c50819300ec67540b58156193432580b50bc2356205ac03b174a05bc01d83ed19bd02ae051864d0c96100c2f040a3807633c2039c03b01922f5a030c03b19e2193432585da808f0184039803b008e100c6784047807633c403983e1008e00ec326862f0c561a7c34b864b081a35543e285db0b36028c17682f124a60ae405581fb01660dcc2e88339238502ae08d8c0d01560dac60a40ab86d630d46ab40a38c9a0474051803b17f9028e325864d008e1f14039840d00761a7c34b82f1014644a494183728147192c61e8c31098e0dfc47d407382de3a3c069864d0902226486b406180ae00ec326869f0d3a082c44c8c53077a11640b2404799a600ee023803b0c9615f427f8d58808f3a3c01dc03b003201fc015807b13de352a01dc03b008e47fc1b48148808f00ec8ff864b06d2028a01dc04700c2055c1f0862b0c66192c05582f105da0d1c1ab807318c22e64647818d02c22bdc10a803b05ca04a45fb407380e6011c030815707c219343258f2b00b200e425c820103fa26e404b8e0f12f102ae326864b18da2ea40678f2b00b2322c68182010dae383c47a87170f2a1bb2030c69f1672292a023c0ab029a044c326862b0c66192c0a38ba905720bc41a3835705ca20f45c4886f05821f643658b95175a2e745c8818d051201840ac870d1742055405a8b9901de011c129825f170a346409e8620829b044c325814d10de2e220a6c21505821f643948230828f192c17681488157044c1f0864d0c96051c10a80590156455c10081608157016432582150c9a1a7c34b869d17e602ac50982ed05960d1c0b08bed040200f464a851b11e9051e089807307c21a7c34b864b0d3a3cac0a38537149205345f980ab1812033c01f806f05e21b5c1a383570e2e06ec0c68c04829b18bc315869705821f643658d190c4217d462d8495152e15820a3c64b0226193427e814d17d6304a094c69f107a251a039c64b00e649a468540a3838e2f6c68340739a1601cc0bb81670c960f8431586330d3e0bc41768357058231fc3e987d921f21ca409482e5014649540b8819107f104a632582ed0c9a0b2c0958cb90f8a07d464e407382ee0f8434f86970d3a2fc40d18d0b06ae0b0468e8c7f0fb21ca43658073022604a405181ad1aba1a9430e40a38c960bb415c862b0c66310417284dd0f2d01ce32582ed05821f6439487d321f231fc15c8bf106ae18ac319869f0d2e01cc05188db034a3104172821502e2137411840a38c9a028c3e281471b5e05e20d1c369037a05220c8c6970c960f546ef8485169232ba0bbc64b1e55059e05b80b902ee0a3c0b3864d02f300e464e41778c960bc468541678c9a3554551820a82c33cac50182c08293193434f86970c961a74089814882ab193470541538bf22e020a4cbeb0155051614e82b321f20c9c5d541418d1e084a092c7b50fd636842bb411f801e1acc7198a8d12b2093a087c31b05f1043618d8d79076a1e7c04b8a56820f06c468d855f091605e423141018776129467e40fd848e0cca07cc1f91cc5) (ReplayFast.packedGroup 6 0x14e000816f0d26071c72c8085026a02ec0d8809880830e6c0b7403b804a008e0118eb30bde004c01d81371cb2078c08f842706ae050a01dc02300263acc2f7803700762abc04f86b9049d00ee0118eb3038e2aa41368142804701cc01d84b9004500ee0e386b30632014a011c023017a00de27b8000804701cc18c8023006e00ec173804104e2017c08c40418076008c01b80010d060cbc546803b0002071c18c86b300a6008c01b82e70cf61a0c6dc819f044500ee18c8023006e071c35982ed007602cc71e80af0bc236e201dc02304e238f40a640379896109c13880c88047396403986b3038e0c640c0850114da25b40b7853702ae0d1c1da81151ae600740d180010132151c53c812b1b4600dc11180b3103e382417380810046265c6b1889f0076447423482870196063c0dc8062806f01cc18c8a6d1ae6068c0008a791cb21acc0e381810a0225b40958da302de0ed404c8d8b0a8e014c0868253006e312c1c38d6302be13b444f803b223a000c13080cb08d2063c116828b03b2265c2f18df6806f01cc18c8a6d1ae6068c0008a791cb21acc0e381810a0225b40958da302de0ed404c8115006e014c12981570d0603346dc80a50102008c1ab80cb08d20afc3a38087051a063402041a380e60c640e386b300a612e479541a189c605ba0bbc5f1019104be2d785b90141042e08480010bc103f6819902d0a123d1a04cc6af0abe0f8435780fd15420ccc33d8bcf177e12346b98033005a007c085805903420cbc0bb812f110e47e4549832716ba469c04c82231546480c2b841a187c203f45508333177e0e342468757179e0f0433d852109be1abc75580e702ea47e4549807102f20b142b885f50646231426d88c281fb1a0c1f081a101fa2f3c5df85d303aa331444c805922ae08047c78dc507e23e4a0d0c6790d060f8435780fd179e2efc24685bb084e05e409782af23f2169a097c3151ae623840bf40998132082409740998416044c08580991f5e37441f88fa2833f2b740944127824e10440b74057876a015c6bc85f1146d042e0858d948327016427b80e522ad06465388560820f03944404015802a041a0c5c015033d061e00a870a80a700540294179802a31220bbc015034105ce00a864682cf00546844161802a0ec20aec015219d056600a864482ab00541a8414d802a21620a4c01511bd051e00a8ce4827b00542e24137802a16aa07fc01501fd04c600a85be80cf00540334129802a3932092c0151ddd046e00a8bd4822f005447e410d802a268a077c0150d51039e00a8ccc81a7005472540d1802a0ee2064c01521b5030600a90e6817f00540f840b5802a0e3a057c01504e902ae00a81e88147005435140a1802a1922049c2c50dcd024610089c4811f36cc47a808b8a1a00d2042c01510b2071c0e64073802a071c35983170be200fc0ef8eef012e36bc58789b1041e2a1a02dc511006b00d402d406f9bba05ba01ac06f004a239c00a80350f8601cc358808501163394571890a8117023c18c81c70d62024c1a2808b0121024e66185f1012e04343648d80811700540e3835723aa022c0a183510176116c70a4091802a2a3495592431a3e064c29a80930b9e09ec400408f8632071c3588c7d0026050c1a283572486064a044c89b02dd02163e1803500b605cc358808502060b9c598802506321ac463e8c4b1a3e2f4c0474085921600543e1803500b605cc17386b11662040c18c808501120dd427580248113016c0ca87c2810b082c4c3808500b600d417387c30d622cc408180891896347c047c0d708f9022601a805b05ce01cc0b784ab147e3e4a042c987006a016c1738c8d02061f0c3588b310632024408c8007038e14b43dc8f9680b7016c4634073806a02b4012805b006a01cc2ec84f7081e2892039c035004a13dc000805b13fa29445768073010a35bc5f48a4e810b00d401284f70002016c5728073006a13dc000805b13fa294457685650cb61f0c10082e90bfa206416487fd0af2269c3d187a109a60c6c361808480e7016c01a80ad15d5016e02d805880d31254030c03d2281016e034887f006a1f0c48680610aea080c281817500b61cba034c90d0f8601bc473801300d2242a037c51911e10186030887f0f8600d4012806f17a6109c03980838d060cba039c7c3002600d45e986af015e184c11e808f0bf21fa2037c02500c2275453287c3063600d435782f9007e2afa030c025121600d435787c311e207f428c8a1911ce2b8c0ba403580e601843e1815705821f643ee87290d961d9404180350026027c0fb865101422bbc4268b2b069e2b0413483491a3208cc0c682890c02022201ac06100de018432880a305821f6436587d30f6602ac05a8035141502d605188968157018432880a301060b043e987b30f4a1f0c2f588968147018411b80a19db20182042caeb15de2a542fc82a50249020e041806105821f4c87c80a3244e3b64030807309860b043ee87650fa61cd43e18aef13b22b0c1a48257062a0a9465f40838146018476c81fd13b101ce0308db300e6020c03082c10fa643e40428ed913b223fc44b4083814601cc03082c10fa643e404287c3004a020c76c85ed13b2027c76580a11509021603087c30026027c0fb80a324e60212051cd6500c1021603085ef0f860094041c01510b23b647484041a38a)))) (q (q (ReplayFast.packedGroup 6 0x32cc2f88193014601e46054091801e1abc39f857b1c660ed4056404f801e094c27d8cb30326174c051404d84163e2a01dc001001e0a4c7f78683200500de00786af0475008e5c581290069001e01f817480030094007803b009e008c0898037009a02641da800700021a0c0438ed2809f003c01b804d01320ed4027803b00021a0c1058091010e3e8a04cc00f009a00dc003804f00b2238c02e809910f607f40e285f911f102660078007000200ec341832f062e008c2f7811301a23b8a026c00f006e000401d8683065e05dc04c804d001e013c01d82e700b2228443d8df911ed0266007800100761a0c1978177087a001c027820b01223a840898157013102460488058809f05bc28c851b009e02660078025006e000401d86830132082c01c8ea1022635cc2f38dd114f205ca04cc00f004a000401d8683065e0b9c02c8cc30046257c49d8de112c5013e0078025000200ec341851b0a320cbc759804f0bda016443c88ed03fa17e40e2404f801e000401d8683065e0b9c0aa8d670e12053469b812302e900ee0b78195004a003c04c803b0226013c00080370242361407b8ebf017a146c4354195801e026401d8113009e000447b8025006e048405e8d851d7e03de02282d31d7a03cc760409991de00ec4b9404f801e016404c8201156223d402c81fd0402146c0078ab10076249c027896a81330264007816f222e2ac4418803b02263a5c59e80830b663b1c2fc89188133003c0b78ab1106200ec02c86ef0c4e159c08980f71d2e0264023820b009e2c7a0afc5530049048601d8007024101de07e803480a73e447c781151b8900ee0ca803b001e01dc029815f076a0c6435883750b82490c89080891336435a0afc00f0d620c641ba805300ee4484534800f1562003c18c86b106ea490c03b85c102bd02b6043902e80a7003c056800f0336003c18c842700a6359a03bc0ad001d0136026800f0bda1f7c60580771c51013600787df0099013e0078113009e330a0a9cd85021a3afa02ac0550f61048e0918ec8809f013c37f4151a2160542094c75721ae040c0188128823f047c0a99076823f0664709811f1c31054e84081151c3d040e0a9839101e6040a0ccc0f3021a41c20afc3dd011103f60af80fc82a30544820418f800631348e584cf171906362688902830306040c68e05019a418a0c6c0cb022a381a0c0d05b1c0603d482c417b9be2408c07a80cd203e442c80e417992923fb42dd8223183e28c404441739f5204547d1415f984604540af41719bf640c408a903c82df001c01240718d061d2431e85d30bae199439c81190e7e350c0389167242a1742039c3b50eae32041c1807282bf40fc7a48509207105460a88dfe829f053c6f9810d2055053e08f80f31be9020e0418ebc825306740a741039ea2422c284908481af03246e140bb819237d204fc9f11ada03d404f40af8aba1e6c29a4077a21201da04ece01206e0454821408781662072041cd85022a3afa003c083000e02740578d4f249617e430e87bf0e6a43e40da8087145a05d408180591d96221a057c007010e05dc7599157249602cc4458acb02ea040c6f088868147316c1ee8617014e410a04ec007009d020e01b8007010d013e04380010106109a003c1050d6629b40e383191cb2008c0bf804f0abe036405d8007220a006c0d8809c800f041402780230d66071c18c8a6d0abe0364507814d000e116c04e8d89003a003c17386830b82088c6dc404f820a29b4359804f0172035c8fc8a32809f04140af800f0632071c53686b3009e109c003404f806e028c0e38e5917c2008c53686b306ae0b9c341867b028605340278db9045204a4057864302f23342027c20b009e17b404e415f838e0c6401186b3052a0dca0acc5850415028e000800e800f0dd405180d704e2001a0a9ce2314fe36d20a8c10d209504de27f81510d0d04d61e1816e823f0f8c0b7411987d205ba08ac3e702dd04361f5816e81eb0fb40b740f387e205ba035c06b02dd01b6036816e819b0fcc0b740cb87ca05ba064c3f502dd02f61e3816e8177069c3c940b38aea0e82057c64102b102962b586690095027e7c28b531ccd02661ce816e812b06640b7408f9bb205ba007c00f1e55021e007886e80ef17b41d68076810b17f40a9404b8d1e0a94050400f801e0092008c93f02dd003e02582c10fa643e46b2800f1db207f492482b6801f012c0078ed91279003e0478011001e012c6894011811e012c2618011010a146c76c8b1912f9021641a8d188097012c24a91ce8097023c04380850046130c0258099011e021401184c300960dfc3098521012a023c042866d00460bc42618087013e081c18d82c10fa643e42138e330aaa02945548105022a03cc93780f521ba05c2052c08f084e38cc04f81f705821f4484986510cda2844937888b24e605ec1528bb704b248ea04cc2c10fa2424c4138d271a7e20d428c8b32812b19b42ad82f112222fd47fa4085811e021c04f81f705821f6436589bb0c42125404284c300220b043ec86cb0c422c6476c87d30e6a2f34599408590021484773831d151a25644b68084810f0b043e990f9011e10f40098035010e3b6444b8ecb11fe14340f98a8b156e1a9c4614087811e004c4dd4085a4a629b2040c31508422aaa039c5f108c6025422f40639aaa1b8a02fc63f02e5) (q (ReplayFast.packedGroup 6 0x2c0b98029015e3fd2014c00b005205cc05f8d4d1fe100a605f8079005200ac01281d702de00b40e385210ab100b6005820b02e63e044bf91bf040d002e015802d0016030c8f3400b806600b4663800b017e04b48f3803101f6093415191910c2e3fb404a8210806724dc016c041017e002c01682330c2e04847fa80c1054602545c38902805b00b405f8612805b010405f800b016200cc151802d004a075c0b788991292003405d87a681833fe43d3816f113100ce05882550902123403c891100663fdc7f6853b049d00ce2468481006502c6060800b017e02c41898427004a071c0a6863b176e076c13387a68183002c05f804101620c4c78180bb849a095405d824d01b600940e38b9681770c845db863b017502c600180c104620844058818e81833c4c580901f031a408a04fc5f108cd010605f809f005201e46a68041001600942ee81c70b1a0304126810904be00fc0bd81e90462068442940c1817e00a403c8d4d0082027c2ee858d00161e9a014c4950051002e005802b180e030406981bd04920534004896081a700ac11440c1849a09544eb400b805608a40de814d0d321a6c0054041808205c205fc1bd017700740a640af81ea3792055c1b303f1027e0eb8024812b000c7fd85a11fe100a60148094808b071c2ae40298052027c02280bb207900a60558029019237ca055d03101e637ea04fc119021a37ea020c0411bea03348154041819603d46f94033838e1562015c23f004900760e38024802f09cc13a80d901d10046008809f0bba004402080b90066027c1ec80d5016e00bc015801d18f602ac0938017017e165c0bc80af095502fe04f8041002202ac05c803307b2049c00b802b016e162c0698025036215ea00bc56f003a00ac0178c7b016e1a6434d81c70386165c0f38eed002e1dca055c6cd0156129c01240ab81aa09ba008c01114b205cc05581cb04b60732055c1c705c6405a008c09f006628c40084041813e0104019801103e202dc017812b14620304019802b003a070445281cb05ca1a645e34041803a00cc0158041114a070405c809f03e226bc56e80eb017e02ac77885dc81b304541204041804a071c06a8561016e06b405c8033013e0f6406f84a70d9a06040f48223008209ca060c0bd001a05ea04fc0d9013e06f434c80c0813f027c06cc221006602e4015802f003a0bfc62281de813f02e401990d703aa065451881bd024e037c06c809f02ca1a6c060c0bd0299027e09380d901be03040ea819503da06040ee8213041207fc04f820b03c238ac07a80cb1b91027e60390f5013d07760f6802b005e007417f80b7006631140ee8c07140214e43b94275819603346f442739bce3ffc07a9002818300ac017801d05fe06f405c803303da26bc060861503bd09be0fc802483ab02e401981d521ae056a0eac0bd03a9035601980b921ae037406a809501aa07540ad80bc81ab02e406e81271462162436680d50066090c2314131858a04c202acd7314ea062c02a41798bda1772077c0ef24a5041e01c8f86800300040bc400f820e003a038c00100e2003a021c043001d064e0c9800e80c70004031419180020642136c001121d05060a0800e8043003c000802081d303a4007426b800243fa134c00117dd09960008d5a84c3000422042418482003a0b1c00102c50396072800e82130004084425f80020d0a12dc0011a0109660008d7084af00046db4255800230ca127c001114d09360008bf08277000409d42498d16003a123c00116e509165b7800e847f35bc007423d98aa003a11dc2cd001d08de00087e2846b00045b24233800235fa118c001070108be0008a38844700044c4421f80022d7210ec0011a7908660008562842f2014007421597a6003a109c00113390846000898e841f000430f800e801b0004006420980022632103c001130108160008bca83f7302c00741f9984e003a0facb61001d07ce0008b5883e3000446841ef8002288a0f6c0010569074e00081d283d300043c741e594a2003a0f1ce65001d077e46b800e83bb361c00741db9ace003a0ecc001183d075e346800e83ab1e1400741cf89ee003a0e6d0bb001d072e342800e839319fc00741c78d5e003a0e2c679001d070e33b800e8383199c00741bd8cca003a0ddc001118506e60008340836b000419f41af80020a620d6c0010679069e00081ce834b000446041a38002232a0cfc00110bd066e00088ce8333000446641958ba6003a0bbc5d7001d05ce000829282df176400741558d06003a0a6c689001d04a6000887482471a04007412180023732075c0c1044902a6054800e810b3a6c75a800f000203ac09085d70bb201645e58201010a3b92090c00f000203ac03c80251a022d82075c00f1dc603ac0908ed501ea363a090c1212216003c77185bb1d52174c0908d8f0706392490e4121801e3b8c0758ecd019a363a068c00123fd02f600082e8815b00044624099801e1abc411407980f20092048c79f0bce003c33c858101dd01e600786af0132024476080790d1235bc3328ff300022fc45e5822923ce0d0c82682bd0bfa22aa04cc0011611024600781131ae61abc6828e33024a45a4817808709ee29442ac8bd1024d01e6007800109ee1abc6828ff305262fc403c809101b604940e540798002003c08284fb0d5e0a4c61982530122) (ReplayFast.packedGroup 6 0x7d40148173041e0164015817502860d3c010875f21f223fc3dd402b82ea04a436e819a804315ac0de85ed19fa3a6441281fb00422e3a014c32f1c65008e2b58009037a069c130821d041e07d42a4802304b900260de800880432774033401f80020c540db401d817a0002006cdc71f3603347cf400b804a000402c81fd0016094c08980bd001a14dc02c82530016007408981731b0601ac02d81fd056e43e43af87430d961b5403780e0803b06ec00dc51b033d0036021817304163a52005c01f00b2492c2fc861d045610f42bd4009803a072a001c001024e055408f4001801a000c0008025048a002c0e7801b0bba00a4010802b0012095401984a100f2026c6f2402b95ce0002010c83d250604ac0d58095020a00041299193047205d40059157039e00ea004c01b00060414012800b039e00ac05b824d005e0084129800903de086411c915702ea00ee02c819302d202cc2fd400984a600a400d80030002009400581cf05b600ec59e80090112345c2578aa9032500ee012800b0036094c00181050066091c0c94021849a0082017c0010382098a015c029001600940e78001048a006c2ee81c7005636ac0178033007e0082019c00b039e0ed40438fee805f002c0e781c704ca05cc62e803f011d00ae014800b004a073c0008245003617742138003020a070409d80a1005616d41678033005e09940b98c5d01a2022402783b48067002c0e78d5504162cf400482530112345c0d8808700d900be7fd8fed1e0e00bc03f807b154e03e411b402f818a031c00180e3032e0a3400082b90c0201d2015c00103720b6a014c00b004a073c00082450036177421381c10b7616b42d9805f009600a40ef88990f4e09340dc8082805300040e0805f0096030c135808280370004213800d004a002c0e781c7038208f400d802907ba058406182a502920192014c025038e08f421380030016073c0148e3318b6215c12a80a2805300040128245005216340e3823d02e6184c7fd817300b23e040fe85f913c100a601281c7047a000421382450016073c26f8029042a05cc6f2802b007500a600580250006073c62d80a7013a08147f8401b838e08f400082450016073c44a813f0ada1604945804100690036001810500020094122800b039e071c00d8031084e003411e83db005e04fc0198581005220f403c8c5b0a8e345c0be807708a2205a017c02f000207041128116805300c40058025039e071c001800d047a0f6c00082450b02184c04e400d8002002c0e78427055209142ee87c51af2003402f87a702ba0764044400d8002002c0e78d790f8a09142ee81050b76022402981d91fde01f40434003804a02bc0488063000604740008025001602bc0488063000635cc0e782450bba00342dd90d704aa1e9a006c00b004a02bc04880630006073c2f3808903b20032001c00b039e000412285dd0052000474b82450016073c6c28eb1045a095412680030b7631740a98078815f02440008025048a002c0e781c7047a109c71981131b0a03dc0a9807903b23ac2048c091004902b60a3820303d5024600082450016073c0b98cd51d6202446b98de51fde03cc08a807917623fc204dc10d1fe102560b980208107052416d405f80be000203ec1690072091c8ab406d80020ae478a8ebd1cda31647b44065800209ac11d4041907a04ac07e80c3048500b60818034800300045ba893723ce04b4061802f006203ec4d7802d008204bc11340418002479c0968937005a002c0008b75018603ec01889af038a028412685830f4d00ce2ee8581029d00b600091e7049a3fe2015c1151fe1009e6de820a8043082c01c8f808003009400581c7039e00040898021047a04dc01380591c6e00a474b8201028a068a014c89904fe020c6c28ebd176203cc03c40278042071c11e8001110e455c0e88058804300040108887022216f2010c00b0002044c0108ebb03da09a474681cf04660f7475f8e7f02a6361403c80cf00b2151c76184d7015a240c451854b026a086a010c00b0002044c0e780211d8a361407b800b0002008408981cf1cfe361475f808302a601e42a38553122a3b0c7468dbb09ae11e402c80ad114601f42a54021910e0c9c00fc21f00b10006000801f004200b40ec8ff88043050400581cf038e137c13f8589076a00fc0f98039042d007e000800b039e007c03c8089005200840688de5001601e40e780f31fdd008618a81c70abe05fc2468304803f000418a81410016073c2a981d900422ec4240801f1ae601940c240218016073c006cde51fe204547f7400182ae0004010800d036a109c00581cf1be2407408a901f204e2ec40e281868043002c2a98547036a109c0e785371902009c0068df11e26409475d901f1ece01b407184d701361f2a000c1b50016073c03c802b005a09fc0198021001a0002019c1b50016073c88580331bea09b46f84033836a002c0e7810d001a407a016c00b039e071c09b8150805701e400581cf038e053c0158137179e157c0688ff88057002c0e78079029e06d421381c7038a061c5df855f01a200347f640298016109c0e781c71ae6009c0a783db21ae06f409b85bb017206bc2d680ef0f4d009e0058027039e071c53a85e70122062c11e82271e11002e014802503ae002c0b7820b047e00ac05f82290f4d00ae00581728053))) (q (ReplayFast.packedGroup 5 0x64c00780e4802b01640e081f500160392008c00b1a9d003e2528098801b071c01f400184b60002004c15500010016000800d001200140bb8195076a003c00890b51bce032480040118002003c002815502ee065400683b501a2400a007c005032a05dc043800d800a003400c90e11c4d003602c8025001a00140bb81950016003c000800502aa05dc00680250392002411780110322034400a8195013e2cf41288276802b00040028177001206540e4803f04160052006c001000a05dc0ca800d0392049409c8009002b05cc01c810701ae085a006c001000a05540bb8009024e072409281950eae009c230816b017a0004002817702aa00240938173032a06f400a838d016a039c161912d007205d47a08f7f05ea003200ac001001200140bb81c902aa2efc86b855903a500260008005032a05dc004815501ba03c408583b5002d00260108481004600540044023800200146908177092a06540aa81b30052082c0118f89019a370a014c001000a065410581771a42008424084950366008c5c58f8280471de41034021800200140bb82590942002400a8d2102aa005c002817704b21284004819508ae040463b4019800205dc0aa874900e21cb40658738802b000400281950392049411a87f71132090a004c005092a065402c85570a36018443440058012057c00240038826000a002c025004200240de81f50a9200543ab800500e600b40ce8019065e440c01887c501fe435c12a8db88033000400481bd03ea152400a875700420014039802d0c160cbc10784df03660a9418980b5027a08740a58035097e04c4302831d0a1a06ec1a5850f0eba1aac58a4005837a07d400a8021041600641da8a3110a205cc028824b000a008a00fc01f1b71008e0078058803300240de81f5002a1d5c2a48021065e00b40ce816308c200648a4816d0be6076a00cc1f5041e0a9409e821d0be6050200ac0010012048c01081bd03ea000c0178029041e056c1258001037a00240fa80210246000c017802902e606fc02a832f041e024c0b3811b00a200642a481b3000a00cc2fa81bd03ea0ed41078db9003e0054011813302ea04a457d852b0cb62612019c001037a07d4010800900060cbc107809302ce046c0288123005e00a40b980050b96007c01a850d037626fc4e48049133d00be00081bd03ea0024091800300aa0084197820f0126059c017811b00a20ed40ad800b1a9e00fc12880d104ed00be0428d95021a3b6a014ca31076a049404b8057063d008e35080ed030500860128001004615ac0048123037a06cc10781f50aa600a40108315036e02942e6838d1a7500860008123037a) (q (ReplayFast.packedGroup 4 0x2a0c3a64005811623d4000800900b2003c002802500d207e2008c08b0375002e04580010012002c0dd400f8bba0002005c0250cb217f4658820d0f7a06cc02290931925001e0b780008007002400182b7098a13247c488bb2005000e01280090e8643e4365875f0c420d3c24a80aa800300740008003004a071c003800f02e6050c005887b002207dc442851b0092216c00f81748023016450c8f8b02ea277488492531d7200440a0808102b206a40f1400b8382016400581fd14323e2c0ba910901020a940a081a902b20282007c05911de21f400581fd143205d4571851911c9001e0008025000e23bc197851b042a2192003c001004a000c003832f042a492c024803702e9001e000802500060cbc10a81131d72093401b817503720c8c7644003800600040dd8025065e085400d4003804a071c0dd851b033e000428c81a515c600ac02c4001804a000400780590006071c0dd81a3028e05d414f800702521f240cc81e5008e02b2003c1c704a60c6c2f880e512ba07d2001c1c70002003c02c8003021e001a001c17300720132000c025003a0ae4000800f03ea0ed40438d31200e0954126817302120c6c001907703b60f7486b838b17ba017412b8271000a35cc0c4808c801f155c28d857b00b2067c4348025002a21741938145175e) (ReplayFast.packedGroup 2 0x405480030016009448b8001039e01640088061007a12543af8da503f1000e0038001804a0014000819500b2002c0cc8003001e23ac006801302ea16f4004400f8016001400081950a3223da001c00b00b2066447b800102e6220c0fe80028013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39208 : (runProg 6 (evenMask 217) (s39208,get4 s39208 0) p39208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h84 h87 h90 h106 h107 h109 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3994 u12 12) u76 76),(R Z7707 u24 24),(R u1 Z4 1)⟩,⟨(R u20 Z879 20),(R Z5346 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1849,(R Z6130 u28 28),Z1849,Z1849⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6847 u28 28) u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4778 u12 12) u76 76),(R Z7825 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5481 u109 109),Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z6348,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3116,Z7045,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,(R (R Z5664 u106 106) u109 109),Z1484,Z1484⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6548 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3428,Z7219,Z3428,Z3428⟩⟩,⟨⟨(R Z702 u110 110),(R Z5195 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1675 1),(R Z5853 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2589,(R Z6735 u68 68),Z2589,Z2589⟩,⟨Z3665,(R (R Z7512 u24 24) u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4248,(R Z7736 u28 28),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5385 u90 90) u107 107),Z958,Z958⟩,⟨Z1876,Z6176,Z1876,Z1876⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z6879 u52 52) u68 68),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z298,(R (R (R Z4803 u12 12) u76 76) u106 106),Z298,Z298⟩,⟨(R u57 Z1245 57),(R Z5522 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2058,Z6404,Z2058,Z2058⟩,⟨(R u126 Z3208 126),(R Z7093 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4921 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1555,(R Z5715 u106 106),Z1555,Z1555⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨Z3503,Z7258,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R Z5227 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5982 u68 68),Z1729,Z1729⟩,⟨Z2632,(R Z6756 u68 68),Z2632,Z2632⟩,⟨Z3763,Z7542,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4598 u107 107),(R (R Z7752 u28 28) u52 52),(R u1 Z40 1)⟩,⟨Z1046,Z5426,Z1046,Z1046⟩,⟨(R u46 Z1926 46),(R Z6226 u52 52),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2960 121),Z6897,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4827 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5561 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2141 46),(R Z6456 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3322,(R Z7132 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z621,Z4960,Z621,Z621⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5762 u106 106) u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u46 Z2469 46),(R Z6646 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3566,(R Z7309 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z794,(R (R Z5269 u106 106) u109 109),Z794,Z794⟩,⟨Z1765,(R (R Z6022 u52 52) u68 68),Z1765,Z1765⟩,⟨Z2656,(R (R Z6791 u52 52) u68 68),Z2656,Z2656⟩,⟨Z3828,(R Z7590 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4739 u12 12) u76 76),Z7777,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5450 u117 117),Z1106,Z1106⟩,⟨(R Z1972 u110 110),Z6294,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R (R Z4847 u12 12) u76 76),Z387,Z387⟩,⟨Z1391,(R (R Z5613 u106 106) u117 117),Z1391,Z1391⟩,⟨Z2243,(R Z6508 u24 24),Z2243,Z2243⟩,⟨Z3376,Z7163,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z661 46),Z5007,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1642,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1642,Z1642⟩,⟨(R Z2506 u110 110),Z6708,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3616,(R Z7437 u24 24),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z827 1),(R Z5303 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z6076,Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6822 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3868,(R Z7636 u24 24),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4012 u12 12) u76 76) u106 106),(R Z7713 u24 24),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5361 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,Z6138,Z1856,Z1856⟩,⟨Z2838,(R (R Z6854 u52 52) u68 68),Z2838,Z2838⟩⟩,⟨⟨Z269,(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z7844 u52 52),Z269⟩,⟨(R u7 Z1146 7),Z5488,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z6360 u24 24),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3120,Z7064,Z3120,Z3120⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4876 u12 12) u76 76) u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1496,(R Z5673 u107 107),Z1496,Z1496⟩,⟨Z2310,(R Z6560 u28 28),Z2310,Z2310⟩,⟨Z3445,(R Z7240 u24 24),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R Z5201 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5958 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,(R Z6740 u68 68),Z2598,Z2598⟩,⟨Z3690,(R Z7518 u24 24),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4380,(R Z7740 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1888,(R Z6190 u24 24),Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4807 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R Z5532 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,(R Z6412 u28 28),Z2074,Z2074⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7102,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4932,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1564,(R Z5727 u109 109),Z1564,Z1564⟩,⟨(R u63 Z2413 63),Z6614,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3512,Z7268,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z746 71),Z5240,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R (R Z5990 u28 28) u68 68),Z1739,Z1739⟩,⟨(R Z2637 u52 52),(R Z6760 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,(R Z7550 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4630 u109 109),(R Z7759 u28 28),(R u1 Z44 1)⟩,⟨(R Z1070 u87 87),Z5432,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u46 Z1939 46),Z6244,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2964 121),(R Z6906 u24 24),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4831 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5577 u117 117),Z1373,Z1373⟩,⟨(R u46 Z2154 46),Z6472,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3328,(R Z7143 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z628,(R Z4969 u106 106),Z628,Z628⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5768 u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2487,Z6664,Z2487,Z2487⟩,⟨Z3575,(R Z7355 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z804,(R (R Z5273 u106 106) u117 117),Z804,Z804⟩,⟨Z1787,Z6032,Z1787,Z1787⟩,⟨Z2661,(R Z6798 u68 68),Z2661,Z2661⟩,⟨Z3833,(R Z7594 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4745 u12 12) u76 76),(R Z7789 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z5460 u117 117),Z1110,Z1110⟩,⟨Z1977,(R Z6306 u24 24),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z6988 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4853 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5625 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2248,(R Z6516 u24 24),Z2248,Z2248⟩,⟨Z3384,(R Z7170 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z679,(R Z5014 u106 106),Z679,Z679⟩,⟨Z1649,(R Z5802 u107 107),Z1649,Z1649⟩,⟨(R u57 Z2518 57),(R Z6715 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7445 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5319 u90 90) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6092,Z1823,Z1823⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6832 u24 24) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3882,(R Z7645 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4030 u12 12) u76 76),(R Z7717 u24 24),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1866 u68 68),Z6148,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6859 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R (R (R (R Z4791 u12 12) u76 76) u90 90) u109 109),Z288,Z288⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5511 u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),Z6368,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),Z7078,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4883 u12 12) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1530 126),(R Z5698 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6572,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3469,(R Z7245 u24 24),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),Z5210,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5966 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z6744 u68 68),Z2607,Z2607⟩,⟨Z3713,(R Z7524 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u117 117),(R Z7744 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5406 u90 90),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1897,Z6202,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6889,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4813 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5542 u106 106) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6424,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),(R (R Z7118 u24 24) u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4946 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1569 63),(R Z5739 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6624 u52 52),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3522,Z7275,Z3522,Z3522⟩⟩,⟨⟨Z754,(R Z5249 u107 107),Z754,Z754⟩,⟨Z1754,(R Z6000 u68 68),Z1754,Z1754⟩,⟨Z2644,(R (R Z6769 u28 28) u68 68),Z2644,Z2644⟩,⟨Z3801,(R Z7566 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4636 u109 109) u117 117),(R (R Z7764 u28 28) u52 52),(R u65 Z68 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5436,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1954,Z6260,Z1954,Z1954⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6928,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4836 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R Z5594 u117 117),Z1379,Z1379⟩,⟨Z2198,Z6492,Z2198,Z2198⟩,⟨Z3351,Z7149,Z3351,Z3351⟩⟩,⟨⟨(R Z649 u109 109),(R Z4983 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1633,(R Z5774 u106 106),Z1633,Z1633⟩,⟨Z2497,Z6680,Z2497,Z2497⟩,⟨Z3594,(R Z7390 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z808,(R Z5280 u107 107),Z808,Z808⟩,⟨Z1792,Z6048,Z1792,Z1792⟩,⟨Z2665,(R (R Z6804 u52 52) u68 68),Z2665,Z2665⟩,⟨Z3858,Z7608,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z7801 u52 52),Z194⟩,⟨Z1118,(R Z5467 u106 106),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z6316,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6995 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4860 u12 12) u76 76) u106 106) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5630 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2256,(R (R Z6526 u24 24) u52 52),Z2256,Z2256⟩,⟨Z3390,(R Z7200 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z684,(R Z5019 u106 106),Z684,Z684⟩,⟨Z1655,(R Z5817 u109 109),Z1655,Z1655⟩,⟨(R u121 Z2547 121),(R Z6723 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7454,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z5325 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z6108,Z1831,Z1831⟩,⟨(R u126 Z2818 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3886,(R (R Z7690 u24 24) u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u109 109),(R Z7729 u24 24),(R u65 Z20 65)⟩,⟨(R u20 Z919 20),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1870 u68 68),(R Z6162 u52 52),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6867 u52 52) u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z294,(R (R (R Z4797 u12 12) u76 76) u90 90),Z294,Z294⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5515,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2044 56),Z6380,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3201 126),Z7088,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R Z5710 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6588,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3475,(R Z7252 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z723 7),Z5215,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,(R Z5974 u68 68),Z1715,Z1715⟩,⟨Z2612,(R Z6748 u68 68),Z2612,Z2612⟩,⟨Z3729,(R (R Z7529 u28 28) u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4562 u106 106),(R Z7748 u28 28),(R u1 Z36 1)⟩,⟨Z1027,(R Z5421 u106 106),Z1027,Z1027⟩,⟨(R (R Z1922 u109 109) u117 117),Z6212,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R (R Z5551 u107 107) u109 109),Z1341,Z1341⟩,⟨(R u57 Z2089 57),(R Z6442 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,(R (R Z7126 u24 24) u52 52),Z3318,Z3318⟩⟩,⟨⟨Z609,Z4954,Z609,Z609⟩,⟨Z1585,(R (R Z5755 u106 106) u107 107),Z1585,Z1585⟩,⟨(R u46 Z2455 46),Z6638,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3531,(R Z7290 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z782,(R Z5258 u106 106),Z782,Z782⟩,⟨Z1761,(R Z6012 u68 68),Z1761,Z1761⟩,⟨Z2648,(R Z6785 u68 68),Z2648,Z2648⟩,⟨Z3809,(R Z7584 u24 24),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4686,Z7769,(R Z87 u68 68)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5441,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1963,Z6276,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6942,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,(R (R Z5608 u106 106) u107 107),Z1387,Z1387⟩,⟨Z2209,(R Z6500 u24 24),Z2209,Z2209⟩,⟨Z3359,Z7155,Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z5002 u106 106),Z653,Z653⟩,⟨Z1638,(R (R Z5784 u106 106) u117 117),Z1638,Z1638⟩,⟨(R Z2501 u110 110),(R Z6694 u52 52),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3611,Z7416,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5288 u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z6060 u24 24),Z1814,Z1814⟩,⟨Z2706,(R Z6814 u68 68),Z2706,Z2706⟩,⟨Z3862,(R Z7616 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4773 u12 12) u76 76),Z7812,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z5474 u107 107),Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z6328,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3105,(R Z7000 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4864 u12 12) u76 76) u106 106) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5653 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6536 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3422,Z7210,Z3422,Z3422⟩⟩,⟨⟨Z692,(R Z5034 u109 109),Z692,Z692⟩,⟨(R u1 Z1663 1),(R Z5826 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6731 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7472 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z866 20),(R Z5338 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1844 u52 52),Z6120,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6843 u28 28) u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R (R Z7695 u24 24) u28 28) u52 52),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3998 u12 12) u76 76),(R Z7708 u24 24),(R u1 Z5 1)⟩,⟨Z882,(R (R Z5348 u90 90) u117 117),Z882,Z882⟩,⟨Z1850,(R Z6132 u28 28),Z1850,Z1850⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6848 u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z247,(R (R Z4779 u12 12) u76 76),(R Z7828 u52 52),Z247⟩,⟨(R u7 Z1141 7),(R Z5483 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6352,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3117,Z7046,Z3117,Z3117⟩⟩,⟨⟨Z436,(R (R (R Z4871 u12 12) u76 76) u107 107),Z436,Z436⟩,⟨Z1487,(R Z5665 u106 106),Z1487,Z1487⟩,⟨(R u46 Z2297 46),(R Z6550 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5198 u90 90) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),(R Z5864 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,(R (R Z6737 u24 24) u68 68),Z2590,Z2590⟩,⟨Z3666,(R Z7514 u24 24),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4278 u90 90) u107 107),(R Z7737 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1877,Z6180,Z1877,Z1877⟩,⟨(R u57 Z2939 57),(R (R Z6881 u52 52) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5523 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R Z6406 u24 24),Z2061,Z2061⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7096 u24 24),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4927 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1557 63),(R Z5720 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2402,Z6604,Z2402,Z2402⟩,⟨Z3505,Z7261,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),(R Z5231 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,(R Z5984 u68 68),Z1734,Z1734⟩,⟨Z2633,(R Z6757 u68 68),Z2633,Z2633⟩,⟨Z3775,(R Z7544 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4603 u107 107),(R Z7753 u28 28),(R u1 Z41 1)⟩,⟨Z1047,(R Z5427 u117 117),Z1047,Z1047⟩,⟨Z1928,Z6232,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,(R (R Z5562 u109 109) u117 117),Z1368,Z1368⟩,⟨(R u46 Z2147 46),Z6460,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3323,(R Z7134 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z623,Z4961,Z623,Z623⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5763 u106 106) u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2472,(R Z6648 u52 52),Z2472,Z2472⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z798,(R Z5270 u106 106),Z798,Z798⟩,⟨Z1768,(R (R Z6024 u52 52) u68 68),Z1768,Z1768⟩,⟨Z2658,(R (R Z6795 u24 24) u68 68),Z2658,Z2658⟩,⟨Z3829,(R Z7591 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4741 u12 12) u76 76) u106 106),Z7778,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,Z5452,Z1107,Z1107⟩,⟨(R Z1974 u110 110),Z6296,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3034 57),(R (R Z6982 u24 24) u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5615 u106 106),Z1392,Z1392⟩,⟨Z2244,(R Z6510 u24 24),Z2244,Z2244⟩,⟨Z3378,(R Z7165 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z5008 u117 117),Z663,Z663⟩,⟨Z1643,(R (R Z5794 u107 107) u109 109),Z1643,Z1643⟩,⟨Z2507,(R Z6712 u52 52),Z2507,Z2507⟩,⟨Z3617,(R Z7440 u24 24),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),(R Z5308 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z6080,Z1819,Z1819⟩,⟨Z2735,(R Z6825 u68 68),Z2735,Z2735⟩,⟨Z3875,(R Z7639 u24 24),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7714 u24 24),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5365 u90 90) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,Z6140,Z1858,Z1858⟩,⟨(R u63 Z2839 63),(R Z6856 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z270,(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z7846 u52 52),Z270⟩,⟨(R u7 Z1148 7),(R Z5504 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z6362 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3121,(R Z7066 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4877 u12 12) u76 76) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1497,(R (R Z5676 u107 107) u117 117),Z1497,Z1497⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6562 u28 28) u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,(R Z7241 u24 24),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z5206 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5960 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,(R Z6741 u68 68),Z2599,Z2599⟩,⟨Z3691,(R (R Z7520 u24 24) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4384 u106 106),(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R (R Z5395 u90 90) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1893,(R Z6192 u24 24),Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6886,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4808 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1279 121),(R Z5534 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),Z6416,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7103,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4933 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1565,(R (R Z5728 u109 109) u117 117),Z1565,Z1565⟩,⟨(R u63 Z2418 63),Z6616,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3517,(R Z7270 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),Z5241,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R (R Z5992 u28 28) u68 68),Z1741,Z1741⟩,⟨Z2640,(R Z6761 u68 68),Z2640,Z2640⟩,⟨Z3783,(R Z7555 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4632 u109 109),(R (R Z7761 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5433 u106 106),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u46 Z1942 46),Z6248,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6915 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4832 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z5588 u106 106),Z1375,Z1375⟩,⟨(R Z2160 u58 58),Z6476,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩,⟨⟨Z631,(R Z4970 u107 107),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5769 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z6668 u52 52),Z2488,Z2488⟩,⟨Z3589,(R Z7357 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z805 u76 76),(R Z5275 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1788,Z6036,Z1788,Z1788⟩,⟨Z2662,(R Z6799 u68 68),Z2662,Z2662⟩,⟨Z3837,(R (R Z7595 u28 28) u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4746 u12 12) u76 76),Z7791,(R u20 Z157 20)⟩,⟨Z1113,(R (R Z5464 u106 106) u107 107),Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R Z6308 u24 24),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6990 u24 24) u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4854 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5626 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2250,(R Z6518 u24 24),Z2250,Z2250⟩,⟨Z3385,Z7181,Z3385,Z3385⟩⟩,⟨⟨Z680,(R Z5015 u106 106),Z680,Z680⟩,⟨Z1650,(R (R Z5803 u107 107) u117 117),Z1650,Z1650⟩,⟨(R u121 Z2535 121),(R Z6716 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7446 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R Z5320 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z6100,Z1825,Z1825⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6834 u24 24) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,(R (R Z7650 u28 28) u52 52),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7723 u24 24),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5375 u90 90) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1867 u68 68),Z6154,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z6861 u52 52) u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z291,(R (R (R Z4793 u12 12) u76 76) u90 90),Z291,Z291⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5512 u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2024,Z6372,Z2024,Z2024⟩,⟨(R u126 Z3197 126),(R Z7080 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R Z5703 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6576,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3470,(R Z7248 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z5212 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5968 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,(R Z6745 u68 68),Z2608,Z2608⟩,⟨Z3716,(R Z7526 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4506,(R Z7745 u28 28),(R u65 Z33 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R Z5413 u90 90) u117 117),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1919 u109 109),Z6204,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2953 121),(R Z6890 u24 24),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4815 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5543 u106 106) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z6428,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3306 126),(R Z7121 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R Z4947 u90 90),Z599,Z599⟩,⟨Z1574,(R Z5743 u117 117),Z1574,Z1574⟩,⟨(R (R Z2451 u109 109) u127 127),Z6628,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3524,(R Z7276 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z758,(R Z5250 u109 109),Z758,Z758⟩,⟨Z1757,(R Z6002 u68 68),Z1757,Z1757⟩,⟨Z2645,(R Z6772 u68 68),Z2645,Z2645⟩,⟨Z3803,(R Z7568 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4654,(R Z7765 u28 28),(R u65 Z69 65)⟩,⟨Z1076,Z5437,Z1076,Z1076⟩,⟨Z1957,Z6264,Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4838 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z5596,Z1381,Z1381⟩,⟨Z2200,(R (R Z6494 u24 24) u28 28),Z2200,Z2200⟩,⟨Z3352,(R Z7150 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z650 u109 109),Z4989,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1634,(R (R Z5775 u106 106) u117 117),Z1634,Z1634⟩,⟨Z2498,(R Z6684 u52 52),Z2498,Z2498⟩,⟨Z3596,Z7404,Z3596,Z3596⟩⟩,⟨⟨(R Z809 u76 76),(R Z5285 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1794,Z6052,Z1794,Z1794⟩,⟨Z2694,(R (R Z6808 u28 28) u68 68),Z2694,Z2694⟩,⟨Z3859,Z7609,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4770 u12 12) u76 76),(R Z7806 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5468 u106 106),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6320,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6996 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5634 u117 117),Z1447,Z1447⟩,⟨(R Z2264 u12 12),(R (R Z6528 u24 24) u52 52),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3412,(R Z7204 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z686,(R (R Z5021 u107 107) u109 109),Z686,Z686⟩,⟨Z1656,(R (R Z5819 u109 109) u117 117),Z1656,Z1656⟩,⟨(R u121 Z2548 121),(R Z6724 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7461,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5330 u90 90) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z6110,Z1833,Z1833⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6840 u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R (R Z3895 u12 12) u76 76),(R (R Z7692 u24 24) u28 28),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,(R (R Z7732 u24 24) u52 52),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R (R Z5380 u90 90) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,(R Z6164 u52 52),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6872 u52 52) u68 68),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4799 u12 12) u76 76),Z295,Z295⟩,⟨Z1235,Z5516,Z1235,Z1235⟩,⟨(R u56 Z2047 56),Z6392,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3203 126),Z7090,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z493,(R (R (R Z4894 u12 12) u76 76) u117 117),Z493,Z493⟩,⟨(R u126 Z1546 126),(R Z5711 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6592,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3498,(R Z7253 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z5216,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5976 u68 68),Z1723,Z1723⟩,⟨Z2613,(R Z6749 u68 68),Z2613,Z2613⟩,⟨Z3742,Z7531,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4575 u106 106) u117 117),(R Z7749 u28 28),(R u1 Z37 1)⟩,⟨Z1032,(R Z5422 u107 107),Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z6216,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z6894,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4819 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R Z5552 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2095 57),Z6448,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z7128 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z615,Z4955,Z615,Z615⟩,⟨Z1591,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1591,Z1591⟩,⟨Z2459,Z6640,Z2459,Z2459⟩,⟨Z3534,Z7299,Z3534,Z3534⟩⟩,⟨⟨(R Z783 u12 12),(R Z5260 u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1762 u106 106),(R Z6014 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,(R Z6786 u68 68),Z2649,Z2649⟩,⟨Z3823,(R (R Z7586 u24 24) u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4734 u12 12) u76 76),Z7772,Z88⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5443,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1966,Z6284,Z1966,Z1966⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6957 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4842 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,(R (R Z5609 u106 106) u109 109),Z1388,Z1388⟩,⟨Z2210,(R Z6502 u24 24),Z2210,Z2210⟩,⟨Z3372,(R Z7156 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z654,(R Z5004 u109 109),Z654,Z654⟩,⟨Z1639,(R (R Z5789 u107 107) u109 109),Z1639,Z1639⟩,⟨(R Z2502 u110 110),Z6700,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3613,Z7427,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R Z5290 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z6064 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6818 u24 24) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3863,Z7623,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4774 u12 12) u76 76) u106 106),(R Z7813 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5475 u107 107),Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6332,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,Z7039,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5656,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6538 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3424,(R Z7213 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z695,Z5042,Z695,Z695⟩,⟨(R u1 Z1666 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6732 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,(R Z7484 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5342 u90 90) u106 106),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1845,Z6124,Z1845,Z1845⟩,⟨(R u56 Z2828 56),(R (R Z6844 u28 28) u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R (R Z3976 u12 12) u76 76),(R (R Z7696 u24 24) u28 28),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4002 u12 12) u76 76),(R Z7709 u24 24),(R u1 Z7 1)⟩,⟨Z897,(R Z5350 u90 90),Z897,Z897⟩,⟨Z1852,Z6134,Z1852,Z1852⟩,⟨(R u63 Z2836 63),(R Z6849 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z267,(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7835 u52 52),Z267⟩,⟨(R u7 Z1143 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6356,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3118,Z7048,Z3118,Z3118⟩⟩,⟨⟨Z440,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z440,Z440⟩,⟨Z1490,(R (R Z5668 u106 106) u117 117),Z1490,Z1490⟩,⟨(R u46 Z2299 46),(R Z6552 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3441,Z7222,Z3441,Z3441⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5199 u90 90) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),(R Z5954 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2593,(R (R Z6738 u28 28) u68 68),Z2593,Z2593⟩,⟨Z3670,(R Z7515 u24 24),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4319,(R Z7738 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5388 u90 90) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1879,Z6184,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R (R Z6883 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R Z5524 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R Z6408 u24 24),Z2067,Z2067⟩,⟨(R u63 Z3231 63),(R Z7097 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z519,(R Z4929 u109 109),Z519,Z519⟩,⟨Z1558,(R Z5725 u109 109),Z1558,Z1558⟩,⟨(R u63 Z2404 63),Z6610,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3509,Z7262,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z742 71),(R Z5237 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R (R Z5986 u24 24) u68 68),Z1735,Z1735⟩,⟨(R Z2634 u52 52),(R Z6758 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,Z7547,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4614 u107 107),(R Z7754 u28 28),(R u1 Z42 1)⟩,⟨Z1049,Z5429,Z1049,Z1049⟩,⟨Z1931,Z6236,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6899 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4829 u12 12) u76 76) u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1369,(R Z5564 u109 109),Z1369,Z1369⟩,⟨(R u46 Z2149 46),Z6464,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3325,(R (R Z7135 u28 28) u52 52),Z3325,Z3325⟩⟩,⟨⟨Z625,(R Z4962 u117 117),Z625,Z625⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z5764 u106 106) u109 109) u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2479 u64 64),Z6652,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3570,(R (R Z7343 u24 24) u28 28),Z3570,Z3570⟩⟩,⟨⟨Z799,(R Z5271 u106 106),Z799,Z799⟩,⟨Z1770,(R Z6028 u68 68),Z1770,Z1770⟩,⟨Z2659,(R (R Z6796 u28 28) u68 68),Z2659,Z2659⟩,⟨Z3830,(R Z7592 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4742 u12 12) u76 76) u107 107),Z7779,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5454 u106 106),Z1108,Z1108⟩,⟨(R Z1975 u110 110),Z6300,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6984 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R Z5617 u107 107) u109 109),Z1393,Z1393⟩,⟨Z2245,(R Z6512 u24 24),Z2245,Z2245⟩,⟨Z3380,Z7166,Z3380,Z3380⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5012 u106 106) u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1644,(R Z5796 u107 107),Z1644,Z1644⟩,⟨(R u57 Z2509 57),(R Z6713 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R (R Z7442 u24 24) u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5317 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6084,Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z6829 u24 24) u28 28) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,(R (R Z7641 u24 24) u52 52),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7715 u24 24),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z5371 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1861,Z6142,Z1861,Z1861⟩,⟨(R u63 Z2840 63),(R Z6857 u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z271,(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),(R Z7849 u52 52),Z271⟩,⟨(R u7 Z1149 7),Z5509,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z6364 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3123,(R Z7072 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1498,(R Z5678 u107 107),Z1498,Z1498⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6564 u28 28) u52 52),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3447,(R Z7243 u24 24),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),Z5208,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5962 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z6742 u68 68),Z2602,Z2602⟩,⟨Z3696,(R Z7522 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4392 u109 109),(R Z7742 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),(R (R Z5399 u90 90) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1894,(R Z6196 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z6887,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),Z5537,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z6420,Z2078,Z2078⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7104,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4935,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),(R Z5730 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6620,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3519,Z7273,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R Z5243 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5994 u68 68),Z1744,Z1744⟩,⟨Z2642,(R (R Z6762 u52 52) u68 68),Z2642,Z2642⟩,⟨Z3784,Z7557,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4633 u109 109) u117 117),(R Z7762 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5434 u107 107),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1951,(R Z6252 u24 24),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6924,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4833 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R Z5589 u107 107),Z1376,Z1376⟩,⟨Z2194,Z6484,Z2194,Z2194⟩,⟨Z3337,Z7147,Z3337,Z3337⟩⟩,⟨⟨Z646,(R Z4971 u109 109),Z646,Z646⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z5770 u106 106) u117 117),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2489,Z6672,Z2489,Z2489⟩,⟨Z3591,(R (R Z7360 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5277 u107 107) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1790,Z6040,Z1790,Z1790⟩,⟨Z2663,(R Z6801 u68 68),Z2663,Z2663⟩,⟨Z3840,(R Z7596 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4747 u12 12) u76 76) u117 117),Z7798,(R u20 Z160 20)⟩,⟨Z1114,(R (R Z5465 u106 106) u109 109),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z6310 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z6993 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5627 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R Z6522 u24 24),Z2253,Z2253⟩,⟨Z3386,(R Z7191 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z681,(R Z5016 u106 106),Z681,Z681⟩,⟨Z1651,(R (R Z5807 u107 107) u117 117),Z1651,Z1651⟩,⟨(R u121 Z2541 121),(R (R Z6720 u24 24) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7448 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R Z5321 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z6102,Z1827,Z1827⟩,⟨(R u126 Z2815 126),(R (R Z6835 u24 24) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3884,(R (R Z7688 u24 24) u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7727 u24 24),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5376 u90 90) u106 106),Z917,Z917⟩,⟨(R Z1868 u68 68),Z6158,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6864 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,(R (R (R Z4794 u12 12) u76 76) u90 90),Z292,Z292⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5513 u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R Z7084 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4887 u12 12) u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R (R Z5708 u106 106) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6580,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3471,(R Z7249 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R Z5213 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5970 u68 68),Z1712,Z1712⟩,⟨Z2610,(R (R Z6746 u52 52) u68 68),Z2610,Z2610⟩,⟨Z3719,(R Z7527 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4518 u107 107),(R (R Z7746 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z1023,Z5419,Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6206,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6891 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5544 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2082 u120 120),Z6432,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7123 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z605,(R Z4950 u90 90),Z605,Z605⟩,⟨Z1580,(R Z5748 u117 117),Z1580,Z1580⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6632,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3528,Z7283,Z3528,Z3528⟩⟩,⟨⟨(R Z779 u12 12),(R Z5254 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1759 u106 106),(R Z6004 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2646,(R (R Z6777 u52 52) u68 68),Z2646,Z2646⟩,⟨Z3805,(R (R Z7578 u24 24) u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4658 u117 117),(R Z7767 u28 28),(R u65 Z70 65)⟩,⟨Z1082,Z5438,Z1082,Z1082⟩,⟨Z1960,Z6268,Z1960,Z1960⟩,⟨(R u57 Z3021 57),Z6938,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4839 u12 12) u76 76) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,(R Z5598 u106 106),Z1384,Z1384⟩,⟨Z2204,(R (R Z6496 u24 24) u28 28),Z2204,Z2204⟩,⟨Z3353,Z7153,Z3353,Z3353⟩⟩,⟨⟨(R Z651 u109 109),(R Z4994 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1635,(R Z5777 u106 106),Z1635,Z1635⟩,⟨Z2499,Z6688,Z2499,Z2499⟩,⟨Z3609,(R Z7409 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R Z810 u76 76),(R Z5286 u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1797,Z6056,Z1797,Z1797⟩,⟨Z2695,(R Z6810 u68 68),Z2695,Z2695⟩,⟨Z3860,Z7613,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4771 u12 12) u76 76),Z7808,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5469 u106 106) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6322,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6997 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4862 u12 12) u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5643 u117 117),Z1461,Z1461⟩,⟨(R Z2268 u12 12),(R Z6530 u24 24),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3413,(R Z7205 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z689,(R Z5024 u107 107),Z689,Z689⟩,⟨Z1658,(R Z5821 u109 109),Z1658,Z1658⟩,⟨Z2560,(R Z6727 u68 68),Z2560,Z2560⟩,⟨Z3647,(R Z7466 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z859,(R Z5333 u90 90),Z859,Z859⟩,⟨Z1836,Z6112,Z1836,Z1836⟩,⟨Z2825,(R (R Z6841 u28 28) u68 68),Z2825,Z2825⟩,⟨Z3931,(R (R Z7693 u24 24) u28 28),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4204,(R Z7733 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1873,Z6168,Z1873,Z1873⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6874 u68 68),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4800 u12 12) u76 76),Z296,Z296⟩,⟨(R u57 Z1239 57),(R Z5517 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2049 56),(R Z6394 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3204 126),Z7091,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z506,(R (R Z4896 u12 12) u76 76),Z506,Z506⟩,⟨Z1553,(R Z5712 u106 106),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6594 u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3500,(R (R Z7255 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),Z5222,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5978 u68 68),Z1724,Z1724⟩,⟨Z2625,(R (R Z6753 u24 24) u68 68),Z2625,Z2625⟩,⟨Z3756,Z7532,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4590 u107 107) u109 109),(R Z7750 u28 28),(R u1 Z38 1)⟩,⟨Z1038,(R Z5423 u109 109),Z1038,Z1038⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z6895,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5559 u109 109),Z1358,Z1358⟩,⟨(R u57 Z2099 57),(R Z6450 u24 24),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3320,(R Z7129 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4956 u106 106),Z618,Z618⟩,⟨(R Z1600 u87 87),(R (R Z5759 u106 106) u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2461,Z6642,Z2461,Z2461⟩,⟨Z3563,Z7300,Z3563,Z3563⟩⟩,⟨⟨Z787,(R Z5264 u117 117),Z787,Z787⟩,⟨(R Z1763 u106 106),(R Z6016 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2651,(R Z6788 u68 68),Z2651,Z2651⟩,⟨Z3826,(R Z7588 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4736 u12 12) u76 76),Z7773,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5444 u106 106),Z1103,Z1103⟩,⟨Z1969,(R Z6288 u52 52),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6961 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4843 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,(R Z5610 u106 106),Z1389,Z1389⟩,⟨Z2212,(R Z6504 u24 24),Z2212,Z2212⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩,⟨⟨(R u46 Z656 46),Z5005,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1640,(R (R Z5790 u107 107) u109 109),Z1640,Z1640⟩,⟨(R Z2503 u110 110),(R Z6702 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3614,(R (R Z7434 u24 24) u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R Z5294 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),Z6068,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6819 u28 28) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3864,(R Z7632 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z7815 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5476 u107 107),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6340,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3114,(R Z7042 u24 24),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4868 u12 12) u76 76) u107 107) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R Z5659 u117 117),Z1475,Z1475⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6542 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3425,(R Z7216 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R Z700 u110 110),(R Z5047 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5833 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6733 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,(R Z7491 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5344 u90 90) u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1846,(R Z6126 u24 24),Z1846,Z1846⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6845 u28 28) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R (R Z3982 u12 12) u76 76),(R (R Z7703 u24 24) u52 52),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4010 u12 12) u76 76) u106 106),(R (R Z7710 u24 24) u52 52),(R u1 Z9 1)⟩,⟨Z909,(R (R Z5355 u90 90) u109 109),Z909,Z909⟩,⟨Z1855,Z6136,Z1855,Z1855⟩,⟨Z2837,(R Z6852 u68 68),Z2837,Z2837⟩⟩,⟨⟨Z268,(R (R (R Z4784 u12 12) u76 76) u90 90),Z7843,Z268⟩,⟨(R u7 Z1145 7),(R Z5486 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z6358 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3119,Z7060,Z3119,Z3119⟩⟩,⟨⟨Z459,(R (R (R Z4874 u12 12) u76 76) u107 107),Z459,Z459⟩,⟨Z1495,(R (R Z5672 u107 107) u109 109),Z1495,Z1495⟩,⟨(R u46 Z2304 46),(R Z6554 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,(R (R Z7238 u24 24) u28 28),Z3443,Z3443⟩⟩,⟨⟨Z705,(R (R Z5200 u90 90) u109 109),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5956 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6739 u68 68),Z2596,Z2596⟩,⟨Z3689,(R Z7517 u24 24),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4342,(R (R Z7739 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z5390 u90 90) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,Z6188,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4806 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5527,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,(R Z6410 u28 28),Z2071,Z2071⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7100,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨(R u63 Z1560 63),(R Z5726 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2407 63),Z6612,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3510,Z7267,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z745 71),(R Z5239 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,(R (R Z5988 u24 24) u68 68),Z1738,Z1738⟩,⟨(R Z2635 u52 52),(R Z6759 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z7548,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4622 u109 109),(R (R Z7757 u28 28) u52 52),(R u1 Z43 1)⟩,⟨Z1054,Z5431,Z1054,Z1054⟩,⟨Z1937,Z6240,Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z6900,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R (R (R Z4830 u12 12) u76 76) u109 109),Z334,Z334⟩,⟨Z1372,(R Z5568 u117 117),Z1372,Z1372⟩,⟨Z2151,Z6468,Z2151,Z2151⟩,⟨Z3326,(R Z7136 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z626,Z4968,Z626,Z626⟩,⟨Z1606,(R (R Z5766 u106 106) u109 109),Z1606,Z1606⟩,⟨Z2485,Z6656,Z2485,Z2485⟩,⟨Z3572,(R Z7354 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z800,(R Z5272 u106 106),Z800,Z800⟩,⟨Z1773,Z6030,Z1773,Z1773⟩,⟨Z2660,(R Z6797 u68 68),Z2660,Z2660⟩,⟨Z3832,(R Z7593 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z7780 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R Z5455 u107 107),Z1109,Z1109⟩,⟨(R Z1976 u110 110),Z6304,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3048 121),(R Z6985 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1427,(R Z5618 u107 107),Z1427,Z1427⟩,⟨Z2247,(R Z6514 u24 24),Z2247,Z2247⟩,⟨Z3382,(R Z7168 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z5013 u106 106) u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1646,(R Z5797 u107 107),Z1646,Z1646⟩,⟨(R u57 Z2512 57),(R Z6714 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7444 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5318 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z6086,Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6831 u24 24) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R Z7644 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4022 u12 12) u76 76),(R (R Z7716 u24 24) u52 52),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1865,Z6144,Z1865,Z1865⟩,⟨(R u63 Z2842 63),(R Z6858 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z287,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z287,Z287⟩,⟨Z1222,Z5510,Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z6366,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7074,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4881 u12 12) u76 76) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1499,(R (R Z5683 u109 109) u117 117),Z1499,Z1499⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6568 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3449,(R Z7244 u24 24),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z714 7),Z5209,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5964 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,(R Z6743 u68 68),Z2605,Z2605⟩,⟨Z3712,(R Z7523 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4402,(R Z7743 u28 28),(R u65 Z31 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5401 u90 90),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z1895,Z6200,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z6888,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4811 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1282 u90 90),(R Z5538 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2079 u120 120),Z6422,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7105 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4937 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 Z1568 63),(R Z5734 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6622 u52 52),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3521,Z7274,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z5248 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R Z5996 u68 68),Z1750,Z1750⟩,⟨Z2643,(R Z6764 u68 68),Z2643,Z2643⟩,⟨Z3789,(R Z7559 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4635 u109 109) u117 117),(R Z7763 u28 28),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R Z5435 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1953,(R Z6256 u28 28),Z1953,Z1953⟩,⟨Z3018,Z6925,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z5590 u109 109),Z1378,Z1378⟩,⟨Z2196,(R Z6488 u52 52),Z2196,Z2196⟩,⟨Z3341,Z7148,Z3341,Z3341⟩⟩,⟨⟨(R Z647 u109 109),(R Z4981 u106 106),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5772 u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6676,Z2490,Z2490⟩,⟨Z3593,(R Z7375 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R Z807 u76 76),(R Z5278 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1791,Z6044,Z1791,Z1791⟩,⟨Z2664,(R Z6802 u68 68),Z2664,Z2664⟩,⟨Z3854,Z7605,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4749 u12 12) u76 76),Z7799,(R Z163 u12 12)⟩,⟨Z1115,(R Z5466 u106 106),Z1115,Z1115⟩,⟨(R u7 Z1986 7),(R Z6312 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5628 u109 109) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2254,(R Z6524 u24 24),Z2254,Z2254⟩,⟨Z3388,Z7195,Z3388,Z3388⟩⟩,⟨⟨Z683,(R (R Z5017 u106 106) u117 117),Z683,Z683⟩,⟨Z1652,(R (R Z5812 u107 107) u117 117),Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R (R Z7451 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5323 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z6104,Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R (R (R Z6837 u24 24) u52 52) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3885,(R (R Z7689 u24 24) u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4042 u12 12) u76 76),(R (R Z7728 u24 24) u52 52),(R u65 Z19 65)⟩,⟨(R u20 Z918 20),(R (R Z5377 u90 90) u106 106),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1869 u68 68),Z6160,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6865 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z293,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z293,Z293⟩,⟨(R (R Z1232 u87 87) u120 120),Z5514,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u56 Z2042 56),Z6376,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3200 126),(R Z7085 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4889 u12 12) u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R (R Z5709 u106 106) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6584,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3472,(R Z7250 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z5214 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1713,(R Z5972 u68 68),Z1713,Z1713⟩,⟨Z2611,(R Z6747 u68 68),Z2611,Z2611⟩,⟨Z3722,(R Z7528 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4554 u106 106) u107 107),(R Z7747 u28 28),Z35⟩,⟨Z1025,Z5420,Z1025,Z1025⟩,⟨(R (R Z1921 u109 109) u117 117),Z6208,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6892,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5547 u106 106) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6440,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,(R Z7124 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4953,Z606,Z606⟩,⟨Z1582,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1582,Z1582⟩,⟨Z2454,Z6636,Z2454,Z2454⟩,⟨Z3530,(R Z7285 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z780 u12 12),Z5256,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u106 106),(R Z6008 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2647,(R (R Z6783 u28 28) u68 68),Z2647,Z2647⟩,⟨Z3806,(R Z7581 u24 24),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4666,(R (R Z7768 u28 28) u52 52),(R u65 Z71 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5439 u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1962,Z6272,Z1962,Z1962⟩,⟨(R u57 Z3022 57),Z6939,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R Z5600 u109 109),Z1386,Z1386⟩,⟨Z2207,(R Z6498 u24 24),Z2207,Z2207⟩,⟨Z3355,Z7154,Z3355,Z3355⟩⟩,⟨⟨Z652,Z4997,Z652,Z652⟩,⟨Z1637,(R (R Z5779 u106 106) u117 117),Z1637,Z1637⟩,⟨Z2500,Z6690,Z2500,Z2500⟩,⟨Z3610,(R Z7413 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z5287 u109 109),Z811,Z811⟩,⟨(R Z1813 u107 107),(R Z6058 u24 24),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2700,(R Z6811 u68 68),Z2700,Z2700⟩,⟨Z3861,Z7614,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4772 u12 12) u76 76),(R Z7810 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5471 u106 106),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6324,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3102,(R (R Z6999 u28 28) u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4863 u12 12) u76 76) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5648 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,(R Z6532 u24 24),Z2285,Z2285⟩,⟨Z3415,Z7207,Z3415,Z3415⟩⟩,⟨⟨Z690,(R Z5029 u109 109),Z690,Z690⟩,⟨Z1659,(R (R Z5824 u109 109) u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6729 u52 52) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z7469,Z3649,Z3649⟩⟩,⟨⟨Z864,(R (R Z5336 u90 90) u117 117),Z864,Z864⟩,⟨(R Z1843 u52 52),Z6114,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u56 Z2826 56),(R (R Z6842 u28 28) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z3939 u107 107),(R (R Z7694 u24 24) u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4218 u107 107),(R Z7734 u28 28),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5383 u90 90) u107 107),Z943,Z943⟩,⟨Z1874,Z6172,Z1874,Z1874⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z6876 u52 52) u68 68),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4802 u12 12) u76 76),Z297,Z297⟩,⟨(R u57 Z1242 57),Z5519,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,Z6400,Z2052,Z2052⟩,⟨(R u126 Z3206 126),Z7092,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,(R (R Z5713 u106 106) u117 117),Z1554,Z1554⟩,⟨(R u46 Z2370 46),(R Z6596 u52 52),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3501,(R Z7256 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R Z5225 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5980 u68 68),Z1726,Z1726⟩,⟨Z2629,(R (R Z6754 u28 28) u68 68),Z2629,Z2629⟩,⟨Z3760,Z7535,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4595 u107 107),(R Z7751 u28 28),(R u1 Z39 1)⟩,⟨Z1044,Z5425,Z1044,Z1044⟩,⟨Z1925,Z6224,Z1925,Z1925⟩,⟨(R u121 Z2959 121),Z6896,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4824 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,(R Z5560 u109 109),Z1361,Z1361⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z6452 u24 24),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4958 u109 109),Z620,Z620⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5761 u106 106) u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2463,Z6644,Z2463,Z2463⟩,⟨Z3564,Z7303,Z3564,Z3564⟩⟩,⟨⟨Z788,(R (R Z5268 u106 106) u107 107),Z788,Z788⟩,⟨(R Z1764 u106 106),(R Z6020 u68 68),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2655,(R Z6789 u68 68),Z2655,Z2655⟩,⟨Z3827,(R Z7589 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4738 u12 12) u76 76),(R Z7774 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5446 u109 109),Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z6292,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3032 57),(R Z6969 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z5612 u106 106),Z1390,Z1390⟩,⟨Z2242,(R Z6506 u24 24),Z2242,Z2242⟩,⟨Z3375,(R Z7161 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z657,Z5006,Z657,Z657⟩,⟨Z1641,(R (R Z5791 u107 107) u109 109),Z1641,Z1641⟩,⟨(R Z2504 u110 110),(R Z6704 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3615,(R Z7436 u24 24),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z825 1),Z5301,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),Z6072,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6821 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3866,(R (R Z7633 u24 24) u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4776 u12 12) u76 76) u109 109),Z7823,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5479 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R Z6342 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,(R Z7043 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R (R Z5663 u106 106) u107 107),Z1476,Z1476⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6544 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z701 u110 110),(R Z5193 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1674 1),Z5841,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6734 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3663,(R Z7501 u24 24),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z877 20),(R Z5345 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1847,(R Z6128 u24 24),Z1847,Z1847⟩,⟨(R u56 Z2832 56),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7705 u24 24),(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39208 ok39208)
