import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s31989 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704883211) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 837755296490520604) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 1035933474257109044) (lf 7449747535) (lf 7449747535)) (node (lf 17248936159) (lf 1103509466014089296) (lf 17248936159) (lf 17248936159))) (node (node (lf 9887580933094851559428) (lf 1116994971229945914) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 9150485866255372320796) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 8486457137089800208438) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 91268592631846) (lf 3195179) (lf 3195179))) (node (node (lf 12013756563) (lf 128657893621771) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 128655343173672) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212065) (lf 125358017347648) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440993) (lf 6272568606372032331796) (lf 3440993) (lf 3440993))) (node (node (lf 121506572230805) (lf 126450682724376) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369609349) (lf 128655344107578) (lf 15369609349) (lf 15369609349)) (node (lf 136355080093896) (lf 128658297159782) (lf 136355080093896) (lf 136355080093896)) (node (lf 94568470110236) (lf 1071957877122252832) (lf 94568470110236) (lf 94568470110236)))) (node (node (node (lf 1335431) (lf 119855827861556) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 981879287236476956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412361) (lf 15705145396) (lf 53331750412361) (lf 53331750412361)) (node (lf 3482023) (lf 747678911131074580) (lf 3482023) (lf 3482023))) (node (node (lf 253963) (lf 1116998268757737483) (lf 253963) (lf 253963)) (node (lf 4362477609) (lf 1026943870812553244) (lf 4362477609) (lf 4362477609)) (node (lf 122610379350219) (lf 7379562422871689527354) (lf 122610379350219) (lf 122610379350219)) (node (lf 3359035) (lf 12349145176) (lf 3359035) (lf 3359035))) (node (node (lf 116558232961156) (lf 85764591550488) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244527) (lf 1117002666804314152) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 9150593972437638709312) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 125356808290328) (lf 4228128799) (lf 4228128799)) (node (lf 15503843527) (lf 116561924161620) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 1026943874973302874) (lf 16040911055) (lf 16040911055)) (node (lf 125354795687964) (lf 7674638259462424887334) (lf 125354795687964) (lf 125354795687964)))) (node (node (node (lf 1122437) (lf 900819985864507403) (lf 1122437) (lf 1122437)) (node (lf 1333122667527872550) (lf 1116978477548339228) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1008921229322158224) (lf 1117015860944044084) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178773) (lf 936831194992607254) (lf 3178773) (lf 3178773))) (node (node (lf 1695903) (lf 15302492171) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 123156845821992) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 954875283671515194) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853262868) (lf 3489988632) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 141300197630113) (lf 125359358738472) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777123) (lf 1053958874459701320) (lf 131407277777123) (lf 131407277777123)) (node (lf 11543863320) (lf 101165136805910) (lf 11543863320) (lf 11543863320))) (node (node (lf 53328528777241) (lf 128656282812440) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027399305) (lf 1035951071141085280) (lf 14027399305) (lf 14027399305)) (node (lf 679987) (lf 134699570757644) (lf 679987) (lf 679987)) (node (lf 109960223064104) (lf 101166478983210) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 79174032212100) (lf 128655075401782) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 1026922980091314204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 186922681647124) (lf 8486367065097252634678) (lf 186922681647124) (lf 186922681647124)) (node (lf 3375389) (lf 936836692550746144) (lf 3375389) (lf 3375389))) (node (node (lf 14026940553) (lf 1117009263874179079) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 837769590141796392) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 1053965470590042170) (lf 15101321375) (lf 15101321375)) (node (lf 3375445) (lf 693631314334793740) (lf 3375445) (lf 3375445))) (node (node (lf 8043618172539877081226) (lf 13691617304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 15704883252) (lf 14161633475) (lf 14161633475)) (node (lf 7047274537) (lf 1008922878454530132) (lf 7047274537) (lf 7047274537)) (node (lf 116557561364504) (lf 101165405241370) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 1008911880453079196) (lf 125358956036120) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8634004080183119200394) (lf 864793387331960884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1693419988264484952) (lf 1103475376589717516) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 102266125246522) (lf 127550328864830) (lf 102266125246522) (lf 102266125246522))))) (node (node (node (node (lf 155659) (lf 100064886702132) (lf 155659) (lf 155659)) (node (lf 1315073083908046852) (lf 981870486713860124) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7449862223) (lf 954873077803057204) (lf 7449862223) (lf 7449862223)) (node (lf 17181819102) (lf 693631317556019212) (lf 17181819102) (lf 17181819102))) (node (node (lf 95118293082253) (lf 900825487919087680) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 128656551936028) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 1026940574022451254) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244337) (lf 93467615887402) (lf 3244337) (lf 3244337))) (node (node (lf 29139004497941) (lf 126459138850827) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366643826842) (lf 954868679756480552) (lf 103366643826842) (lf 103366643826842)) (node (lf 1153045214564942032) (lf 8265096213702441074752) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359079) (lf 6125012668180596998164) (lf 3359079) (lf 3359079))) (node (node (lf 121506840682645) (lf 900819985864507416) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878649868420) (lf 981890283426496576) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 131407411765419) (lf 1026940576035717204) (lf 131407411765419) (lf 131407411765419)) (node (lf 819740903416971292) (lf 1044923081460219936) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1597579) (lf 15301246987) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 1116987276057837596) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223377) (lf 125358553333812) (lf 6510223377) (lf 6510223377)) (node (lf 3178765) (lf 81372987768852) (lf 3178765) (lf 3178765))) (node (node (lf 1187979) (lf 1008916276754251848) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1035953269090598940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 8265006138411358617658) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 127552476479550) (lf 3522875) (lf 3522875))) (node (node (lf 84022336846697872777953286) (lf 837755296490422296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417495893935570990) (lf 15302492200) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15638241507) (lf 1117021363334217792) (lf 15638241507) (lf 15638241507)) (node (lf 3187075) (lf 101165002588180) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 954868679756480536) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 126457528811622) (lf 57729796874311) (lf 57729796874311)) (node (lf 909361) (lf 1035953273251348570) (lf 909361) (lf 909361)) (node (lf 1116978477548142603) (lf 891813892429758502) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 11074183301) (lf 954863185889493046) (lf 11074183301) (lf 11074183301)) (node (lf 1342097980609806346) (lf 918834390011133980) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1745107) (lf 1117019159478976564) (lf 1745107) (lf 1745107)) (node (lf 3227927) (lf 747682209665957914) (lf 3227927) (lf 3227927))) (node (node (lf 2214731789) (lf 15705145483) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856932) (lf 100059182432296) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803997) (lf 128656552181818) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 666609714825691148) (lf 3260743) (lf 3260743))) (node (node (lf 85231410240267290920763402) (lf 109955994943512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620096835744) (lf 15705341992) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 131407277777063) (lf 8486484168583169130568) (lf 131407277777063) (lf 131407277777063)) (node (lf 100064886702104) (lf 7453205266386399789082) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 87046200935750735069642768) (lf 123158993305624) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 136354744074360) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 134701181370404) (lf 2007219) (lf 2007219)) (node (lf 119855827861544) (lf 101166881636400) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 109960827576454) (lf 112162668757003) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292645) (lf 8043645193033766928412) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832803989) (lf 1026930678417653814) (lf 14832803989) (lf 14832803989)) (node (lf 3522845) (lf 792723703497883684) (lf 3522845) (lf 3522845))) (node (node (lf 7674638256168252833928) (lf 1008926172627337306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101167352037526) (lf 954863182198259752) (lf 101167352037526) (lf 101167352037526)) (node (lf 1827023) (lf 9150620990736868098106) (lf 1827023) (lf 1827023)) (node (lf 3490133) (lf 828753600296828940) (lf 3490133) (lf 3490133))) (node (node (lf 15944730714125) (lf 15302230040) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576643) (lf 954863188104085558) (lf 15369576643) (lf 15369576643)) (node (lf 8121032777) (lf 1117009269511618644) (lf 8121032777) (lf 8121032777)) (node (lf 123154362794008) (lf 1044919782925336602) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 1335331) (lf 125359358738456) (lf 1335331) (lf 1335331)) (node (lf 14027432139) (lf 981886979388424244) (lf 14027432139) (lf 14027432139)) (node (lf 141303956185273) (lf 1103509462121775126) (lf 141303956185273) (lf 141303956185273)) (lf 109962706640968)))) (node (node (node (node (lf 548899) (lf 105557411659787) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 128653329760284) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 1035937872303685684) (lf 16040730831) (lf 16040730831)) (node (lf 2105537) (lf 792710509358350348) (lf 2105537) (lf 2105537))) (node (node (lf 112711552835717) (lf 954868683447631936) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1026937273742688284) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 1026943872557383734) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424565) (lf 909823890879496240) (lf 3424565) (lf 3424565))) (node (node (lf 46732801187861) (lf 136354743648267) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559227) (lf 128655745876008) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214430625952) (lf 9150539929242110165056) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3457393) (lf 6125039689778361270292) (lf 3457393) (lf 3457393))) (node (node (lf 6936696433977169445004) (lf 125356539822104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 112163609215048) (lf 1630279) (lf 1630279)) (node (lf 129207784521898) (lf 1053965472334872660) (lf 129207784521898) (lf 129207784521898)) (node (lf 112160655245323) (lf 828759099465662500) (lf 112160655245323) (lf 112160655245323)))) (node (node (node (lf 7158066364012550996100) (lf 15703900167) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 900805692213329948) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573321) (lf 1008926169741606964) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293453) (lf 1071938084302340116) (lf 3293453) (lf 3293453))) (node (node (lf 1695889) (lf 128656283328584) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 1117021360918298652) (lf 105564995960976) (lf 105564995960976)) (node (lf 999920078253867162) (lf 918844287629197370) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309887) (lf 999907978054975558) (lf 3309887) (lf 3309887))) (node (node (lf 12282224791) (lf 954848888546885656) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 1008922871206674472) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867797004452) (lf 125358017413192) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9059893259) (lf 8191291198819703324692) (lf 9059893259) (lf 9059893259))) (node (node (lf 14966595743) (lf 128655745875992) (lf 14966595743) (lf 14966595743)) (node (lf 12101532535098593321030) (lf 125358554054740) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 860241) (lf 1117021365079048282) (lf 860241) (lf 860241)) (node (lf 9060122664) (lf 999900283486847014) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 188423) (lf 1008906378532012043) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 1026920781068025884) (lf 102815948431523) (lf 102815948431523)) (node (lf 1794259) (lf 7822257256844736544822) (lf 1794259) (lf 1794259)) (node (lf 3408153) (lf 84671522865178) (lf 3408153) (lf 3408153))) (node (node (lf 5436088337) (lf 1008922873824018516) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 13690634280) (lf 1499191) (lf 1499191)) (node (lf 53332690034767) (lf 1026937275755954234) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457353) (lf 666609716570521612) (lf 3457353) (lf 3457353))) (node (node (lf 102814874558611) (lf 123151745089560) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 105564659515444) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 8486511190180933402696) (lf 131407143297191) (lf 131407143297191)) (node (lf 109960223064088) (lf 7453232287984164061210) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 123705863954589) (lf 136353133035544) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 864791188308672564) (lf 120410282221763) (lf 120410282221763)) (node (lf 134155586912434) (lf 16443179144) (lf 134155586912434) (lf 134155586912434)) (node (lf 15301959720) (lf 1044931877553242160) (lf 15301959720) (lf 15301959720)))) (node (node (node (lf 352267) (lf 981886979388424203) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 1053947876390469660) (lf 103915460059277) (lf 103915460059277)) (node (lf 14161600663) (lf 954875283403079734) (lf 14161600663) (lf 14161600663)) (node (lf 3195173) (lf 936838891574001700) (lf 3195173) (lf 3195173))) (node (node (lf 1812127763) (lf 1117012563415990362) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1035927976698888232) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 8043681241621995257920) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391835) (lf 8560081960708442816524) (lf 3391835) (lf 3391835))) (node (node (lf 1279039888305635340) (lf 102258474123288) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14295867593) (lf 128655075672118) (lf 14295867593) (lf 14295867593)) (node (lf 136904835916005) (lf 1117012568046501978) (lf 136904835916005) (lf 136904835916005)) (node (lf 126452897726488) (lf 828759099197227040) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 11208532131) (lf 126459138850840) (lf 11208532131) (lf 11208532131)) (node (lf 14832771277) (lf 128655343173684) (lf 14832771277) (lf 14832771277)) (node (lf 1153058410180968632) (lf 1103509463061299236) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 116559776407636)))) (node (node (node (node (lf 1204357) (lf 13690634251) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 864785696924631068) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 119860458373172) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 675621317093015572) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 125357210992651) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275482) (lf 128658162761782) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 1071953477465129008) (lf 3359031) (lf 3359031))) (node (node (lf 117108525670533) (lf 1117019159478976523) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 1008916274136809512) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 1053962172457762880) (lf 15369789635) (lf 15369789635)) (node (lf 3252619) (lf 720657308400746516) (lf 3252619) (lf 3252619))) (node (node (lf 8117414155484147122316) (lf 112162668757016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106338197510) (lf 125357748748360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411994831) (lf 1117018066141511764) (lf 131407411994831) (lf 131407411994831)) (node (lf 981870486713761803) (lf 8560226089090658467876) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 2483200005) (lf 837769590141796363) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 1008892084880834588) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085524113) (lf 1117012562409111604) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244303) (lf 792716006916489238) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 116561923891284) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 109962706092072) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 1026930678686089274) (lf 15101305051) (lf 15101305051)) (node (lf 3440961) (lf 1044949471886901328) (lf 3440961) (lf 3440961))) (node (node (lf 48930482233367) (lf 1035913683047514136) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115557171361) (lf 1117009263874179112) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 8043735289215570313288) (lf 61029808136231) (lf 61029808136231)) (node (lf 85771235328024) (lf 1044916484390453268) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 999887088878043286) (lf 981894675969933336) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13490512009) (lf 125358956707930) (lf 13490512009) (lf 13490512009)) (node (lf 1657385142991847472) (lf 1117021365481701472) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 100059182333963) (lf 1044926379994890278) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 1237127) (lf 125356540518454) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 918836589034422300) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698569875) (lf 9150422830154240180278) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 101165808287776) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 125358553333771) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 15301247016) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321435) (lf 1026940574290886714) (lf 15101321435) (lf 15101321435)) (node (lf 3178833) (lf 6125012663782550487052) (lf 3178833) (lf 3178833))) (node (node (lf 6862900449933387776138) (lf 11543150616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1859779) (lf 119858310889524) (lf 1859779) (lf 1859779)) (node (lf 1071983720075411622) (lf 128658162909256) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 13691346968) (lf 828755800259641370) (lf 13691346968) (lf 13691346968))) (node (node (lf 123708011454621) (lf 1035944469373550616) (lf 123708011454621) (lf 123708011454621)) (node (lf 129206509461699) (lf 981884780365135924) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147495) (lf 134704134160464) (lf 8121147495) (lf 8121147495)) (node (lf 11543863348) (lf 1071965575314260038) (lf 11543863348) (lf 11543863348)))) (node (node (node (lf 1400971) (lf 125356808953914) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 8043681221830785957916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14094483606) (lf 128656552149046) (lf 14094483606) (lf 14094483606)) (node (lf 3260711) (lf 101166210940966) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 125359358738443) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 954865381221548072) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 1053952276852965440) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162463) (lf 8560226075896518934540) (lf 3162463) (lf 3162463))) (node (node (lf 88521223397517) (lf 116553870114840) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295834757) (lf 954865387127341114) (lf 14295834757) (lf 14295834757)) (node (lf 1117020816129425608) (lf 1117015866581385312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 136348770959384) (lf 891813892027105312) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 11476983971) (lf 136355146301464) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 954868679756480564) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 1103509463866605616) (lf 2007261) (lf 2007261)) (lf 123156846174304))))) (node (node (node (node (node (lf 155653) (lf 136350985551883) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 864776894657396764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 128655745876020) (lf 5302214727) (lf 5302214727)) (node (lf 17181819102) (lf 134705744511064) (lf 17181819102) (lf 17181819102))) (node (node (lf 1206973497100812292) (lf 1116994970222805003) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719403) (lf 954875281658249244) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 1053958873251741750) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244331) (lf 999890385868931110) (lf 3244331) (lf 3244331))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 1116994970222805032) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345490641) (lf 128656552230976) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490145) (lf 828744804740546580) (lf 3490145) (lf 3490145))) (node (node (lf 103914386186381) (lf 15703900184) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674885) (lf 1116994973712973882) (lf 15369674885) (lf 15369674885)) (node (lf 136355080077512) (lf 1117019165116268646) (lf 136355080077512) (lf 136355080077512)) (node (lf 85770967089180) (lf 87966836310048) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1597575) (lf 119852807651339) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1008900885000749084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 136353133035572) (lf 6510223439) (lf 6510223439)) (node (lf 3514795) (lf 765693309640589332) (lf 3514795) (lf 3514795))) (node (node (lf 385035) (lf 954873081225707592) (lf 385035) (lf 385035)) (node (lf 11215908654132681310224) (lf 8486511165991677591580) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610379350171) (lf 918839889582620730) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391803) (lf 127555697967208) (lf 3391803) (lf 3391803))) (node (node (lf 954848892909928580) (lf 94568469200920) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244511) (lf 116561923440680) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442819) (lf 128658162843712) (lf 15772442819) (lf 15772442819)) (node (lf 3473785) (lf 7674638249566820237332) (lf 3473785) (lf 3473785))) (node (node (lf 6375612447) (lf 128655343173656) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 119860459044954) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 8486511200076538052698) (lf 16040911023) (lf 16040911023)) (node (lf 1035913683047514123) (lf 792724799788285990) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 10000375941) (lf 900819990360948790) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667527872548) (lf 6863008536317934354460) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1008921229187940496) (lf 126459138850868) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227925) (lf 82472499609622) (lf 3227925) (lf 3227925))) (node (node (lf 1695919) (lf 15302492299) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 15302230056) (lf 12550824099) (lf 12550824099)) (node (lf 15101305037) (lf 981896881435787322) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 6272559594774731063308) (lf 3162439) (lf 3162439))) (node (node (lf 1261056276323049492) (lf 100059182333976) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 869298094524989600) (lf 1035951066443415592) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108608643271) (lf 9150539933640156676168) (lf 128108608643271) (lf 128108608643271)) (node (lf 9060122648) (lf 1044917583902081046) (lf 9060122648) (lf 9060122648))) (node (node (lf 53330676293661) (lf 1117002666804314136) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012041) (lf 128657894244448) (lf 15638012041) (lf 15638012041)) (node (lf 1666396739890462770) (lf 134700107628564) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 109960491499560) (lf 1044936280029069354) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 900799099506311300) (lf 1116992771199516683) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695816810634) (lf 9150422815860589019164) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 186922882998292) (lf 918844287360761910) (lf 186922882998292) (lf 186922882998292)) (node (lf 3391773) (lf 87970057748512) (lf 3391773) (lf 3391773))) (node (node (lf 11879587985) (lf 1117009264881107028) (lf 11879587985) (lf 11879587985)) (node (lf 101167352135846) (lf 864791188308672552) (lf 101167352135846) (lf 101167352135846)) (node (lf 14967070927) (lf 9150593969139103825978) (lf 14967070927) (lf 14967070927)) (node (lf 3391829) (lf 828750301761896460) (lf 3391829) (lf 3391829))) (node (node (lf 1286173) (lf 116559775957016) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 136350985551924) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 125358554316884) (lf 66527500755017) (lf 66527500755017)) (node (lf 119855827861528) (lf 1044936278955327514) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 8265006124671624773776) (lf 1035947767908483096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8634058124478226456714) (lf 900822184887795764) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 206716307161192) (lf 1103475377126588436) (lf 206716307161192) (lf 206716307161192)) (node (lf 105564659515403) (lf 1044943972181147718) (lf 105564659515403) (lf 105564659515403))))) (node (node (node (node (lf 286731) (lf 102263641554996) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1008892084880736284) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 981894675969933364) (lf 14027448523) (lf 14027448523)) (node (lf 1949918) (lf 720652915320291340) (lf 1949918) (lf 1949918))) (node (node (lf 112710479126669) (lf 112163071459339) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 1117004868243882012) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 8486484158687564480566) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260721) (lf 101166882029616) (lf 3260721) (lf 3260721))) (node (node (lf 46731190542357) (lf 126459139154022) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366643761306) (lf 981890277923356712) (lf 103366643761306) (lf 103366643761306)) (node (lf 1013431976714698912) (lf 1026937276158607424) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457383) (lf 828747003763834900) (lf 3457383) (lf 3457383))) (node (node (lf 103914654638221) (lf 112162400288792) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276696379524) (lf 1008911881190768704) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 130857656139978) (lf 9150566961834990714964) (lf 130857656139978) (lf 130857656139978)) (node (lf 837755296490422283) (lf 8560289137286418513952) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1335443) (lf 15301959732) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 819740897712701468) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396644407632502259728) (lf 1035944469373550644) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195149) (lf 936830095480979476) (lf 3195149) (lf 3195149))) (node (node (lf 1187975) (lf 1008916274136809483) (lf 1187975) (lf 1187975)) (node (lf 105564995961004) (lf 128658162548764) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245001371) (lf 1026926280639512634) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211583) (lf 909835985507401798) (lf 3211583) (lf 3211583))) (node (node (lf 10256524826167014998022) (lf 864776894657298456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732412989545260630046) (lf 15705145384) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474425509) (lf 954875284611039304) (lf 128108474425509) (lf 128108474425509)) (node (lf 3219847) (lf 81369766543380) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 981890277923356696) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 15705145516) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944145) (lf 128658163056730) (lf 7449944145) (lf 7449944145)) (node (lf 1116978478823964700) (lf 909828290939273254) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1220741) (lf 981884780365135883) (lf 1220741) (lf 1220741)) (node (lf 10994520702000933650442) (lf 7822239228152575868956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698586323) (lf 136355146301492) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 792718205939744794) (lf 3277079) (lf 3277079))) (node (node (lf 3288473613) (lf 136353133035531) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856916) (lf 102258474123304) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832738461) (lf 1117004870257147962) (lf 14832738461) (lf 14832738461)) (node (lf 3293511) (lf 7305577262904345001996) (lf 3293511) (lf 3293511))) (node (node (lf 85232590831888008332066826) (lf 13690535960) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027619828400288) (lf 136354743648296) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608413863) (lf 1053962172994633800) (lf 128108608413863) (lf 128108608413863)) (node (lf 102263909990424) (lf 720660608680460314) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 87046201075363972919820304) (lf 15302492184) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1486230763019452426) (lf 1117019162968784998) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859795) (lf 134701315588134) (lf 1859795) (lf 1859795)) (node (lf 123154362794024) (lf 1044936280431722544) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1138699) (lf 954865384644313146) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 8265006121918684200988) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098999269653364884) (lf 8486403093894271664182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178785) (lf 101166076723236) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 125358956036107) (lf 1204243) (lf 1204243)) (node (lf 100617260679318) (lf 981884780365135912) (lf 100617260679318) (lf 100617260679318)) (node (lf 1826975) (lf 1117021362931564602) (lf 1826975) (lf 1826975)) (node (lf 3539285) (lf 747674509863337996) (lf 3539285) (lf 3539285))) (node (node (lf 18143888187405) (lf 15704883224) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867587) (lf 981884785868357686) (lf 14295867587) (lf 14295867587)) (node (lf 8121032745) (lf 1008926176989413466) (lf 8121032745) (lf 8121032745)) (node (lf 123154631229464) (lf 828753601639006240) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 2617548835) (lf 1035951066443415576) (lf 2617548835) (lf 2617548835)) (node (lf 14832738507) (lf 1008908577555300404) (lf 14832738507) (lf 14832738507)) (node (lf 140754200461544) (lf 1103475377529241626) (lf 140754200461544) (lf 140754200461544)) (lf 13691617291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1116978477548240924) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 128656282812468) (lf 13893198023) (lf 13893198023)) (node (lf 17249018081) (lf 101164466110476) (lf 17249018081) (lf 17249018081))) (node (node (lf 112711552966797) (lf 981890280943468608) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 8486457122796149047324) (lf 16040468655) (lf 16040468655)) (node (lf 12691900403601361141784) (lf 8486511180285328752694) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3473717) (lf 936845488643768368) (lf 3473717) (lf 3473717))) (node (node (lf 46732801122309) (lf 136354743804024) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107373) (lf 112163608395816) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 8265123235300205346880) (lf 1859683) (lf 1859683)) (node (lf 3482023) (lf 6272613642368306118676) (lf 3482023) (lf 3482023))) (node (node (lf 8117288054694580748428) (lf 128655074705432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027628456416746422278) (lf 954873083708735560) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071985919098699946) (lf 9150593983432754987092) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 954848891969896476) (lf 7674638258362913259556) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1089541) (lf 15703900171) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 112160655441948) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085556937) (lf 125358956036148) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326221) (lf 720658412878430230) (lf 3326221) (lf 3326221))) (node (node (lf 1302667) (lf 1117002668079775816) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 11543150632) (lf 105564995944592) (lf 105564995944592)) (node (lf 999920078253801626) (lf 7822320309438543102010) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 1044943974328762438) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 981870486713761816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 125358553333800) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1035940077903855688) (lf 1892455) (lf 1892455)) (node (lf 126452897726475) (lf 8560226080294565445652) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 10671579287) (lf 1116998268757737496) (lf 10671579287) (lf 10671579287)) (node (lf 1477237858288402505) (lf 128657088938068) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 860209) (lf 1035953273654001760) (lf 860209) (lf 860209)) (node (lf 3489988619) (lf 1044936279760633894) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 319495) (lf 1008906381418037302) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 9150404801462079504412) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728707) (lf 8043618185729653817398) (lf 1728707) (lf 1728707)) (node (lf 3424537) (lf 738678308946083872) (lf 3424537) (lf 3424537))) (node (node (lf 5436219409) (lf 1008922874092453972) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 116553870114856) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 8486457139288823463994) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490121) (lf 8191020978444014092300) (lf 3490121) (lf 3490121))) (node (node (lf 120407060603027) (lf 15301148696) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630403) (lf 109962706092084) (lf 1630403) (lf 1630403)) (node (lf 1071984270166999238) (lf 1053965471529566280) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 109960491499544) (lf 7674593216869081333786) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 123708011454623) (lf 981901273039798296) (lf 123708011454623) (lf 123708011454623)) (node (lf 129206375243971) (lf 900819985864507444) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040053) (lf 16442785854) (lf 2040053) (lf 2040053)) (node (lf 15704612904) (lf 12348751934) (lf 15704612904) (lf 15704612904)))) (node (node (node (lf 614411) (lf 981886982677020730) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 9150449837458353291292) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966907031) (lf 981896881167351862) (lf 14966907031) (lf 14966907031)) (node (lf 3227941) (lf 90169081004068) (lf 3227941) (lf 3227941))) (node (node (lf 10134659219) (lf 1117012562409111563) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 1116992771199516712) (lf 16644513974) (lf 16644513974)) (node (lf 53332689952801) (lf 8265042170506912530496) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440987) (lf 936849886958714892) (lf 3440987) (lf 3440987))) (node (node (lf 1279038238836817932) (lf 105557411659800) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369609417) (lf 1116992774689718326) (lf 15369609417) (lf 15369609417)) (node (lf 128108608659657) (lf 125359359623264) (lf 128108608659657) (lf 128108608659657)) (node (lf 15704612888) (lf 7674638256163890004000) (lf 15704612888) (lf 15704612888))) (node (node (lf 11476967587) (lf 15705341976) (lf 11476967587) (lf 11476967587)) (node (lf 14027432077) (lf 1116994970222805044) (lf 14027432077) (lf 14027432077)) (node (lf 2105589) (lf 134702523793446) (lf 2105589) (lf 2105589)) (lf 119858310889483)))) (node (node (node (node (lf 1335429) (lf 116557292929076) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 900814493943660572) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714439) (lf 123158993305652) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 693635715602530324) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980775231620) (lf 1035933474257109003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1026940572277620764) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 1117018064128245814) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408183) (lf 12349145150) (lf 3408183) (lf 3408183))) (node (node (lf 85771907383428) (lf 1117019160754192486) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 125357747929128) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 9150566950839874437184) (lf 15369789603) (lf 15369789603)) (node (lf 3375481) (lf 720657310145576980) (lf 3375481) (lf 3375481))) (node (node (lf 8117414157133615890572) (lf 954865381221548056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490512067) (lf 1035937877001551944) (lf 13490512067) (lf 13490512067)) (node (lf 131407411994799) (lf 1053968770869805140) (lf 131407411994799) (lf 131407411994799)) (node (lf 981870490002604060) (lf 1044925280483475492) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 9463472261) (lf 837769595577647158) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 125354794975260) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322191048) (lf 125359358738484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260687) (lf 101165137199126) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 119860458373131) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 13691617320) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 8486403096093294919738) (lf 14832853205) (lf 14832853205)) (node (lf 3473729) (lf 127552476479576) (lf 3473729) (lf 3473729))) (node (node (lf 48930482233365) (lf 128653329661976) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288670369) (lf 1008926169741606952) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798918) (lf 8265096218100487585864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9060024344) (lf 7453178242589612261398) (lf 9060024344) (lf 9060024344))) (node (node (lf 1318945) (lf 1008916274136809496) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 128657491591258) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 1117019166726881382) (lf 974931) (lf 974931)) (node (lf 102258474024971) (lf 936839987864404006) (lf 102258474024971) (lf 102258474024971)))) (node (node (node (lf 1368199) (lf 1035927976698888203) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 7822257242551085383708) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 7379562420672666271798) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 87970057535520) (lf 3244315) (lf 3244315))) (node (node (lf 14026940557) (lf 1035944471588290644) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 126450682724392) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 9150566947541339553850) (lf 1843423) (lf 1843423)) (node (lf 3211601) (lf 6272586616372495335436) (lf 3211601) (lf 3211601))) (node (node (lf 8043492070650799079562) (lf 102266124582936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 123156845822004) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1117018065336205384) (lf 1908841) (lf 1908841)) (node (lf 116553869885447) (lf 7453250302382673575962) (lf 116553869885447) (lf 116553869885447))) (node (node (lf 123708011454609) (lf 128657088217112) (lf 123708011454609) (lf 123708011454609)) (node (lf 129207314800843) (lf 1008906378532012084) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 16442785880) (lf 8121147447) (lf 8121147447)) (node (lf 100067101294603) (lf 1044949475108126800) (lf 100067101294603) (lf 100067101294603)))) (node (node (node (lf 1663115) (lf 1035930175722176523) (lf 1663115) (lf 1663115)) (node (lf 846773498580123788) (lf 8265042150715703230492) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14899789974) (lf 1117004869988712502) (lf 14899789974) (lf 14899789974)) (node (lf 3309863) (lf 891803994811842598) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 125359359090784) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 981886979388424232) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 9150485886046581620800) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277151) (lf 1044912086343942156) (lf 3277151) (lf 3277151))) (node (node (lf 103914654638235) (lf 119852807651352) (lf 103914654638235) (lf 103914654638235)) (node (lf 15369576581) (lf 981886984891613242) (lf 15369576581) (lf 15369576581)) (node (lf 136355080093924) (lf 126459139686502) (lf 136355080093924) (lf 136355080093924)) (node (lf 85770966990876) (lf 936849888300892192) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 12013854883) (lf 94568469299228) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 981890277923356724) (lf 5436465227) (lf 5436465227)) (node (lf 2007229) (lf 16443179096) (lf 2007229) (lf 2007229)) (lf 15302230027))))) (node (node (node (node (node (lf 286725) (lf 136350985707640) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 900805692213231644) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1116998268757737524) (lf 6375989319) (lf 6375989319)) (node (lf 2097390) (lf 666609719791747084) (lf 2097390) (lf 2097390))) (node (node (lf 1206980094371930122) (lf 1116994971498381370) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3288719399) (lf 1008918477186793500) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 9150539923744552026166) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260715) (lf 1044926382142717990) (lf 3260715) (lf 3260715))) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 900825483422728232) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 1117004870659801152) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 675621312126959636) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 136347495333912) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276964864194) (lf 900825490133680192) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 131407411962059) (lf 136355146989688) (lf 131407411962059) (lf 131407411962059)) (node (lf 85765396856843) (lf 8560226086891635212320) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1204363) (lf 119856096297012) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 125355869569052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223433) (lf 981901273039798324) (lf 6510223433) (lf 6510223433)) (node (lf 3547567) (lf 792714907404861460) (lf 3547567) (lf 3547567))) (node (node (lf 647179) (lf 954873077803057163) (lf 647179) (lf 647179)) (node (lf 106114751783085) (lf 1053965468576776220) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733439131) (lf 7822284280641524072506) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440955) (lf 108860778528830) (lf 3440955) (lf 3440955))) (node (node (lf 116558702747780) (lf 85765396856856) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638576148527) (lf 119860458373160) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772442787) (lf 1117018064799334464) (lf 15772442787) (lf 15772442787)) (node (lf 3506553) (lf 101165002375188) (lf 3506553) (lf 3506553))) (node (node (lf 2080595991) (lf 1116994970222805016) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 123158993928288) (lf 1646665) (lf 1646665)) (node (lf 1076488969238724782) (lf 1053965472737525850) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 128653329661963) (lf 8560081975002093977638) (lf 128653329661963) (lf 128653329661963)))) (node (node (node (lf 11074117765) (lf 112162400288779) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 15705342004) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 720660611901685786) (lf 3162391) (lf 3162391))) (node (node (lf 7600842271574581133446) (lf 126457528238091) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 15704883240) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 1008918479200059450) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 6493920523659648335884) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 102258474024984) (lf 1269787) (lf 1269787)) (node (lf 1153027620096901296) (lf 128657893621800) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108608643239) (lf 8265123239698251857992) (lf 128108608643239) (lf 128108608643239)) (node (lf 9328558104) (lf 6125039693076896153626) (lf 9328558104) (lf 9328558104))) (node (node (lf 53330676293657) (lf 116561923440664) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035209) (lf 1117015864433901664) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007267) (lf 134700241846294) (lf 2007267) (lf 2007267)) (node (lf 13691346984) (lf 8560199070791429079082) (lf 13691346984) (lf 13691346984)))) (node (node (node (lf 900799099506311300) (lf 864793387331960843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 7379562406379015110684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832804051) (lf 7822320307239519846454) (lf 14832804051) (lf 14832804051)) (node (lf 3440925) (lf 1044923083607834656) (lf 3440925) (lf 3440925))) (node (node (lf 14027071633) (lf 1117009263874179083) (lf 14027071633) (lf 14027071633)) (node (lf 101167352135830) (lf 900819985864507432) (lf 101167352135830) (lf 101167352135830)) (node (lf 1827035) (lf 128658162794554) (lf 1827035) (lf 1827035)) (node (lf 3424597) (lf 7453205258689818394636) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236565) (lf 119858310889496) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758963907) (lf 900819992575541302) (lf 13758963907) (lf 13758963907)) (node (lf 66527500754985) (lf 1035944476218802260) (lf 66527500754985) (lf 66527500754985)) (node (lf 119852807421963) (lf 909811792090742810) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 1008911880453079184) (lf 128657490919448) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8634058123378647646346) (lf 112162668757044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 206716307161176) (lf 134702523645972) (lf 206716307161176) (lf 206716307161176)) (lf 109962706608200)))) (node (node (node (node (lf 548875) (lf 102258474123275) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 125354794876956) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 1008916274136809524) (lf 14027448519) (lf 14027448519)) (node (lf 2105593) (lf 738667313829806092) (lf 2105593) (lf 2105593))) (node (node (lf 112711552868493) (lf 954868683179196480) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 8043735265026314502172) (lf 4228243495) (lf 4228243495)) (node (lf 53332287234073) (lf 1053962171786674230) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375413) (lf 96766150557744) (lf 3375413) (lf 3375413))) (node (node (lf 46732801155093) (lf 15705341963) (lf 46732801155093) (lf 46732801155093)) (node (lf 846779546229620890) (lf 1008911876090232872) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564941984) (lf 8486457142587358347328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 693635712381304852) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 954863182198259736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964814980) (lf 125357211877440) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 130857656139946) (lf 1026943874570649684) (lf 130857656139946) (lf 130857656139946)) (node (lf 837755301926486044) (lf 8781695102167609573408) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1597587) (lf 126450682724363) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 837755296490618908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912858317001) (lf 128657088217140) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244301) (lf 81372987981844) (lf 3244301) (lf 3244301))) (node (node (lf 1302673) (lf 1008916277022687304) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 1117018062383415324) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 8486367067296275890234) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 936857583271673926) (lf 3244351) (lf 3244351))) (node (node (lf 10256632915856606773254) (lf 900805692213133336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 136353133035560) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 981896882375311432) (lf 15369789605) (lf 15369789605)) (node (lf 3416479) (lf 7674737328758622568468) (lf 3416479) (lf 3416479))) (node (node (lf 10805829787) (lf 1008911876090232856) (lf 10805829787) (lf 10805829787)) (node (lf 57730333810761) (lf 136353133461624) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944113) (lf 1117018066544164954) (lf 7449944113) (lf 7449944113)) (node (lf 11543052299) (lf 936849888703545382) (lf 11543052299) (lf 11543052299)))) (node (node (node (lf 1351813) (lf 981884783653765174) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 8043600157037493141532) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 7379535399074901999670) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 891797397742075930) (lf 3293463) (lf 3293463))) (node (node (lf 5435957261) (lf 981901276059746388) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 105557411659816) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8265136760400524181660) (lf 8043735281518988918842) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3342663) (lf 7453151215494289850380) (lf 3342663) (lf 3342663))) (node (node (lf 102815008792731) (lf 116553870016536) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602263833815416992) (lf 136355146301480) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526567) (lf 9150566955237920948296) (lf 131407143526567) (lf 131407143526567)) (node (lf 105557411430407) (lf 7453223280784909303834) (lf 105557411430407) (lf 105557411430407))) (node (node (lf 87046201075363972919787536) (lf 126457528238104) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175256455500754599946) (lf 136355146727544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 134701584023594) (lf 1859763) (lf 1859763)) (node (lf 15301926952) (lf 1044931877553029168) (lf 15301926952) (lf 15301926952)))) (node (node (node (lf 106507) (lf 954865381221548043) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1026926278626246684) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967005383) (lf 1053952276181876790) (lf 14967005383) (lf 14967005383)) (node (lf 3244321) (lf 891802895300214820) (lf 3244321) (lf 3244321))) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 1008906378532012072) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 918844288031850560) (lf 1843297) (lf 1843297)) (node (lf 3277145) (lf 8560036924712169029644) (lf 3277145) (lf 3277145))) (node (node (lf 10477894764999764770828) (lf 136350985551896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369609411) (lf 125356540788790) (lf 15369609411) (lf 15369609411)) (node (lf 7047028777) (lf 125358956970074) (lf 7047028777) (lf 7047028777)) (node (lf 15301926936) (lf 8560036935707285307424) (lf 15301926936) (lf 15301926936))) (node (node (lf 2885984291) (lf 128657893621784) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 125356808290356) (lf 13758980237) (lf 13758980237)) (node (lf 140754200461496) (lf 134702523744288) (lf 140754200461496) (lf 140754200461496)) (lf 13691617419)))) (node (node (node (node (lf 1106053) (lf 109960491499572) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 94568469397532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1117002666804314164) (lf 14966972619) (lf 14966972619)) (node (lf 17249018049) (lf 891789701160681484) (lf 17249018049) (lf 17249018049))) (node (node (lf 6346382602072256233604) (lf 981890277923356683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1053958871506911260) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 9150593966940080570422) (lf 1794139) (lf 1794139)) (node (lf 3506485) (lf 96766150770736) (lf 3506485) (lf 3506485))) (node (node (lf 83418980732527781374738436) (lf 128658296324107) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107357) (lf 954873077803057192) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 1026940574693539904) (lf 15504023779) (lf 15504023779)) (node (lf 3359091) (lf 6493974571253223391252) (lf 3359091) (lf 3359091))) (node (node (lf 8117414157133615939732) (lf 864793387331960856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 981894681473007688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 1035953272848695380) (lf 1957999) (lf 1957999)) (node (lf 954848888546885643) (lf 101166076330020) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1409392645) (lf 136347495333899) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 954848888547082268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724066449) (lf 1035947767908483124) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162383) (lf 738672811387944982) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 116561923858516) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 100067101294632) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 8043681238323460374586) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375425) (lf 111059801931850) (lf 3375425) (lf 3375425))) (node (node (lf 18143619768341) (lf 1008892084880637976) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 1035944469373550632) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 128656552296520) (lf 61029942616103) (lf 61029942616103)) (node (lf 85770966892568) (lf 8781587009179482718228) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 14966579355) (lf 112163608395800) (lf 14966579355) (lf 14966579355)) (node (lf 14027399367) (lf 1117009267364134996) (lf 14027399367) (lf 14027399367)) (node (lf 663601) (lf 1117018066946818144) (lf 663601) (lf 663601)) (node (lf 9328558120) (lf 1071957877524906022) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 581639) (lf 125356540485686) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 7084387479601361141788) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728659) (lf 8264979114614571089974) (lf 1728659) (lf 1728659)) (node (lf 3490073) (lf 747685508200841248) (lf 3490073) (lf 3490073))) (node (node (lf 9731940489) (lf 125358553333767) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 119852807651368) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312102422429726) (lf 9150539925943575281722) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162443) (lf 8559955859918876213260) (lf 3162443) (lf 3162443))) (node (node (lf 120409073885339) (lf 15703801880) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663171) (lf 13691617332) (lf 1663171) (lf 1663171)) (node (lf 1071984270166999206) (lf 9150593976835685220424) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 13691314200) (lf 747682206444732442) (lf 13691314200) (lf 13691314200))) (node (node (lf 106113677893777) (lf 1008922871206674456) (lf 106113677893777) (lf 106113677893777)) (node (lf 129207314784459) (lf 112162400288820) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007269) (lf 134703463071814) (lf 2007269) (lf 2007269)) (node (lf 136348502523944) (lf 127555697705022) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 1155211) (lf 1008908580441292858) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 918844285615931420) (lf 103915460010125) (lf 103915460010125)) (node (lf 14899888326) (lf 1008918478931623990) (lf 14899888326) (lf 14899888326)) (node (lf 3211559) (lf 1044925282631090212) (lf 3211559) (lf 3211559))) (node (node (lf 10403094675) (lf 1117012563684425818) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 900822184887795752) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 1026930679088742464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490139) (lf 1044912086343729164) (lf 3490139) (lf 3490139))) (node (node (lf 1279039888305586188) (lf 109955995041816) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13758963845) (lf 900822191598796858) (lf 13758963845) (lf 13758963845)) (node (lf 136904835915977) (lf 1035951073288568928) (lf 136904835915977) (lf 136904835915977)) (node (lf 136348502523928) (lf 8560081971703559094304) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 12013838499) (lf 136354743648280) (lf 12013838499) (lf 12013838499)) (node (lf 14832738445) (lf 900825483422728244) (lf 14832738445) (lf 14832738445)) (node (lf 2105565) (lf 1103509463195516966) (lf 2105565) (lf 2105565)) (lf 119858311290970)))) (node (node (node (node (lf 1597573) (lf 116553870114827) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 112161730035740) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040845519) (lf 15302492212) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 720657313366802452) (lf 3318163) (lf 3318163))) (node (node (lf 139275) (lf 128655745875979) (lf 139275) (lf 139275)) (node (lf 35737416622121) (lf 1053962170041843740) (lf 35737416622121) (lf 35737416622121)) (node (lf 1558295504352788506) (lf 9150620988537844842550) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424567) (lf 108864000294982) (lf 3424567) (lf 3424567))) (node (node (lf 954848892909928580) (lf 136355146301451) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 1035937872303685672) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15772475619) (lf 1026943873228472384) (lf 15772475619) (lf 15772475619)) (node (lf 3408249) (lf 7674584206371291693076) (lf 3408249) (lf 3408249))) (node (node (lf 2214846491) (lf 981886979388424216) (lf 2214846491) (lf 2214846491)) (node (lf 15503794375) (lf 128656283631688) (lf 15503794375) (lf 15503794375)) (node (lf 16040943823) (lf 9150621005030519259220) (lf 16040943823) (lf 16040943823)) (node (lf 1008892084880637963) (lf 7453250308979743342630) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 10000343173) (lf 864791188308672523) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 1035913683047710748) (lf 57727649128485) (lf 57727649128485)) (node (lf 941365585509941392) (lf 1035951066443415604) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293455) (lf 82472499396630) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 123158993625184) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 116559775957032) (lf 12550856883) (lf 12550856883)) (node (lf 14832853197) (lf 1053952276450312250) (lf 14832853197) (lf 14832853197)) (node (lf 3506497) (lf 5534689831825006821388) (lf 3506497) (lf 3506497))) (node (node (lf 1261025489527685140) (lf 1116978477548142616) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 141300197695665) (lf 125358956036136) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798886) (lf 1026937276695478344) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 11543830552) (lf 828753600967917590) (lf 11543830552) (lf 11543830552))) (node (node (lf 53330676293663) (lf 125357747929112) (lf 53330676293663) (lf 53330676293663)) (node (lf 128106595147913) (lf 1117012565899018330) (lf 128106595147913) (lf 128106595147913)) (node (lf 974899) (lf 136355147186296) (lf 974899) (lf 974899)) (node (lf 105562176487464) (lf 8560226090190170095654) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 1630343) (lf 1035927979182309430) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 8043618171436002656284) (lf 129205167022243) (lf 129205167022243)) (node (lf 186922882998354) (lf 7822284278442500816950) (lf 186922882998354) (lf 186922882998354)) (node (lf 3277083) (lf 891800696276959264) (lf 3277083) (lf 3277083))) (node (node (lf 10805715081) (lf 1035944469373550603) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 15703900200) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321375) (lf 1026943872825819194) (lf 15101321375) (lf 15101321375)) (node (lf 3244369) (lf 828747003226963980) (lf 3244369) (lf 3244369))) (node (node (lf 8043618172539944263818) (lf 105564659515416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 15302230068) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 1117021363871088712) (lf 8121032807) (lf 8121032807)) (node (lf 116557292929048) (lf 7453277323980437848090) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 864779649745649808) (lf 1117009263874179096) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 129207314768067) (lf 125356539822132) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798647) (lf 134705744773224) (lf 7986798647) (lf 7986798647)) (node (lf 100067101990966) (lf 127555697705048) (lf 100067101990966) (lf 100067101990966)))) (node (node (node (lf 1155085) (lf 128655343173643) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 1026930676672823324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122059885166742) (lf 8265096208204882935862) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326247) (lf 909818393321357350) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 1008908577555300392) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401054597152) (lf 954875284074168384) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3318163) (lf 5682272796012252938260) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682651) (lf 123151745187864) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369674957) (lf 1008908582655885370) (lf 15369674957) (lf 15369674957)) (node (lf 128108541542600) (lf 15705342156) (lf 128108541542600) (lf 128108541542600)) (node (lf 85771235426332) (lf 101165807894560) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 15235080355) (lf 85765396955164) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1008911876090232884) (lf 5436465223) (lf 5436465223)) (node (lf 1810621) (lf 134705745166440) (lf 1810621) (lf 1810621)) (lf 15302230155))))) (node (node (node (node (node (lf 548869) (lf 100059182432267) (lf 548869) (lf 548869)) (node (lf 29139809902597) (lf 954848888546983964) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449731143) (lf 112163608395828) (lf 7449731143) (lf 7449731143)) (node (lf 2097374) (lf 675616919046504460) (lf 2097374) (lf 2097374))) (node (node (lf 1206980094170578948) (lf 900825487650652224) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4228259887) (lf 125358017052700) (lf 4228259887) (lf 4228259887)) (node (lf 48933972287513) (lf 8265123229802647207990) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309867) (lf 792727002032767018) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 103366643826858) (lf 112163071459368) (lf 103366643826858) (lf 103366643826858)) (node (lf 141302345490593) (lf 8043735284817523802176) (lf 141302345490593) (lf 141302345490593)) (node (lf 3539297) (lf 5903651739295679725588) (lf 3539297) (lf 3539297))) (node (node (lf 88521223348365) (lf 864791188308672536) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284611940484) (lf 954868685662224448) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407411962027) (lf 8265123246295321624660) (lf 131407411962027) (lf 131407411962027)) (node (lf 85771235524636) (lf 8781587015776552484896) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1335435) (lf 123154631229492) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 128654404452380) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750363153) (lf 1008922871206674484) (lf 53331750363153) (lf 53331750363153)) (node (lf 3383707) (lf 101165002981396) (lf 3383707) (lf 3383707))) (node (node (lf 81605370723245044590002182) (lf 1008916274136809479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 9150593952646429409308) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 8043645209526441345082) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506491) (lf 9127526462) (lf 3506491) (lf 3506491))) (node (node (lf 1237015) (lf 819740897712504856) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 123158993305640) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8634112179769926238370) (lf 9150620994035402981440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539321) (lf 936849887495585812) (lf 3539321) (lf 3539321))) (node (node (lf 4228112411) (lf 900825483422728216) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 15302492332) (lf 48933703852103) (lf 48933703852103)) (node (lf 909393) (lf 9150593986731289870426) (lf 909393) (lf 909393)) (node (lf 1116978478555529244) (lf 101166210334758) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1155205) (lf 954863185621057590) (lf 1155205) (lf 1155205)) (node (lf 10994520702000933650442) (lf 7379517370382741323804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107603027) (lf 136354743648308) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 738675010411200538) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 15705145355) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 136350985551912) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832804045) (lf 125358017298490) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 828743704692031500) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 105557411561496) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620096901280) (lf 126459138850856) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131407277777095) (lf 1026940575230410824) (lf 131407277777095) (lf 131407277777095)) (node (lf 100064618266648) (lf 828750302701420570) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 53330676293649) (lf 119860458373144) (lf 53330676293649) (lf 53330676293649)) (node (lf 1044949476249747592) (lf 15705342124) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007251) (lf 134700912934944) (lf 2007251) (lf 2007251)) (node (lf 116557292929064) (lf 1044928579018358826) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 109960357789828) (lf 900822189384204346) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633913991695749628042) (lf 7822284264148849655836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 8265042165009354391606) (lf 14295916693) (lf 14295916693)) (node (lf 3490077) (lf 747687707224096804) (lf 3490077) (lf 3490077))) (node (node (lf 14027202705) (lf 1008926169741606923) (lf 14027202705) (lf 14027202705)) (node (lf 828762948696850582) (lf 112162400288808) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967070879) (lf 1117018064396681274) (lf 14967070879) (lf 14967070879)) (node (lf 3473749) (lf 720652912099065868) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236557) (lf 123156845821976) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295834819) (lf 112162401255478) (lf 14295834819) (lf 14295834819)) (node (lf 57731273269289) (lf 128657089200212) (lf 57731273269289) (lf 57731273269289)) (node (lf 119856096296984) (lf 7453376403172240179226) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 1008911880453062800) (lf 1117012562409111576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8634058124478159274122) (lf 954865381221548084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 206716307046488) (lf 1103509461987557396) (lf 206716307046488) (lf 206716307046488)) (lf 109962706092043)))) (node (node (node (node (lf 286739) (lf 102263909990452) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 1035913683047612444) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 125357747929140) (lf 14966989007) (lf 14966989007)) (node (lf 2105569) (lf 747674513084563468) (lf 2105569) (lf 2105569))) (node (node (lf 95118293049477) (lf 954868679756480523) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 8265096193911231774748) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 9150566945342316298294) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391797) (lf 891809492369981488) (lf 3391797) (lf 3391797))) (node (node (lf 29139004465157) (lf 15705342091) (lf 29139004465157) (lf 29139004465157)) (node (lf 102816283967642) (lf 1035933474257109032) (lf 102816283967642) (lf 102816283967642)) (node (lf 1153045214564843680) (lf 1053958873922830400) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408241) (lf 6051252713483388846100) (lf 3408241) (lf 3408241))) (node (node (lf 103914386137229) (lf 1008906378532012056) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276964864132) (lf 1116998272247857216) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 130857655943338) (lf 8486511196778003169364) (lf 130857655943338) (lf 130857655943338)) (node (lf 900805696441352220) (lf 828753601907441700) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1597603) (lf 126453166161972) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 864776894657495068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573325) (lf 1117009263874179124) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260685) (lf 1044916486538067988) (lf 3260685) (lf 3260685))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 9150620974244193681436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867210) (lf 9150449853951027707962) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277119) (lf 108860778676294) (lf 3277119) (lf 3277119))) (node (node (lf 12282159251) (lf 112160655245336) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 981901273039798312) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638241445) (lf 1008918480139583560) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 936830092259754004) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 125357210992664) (lf 10805829783) (lf 10805829783)) (node (lf 12101532535098593321030) (lf 1008922876307046484) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449747505) (lf 9150621008329054142554) (lf 7449747505) (lf 7449747505)) (node (lf 11543863336) (lf 101166210547750) (lf 11543863336) (lf 11543863336)))) (node (node (node (lf 1105927) (lf 1008906381149601846) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 8264961085922410414108) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 918836590779252790) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 909811796251590682) (lf 3326231) (lf 3326231))) (node (node (lf 3288604689) (lf 981901273039798283) (lf 3288604689) (lf 3288604689)) (node (lf 169328347742228) (lf 109955995041832) (lf 169328347742228) (lf 169328347742228)) (node (lf 1826911) (lf 8265096210403906191418) (lf 1826911) (lf 1826911)) (node (lf 3408201) (lf 7674512144379207122956) (lf 3408201) (lf 3408201))) (node (node (lf 120407194837147) (lf 119852807553048) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 100067101294644) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 1026943873765343304) (lf 127008828350631) (lf 127008828350631)) (node (lf 105562444922904) (lf 828753601236353050) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 106113677910173) (lf 15705145368) (lf 106113677910173) (lf 106113677910173)) (node (lf 129206509478091) (lf 837769590141796404) (lf 129206509478091) (lf 129206509478091)) (node (lf 1728691) (lf 134701986676784) (lf 1728691) (lf 1728691)) (node (lf 15301148683) (lf 8560226095687728234544) (lf 15301148683) (lf 15301148683)))) (node (node (node (lf 221195) (lf 954865384912748602) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 8486367050803601473564) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967005335) (lf 9150485880549023481910) (lf 14967005335) (lf 14967005335)) (node (lf 3277089) (lf 909817293809729572) (lf 3277089) (lf 3277089))) (node (node (lf 1812111379) (lf 128657490919435) (lf 1812111379) (lf 1812111379)) (node (lf 12886417590) (lf 125356539822120) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018385) (lf 7822320312737077985344) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359067) (lf 7453250294686092181516) (lf 3359067) (lf 3359067))) (node (node (lf 1279039888305635348) (lf 100059182432280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369674947) (lf 1035927981396901942) (lf 15369674947) (lf 15369674947)) (node (lf 66527500509225) (lf 128657491853402) (lf 66527500509225) (lf 66527500509225)) (node (lf 15301017611) (lf 765699903489130528) (lf 15301017611) (lf 15301017611))) (node (node (lf 2886000675) (lf 1117015860944044056) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 1035930175722176564) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905574121656) (lf 1103509462792863776) (lf 136905574121656) (lf 136905574121656)) (lf 116559775957003)))) (node (node (node (node (lf 1138821) (lf 13691314228) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 819749700650844188) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 116561923440692) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 76974941470732) (lf 17248821441) (lf 17248821441))) (node (node (lf 7526974222789667537028) (lf 1008911876090232843) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 9150539909450900865052) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 1035953270835429430) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 1044931879700856880) (lf 3522869) (lf 3522869))) (node (node (lf 117108525670547) (lf 128658296627302) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 981894675969933352) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 8486484164185122619456) (lf 15772459235) (lf 15772459235)) (node (lf 3506547) (lf 828750302298767380) (lf 3506547) (lf 3506547))) (node (node (lf 8117414157133615939724) (lf 900822184887795736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736546106405347334) (lf 1008916279237279816) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943847) (lf 128658163007572) (lf 16040943847) (lf 16040943847)) (node (lf 954848892238331932) (lf 1044936279626416164) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 2483134469) (lf 136348770959412) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 981870486713958428) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085556881) (lf 128657490919476) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211535) (lf 747680010642702358) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 116561923440651) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 105564659515432) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 8265042167208377647162) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408193) (lf 114358336815184) (lf 3408193) (lf 3408193))) (node (node (lf 48929945346069) (lf 125354794778648) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115557171377) (lf 128657088217128) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 1117004871196672072) (lf 57731273252903) (lf 57731273252903)) (node (lf 85763786211339) (lf 999880487445659668) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 14966579351) (lf 954873077803057176) (lf 14966579351) (lf 14966579351)) (node (lf 15638012103) (lf 1008926174841929818) (lf 15638012103) (lf 15638012103)) (node (lf 7047094321) (lf 9150621011627589025888) (lf 7047094321) (lf 7047094321)) (node (lf 100064618266664) (lf 91265371193382) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1122439) (lf 125356539822091) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 7379535384781250838556) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 1026922981836144694) (lf 14698569923) (lf 14698569923)) (node (lf 3522841) (lf 792721504474628128) (lf 3522841) (lf 3522841))) (node (node (lf 10805715085) (lf 125358553751636) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 123151745187880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 8265123232001670463546) (lf 15101321435) (lf 15101321435)) (node (lf 3195211) (lf 8781316788803793485836) (lf 3195211) (lf 3195211))) (node (node (lf 120409073868947) (lf 136347495235608) (lf 120409073868947) (lf 120409073868947)) (node (lf 1728707) (lf 116559775957044) (lf 1728707) (lf 1728707)) (node (lf 1044962122311188646) (lf 1035953272043389000) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 13690404875) (lf 8560036932408750424090) (lf 13690404875) (lf 13690404875))) (node (node (lf 123705863938193) (lf 125358553333784) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416439491) (lf 954863182198259764) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007253) (lf 134703731507274) (lf 2007253) (lf 2007253)) (node (lf 11543150603) (lf 1044943977549987910) (lf 11543150603) (lf 11543150603)))) (node (node (node (lf 1269899) (lf 125356808290315) (lf 1269899) (lf 1269899)) (node (lf 846773498580123812) (lf 7822320292945868685340) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14899888278) (lf 125358017265718) (lf 14899888278) (lf 14899888278)) (node (lf 3227943) (lf 792724803009511462) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 125359359058016) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 112162668757032) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457315920) (lf 8486403099391829803072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539291) (lf 909804096448970764) (lf 3539291) (lf 3539291))) (node (node (lf 88521223397525) (lf 13690634264) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674953) (lf 112162669690938) (lf 15369674953) (lf 15369674953)) (node (lf 136904835899593) (lf 128657894506592) (lf 136904835899593) (lf 136904835899593)) (node (lf 136347495104523) (lf 8781442900588476366880) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 15235063971) (lf 1117019159478976536) (lf 15235063971) (lf 15235063971)) (node (lf 990906280989769868) (lf 112163071459380) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105533) (lf 1103492970789290026) (lf 2105533) (lf 2105533)) (lf 123156845821963)))) (node (node (node (node (lf 1204359) (lf 116557561364532) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 954857689472204828) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 126457528238132) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 738671711876317204) (lf 3449251) (lf 3449251))) (node (node (lf 253969) (lf 1116998269764829248) (lf 253969) (lf 253969)) (node (lf 35737416572945) (lf 9150566931048665137180) (lf 35737416572945) (lf 35737416572945)) (node (lf 12765570287405265141786) (lf 1117021362663129142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522871) (lf 114361558433872) (lf 3522871) (lf 3522871))) (node (node (lf 116558702747794) (lf 136355146457208) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356244535) (lf 128656282812456) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1053965470992695360) (lf 15504007363) (lf 15504007363)) (node (lf 3424633) (lf 828753600833699860) (lf 3424633) (lf 3424633))) (node (node (lf 2214846487) (lf 1008908577555300376) (lf 2214846487) (lf 2214846487)) (node (lf 15503777987) (lf 1117002670294368328) (lf 15503777987) (lf 15503777987)) (node (lf 16040943791) (lf 1117021364676395092) (lf 16040943791) (lf 16040943791)) (node (lf 1008892087766876188) (lf 828759099599880230) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 128653329858588) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1008921229322190992) (lf 128657893621812) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 891795198718820374) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 15302492295) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 119858310889512) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 9150485882748046737466) (lf 14832853149) (lf 14832853149)) (node (lf 3522881) (lf 5903624713299868942348) (lf 3522881) (lf 3522881))) (node (node (lf 10330573015638421454868) (lf 11543052312) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 141300197695649) (lf 1117012562409111592) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214755541699262988326) (lf 8486457146985404858440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 11542921227) (lf 7453250300183650320406) (lf 11542921227) (lf 11542921227))) (node (node (lf 35736342732825) (lf 1035937872303685656) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638077641) (lf 125359359361120) (lf 15638077641) (lf 15638077641)) (node (lf 811091) (lf 1117021365884354662) (lf 811091) (lf 811091)) (node (lf 105557411561483) (lf 1044926379995103270) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 110510650499205) (lf 128655074705419) (lf 110510650499205) (lf 110510650499205)) (node (lf 6862972516324592599178) (lf 8264979100320919928860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531272257522515988) (lf 8043645207327418089526) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293467) (lf 909815094786474016) (lf 3293467) (lf 3293467))) (node (node (lf 11879456905) (lf 128657088217099) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 136347495333928) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321423) (lf 8486511182484352008250) (lf 15101321423) (lf 15101321423)) (node (lf 3342673) (lf 7453178237092054122508) (lf 3342673) (lf 3342673))) (node (node (lf 8043618171440365453450) (lf 109962706092056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 126455380754484) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 981901280690258004) (lf 7047274569) (lf 7047274569)) (node (lf 116553869885451) (lf 936849887898239002) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 1008894837821505680) (lf 1008926169741606936) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8043708269824413548682) (lf 1116992771199516724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 134706147426414) (lf 2039929) (lf 2039929)) (node (lf 102266124582923) (lf 1071984267011932264) (lf 102266124582923) (lf 102266124582923)))) (node (node (node (lf 9887580933094851559428) (lf 128655343837242) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580074636) (lf 1053952274437046300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287332425) (lf 1026937275487518774) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 936839991085629478) (lf 3457321) (lf 3457321))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 125356808290344) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025212113) (lf 981896881838440512) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408225) (lf 5903633724897170210836) (lf 3408225) (lf 3408225))) (node (node (lf 86322065875085) (lf 15301247000) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867525) (lf 125356809224250) (lf 14295867525) (lf 14295867525)) (node (lf 1117020816129425608) (lf 136354744336504) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 94568469200907) (lf 1044936279357980704) (lf 94568469200907) (lf 94568469200907))) (node (node (lf 12013887651) (lf 819740897712603164) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 125357210992692) (lf 6376005711) (lf 6376005711)) (node (lf 140753864720572) (lf 134705744511038) (lf 140753864720572) (lf 140753864720572)) (lf 126455380754443))))))
set_option maxRecDepth 524288 in
private def p31989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186639786188e131cbc38446fb8e1a1bea376c70d0dd919be386866e80271cac00946718e5619c22e1c7170b85186638a85c28027186400950ed85f6069c1458326a193014c86450eb8092046a828c07920a1412e03c904a8be3174c2f8501781ca405a1efc07b07bd026e03a809a813301d404c45318baa14c2116c05b04590f8603d83e087cb01ec1f2423580b608d2118c05b046108be02d822e8467016c119426780f2099a12fc07904bd098603c826084c701e41314ff980f23fe2132c07904c917ae2e985ea88d7175c23543a380ba0e8a099c059026501a602b8068812f01d404b409580ea0252032c05700c917be2e985ee9feb01dc7fa415b80ee056a0acc07702b1057e03b815e9fd3016c7f450e98c1e17fa873c1af0c97016432550e58a4600c2871c3f30879421e8548bf0832701640d781328323064c2fe81908ce719cc34142a3850e033c19782a280c301640d78060849701c40d382fb0496052230dc0510c351bf601d80d52035197600f802d0745092e32e824a8d0b0c4c185465d8d0a1972358c6fd0d6119de2fa85fd06890d2e14681a705f6421c19586770e321ab21a1c34b0bee0d0a821c03f208501fe03680cb006e01fa339c7190ce60822870c27d21bf036415850dd805a0e3286dc0f5006143660f88212a1af0e7423c4ffb80f23fea31dc4190ab1029e31d80a6a1ab00fc80e50d3877a0192868c0e7219f103c0625095a12a020a030c13300320182866c2930561432e36086bf06690f361a883cca1930a2484346d78e561b5a863c079051e03121f1c07b07c5431607181de87cf01ec1f350c38162030c15650c181620ac231fc63f014d1c4605680bf055918d631a80a6842f085c11146af8e1a1aba0e6c0a70e22073285fc0ad017e0ac232dc6490cb51a1e37e8686a11701e484550bd834e01bc85e46cd83e609ea359c6b30d9942f6193814921771ac437e865ea12b425405350b983e6083a31bc2fb014e18dc0a4500f814e10ac8078634a16f42b419a50b581b20aa2123c2fb048d42ce0388246847f08fc33f8722a16303d40cd46a38e5a1a8a342c70d0d091b7e07182b08c671b7c35986328c631a1c37e8630a15f0a4415850ad8e3e1ae2855d0a9130630b40858a3ea15342a4084810d152942a64ed8111127519fe389867ea0fb111c244907c8c47188c374461b8c361a0a378c72d0de1429e2ed85e305aa08ec198506d85420cc2350d06d0d411c7e390871e8dc71cb437150a585720b2a851c3310c4f189c35050a185720b2284fc4110189427638c867682570144095509b8e5e1a8284cd0730bc518ae395862aa12701c402981ef2126092433a86818e561a0284bc0532125425631a87290c5118e631c80a68d8f1c64363509383de088a848c40b0189423e84780a68c931c64324508f8c7640b409446458e521912103c20716b942260289088a11b1c3432e46598e561962845c1f304cd18de32c872b0c6d1c46388866a82bb01dc0ae508981e219ee05386390c37186c324812a8c9703cc099463d8c961c3433c461d8c3a19ea10bc67b014e187431e42118422006c10b416180ee0582843c1ef0441058607d81608e231ca431a406780ae019a310c6210e21421600e802f041d018e020806280c30374030508380ee0582824c39108f11a7e24584250ad24122312c6250d3d419e83386a08bdb175c2f6508183f607f42e8504f8632132c827507f8ba615d42f5507d88be41ee37485e50c47188c3925079838213e283bc14702dd41d6267842509ed416e82d86a0a0e71c74347c72d0d1d187e38f861f0d720cc2838c5d30c2a0bb42f646b5a04a00c2313c6270d6941be0e28332a0db189c35a8332a0d70ccc16b90698d6a1a663978698a0cf1cbc34650658cca1b9639086e48ddf1bbc3978660a0c704042e846558c461952830c6f50e0a1a9a82fc72f0ddd4176377905b8e5e1c6a82cc1d90a21415e184830b0586098282ac6650d231c843485053805600b4293505184020a5c130504f83aa022c0cb504d863217fa825c29504c141262f084f708871c7c3908700887710ec0588442a08f00640168386a08b07d40f9830ca087015c06f80608a070d6c281504180f6104c1ad83e6a07f03cc08d503d9afe15746bd503ba0763adc1d48eaea0773acc75c83ab1d5940e608d802b042540de189830ca06b1844819c3170bfd40c605880c103bd3ace1d683a71d6540be364902d8e1a192a815c3a32053150c2e85027816e02f4018502583ea07dc2e8502389860fda810c5cb08ed17c630a85f0a03f06bc0ef501d81ba406e02b80608df31ca437c41e7815602e40f141e183ce02b40f04caf971e0c4c65750198ba617b280bc505081e110280ac0bf03c5404e02b83c300c9404607182ae8d8710ac361900f8e521b62281c07b08260f7a27fc50309fe17fa806c1b103ba077c30b85010bfd401e03d8355200d402e206805d076a0d4c1d1500980ae10341dd83a280c7015c07083c100c5401e1f4840b07bd40162ed848f0bc9400e2659001863617fa7ffc5c706323ff626585fe9ff70a5c1314ff983f2097a7fbc4c30bfd10e607c8103032910c6218843901893fd6081815a9fe715bc24585e69fe3176c2f24fef889a113c0184fed8bca16f41644feb85760c7c17e4fe983f20a5411a4fe7843e08fa7f2c4251af1) (ReplayFast.packedGroup 6 0x470622083f68e5f176c15d82cb0e5e0b5a8dfc5db05760c7c83551bd8222203a8ddc0b501520ab28dcc61520313b9e0b48ee6896f114427284b6a36f0a540fc822ea36b0a448d851b3808e0262100c1ff040217428d8c1f1045d44ce1a99132a35f038c19d82a8872f14e41cb51ad897a45a28d5c0e3235306c406251a7851e0ab28d2c28f04d2468e0f9825ea343111c24c519f873600c28cdc059233544460269110a33b0bbc80c519b80ba11ea8ccc41b0c0542ce02481208c63020431890b2a32f06940788148810f05a4043424983de09228cac18b0bfd464e27290828cf70404841405180a219ea87cc04d21f14646026803083db07b4859518f8a3e17421c7c2a7062e023413d42b388260e3a155c2b3015e0aaa8c6c6910d7106260c485fea31709dc13d818d04e9462615e8306a30f132c049819aa30b311c8c1c56b15b1049630a85fe823f049400c811ea2ff15dc2f5438f86b60e8a1c2c385003a0e3a8b7c04707da0d541c349198976112c235491582aa0662484c44908d523fe1ea914291db1a9434890a491bb095481b48c58a2e162a44dc4bd07aa12ba42dc4bf02aa12c2416c51b00611ffe03780730c72111c37986e508bd1e8e37f87010dc61c7c22f85bb0bc91cce4628909105a184444d860f11fe216c353866722ca1e8c399806b00de01cc03687ff122a024c46e88ed07aa443c76f825306da0e040a9803091bb242442d86a70dea01bc039863906fa237243dc51b0a3200c242dc85b10f61394476487b905a216c30085f300de01c48c187ff1212245428b85d10b1a0ad412a916e90b720b430689190c1e23fc037807322fe23b443d88dd0c721204379871f10b521ee462837d1211216e8bf88ed230620b430689190bee17cc7f8885b230a17448c3887b0c160c1c2c38914a30f01bc03883010b7a17928c2c06f00e20ad415e916ea30720b430788ff0c1a24640378073088a127437986e52302112446e5181890211728bfc91508a220b42fa84af07aa23128bec44b095d45ee0aa916988a212c2805c5950c0520b6462900b0dee1aa441688ff09861ffc484916922f317542ff516980de01c41899168a2ef0c4c2ff5171a15a0cca0e8c1d703a20312805d00b22e223b28bac11102e545c641688ff09b2181a805c82d11fe45c4037807309361274267844508ea402c284517180de01cc25c84c122e920b68b8882d0f46132c462517591da18e446e482da2e201bc0398607099e20b4330905f093623b425e88c4905b01bc0368173105a044446e84c7118945c6484917510f645c43d1806f00e217543ff9035105a226c15c91650602426c3305175921217542ff83130ffd45ce12a858ca2e324242ea85ff06361ffa8b7c30110f545b62728606a2d70954183516990f620b48b3c2b906014596037806d0d97070c0b84639888e127230ec0530d961b1c30e86390016088a8b1c07501ae03128b0c2c722bf0064107504f8996413c18c80c500ea065a8aec4bd0969456e023809686570bec19551598092084a88fc0e5223d455e31586c4a19f06c407290cea2ab0a1c1978326a2a7175410951518a3a162a8a7c4c50335138e271914d88a212ba8a5c1b301f60562287c4a91fe9142e28785f50a15452606f90138082404a8a3c449204945160d98132825306a41698128a287114425c84d7095d439629290e4a2830b4c195513f8a4e174289ec4c90bfd44ee30985fe86bf136c284435d86be0d742e8463780e20a2c31b5139a1260e1a206c40d074544de09084c9032d4076020901ca26b039c1585133876e0e8a898c3ff0c6944be1498604a25b0cdc2ff512b8c1e44a626d8606a24f06dc0995069a0d20cc2892c1690101448e06f872aa24302fc0ee511f8a0a078a88ec6110c09446e26385fea2330bec0d381488ce707b433951178a3a164288ac4f50855444e18d827ca223424c1c5510f8a2e1642886c2b905f93bde09d8ef6a217131c2355109805e084a883c2c90d1e1adc198461b81e2186a882d025042509d613a85fea2070d4c1c35101805e0e22003c00707254116822820ea1ff058c09150fd8256196c0a5502ba0561902390c41b06a60e8a341c7210d0543ee0d280f1025519ce33982488db31b6421550f98a5e084a87bc3b70e2943d607c85d0a1e714bc10850f186a60e22877c0db07e6026230dc61b0491434e316864902554326323862b0105425626181e2a1270d6481dc3570ba140e63069018a05b183c26d8602a0571914095472f8d321a32396c0dd0e5700f480d47298786019a33cc679205a04b2390d09d21911c66078812c8e2f01b484a421780a6085a38ac05d2055092e145824a8697014c1a5424780e2091a1e6c0730799135620484d48e27156c81d470d809240e2382c05d21a51b561449092829301bc0a4422180a60882041c06d0105021e0368086849301c4124414b80de052a1cac05507290f2e03983ca872701541c9439980aa0e621cbc055072d089602982248447014c111412d80a204b2094c051025102060368080810b01b4042469d8e421a72329c7210ca5198e39686628c871c6432146358e5218d2360c7290da91afe36086be8d531b0435446978d821a5a334c6c10cd1195e36086568e071c1438146f58e0a1bd2374c7050dd11b4e38286d28ccf1c14333470b8e261c2a368c7130da1)) (q (ReplayFast.packedGroup 6 0x213c10f88fca4331f2c24187c6a42b015c90a8eb6a42f15dc220521580b2015c30a80bd0156017400f801508f211240908e2d21ee3ffc21f47718e761dc43a352139d4204e471d5211826a38ea33cc6790449483e00f80150241483605c80ab03ca0c640ef520b8f9607143de4e97846e3a5a8c3c31b230d482625f81550329481e34782caa40b22a43a881c5110d480e34887008ee3087c3b852018bfe13242658386a3ff18342f551fd9caa08ec72b51fb817602ac158511786220d2287bd0f7222d47e625f85fea3ef015c70e51f5a3c64292457c05b00b20af4175483f907e087c45751f38a2a155a8f8c0bd015611028eec05b00b20ba28e7c5fb239d45560d09154a0d706940d3906aa11b0af4343c3130611197e25f819a807700ec8ee4631a04e0e8a317c41b0745164e28e85928953166428e8552848f0fb40a4c35507bd003e2549082800b4204116400385f600140a48003001e18c2002c65f211a1a1c3178247000a02028f7c3151ff918c614186308e33069438c51ed81ae05e404a51eb88a60d8c2e851e981ee006c08d51e7851208928f0c04b078e0e2287ec1a501e2059409a90fca3bb035403251d78636065c8a780f52105161620b858506c60f828e3c3112311462e8c591c7126e043454851c7821204444eb518b92fe28ec0858c28a22f1cd43ae81110e8543de87b8783021a1e4a87bc10b0212206a86ec05b045e009c06241718dde05c280cc3110bfd40162ec85e09fcf11242e84f0b8c2e40ca48bc03d00cd242e2be85ea90c316ec2de91e690b3114425782b308f920ee28b824f0b1920be18d809304f520261b4837b00611f4e00c90dc8137011c04d47d180f601e488b47b5827a46e43e987e10e820c5c03d807500f21f442bd910f04f609f414d8205123e20ec2f1871d0e461a3c33f90a1101220bc7f387b48fa301ec03c87d110b2245c03d8079221e242a42cc7d3016a009c116813d016e01ec03c8f0b10c21694887885890c302d4013822d1e163f7c03d80790b2a163c4304f0b843e3eca763c6150bd521fe28a8879873a155a3e9c07b00f221e42b587d18fa2443c3e94879827a156c2f887f580f601e48ee89128fc301ec03c8879221e21fa3a0c7410fc11fc626784fa8e831d044028615027a40623f6c2c70ba1170e2e186e908b91f7603a8025002e01dc09081988fb3132c1fb47418fba1d043f847819e2e3c2c0b38ec68e831f7409e84b70fea1d0426484c10f02051c8024741896e1fd403b87410fb21e040a38f6109221fa41b887eca00b1e043a080b3015201dc3fc81df03823d1a3ecc07500ee0c6439c81990ff2041c80287d91e0b1c7434790a4827b04f417947f18fb21d0415d87f10912043416586950d2e1ba4393845f200a111c8e34f0185963bfe34b87270bc93bf618b8ebd80ea005c03c8027042609f245cc07500f209ea439c2b702120b2a42ec2b705951ce618c807500ee1ce2429c44921ad21362608908909315ac3e8483b8bb6176442e480f8e3a1e6e34790a08f131c9c3acc56b0bc51ce626281d9032d04f62e98615027a0c6489b81d90e721d643ec833b063201e48c54759863244dc0ec833b0c2a174c89e8075004a005c03c80770242066426584bf04f61fd415b87590e9621bc43a8767821a0b2c8f187608eb31d9c3ac87f88ecf42943f8810d0e811d663b38759021a22e23b3c7590d2a1ba43f8876189061d26223845e8e7301d4012801700ee20ec3a4880910a60ae439c82cb0d2a1ba43b081211092066424184bf08be111c42647618ba644f239cc07500ee041c08681990992212209ec027004a0b1c30a91d7027a02dc01485d3089211e487b85ea896f01ec03b84bb23c104f60128017023602a480d91d700f201dc25b813d10761d243c4880910920ae416586950cce1ba478087391e0a01ec223884d228647a442947398f1202cc054807b0376077c0b781472286213225bc4b70e721d1408887608e73042c084881e896f1ce43c3810d0f2d04f609e8025002e046c05a8027045a475c05980a90f2e12dc89581de896f1d840548017203601d403b8ebd101e04e4716413d804a005c08d80b5004e08b4054901b23ae1d9c3c687390f0e0aec16586950dd204f44078e190272117c22384b70f35203e7888eff05a63c6209ec2bb0f0e0b2c34a86550e72009400b811b0152406c09e4767804a005c08d80b5004e08b4054901b23ae1d9c3a5880f056e0b2c34a86550dd23bf4439813d837604f471482d31c4121ce03d807500ee3af48a18873088e3c1622f81391c393bf63a580b3015221d40ef91e88ecf009400b811b016a009c11680a92036475c05984b70ece44ac0ef8efd028e47a44744efd80ee386a75ecefd1d7a059c77f4f019e0a3c0417d8efc8ecf0aec03b87450ece0b2c0a3868d1dfa3c2484d82d305fd47a624181c11e35479e22f91e58596478e34b86eaa26f01d4012801700ee44dc0c851e1889612d28efc017004e083a8eed10f123d476e03a91d980f209f28ebc0b3004a04ca8eac6110c0d474e15882788a8315042e851d1862e01d400b8079004e40d48e7d15304f9473613d91cb816a02a415851c98a2a1742464c017004e084a461c07b00f2232488788c2896f01ec03b84b6a38f01ec3fa91430ff1470e2ed91c2a38b1a8c34d51c385ae1794312c6250e4d) (ReplayFast.packedGroup 6 0x2e40558023002a05ec0ef81e5241a0cfc900418b8b9e0baa0bdc3a522ae09cc02b81351cc6376c919817b067e0ce42ff417b874a48cc043805722ae04d473186451d6e02e405581dd02f6015c6ed8129825217fa0bdc16307fa015c07680bb009e00840c5817b06360c5470b8e5104be03340d28e890c6e3a9a139d15700ae09cc35881371d411ac602c80571c7509ce91b83a5017a02ac220915700ae0e9408a8e13006a016471d80ed04e639640cf90d3013d04ae0cf80ed0255193685685e68c8b09cc8f84643804600541f4900712320e1a320ce0b04e714148cd41e7817202ac2659094822b02f405590e2810f017402b91571d3a021c757409f82d60324040408780ae017402c8e3f074a02e40558023002a04dc04f845b08fe0e1c08a81e7010e130c0ef41e780ae017402c8e3f026e02e400f86410ed23934918847a810f015c02e8dd5010e17fc19f81e70253141c8cd408780ae017402c8e3f01da016c73d80b9003e48e4095864d0d62021c726815905f23a941469140810f015c02e80591c7e03b409586470c56008c00a838700b639ec055806f010e38548b783f3012a3aac756827104e60fec747924101a64222043c035010d04561d2809f08b6008c00a805d00ae0e1c23f80591c7e04dc07681070176058c26581151c2a00d409486431c9a06640d2831b0256191c3158081019646ba094c05700ba38540838e5d03360324094464380ae01746ea817b0bfe0cfc91d80b90156017402b8eb10a0e079208ac3a5004600541c384cb00b6017402b8e7b00b238fc6ea916f07e6024c7558ead00e60fec8968e8f050a034c028819f034a39748f68e4c813f015c02e80591c7e04dc08380b9003e491404f8e15022a39340ad818512121d7208ac05700ba016471f8137020e491404f8e151baa02ac00a8115012e0254320864307ea017402c847b1c8a23340a3886b062617fc19f850703cd190e72287928c83015c02e80591c7e04dc72e81650e69045602b805d00b238fc09b81070eba1324484409f80ae017402c8e3f01da027c72681a52056490a04fc03500ae017402c8e3f01da02e400f815b02c6045432086430c8a18b4095809f010146be8d78e8ea48b017402c891908f6135c3b888d191a2122c4715243806a05a408a523980ae017402c8e3f03523a92919c023002a130491c412980ae017402c8e3f033e03b402d8e7b24660724336864902523a92919c05d00ae05ac70a80b90156017402b801f002a058c0b292330129490614282891d0d44b68fd833d867a44b291fc7270bcd08860f58220a47b0c540ad46d38da60eba311c62308b948ee267919aa0e7178c83982caa12f0a2484b523989860e1a91bc05d00ae48d674e8ea1074e3a7a919ce4d06260562918c4d702b548be84c885ca2af455c916c4db233548ae2cb8604a44f0554905c2bd06113bfe77f90a4a2af23f48ab8771120623442428057074a01748f887132416179a910c71d0d1e2172905c71d0dc6118a8abc4ed074a02f4055844122ad482628a8530a3ef172c23c4e979d2e3a12369c6d30e49455e212877100ae3adc245847f11fa238a782c68f059d391626389089c170e948f84e0987aa162a46bc71d0d1e0b2245fcf050bcd215642a8e1d1c0a059c70d485590aa382c0b48e4490ab05ac0b28e08909f0c54904483fa2ae02022f8c2ed0be11f2e17790388ee31dc445f80bb017202ac02d8057002a0084740860d0bd61f2c0f28e63240a15dc1588e95042639cc11b920b0e751f2e02b801f002a1f2c39d87b111fa04843e3810d1c591f2e838805b00ae3a0402c8e43107e3a9c16988548ee3015c45f87710ba6016c011801500420e9481c860d0bd648848388e810f96213c109838b071239cc2638237225a3a523e5c023002a1f2c46b91f6a443489c05c80ab03ca015c73180591c86007c00a8135244238b2913c4250ed1235e2bb84250f8122fe3b88847083e017402b83c70aee23dc45f837111ae120c3b65107856e441a911c68f0d6e487e1508334909f15c441f8425109d487602e805908f1486602d80571cfd20fe2b88577107d485e11b8e94a3ef23f41c54847a43223f442347718ee247dc90b52198ed21d4447e847f0eb9485e90b860d0bd623f490e52178e7602ec055805b00ae3adc740922300b6015c74080bb002a008489a92171d2a084c11b8e72a3ef02e43b880ab03ca016402b801f002a486490f91f7027204ec9108e18a3ef016402b801f002a38cc09b922123ed487e90f80bb0156015c75b8e63242e482c911cebb04760ac474a52198ee202e405581e50176015c00a80210426488c90c92271d6e398c9058237226a3a52913c0571ce5486691180150042084c02c8057003e486491388fd024248a670f81371c69486647e9218a44f02ec055805900ae007c00a823711fa048415892259c7204dc7125223802a007c90f92212435487e02d80571d011dc602d80570c2a17ac3b8921f1d01488647e8120a42f02f40559216a43f007c00a88fd0242486c90ec7690eba11fc3a885770ed9486e02d805900ae38dc02d8057026e388290ac05b00ae399a3b8c6150bd640e417692150ee223f602e80591147112423c47718ee215d442387690eba11fc3a84847908e121c24188a8908f234424688a28ee31dc490c884f0906236c10f8846909f))) (q (q (ReplayFast.packedGroup 6 0x30342428c26a673122c677533798fa1214633533593de270c23f89dca38301d403d80a9016e47023a8c0870ea14cce98c8306a6574cac98d5331884a301a997c3e3265b105420b92f8a65702ec13053298ad215ac56753278ad2304a98fd31f07060ddc1b784c9062a112497e9327263601dc99153278baa221c992c6110bfd4c8e184830b00f24c62990c07700f20c2a98fc32d07060dbc18a931d08924bf447e931aa63b02a405981e5226d4c6e18a931900620544184531985860b14018531783ca065a82bc30b00f2415a98ac1950332035c0f25313851e098282bc61120ae0c2c988c2970c094c3e18390510ba14c362e782e4a5fb175497e530b8ad2179a8f3d1e709314c260ea8348a60f0ad416453058baa47ba981d025041d4c062239282a5ff00c4161873ca5fb0b0c28d85d0a5f70d541f252f98c1a180a97bc44908e94bd62fa8606a5e73c142f352f1838613e2977c10712112dc65b8887312d54bb629085d0a5d7036404a52e98b9608a42ac50ad838642b2973c5cd060d4b9615e8406a5c7012c1c452e1820e217296fc25104f94b762e982bd0ba1187e30f85e2a5b70af418752bf85364afa96cc36108e94b5e086845ea5ab043493852d380560982968c481192147968f284628c330adc2ee86188a770e4429d52cf890230f2966cd3b0ade2cc2416c531070220b2965c485090229ea964c45108e94b1e25685d0a58b043449648d791ae3fc2961c07d02e94b06375865702854afe0dd8334a57b070c0df897ca5770adc164508f897e0c5484752b98622049295bc5c70bfd4ad620b80c4a5670c4490552b189024abe0889270a55b011404b52ab890249c64309270a55317642b2922ea54f081416452a5a3ce1182951c2bd231d0f861ad841307c14a8602083c6a0bb417431c48d7856e235a94fd0a505960adc62b45638ade158c5a3529d838606fc4f45233a46629b294dd2991a9e12444f452998916123c4de5297838624ea86dc07b08d60d5486d5295805a0f9a949c31702494a460e1842509f94a3e18f9242a51b18343034887810e221a458c08711614a2e0a39166a5130a3c1335287828a459a942c02d003a0482941c4812302179a940c4810bcd10d621a80c4a4ff0434165513b8ba644ea85bd0b70bc949f6086907c86c70d8c1f351818e3a1b8c8c0527b8c22180a93cc417052e099c01783e6a4ef12042428d52a00b15748025275836649ce07d815aa4e317948f6c71d0d1e1b8c8f6526f81ca1102936c8d70bcd49ae38f85e6a4d304cc23e4f059e0a1c72930c11124c1499e01882c51b8b11542e847138e263712932c111021a24aa082c12f08aa0412931c04d042549860e1925f90ba49768c68334a15b0cd485685e2a4b71a443795259803a084a92bd05d0bc549560d68348a4a70e7472652518902118a927c2a704fd04962e98124a49b13f4221c4430bcd419e8b390672141492e38186bf09fa49262da8334a48f10cc2845245a4423fc2921d1711fe149060868111126948ee23f8481150148e623f84811ab548de14782b0901f203c2f25233838226ba3c7c0870f1d48c60e1816ea41b0714492520183f20a5413351f18222070c78d4f379e363cbc2798f36a3db117c8f3c5c10595475e23f8481182946be2408483130945ee26291d680070a1c001432b85160caa8abc0370105101e2eb8fe6872f101c1cb43cd88060f3226ac1ab09a945160da819e813f00d404f5141897e45ea896c0fb2289447e0d8911e8e0b037c38250e386220c22007c1b5001d143e0da850ea0a3161c82850d38c1a18127fcc2951ff142561aa83e0a11f055425885cf06194226037807122cd412e20e902b852e0312748ce6f046e3a42803c5710bd53b9e0f8822c9dc30af41714eb3852208ca758c02b0032084a756c02b061e0c1c840831508a2056a755c1f104613a9628b85309d13105c14b85890b4939460f791e69c9b114427284749c8313948b44e3f8c1e181a0f3c1e71dce3d2a70ac55f0ad236ea709c5150aa5382e2ae856b1639381e06f82b09b8b3ae47598eba9207240c6ad856b1635240e2b68569169523466ad855d1aad003e081800e919b17f4129827c8ed3112c258473d8ba2424c398c52100611ac62a3862e8c8b07e482546438a460f4c2c544ff81e60b74099417b84aa09da08ad081052208ba069c76909021dc43ba4087a2ae021c069805900ae041c1d28e43074e390408a8e0702f6466c02c80571c86371428284ff1c6604ec0b5873506361cf2320c179012d109e223845c86bf1c0c27e419f8956056a028c19f00a109ce223862283cf05ac0b28ee081a7455c08380d3245a05ee1d28023002a05ec47e838682f739143b888d108fe121448140d3a2ae021c08383a500ae034c1fe84031d6e190c75a40d382f6015c8ab80d31cc6016c74081e705a63a9a028c0cf00a1079e398819f00ae03b41d2804f03ce423c06880c91d6e045470b41e780b6015c740828d1d4d034e32080d3074a48cc0d4c60f06bd034e02b915704e603b40bd80870c823adc1fe8ea700ae02e4055864503c61ac46ed805b1d02013c14682d30352423c21380d3117a3a540f3912c8d6301b40378e1702f23942322c05b00ae3a04027833b1d2a3a9c14280d305a606a4398908e8c6f0cd427e87030d7905ee02b9157026a398c6ed8273074a) (ReplayFast.packedGroup 6 0xc229ac5390a6a3f5aa2bc25b049a22c2848c1ad00ee03948485455835a05628cac18d2329514e2368200a8a3420411847af80f201d413c87aea89f01e414a80c4a89b100c1a88392a897145c2c65441a8821ada3b4c4bb0ed151269a684f89fa73ebc1698fd2a88f133c27c54458a3a45caa21d05502dd5106351943ca87f044442e543d85720bfaa1dc2bb05a950e6264904ca86f017402c845109ca11f28b5c2bb063e0b5247bc05d00b601642ab85cd05d522f6189916a915323dc04388a906e622f2a1ad17304aa4b9aa19c2eb0b9e11e2a01c5512789491e2619246825704d4095539f897e4e7a93cc58924f105ee189817aa2af032c8ab53b78972500a835c4bf276d3ab61618eac833b0674835525da4ba4292a18c2a7054a0312a17c1bf20c950b62d18604a8570444852542980960e1aa13c0e5213d509683b9423a0aa4292a10c605052e10dc185810102b545c68b885e2a83f04247805065888e042c22f906520ed46ae14991aaa83b09fc13e82a504cd506e134830aa49f022492754198082019aa0bc04700960642a0ac58d1ff21562a09d3f905594c5e03b8075262d50460978479083211da173c12f05cd503e9ed8dc4a77f01dc03a80a901664efa001c0cb0005321625f8c84a81b14c428c8386a81704d471c48ad915a122c2478752915b1dac24888aca29f0c640ec914e990b4f0c25a84e3036a0312195c32b1909502628d820b0a61501e0d69082a80b0b04841540389ae45a2908ce592422389aa00c07700f20c329ffc5f703354c5e05480b3262d4fb603d93eca7fb0bdc17153fba7b64d729dbc153276d4fe614782930b194fde147825ea7eb02bc12f53e18a2e14c402693e0a7e707cc132537583ea4dd29f8d2b305e5457e015915ea7db0d5401853e9a7d232dc2428ccea7d312049f44e439c8638b299bcb31043e363a721ce43217704d4731436186c20f7a195d33709164fb2077c0ef223242ec195441988320e8a9f7c14f09614fb66328c67090231ba9f5d3db0ba13a2e1a986309cd73a2c73553e9891632ca9f3c0ff0ba14f9616e84789d3b0ea474e53e3972e12045c953e18a2e164485c8530a7bf109c5db53db857e4f6a877c04721dd4f765cf8bc508fe2ed29ebc0c107453a2e9eb8e8aa7b70b0401853d9810e1f029e2c299045d34ee9e289b7091e34ea9e2c489090226ea9b8cfc71fc20bec7b45343a78a4c5299ad343266a4dc46c953d7846e39e29eac80927a7115416085d0a7a313247f78031022e11aa64ac0930fb1321664a8c84a6734ce467d8d1108fe348299cd339090a120467953cf9fa63f241978f7ca79b0b1c84953cb809604829e4c4c5227543d607b90f4a78f02c406081e4a78b06c40ca53c3897e12ba9e0c2b9056e31529dfc1e503212bb6649856115d94ef692484fa837304c40dc53bb8ba203f423c53b9854216e29dbc45909614ed6098847ca7672fbc565821f179d008e18d82550046055418540238a2e09542c68591082e008c0a453b18baa4ebe18d93aa8047008c28b82550b2201ec2c6831b0126132c1c0882f07a609f4149820b056202ac071803102a2065a9d5c4c521d14ea60a293a7a69a126a011c5d527564eb412a85170b22163420b93a7063601ec1ef802327514eb62ea84cb20694eae25f9034a753167c062814d06154e9e18d8089054e09ea9d2c979092230229d1d3a3090a12244af53a3972612444b153a188f2449c23a47e5810e1f929cfc15509691426284851109be07429cec61320fd4c4618a814d061110de9888306885f10dc21780c4a737132423547318a3e1cc2805c4cf201518ce319842aa73317342a95397a0be46829cac4e90c054e4e8f18460a6c74d8c3465391a61203122f7c2ef0bdd49fe15b927ea71f120c27c538d838a18da9c5c6570e0d4e2614b90d2a31b41bc8c682caa70f1a3c328453d843e14f29c2c60d21a64e0e20e8606886b006c0158120885b10b421a48b191622f1a9c0c1c512d14dfe06e8068a6fb06540cb937b808604829bcc29900094dde15b8766a6eb013410753738aee47fa9b8c48d1a854dbe2438c0ca6db156c8ff536b8b2a133c97c5369852e44729b3c0e503ca030421f5365882a0f8a9b1d05f09314d861508abe813302649afc04703314c162ca92f8916322c4306930517554a9e15a92a6a6bb11442e8535b8a2a4d429acc10d0ec14d5e2a99355853208b29a9c39d078d4b5624492d4a6a30e742a9534f89324d362678606a697133c23d534989e20cd243cc5150ae621e299ec1c5066941ee2ed907b084d02660ca819901ae026298fc01b005e0e1a458c8b1175549de23785d0a39317548e4504589ca4502458c373179a4c7c26588b11c820e0418a933d208a14c493b932b890212145cb48b1899647041c0836d265622c29a1d34326694d062408485091226ea995c3150b9a146c995830691632f3418a8381263e22c49a085309fdb117437586e90d2e1c947f648b1899616042ad91c107020db40a885d5116149de2ad85e70e3a1b8c2138bba916322c493b92ff0bce1114311531fa63e2eca9a3c5db0bb232029a2c56b0aba2d0a9a1c483090e35529a0d0b9041e0b0c1834c95992a11fc637533f856e176c16a533d8b9a0c2299cd3391a114cee6d384471b25475e8eb8c15188211fc61751d7a676475c2458c08a677)) (q (ReplayFast.packedGroup 6 0x4444ac53ef897e4fba8fed4e51bad37ee8fe8dfaaa43175486c551f809a0e32091c0430245539602385d50bae5392a8ec04b024553961aa94e4aa3725044a68111124147f60eb8de49ceb174c1788dd09ccb174c17b8dd0961b24e4549810d1479280e8fe8e64928f251c58681c50382280a586cb0d037e282a4a3c951128e070c4904e679cea546c7338e692a3739d411e82391ced399e11d8e66aa33037c034551787d61284a44536d803600bc1c54849838641da3e2d36d0f8a212282bc31120ad1f16a8b83730f89545e9b695170ad61f0aa8bc56926d95456223810b08bd416e7f8905b1fd53b460f38ed0aa2701d403b84c9291954463e8890e8f8b4db42b587c4aa1f0ae43b3550d80ea01e42fb827caa170c44a005061a0c212722c9c07b00f2164a8e0c3732381540e18d9136a06f01e403b82bd206d4db6a8194f926da247aa84c07900ee4b6a31fc6b30c7d541e03c80772a091a1603c80770d095416188830aaa074db448954b78a3a52da206c2b3081a0fdaa80c02f005a0b1aa7fc515297553f6016845722ba51ec257539186364e42a7dc517005a09541629173221e40dc20b815707bd53e603c807b221d53de12a831302f653d613e94f381b2025aa75c3050ba1534e2728602a99325bc4c6c98d0222249a8e7c29529911d062e485fb004e01e400b80752802473c3a054cb8bb6426495d5109809a44241c541d7a9e6532ca698489091e04ec08385d50bae53ac0eb918aa9d717542eb8d8ca9b3055495954d3827617542e985d729a653aca6c8d98a9d7041c0eb54d3a9d6534a0ebc5d329ea0bdc6fe8ded1ba2075c80954f583b2453c37e8dc6a9e753cc2e985d513e94e46a189390a9e717542eb89d7090244ac4f454f183b21432a77c255238d53b60988476a9d7174c244810d02162902a74c1eb29cf0a1411154e587da0e32a67c3c7299e538e1f9915a907f033441f944ca9c3038c13f51718bb645c2a6fcd99247236d2a6dc48529b553766a792391a79536e2458d8ca9b3174c241810d1881535e6c7848f13b1534e2e985d7185e27740848a9693d7120424489eaa9a32a5c0868a40a43b171c90e54cb8baa532ca6894d30912254aa69d4d129a5535614b8276a9a7174ca658adf021a255aa68d4cb0baa174c2b58c47021a27d2a67c0db01aa0f1aa66c5d50ba61a2aa65c5d50ba6175ca65856b1b31532e2ea85d7166553262aa8559073a160aa63c51d0b1953168ea91ab2239530e26381248a7b177429e527389ca49caa60c1b123a952fe182850f261d52f628e85970b1944f62eb831b227952ee14a8558a97343d401854b78b2e154aa07c5950b71440600d9100931f012c484476b93d21dac45485d50a2a263c4e4836d0702259c4f694092952165ca258031281e0a52a5ac597223952ce06e81de9fff1834803498f8ab615cc2b8895113de52cc2f3871d0dc6263ca5b89c8931f2724a5a84450ae227bc2ad85732966179c38e86e3131e18447ff897d08922754920845e931f26b4a5a857113de1dac2ad85732966179c39386bf0e3a1a3c4be82f708922754a5d8fc905720adc155899f131e0e047708313261a08a41b68538a96b15c44f789510ab614542b994b30bce1c9c35f871d0dc61a3c2ea85d1056a2724a5b94b5297226b44be94bb06fa2752a5dc33512ce0b2c0dd8107230e4902a5ac4c7296a2752a5cd03512cd52d625e84cb13be52d449a54b78baa0a844b389ad0c2240d480184c7097a24d44ea89df296b111c22f811112f952ce9a089d506fa2722a58d40f006146ae20e91aaa95f165c97c54ad89d6181aa55c1b5061152a62cb8554a94f11441b0543b843e50eaa52d0750c0d3a5e2ea91949ceb3a5c73a54a385422af20e5c4f3039552860f89158a93f17f413d503f9212012c81f549d890241eaa4dc04b10994b1e963830ca707012c08d51458bb61d627a3c25506160c1c2e68101228a164276ed3831e8e3b72a4cc6750c56455aa13c079052e509a9c1c16b1db946f60b581651db118fe0d080d10c7d428e9c185a49f970a5c1334f978bba087c8b54f919fd60c7c8514f8f9f1e3e5c7e582371f653e3e7c7823d04723e7a7c7cf9104763e3a786d1bd10dd3c2600e80649da33b4478681671e353b8e78481671e213b7677181651db93d1e0b48f468d172d1c3458b4a968f15ac2ae8b468d1715846dd466f839619bc34554979c7204e474a54959ce604e471a5493a10208baa48c02b0235523e87a811aa91b0c640cb548b8402097aa44c4150291521e24a815aa90b177c2c15483851a18d2a40c35108060e52205c40b212951d600c9474a8ff0aec17f547da18e471c179547b836a0562a05d40b1c490856026803106de0852a3cc07100de3b6aa3bc52d042951d60168388a79b00bc01693cca8e70c6c9e450af8a2a15c4298429583f20a5411640ffa8a208cc07f80bf0265085e06f90ae835f4c540d78194802300f4090400d801a004410b5471889211da88ac3a722291026204840109ed51be1ea915ca8db0a641194a1da87e2872a35c4bb1c8108560268214a8d3147c1cf8556a8cf10541ef54658b9e11daa30d46112ce12044b15463976a2f14241896ca8c3123c2448bae8da71b4c2f0545f87ba12baa2ec45508f1516e188830b069206b4a135459809a4fb27ebc6130bd514e602c932301f6) (q (ReplayFast.packedGroup 6 0x20c441980a70df61354622844318274c9c625912b187e55f4616848109fa1094ac38c2089ab44ac61f89831806070c51f8c13184255c49938c4b225630fcabe8c2d0902260c60192810e3a1c8c39287270dc6188438186bf09ee2d848c38add020e0a843a485b909aa0cc2940d571264e312c8958c3f2afa4a046164c13a25630fc21295791825561e1b98c12ab0b070c31b5571a64e55c2ac1c4c722ed55fe1ac85eca64f18349938c20aaf713949465327a64e174c8018b60a64f260c601912b187e28fc0e193270bd62b741508637084a304c2bb8c44a64f44ac61f860d188a45fc609847f185a0df46104983a64e55ec6098983185a0dc46104983a64e44ac61f848313054c9e610958318964c9cac18c4b2afe28fcab18c3716c244ac61f8611227a4c046165583aafe28fc610958189960c64092557f984218449a6957f0dfe44ac61f9079130555feabe8c2d0dc631142ea8b61206a12f461b9515130555f6610837d188955ee8958c3f091a260aabccc4506e63082abbc50f08f14e3e0e2938eaaeb08a41015573898643a282cc4c520b155c6ab88c4aa9e31314a785327a64e0dcc62255718ad62b722f8c5710be155be0888462aadb04440b7441188221102ab5cc8507b603149f7c4e727dd55a62cb9150aacf14742908266aacb09fc13c83131f95439e22584b70bae213426b93b72286526c07a919b081611dc28590e7229611d415e873d0565556e07181e4aa9f11e407993a0aa97097410150cb8b2e434a166c2b9059913fe15090ca86b31124484804b07120d641a9847508f206dc27f8406aa7354e48ea496392c6553caad954aaac713948ea55618bba0b52aafcb8505422ae2aadc4832ab5557627284511135556e4af857712d1553e4b18b932a9615dc5d8554b89da518a4b1c47f091a258aaa3c6c30b9651baaa2c109021a299aaa1c54928d9137e26f953f8b42180a8cfc47708ea04bc8cf55398c220d1c1a291ab0c0912be0ac815f036a12baa9bc04b250a0e2a890c0af22412c36015802f263e20b41c549d9961a27640858111130127664ec8109185554d630b9018a9af0124022819883c702a405981e2a83f03d40ad540581ae010c04b53ffa70e429270ac59104fa105c12348d19c2a23429bec02f04be099414b86429cab394c72b82371ca94bee01f8066a56b0954189827ca47b4acc8e380fb236e0baa11fc56b0eb20a8411f51319f8630c47e191310bb6321c88e85d91b46182c2ef82f7247a0b9423791c91b4148f67e191310bb6321c88e8d1313be2cec150856b0c1613ac30285f70bea16f415e82c11c76335c7ea8a992686041c165925d0d2e06ec393937d0bce368424883771a893f560df810924b93f0e898902c832b0c6c0ca451f8a3e0e7c2a94f639faa3f0c17d8f62a26344c48958da4a42709e413f85fd062649e41fb51a98c8a0baa8c8d23d060d44c62ec85972256368a84fc02d003a046a76bc10b021a28e2612ced5151a04246124ed58216043451b4ed380f6016c14c92b493d727aca6b4ecf80f610548d44ecd836a420a71dc2bd2809389e7508e3b026e389a765d3c50b193b2628e85170af13b16291903a8447016c1114ec3a4263962760c2b7283d3afe0888e05a3ea118a382c2550b211b0e1ea85908d1302ac072945907ed19e608f921087770fb497d43a986320d221ccc5f527fd0e5606891308547036413691a685030fb48d94217842e3812111c1f12321085e10b85330546088c1ca8ec4844719e43949538842f1ca476a828104463b2c3948ed5042e3b0429b9547072b088c76583991dae1ca476a87c5203a3afc02b95430c3a0a4c84f8ecf018a3b34aa583fd075210741a88ed3072a13cc361421787323b5c3948ed50f8a015caa18299278a0a8c06284111d9e085c2db954485471ca476a828181be0384a9a42238e523b541cc8ed70e0a3b1411180e12a7d088e1cc8ed70e0a3b1420d87291daa1f1480e8ebf00ae550c062828105320a5c7608ec31d9208ec0f783bb0a66088c84e868905450eee1cc8ed70e0a3b143948ed52a7e03841dd4399873219e21e2c3c52a9d427e20b82932a751ca602087288c3b039c84f4399a01254da006c61d001a0e62aacc2670d0e0982817c12d205e5132aabc54d0ba155563438645061d4ba615f92e925d9554e14980c5056210748ea53e785824f9aaa8c41b0a8e44ca382c41b2a860a4ca9d80170f8a1c1476a509f8526427aaa7c0e100d1552e068954aaa9b0804133554b9d7e407470255498a9608baaa3cec500c654faaa2c2ad1d89550e70280ad2a81402606f95409e130a6420d85a487770eec7849008aa83010480d553f8b6e3b3a33cc0631d9d0d761ae83a2801300240058678aa7b089431e8718aa6b54d4767454f8a9e1742a9dc05701be03128c8d093232154e62db8ed4aa6f16bc762421783f207c410b831704f9085e0fc81f1042e09e2a9ac5b71d89102e1f4840aa32f23b4a1e466f85460cbc0d0866e8cb71c6432d9196a6830c6c044819aa66b4cd469dcd3b268254ce248848b13a954c64988935090224f2a97c489091e363276ecd1d0902342a3c0cedd0f0154b62369080aa570c4c183552989022ff4240811114d5549e6888a7302223012a31d46128c554969ed82e4aa47548ca928a1f021a2852a92c10902162d5aa91c9631246) (ReplayFast.packedGroup 6 0x44ca56815d090213442ef912904d50bf67ca8fc9046e3eba135c31b062e078417b93cf1ec209ac17d8fc08227044c240872f09a204ac18d92f10efa1dec4ff917d0ab60bf4507924d14190bf615c85d90bca1c74393868f0d461afc17e90a0a2fb120415c85e724da1c7439386a30d7e0bf617e917d06614bc6086916d063624cc2b59300a50309cc2f3524d8bf6502428a93d4a487160475251c38bce1c9438185f7289143ee38194488adf15bc50546cba21e3642076c4990b7603b21fdc1c30d6e1af433186f10e061b2c24d84fb019a0fea853d44106651cbe08385df225217f4397890926691cbe87d90a70e5d43f62da84fca14f071485350fb863643ec397916d126624b449b90fd126224841398ff2a37f1b8c21350fd86fa24ba87dc72f0386429e18b9129063607842ef8f7d85ee3df2397c10722520c6c2fe92410e5e24244ea472fa2520c6c920810702122a3c38bc5fd1211134608385fd12121342336ca570212265a326c313063644a45f58a2d17c6070c21286238ad24932268c4d10bfa0c5c189831b039245b489485f70c462fac5168be917ce111c22e86e30dfe0a0a311c313063613448b6864d022229742238a010ad6188c2f3464d86260c6c2fe831703921344189831b14b644a466781c315f215ac326921e89a30c4c18d81070bfa2424894871725022f9a095d12906360c4c095866d09a21c5e2408a5f02222faa268c66d0bfa0c5c189831b0256072489485f70e2e04442688bea8e2f45b4189831b2252297ca4e8a5c8cdb17f4189831b0256041c336890914b519b62fe8313063604ac08389090e2d192626785b509f513467f887250e060a0e9a692f08393041c52a8be102222424652412b862e0c6c894812b039254a48b685db0bca1c7437182830222109c5fd428386360c5c2138a68839344a418b812b020e17f42fb82831212176c2f287250e0634240e494a519dd0a0e2fe83170bbe44a44849339039333f41b98d0a82570aec2ed831f03923fc492191c30e3a1c6c09586a30d32191c2688fea83930c7c15d85db020e44a418d85fd121207243518feb28fe0a0c19991bf0d7204dc87d869d0c8e134616a868104930a241244283863e0724351947f0bbe04ec0b2953083930c7c2ed86b70e3a0cc4076c5b30bc5014618f82bb1fe2490c8e1871d0e4e04d40d180ed02561a8c35f86491fd651fc198866d00e20a0c0b290fd019e014426881c88c7b176c18f82bb0e5e0b2c839868d0d2e1a3c34c909b0e4e1adc99f90a7066604e42ae863ca25317dc89444dd89ba53b2ac7c13b2b1b04e470c558b8542284aac4cc3920ee2902ac3c5b320e555f60a38c24aaf34f4c08d5571883247daa93c5711a1554960a392ed82224bb2a7ed40910114d8e0a39363214953c6281836108f1538e05a9524a9a72f3c521811118a1000e0b48002a3cf1124203854308f1309661289d3022225ea38bc717250225c238bc10902162f9a1fdc3fb0e2d05be0b786650cc21a4482f91e6a9a3150c89951f5a3ea1d22a21d0a5037e510aa54d4a929a2042c0848c2ea953277449e811113093e1e3489527214a3012041c0c901053dde18f947e9ee7299423f8a6a8b5716ac7b985ad1f0d16ae2db85ab1eed51e62e682e4a8ef0b0440449c5a8ee3584695848d138951dea3b8d2f090626d2a3bc47f090e2722795c10d1e55513e150941d884a5612a02cc3b1476070c5ff53b98bf64c9e2a782eaa6133afc508516d8bee45b2976d4232ad94b66088892aa52f07140df8a5ea5034a0452d810d12514a0608881091335452e22884e52295493e1338278a48f40fc23c4d1f863617ec1c1948e85ff0bfc68f8aa5037e27b291ec92d233329940e28a7aa29745a48a58476846b3fa411a8299289545f61418672a17729b40888d0aa12f29f46078d5b2562353a5b0c45109ca534ca358b61229611f442c859707c140ae5f68cd119ba29849588ce69f8717242e7954c8c7b51fc17e90fb0c7a425a7a3c4e9233112be25784b49e1304040af46d38ad21b4a756c4251ad53216160923c87a30f44a7e4c4b86263d1a622c319261130fe18c924e8007069c001441181ce104261bc61729e130b62768fc2984315447844c138a3a52a2601c1f728ed2fc602d944e8c27184c92344df8c1e137a5b0c4bb22f92b760c39404947f01b4a3c4161836605824c1c0db29c520ce2288c8490630c5ca0e46fb86b64b6237cc1f91d5903be0d380ee8d6b04dc85d466b857e4bb220dc58b0b22106c81546418422084c0f9949e89ab035c8ad44d381ae1902214c0490d69108e26986f90cd5102608c81170e610bfe17f81c1038a29c217fd2971361071e247844320f106f60e38409037a311421181bb05fe13520ded12b187e260c60181bd188a108e37d8c12881355c49938c4b225630fcabe8c2d0902260c60184230df61024940872315ba18849dc41c7a64e312c8958c3f2afa30b42408983180610a40e386fb09f90bfe6228983180655c49938c4b225630fcabe8c2d09021bec60981c3147e2d842f3871d0d4620c42e08447186e12fc8228e4117e2051419082fe90634c9c625912b187e55f461684812ae2260c2f3871d0dc6300c37d8c13038628fc22f8107230e308237dd571264e312c8958c3f2afa30b4240844289ab55c49938c4b225630fcabe8c2d0902))))) (q (q (q (ReplayFast.packedGroup 6 0x18f685286970e4e18f22b7c0ed022604ac85286970e4e144c894831b0ca615bc2f384911269194e07681130256429434b87270a2618f6245930a8a2703b40958113225245b418d83170bfa17dc3298513214a1a54381863d0f261e5c3cf8377121223f41b88379089229243d0811b125e00ac24781c5288e467a3cfd0a50d2a1c0c30384cf0f3e48f427c479f891e24b23cbd0a50d2a1c0c33385f7038621243cb8607099e13e424789b88f2f0ddc1b88d6c8f2703b4089812b0a26429434a86670ca645b418d879310921e7a3c9c11301da194c289831b255604ac31e90a50d2e1c9c3cb879314ee292c548877b152645f4503463da14a1a5c393863d1fe11e7e2fb92ab214a1a543818a8d038604fe09f925c8a27194c0768113062e144c9558cf51a160dc418b8d008a2745b418b831b0ca603b409581130bee144c1bb837d19d9144e95590a50d1a426c82f82b91a0e299c0a385128ca703b40958113225245b418b86530f3e33cc68983771a122656223939321491e7e3299129115203b409582b9022645b485286970e4e26543cf81471a8a23a48988f010c7a321c3bd8da322fa2cea3cfc0ed022604ac85286970e4e194c89488a9063629ec3cf8377151e49c431e8a4f0ef62a8c8be8a0a932b2654076811302564294346909b05723ddc3299129115245b46a288e92262321c839877b26892656076811302564294346909b22ce417c32991290bee26541228607099e126c1e4910f1aa52656076811302564294346905f225217dc1bb83731ac22356223934e8ca703b40958113225245b418d85f71542353c6d08147214a1a3482f8607099e12642238d8d06e235ca095c653062644a4095886f99ba207e1be8cc48ca703b418991290256044c667927127d216ce66e8373198904ae189831b01da044c09586530b66120452d81c3103e31442ed82b72b0e497a40fc65306360c4c095811301da16cc2408a5b103e334c2ec8af90aca214e15090ac903f0c4c095811301da0c6c89486530b661204435886f27d2177c3bd902a8b670c6c189927114b6070c2d9465382560c4c0768113062e4aac65245bd86a61062095c3130636044c18b812b0b7a29543298cad0bb2179439286550f0f26543bec1c102851c0686487188ca70c5c189831b225204ac52a81130bbe07844ca81c11956193417b8f168c9b145468f45bd891632841b88ca282570c4c18d912901da044c2fb812b0b7a122c52b837114b116f62de9297125119261b88d7c8b7b16f416590fb0d2916f62de85e521f61c92095c0ed0226070c09585b38b660cd485b86b70b7a481a2d9c5b30386179c392870321f904ae189848f0916265c1b8899881db04ac894916d062e044c18985f701da25c44bd897d12e6051c0e192310cd2199c38386bd066a04fe324860681db04ac89483130bee03b45f5848f027e1c049a69078827f0c4c89480ed17d6123c18d831717c24a5c8b68be902261c7c32986e50bca04fc3b0864d0bb2049c5f3885317dd03b6095912922da0c5c08985f70efa2ff461881bf028e41dc33286610cce1c7c82f86bd066a181c26780ec8efb04ac089848f038213448b6831717f6470c095872f8b6216ccac244d18382123c83b86650cd21c7c38385e70b6213f2095d129063628e4095848b090228c451a8371146504ae18d912914720c5c51785df03c21cba089c71722520c6c089831702561f144138813103e1e1c0e18481238504ae0958717225245b418d811309a2177c18983170efa475c0af81e1147a2354abe8f4b0382070c4b948d58bbe0c6c18b8a2f0e5f24940e28f7c82bf057c081802d0e5d1df638b831b21ee1df418d912902261c5c51e831717f225e40e2848f238604ac38b811323062354569477d863644a40898717147a04ac2ef8317235e1df44b989250386470c4a091830aca1dec4c0477d8226177c18d91290e2e28f48d78317021628bc0e2877d238528f66138ed712f923562b2877b18551df6089831b13fa04ac8c185650ef628f2095c11302560c6c515871717ae0c5c8948bd117b6070c24091c30ad62b22397cf0902ba49d406081b5276a4ee41d145c3a7b600c429284068227041c2fe89090225144e18085c3274d044e18b81130a260c6caa289a88b870f24122910f1a1d144e18b916d0636044c0888a69088e44a4a94872f09a20ae43be82050a26156c9404513a41214c453785130bb2170a3bec31722da0c6c089811114d244a4a9484d121421a5437484268e5f044c18d83170e5e116c85d472f8e5e1c5e08387168e5f0c5c68581138226041c2fe890902221cbc599916d2252041c26885fd1212044c088872f1b1a043c6c481c30bee051c85383210646235430384cf07f70fec90f472f8226044489485fd020e1cbc48484d1025617dc3be820521421a5434b868f0e061c9c35b8f95249a4d347e0524da25222a44698b310ef6363c8bec5d90aca178a7e0c1c327793e560888c7d15d23d860e1921e8efb1cbc3be8d9b8ae648223bec1130222041c39785fd12121df42ad8ea5166e15946cd477d8bfa2424894877d06e62c8a3bec77d0d721c7c2f185d906e635923bed21f03860dcc6b04113863617f4083872f1212044c54883731505044e397811322520c6c550837315091dee2b9924c84d71bfc0e2944882270c4c8b6831b0bee) (ReplayFast.packedGroup 6 0x28f6650917f1955251e0a39525285613c49cb868c8f0f0c5c0768caf063629cc0a3845b0bee4d348d08f870de5072618b831b0c6e17f418981c924ca47d20e4c1c90e921bac32b89470dd61a5c93290a50f0e29524a3d35925b21d223d3d1e30e9118de1d0912922da0c6c18983170bfa17dc3d3877b0c6e2fe45fd8a2f17fa2f844b9892f838224ba31bc5f70bfa0c4c18d83a10f4e1dec894916d062e18dc52d477b8ef617aa31bc63715ae2b545658ad31282251c497c48320c918f631e8a5326de309a31ec97512fa11fc4bc46378bfa17dc15086370c7a2a4a424c5b926d613ea31bcbeb17ce070c5f6917f17c611fc31b463d854206fc19a86b70cc618f23bdc4491212491c497909f076e106231ec1bf0ef618f48bf8c33231621223bdcc31147a41da31ec1bf0c7a302c60484830ef52a4e4b8897d12f6070c0a383350d6e198c3788849020e242446a897894b71e9c2fb85eb0636296c4fe4a6f863e41a47cb4a5b863644a451c8925038a0a8419a86b70dc60c6c492912922da28dc51c83a10bfa17dc52d8a350892491c1db811294b7111c241845c94b32fec517814717c124be224892e94a712342418c08949f3ddc8e28f9694270d4c9f247a7a25245b418d80ed06260c5c2fe87a71482301462081c314261bfc27d8425182a308c1b98c4694272fcc5208c39028e301462081c30cc61bc4ac491a1020e242461747a7899e17dc303474f86fa475a2b7c4cf0ade180a1d0c3a10e9d1e3e0da815c8e9f17dc302856f8b2e06f2289c6a50d4e1b9433386f50e9255b427891a087430c5c07683a10a2617dc30285971a51144e1d080ed0626144c3c789a5089244a4671856f0bee1d3c16582b52392339a3a7c68f04d6123465f860506e2165c6c245138ade44a4076916d0742144c3a787a6910f508c42447a79426369a3c7c56f225203b48b683a10a260c4c3c78ce319b633540e187a70d6e0cd41508b028f4f111c37184608f1f17dc852868d0d2a417c3338717028e369c3a7c1c3214a1a54381813f8bee04fa38bd2311b4e4cec9a7456f81da0e8428985f702221c5c30285971b3d12664848d92874317f418b831b2252144c2b783a10f1e17dc3a784990f4e041c48481110bd615c48658d968f4f051c52744998bd615c40a387a7214a1a3434a905f0cce41dc68e85eb09e2468424c84451a16491caa890d28f4f041c08889091a151d3e3c783a10a2615bc894831b062e17f42fb87a70e9e041c08889092a4e17aa3a7c74f0bd615c468e474fa0fe221c8fa90a50d2a199c83b81c113521d3c48485eb207e479c84f804b01ee47a401847a78ade144c3c78147074244a43d38a4f9426508c9184a13a14a1a543339077037e1daa3d3c513074244a42fe85f7020e044448487a7141717ac2b88d8c8f4f17f408389090742144c08481110bee41fc0e189b70c6e25323c7c51322520c4c18b85f70f1e1e9c50585eb0ae23372505c5eb20fe15c40e18cb90c6e2bfa497d03f08ed1e9e8038caa8f1f0c4c18b85f70bd615c465585f70bd615c4894831319ba17dc2f585710a2641fc18d83130bfa070c57f921f0d7a1c0c65c8ce508fe109428e8cd109f6101c81f84cf28c90e8618985f7074217ac2b88bec8ef730346048975038641921d0c56f0a26051c2fb907f225245b418d8313062e17f42fd877b181a2fd40e186a117a6057c0f089750f1e120c2f58c09089224241d092468f1f051c7a5477b862e17dc3bd900717fd1dee89485f70ef6401c61d477b862e0c4c18d916d2252144c2fb907f0ade1dec2f58571187612344bf477ba89e051c56b81c30d422b240af81e11e951a8618f86a11eed15be8b683170bee15bc3bd85ea8c9b0704326477b8ae23452326c109214a4e1c3cb456f8a2644a48b683130c9a1dec3c7856f1b411e3e0df81090f1d1e5e24681428f1f1e3c3cb47a18d1e09aa3cbc5f720fe401c6a3478f891a15bc0a193ff19b11dee2fb916d200e2782326c5f70bd615c4619463d891a18da289d16d0636144c0768a9f153615be2fb90068a2703b4894831b0bee18f42fb831b01da15bc289907f0f561e9c3bd8aac8a2717dc18b831b01da144c3268a810f1e24f2138c27122de16423c7c31b038a123431b8a128c9b0c6c3c785f7062e03b4289856f0f2e1e843268a770f2724c42468a0714ee1e4c498464d8bee0c6c2fe85fb0892242492385eb0c9a427c02585432a224faa3d0c92f0f4246fc37f47a1925e116c3cf87a1099e1b8c3a494af215124be241847f12591e863cf84cf04d652bc49d479fa71e13dc212892c8f2f290483f8a31124a27f42468793838a18de15084250c6d194e08691f48adf17dc18d912901da15bc31ecaa70bd615c4550456f8bee0c6c076856f148217ac2b88a3a8adf17dc18b8313063603b4289856f14a618f45318a53063e562c883820524122ab231ec31b01da156c2fb83170626144c531831f2b163e441988aad048a1aec2b98ab1298e18845408595084a16e22b7c5f7062e0c6c076851320fe17ac2ad8571141a0c6c1898a6114a20c7c18d8a7d054210947c88331048a1aec55594c70c42503a289ca730bd615c453643a1809655e41d094d08257176c839411386a63d1c1d140ed8a2603b409582b9022645b42fb90a50d1a417c2b7863d0ca641cc2dd9131028e4d3a329c5690a25)) (q (ReplayFast.packedGroup 6 0x15c1b983c7015602f47eb843e995b034c2ef82f6994704349524c5980b6015c11b8e8082570adc09547638636024c13f40d3913e034c47e875c8e8f0c7c19940d3913e40e4916805b00b21dd406987630bb61d1a3b1c5e50e3a1b8ca1b84270ec52fbe02d805905a61d1e1748746913f016402b801f002a23f40908e2691273f4c7a0488d91fa483a3dec7bd17de227c2b594371126466c26d88a911fa4c044464befa45a1dc25f4c51d1673165c2ac4b038b9e221c12e830c95ff012c9af4af984aa0c2a182c5d1060a522a565c311264254e2564c5cd0b9e155c9bc93989557162c2c8829729152a8e15d82b917b52a4e8db8ee0951b175497e926694f7146c0f885308c4b0c7ca1d862522f929ae076827694c70644458908294b7294c722920907112956076827e94a748241c547878f0e4bea51ec06d00e63b7a1b0c4a7082a0d82500ce3b061e420a4fdc47923ee173c47049d380e201b40398eee926b0a844fd48e1a07652c246ac5d1110f116422b80308f430ddc1094787878600fc0f8878704251e7e01a91248f0f1e1c01f87978152406a3c3c78705323b9c0f8803f2a42015c40493c50a9a4f4a3c3c03f2a4207c402b87970f0e08bc05a82130a5a4f523cbc1f11d560ee401f82130a5a154a3c3c787007e43623c3c3b91c251df61fa915a8ef71c1420b91728eb7011410947178382298a373c52504a61632332c31304aa09ea187d191061d197e03c904a8caf02b406084408cab175c88d4637aae2408224cd3dd26560a0a230c057007a52e21fdc45108ed0e8630291ab0c0d0c8e0c8865f02c10a0e4b18bae82df0954a25415f89b238fa09fc145214d043e1298525040503b618d83130bfa44a4076863702be043c0b78aa714c60a0c54b8909027e071449e413f820e429434a8703027e2a9a141d16d021e0c6c076816f153e111c8948aa705061ba45568a8b06e648ec22e42838d2a18dc0878313063603b40b78a6305720e845568a8b15620b2410281c99d4a0dcc2c0416fa25203b48b6810f02be18dc189816f19c617f40e48283020e1262141cda7214a1a543339077037e27ba0e4cda7028e17dc22d811128561a3434a905f0cce1c5a0b7c0ed22da043c0af86370626070c0b782830392488c59f42838c6e057c1898323028e03b4087816f022217dc1fd86e30dfe0a0c24189a487f7111c23043238c6e05bc0af81c301da45b408783130bee55b433286610d22417c46a81c9a856336a0b7c15f038644a4076831b021e18dc1898317039205bc0f089a505ee042478b832305961a5432a8797197e0ddc6734323856a0adc62c82e5025e4e0a0b7c10f02be03b48b6863702de2cfc4f3832185423f520b7c63702be051c0e185fd0bee181c26792ef02dd07260af81c301da45b40878637062617dc6c588e119aa2ce40a390a706460c841fd410f82be18dc1d0912906360c4c18b85fd0bee1dec0e487870dce195c3be899b0bee0c5c189831b22da44a41d0863702be17f43bd81c90f0e1b9c32b877d0386051c85383230642078408f875b129a52b4303815d099e043c78343fb8c0e133c0b7810f821e0fea3bec1c32a4a195c0f0811f134245fc4cb847f23e1195e0e181090f26078408f879f26b2120c37586570ef91e7e668917f1966123478d47938212221a373c1c922520c6c2fb85fd07421dec0af8637062e078408f87a1074a1e4c31b815f06260c6c2fb85fd07421dec0e48787126a44a418b81e1023e1e844e98a010dce1b8c31086ff1272159c23f83a50f3e109415084cf260a16e2500c31b0c6e057c2fb85fd07421dec0e4878722520c5c0f0811f0f4211fc21349d388fe07149ac810d258124d650089212a1e281a3d0c7a1038a24d4241810d1e3524d653b917f15211e86496917f126d1e1e0af81c922da44a418d85f70bfa0e843bd8637062e1e8454681e1023e24cc3c381c5021a24d453c4787951a078408f8933038a04343c347a1839217dc2fe831306360e843bd863722da1e846668a3d1a7219344e94a3d8bee45fc6c447a18392057c8b6912906360c4c1d08637062e04440e185f70bfa1dec0f0811f126a1e8423f8f1a926b17dc8bf8f1b090627823d0ccb5137250ac24187a0839345b4894831b0bee17f418983a10ef6057c31b83170392335c59d8a991b0e50ac34786b713be06fc90f41c98bee17f43bd81c914be333c08881e1023e267c0df8cdd22fe32dc3c3c4871e3507262fb81c9151e490449a91f5090e29ec8bf8aa08393051c0e48787021227523c3d44313a9057e31b83a101da44a48b6831b06260c5c2fe85f702be32a46898a6b1a421dec68481c9a8560444223939282bf45b418b815f1a2a057c8b683170bee0c4c18d80ed1a36329c534863722fe33c432689aa82bf0c5c076815f1a4a0c5c07681c902be34441be8d0482bf17dc2fe831706260c6c07683a103921e1c894916d0c6e1dec6528147147a26a408481c103c2047c7838d0b22fe057a51ec3a103920c5c2fb85fd06361dec68781c90bee17ec2fe831306360e843bd831721a645b4a56815d270a181c65280ed0f0e051c44688910b3e031462e8d0d161251b410f8d0b22fe145c67784251ea6447c06d8f451db246f47718947a1ea54723c3ca730ef6299a0e4d129062e0c6c31b83130bee072423f8787147a251c7b9917f14d9) (ReplayFast.packedGroup 6 0x176c1028cd3216d103667283150a0a1324895931d081a482c8c4815104a214e4484811906d600c229ccce5062a0af4282931d0992175c484835905ca04648498538881b33948958505062a4c7470980930992175c4848449022e0464aa783530faa103271bd2bb10ba38d61028e27820e347a709c5051b4713242248909023243c4aa74d59899255fa6abd3cd07113396672860d0a0a44f45cc4ce5920633926a3caff071134f61ea956899cb44ac6a78d5b2532339268fd187257e1d8a672ccb91ab633d46a789bd181e179c0e282b90e4e49b435f8205066a34c45cc8cd385361d8a33cc31b0cf131a68708276835f44b40d745058a0a31a48658d58995f1d749624c6980ba14162828d3c9607143c0ad82c5261d142661b850909c21e0a284c4c50a11005600a8b028cbf005432f49fb802a27ea46ac01511a9221e00a88869597005456548e1802a2382546c0151519170e00a85c28853005421443a1802a0e8262cc01529c5106e00a841a97df0054a7e4b61802a51da204c01508112c3600a956a94070054a9c4915802a3b3a47ec01516191cc600a873091ef0054a2c461d802a1872478c0152aa5238e00a939091b700549f5487b802a21ea45ac01524cd22be00a947c91530054a624215802a085244fc015284d223600a933291030054a18486b802a424242dc0152355211e00a945a9067005498d482d802a20ca410c01527d9206e00a93fa902f00549e8442f802a10ba405c01527b510b600a842c9013005498c47e5802a4c8a3eac01525fd1f3600a882c8f93005486d473d802a1cf23e3c01510111f0600a90c68f7b00548b141d1802a07423dbc015209d1ec600a90ce8f07005486840c5802a0312218c015086100c600a80308eeb00547f74771811603a23aec111021625d23a8c1bf06691416282912b212d14168958505208a0c546ad87511a9e351c223875c8edb09248b9475d973235648c082551fe246246344509802a183c28447558662091414d882e8a0b34c4282955d1ab11d4691c8d4e8e873f2c302473b8a3a5052282cd3d17321cec282860d0ba634c418b90032ae632e46a38a7d1a9e24bc4de473b9a7a14146988cb91732351c2e9860d200633d46078a7d137a06fca9245059a7a14146ac4679812609f2282cd471ab614146ab85970cf2240cab483c9088e1cd4267849724d61bca39ac5970c1514166ad855d1ab6351c39a92390a091cd62ec82730bc119e691c902d1a9d193e00781b50cf6174231ad4b70a0655a2282d12b1a9d10161898af887f709549738704872f4fe485a4303802a53e428b814b0d860e0412e830311a90c9600a888728be00c216ac31512290aa612485d0853f0b1408d429d838626ea124c01521c9087627283fa834b165ca22414b897a17fa094d20b05e504762cb860281a712ec5b040b9802a423c42d8251110d02aea03819a80bb15f48ff405981c648da00ad22d0ee20052027c2b7020e41ca00ac0150faa1ec439d88fd286e013c3e387c900b249f202dc3190c2e07641a440598bb61eda02bc10d1dfd013e02e805b00b250ca00ac04f00ae48b400a88a905e623f445794370156202c40d8821125e1e0c2658816815748b402b82f3286e22bc47e8015115202ac43588e3091e02e487b84cb116902e677f88bf0bb2156c47b88da8157120c08692ab110247d44784057913e013e9168015115223f43a1875d0eea1204957873509961d5200ac8fd0029008611b8dca803f39fc73882371d250056094804f00b6016400f801500ae047487b91dd0c22008417580d30b920cf202bc129245a02e405581df003e005408e805b00b2015c17990f70cf23c0c78f8bef1e4904a60278611063248742ff4021802a0084094820e825b0aec10e832505a9034e02d805701a6388411b8e248253013c18b80150042454c2ff40d380ae387a05ec4c121d102ee2518606809f034c02780bd00ae39cc62c91fb1d29013e05d87c1017a034c36f805b00b2015c0278e39010f38dc11b8e34809f02ec3e080bd0172034c09486df015607740c3817702c61f343de805d00b6015c02780871cee39ec7248e0f242a0a7c14e806f034a01fc314863507fa10142829218810f02ec3e080bd0172034c09486df015607740bb816300ae0aa411b8e4b010e0b4c746408781e2069402b805d1d1e02f4043812d0cb640bc323864f05f23a4434086590d66052c1cb84951d3249e41248e86855302ec3e080bd01a61b7c3de8057054239a2094c751017a02ec02c805724361b7c0948237245104a602c80572449034e0108129002a084c154876d01a51f0609482a90ea2034c02c80570042211c3f2958f0f81211e8fd8751017a016c02c80571caa525c09c9495046e38da3f2d1590edb15dc17b4129810e02e405580570252079490288471cc504a68fd87e5017202ac02b8e650eda0774262831b02511db605e80570ea21ef402c82a1292e395a154c021002a1db405e805b00ae02ac05d82a9041e399a3b6c05b00ae02f405d80ab05621d4406987bd00b20a8417b876d14062234a05476d817202ac0f2947303b91d463b687510f9b034c3b882f68ea31d443e685771fad32b618a9226880b017402d80571d06101473d47cd85ee034a3e0c05900ae38cc09b8e1c817b1f346568087017a1f042bb87d4817b32b43ea93d900ba))) (q (q (ReplayFast.packedGroup 6 0x175c90f80bd05fd29c65c08b490bb6178438e868f1fde29c25c0d1dd1a462d242ed85e10e361a6438e868f037a2e0473491aa97032d245628b810c3d39a65a485db0bc21c7434781bd23ba39a445851dd837a348c5a485db0bc21c9c35f871d0d1e38dc93f8d670bbe2d242ed85e11a461c7434787270d7e47c417a91fb1cd247728fdcb490bb61784691871d0d1e1c9c35f8e37165547c65a485db0bc21c743478d230e4e1afc71b8d7c9a472d242ed85e10e3a1a3c69181bd24fe343c1be8d02971707045c551e98a2a101a30fc5db2576187c11b933ea3cf461c8f1c76300b219e28b6c57322d9477695d885d040a041c264831b035e0ddca0c921103760cd414d8e6b052a09da8e2c27d251209fa8e1c335053608dc13b82951ed5300610f8c00a37b208464a51ab92d649fc5d94da3884a2e92338c4eb1b4508263388208995f365c93f89f28ebb1d746578a30a24344843de51a98112031288ad2bd23512dc65b881bc9fdf21cc0de4d1da3564a749198d1c8f3f14547f740cd819a1e7a312c5d90c4919be013866e8013028c00440d181a244520e5c0d1039541662b9935aa0a7185c82c446788ce414a1fdc31307f50f4625e83d09f2b183c7ca4a3d80de28f270ace150b191a260458688908f541c4234ec1817e5082586c451161923f62ed8ec08cdf006c47e4009814200221cac1a30729033e067866ea22b0ff488a41cb8346072a8d7d19f27b92236990888c97030c7c5c051ab94da24dc0e28aa0a353483451c4b7196e2289a8cfd3e32656122c5d7519b80960e328c8c39d08924e828a7c5d12126119ca145129805a0e7c894476b891612443b5484fa956181a16ac1d9098a453c07a948c817312fc42782d50376023c27c84cf017105de0bb850a90ff21fc9aa935aa303179485b871d0536198c961827e941f15742b58a0ea1e3143c2e84b49969243c41b99180a3072b5c2408ad2a30315ac5955173838213f28b6c39d281214549ab887ea2c706dc3034c938bb6176464b4ac98b922b22615d2cf18553206649848119013e1ea978f86a29b3dcc228906b24d144a622993a0a24b088c63f50fd863643f2817d02f04ed447e08891e4a237260c13f50fd8ec609fc047940c98d7088c2ae8c6aa1f7175c2608f0aa1ef035c13d4e9f85e62b2a581c1b516053a7674e8e9ea1e315a42b58b1ea1cb1754ab950e196ca235c5a950db9c760baa86cc31b22f14346a25910f219f16741ef508fa36e423a865c88103b60c5c1a450c9808a01240cd50c7836e0baa85dc03110f640ea56dc56b15b5413e282904f0c0942d6812846f05d5413e14c82ea84473a3411183730f8a0dec1b4880b216a156c82750b5a16a088c746837321752c3e2b58b0ea17715746c050b584463a342ea87c50ab614541ce93d323e608a43e3485989ca12ec42c507388aa5042111c2231c1540561b79072844715a42b58e8d0baa14549e98b130baa1f142ad838106da4054405822318262c7a856c8e309994136272914c9daf131430b904c87c3450c1f08ed6a09f413c752505381f24f2a56dc55d15b52d0e0179052966b15ac2ae8b3516852c3e2ae8b0ea12f14b44705053805a414a848c0af22b5423e117829104ed41e605780c3087d382e2b48e0aa0e714541c18f02981f03cc07a8c0ea0d3504408d50658baa145c9e94ecba36e3b2a829c7c50f8d413e2ea87c50ab6145c9e98bef0ba20dec9f090b9294e105c2c6504b825e0baa817d2ad04f540ae1c190219016101a7f8c5cd1fe140563e2855b0f9b0db43e64ff1a6ea14c27f7c5190c6d3f4e0b480ee9f83414c87a4f9589c2181a7c3c9e90902275a7bec367102d12e625c85fe966b120459a4f7388a24fba7a9c9eb0aca54bc4a94347839e0d1a7a0c2bd11623d027a2c2bd1e834acc8e3927523513c962eb85d09e13175c22585d09e07175c3ba88da85c3173c170847c9e0303b413e47c9931e1f22773c4c90b961024235475b84ee1d6c13d4ee3891212144ba4edf8b9611c42ab4ed9a3aa107488e49fb825e27ea76bc4d72591015e02b927d19b13b3e11485569d3310744714e958b4616840624e8d9692177c74689029d23202c4704e8d8ab62d1c743c39d296d2d262b58b489d070c4ca1a4e7788a61cf2734d2e11099356e1ee858a9a9f0c6c227c0930996065a02bc48900ad11362268093089d12a62cc859b0189104e2cc84a908264542698c27b204a1d6a67ac20104c932e615e81b7036a303eaaa82ea973349d41754b1b8622475488e94bf238d29f62eb943882e305c424e49bd858a4e82282d0a30c09103620685050bae34c45cc872f898e40d2206ccf50e5e14143068b1b081a26f2397d12b0e5e356c94c8d4e8e5f44ac2068a7d1cd21cbc6a74b1b8bae34c4ac18b98937b32e467a8a7d137a303c1908b1a9cd3356c67a8a7d1a9e179c0e1872524961c9a72bc0af202938fe2fb860483bb02c406081dc9c7346dc2c8440d8a0a175c264840d0c224132709c14d1101368e27480c4889f132448c846b089e02aa6a3c3190992175c9924ce589d254fa055c0ab03311136264891908d6113c22683891a8e011c0554cd3a95a420a3ead083291910362828ce5081a0c542eb912b11624c743ea84491c8a0dfc08b836b049220242e847d59162141426485d71212368c08b8119057a424c2e1453991ae) (ReplayFast.packedGroup 6 0x499c9958abca677187c0278ea51cd24c6628b8b39a6462ce23bac36f1d4a145ca7c85d510124c643ba8540a6330b0c98c532b884e55bc56a52679412109c5034ebf9646109c592461fa4ce4cec2e7804f0a2e53e497f85d526560dcc1b6838110120c74555957307aa467c2f3871d0e4e1b8c35f8ebf16d2187c5c34ebf884e2dec5108ebf16b14cae9a7932aa67f17542e78517155643441ef80c329154cee99d933f268a0dcc9d15345a67e4cec9a2934f809e3a942ef82f11cd24bc455d5345974212145c8533f809e145c2ea8fe6a677013c75285df26564cce1e182f11d414cae2ef9243009d48a628b931f208e4bbc2cf922904be348a933c04f1d4a177c9334c69a36e089c63453238a8e140c462531b97321a1a848c8312122099a98ccea51cd2552a989c529016e21ea987d1b7060d4c1630b84b8a6034c4c18352ff8ab63a945a452f19d4a0f0c1558e6aa5df512c462825f01860522967c39925b2489c98750dda26a12b464a4ac784a638523d7d2cf158d02de05980a9016a02dc86e901b0f5d47de2a191f6a44f489c17551d380f201d405480b523a51ebe73387aea5cf165ca2550438dfa410c13d5079a0f244d2878c51d21e21cd296cc3990c093a3e73d82371d1d4b4654381c713954b3e1508b8ea05314742cb8c132052156289fd025227d4b1625f92c523f14b262cf859d01894b1619286011ab54b0e06c8190a583165c95795690a06156295fc2010e854af6308942ca55f165c956c295298d4a760e18425091613f294cc3010c724a0612283c9221d42de24085d9216d49362cb9569249a40d2218c4310a2149f61ea84bd28de12cc2e586011c1149ae3e385808d43070c3505269846239a453d526786ee1602932d0c32a753f467df8f9b1d7608dc8918fd0a4bf36d455681c31a494936250927aa4974da48d150b7854242da923c5972059408e21790228373031433881b8a483148c1c4523d8b22162c2cf91a2a47743441aa910ea19f433c2c852399b32120c6da5237a24e181a919d1012126149a918cffb0c0948b6007860aa453007400d859f0b3a097c1ef85908b1f16342c7852307bd489e2378606a44705740da8606a43b16742c549c9939226d27dbc28b05123eda304c3df2912182284ac249212a00c26adcc8300f209246ad8030936707144d94a73896e29ca64bc55d192d32062ec85db1901452e27292f52295486e25d914a802b055400a85d0944751ac896821c936706fc51149a7934e26cc0e28aa6a433109c5d1521789162e92539c2491e1126ce4d989a714e5396e72d81391c79155628e858d1ff215524c3c2b30e42162a25ac9871279115e0aa84bf08ae0f7425a48939d86224a90ac523212b4df48fd4fe58f0e287a690d4dd29b6537a4f7d4f504ed12be7f28d3687af0dac25d920f095e0f5c84a49a7838206fc690498793de070c4d9429d853a269a449d3cf1126261a907c02d09760f74257520d8a921632304c59d0c11481e2ce9394a40b25a45bf8bb117722efc4978a24a3f70f4c2c844e387b6138a8f8cfcf1f7a08dc7cc51dd8e421c4a8e6c3d3221d470e3e890e6a35710641d18fdf9fbe11da538c7310ab10e2e538838aa2931444286843d81ce103c21e5143836a11ea20dc5170835000e7e88f691f8e3f8479c80031df5439e28e8e769273087c49c4e779b8a39dc018462f856618bc46250a98a3a101a836ce1f046e38827f7d3a3176a121c4b64fdf8182192a7ecc02d07153b9e2128b269d3b06341d449c9884a2722734c2952a86512a691c821221d32be071941299330a5c12f4c838b1a163c03d824898a73a0490b8e729703012c1c541cd819207325b8ce7f074e39ea552c4a50ba129c61a9871283bf02bc05f81de943f3a747514a118526169226bcfd91f6a14dc7ef4143884a070408584fd2716050a205c4bf22f10f8643d902082ef0f841b8884d22864edc26b90e7081605da4edd18f0e62236a4d8c7630cf20a3caa649939dce4b924bcd0a118a521fe631848b18e91dce9688c7e8e8f01e403a91cc8c3f287c5d78b7903861d1a30dc205299512462b9887e85af145446a421b863e41b20cec0af2ab104b601d914904fd02e618f8f7702ca45c2027c0b9009e264c248848918da320c1b88c78809f02e4027812d13b6120489589ec825b176c5a4804f0bc61c7434780b9033a04b4426419d93da122c4e08371139d04b697081bc809f013c05c848f2256176c5a485e30e3a1a3c7f78aa4809f02e42478489009e44ac6c8404f8bb62d2422484c908d6013c0de40bd92f212044be40b98172264c0de80bd25aa320a05ec0b9017a0df463c40bd993202e6508896b142226c44aa8b490bb6178438d86990e3a1a3c05c89a3063e187c0de40b9942226c44aa80b912762d242ed85e10e3a1a3c05e89db287e06f205ec3130bae02f45a485db0bc21c7434785df05ea28444d88955017206f495d82050e4e1afc17f81e1238502e65a485db0bc21c6c34c871d0d4602e44d182bb063e3ddc8b5905b025a0b5c0ce821b0c3502e653881bd13b60c6c3b98b490bb6178439287030e3a1a3c42e8caf020e17549d589ed017252744f24a7186361dcc4f9836f070620cc128888c94232e045088b490bb6178438e868f16e128465c08a7101da2d242ed85e10e4e1afc38e868f037a21cc42e8a112152)) (q (ReplayFast.packedGroup 6 0x21fc1518319013217fc19f819b2366011c05783871a460d5c18242a38baa21fc19e8ea5102e0054a0c85df132a0a8c55d85170baa314c16d935c932b0af487892b290ff0054752912b0a2e4bfc2ea85df10fe12fc15182bd0ba211142f3871d0dc611745d0487f8a2e1754266887f26ba114416e8aab2a2e11da43fc2bd154a4aca40bc5df24851f9693b82e48c3f145c1c194f90b370dbc81045998c2e447476c8f9521964b22271c27f09aa0d22151c5170b024c7c97785990b36052412f859080c72c6c959401580c631e4151801529f2145c1b7838309c60c6c30f8ac7102d138e1c1836f1446452a00ac06318f2005415187e509c5115e1bd8369106500568958ea500c60a8c2ef801508ae29242ef8ba50655115e43f82a2802b12fc28b94f90baa0c540aa845715fe202400a44e396ce018e03184e31655187e1bb85172052261c4f644e38bbe0a8c4ca84e30a2e0c6c56394f91d4a175430f44e3854612fc7528e4d09c6139439a91329673175481a49ed89ca45324cac0631575178638e86e31d7d0ece38e86e316710aee15d830080c7018c15183b3009e13242ea903517550ece03185df1d4a39a41bb85812632018c1bb85df1d4a12642c0406380c6359c1518063009e175476b83b3090212244f643b380c6359c03183b325fe176c2f0871d0dc6109c6b740638766018c15187e5863617542ef8ea529f2145c563861f8c3e16043e383b72675144618d819104da0d221d9c0630546175425f83b3206a013a1d9c06325fe176c151831b0816178c28887270d7e54341d985d50bbe3a943f289952442041c61f81bb243e2e9499c4c3f897e0c6c0ca83992682054c0a7808f25921b9c9624ba5876e39324cac31b081654347b989948fcb0a8c03180231d4a39a497f85db0636102c2f1871d0d1e12fc1d985df149230fc80987e5174a4b840ca4ba5aa1a053c4cacc3f097e0c6c4ca4a498a2e175499592c0932b138c5868881049e09da3f2c341067e39aa288d3b10545018e5d585df1d4a39a4288806305e20aac9788e6b208e4c7c020806927ea348a031c5df0546018c75292ff10fe1f941418481174921fe18c85d50c2247e2288c5df0546018c97f94610a221f962ed85e10e3a1b8c90c8ba08a230c5425f845702aa2bfc3f240638a2e3a9473494f90baa131476b82f105564bc47359047263e0104031803b00d203740188d23015e14441ab85f7060a065a1d9c3b303791fb62ea8ed68767177c75283b30fda0ddc2c0887f2052187a43fc3770bbe3a94734887e8fdb177c1d982f11d4a39a42ed82a325fe265460b85e30e3a1b8c3f6848123ae2ff46cd92f1187a008c3128bea8fdb177c28b82a30baa11742228b552656008c3f64995854617549d785df05e23a9473492f110ff0aac43f43b385460ecc6a38c1687670a8c22d85d51dae0c642ed92ff1836178c240871d0dc618448fc8b3885fb044443091ed0bc10a8e1518c7905460ecc6b392ff0bb6178c38e868f05fa0a8ca1f8a8885fb06f4151c3b3054635dc17e8c7114924ac463a42fd9aee0ecc15182fd0baa31c45b3831726664c144ca8111149126566398995189d35de1518bd4943b04449c9943e85473a946bb83b706f6145ca7c82fd0baa0a8c18b934513dd0a8e2ed92ff0bc628741d9912b25fe176c2f1871d0dc61a8c7528d770ae60f0c1bd8e6905fa2d5418b933313de091460d8c1715a228cc60f8be509024944629821f05760c0415181691dd548a66af8cc125162a0a50ec71d0d1e0ecc50e8ba09aef177c752858107660bf48958d770baa49342ea84cd206935de89583b31d4a177c2c082fd093213349144b39982e2a162138c1890ff0bcca0c8e6a87670ddc1d9477581be09fa1d9d12b076621fc1d9877505fa0c5c1c189ef052a4cfc89592ff0bb6178c38e868f0bbe4d3c42e85171d4a041c2c0891916710ece89592ff0bce1c8c3688a8518ea0ecc6314a858eea0bf499f8a85056e4bfc2f3871d0d460c5c2ef838313de09142ea8d7714ea34d475282550b0232c41808147249a34b26bbd2ff0bce1c8c36883b3884a0eca542d33f056e4bfc2f3871d0d461dd417e83170bbe0e0c4f7912b150a35dc12285d51d4a09542c08cc50602051c9268d6aa67f2f54895933f26ae4bfc2ed85e30e461b44603933107654d5e8958c1aa18744ac5934775a256485c5b392ff0bb6178438e868f16aa217408393570baa177c5d590c30a2e3a949fc8919070616040a4910f0b161dd4224948aa6af44ac90b8abb17563a941c18e6900ce314a818c611069240c4a6087bca69f34d42458d76a67f306c2458c06a453175430890192451485e90b8b90a297112428b94f90baa3f9c546933e85fb177c02782fd22960bc4752837301da04b41be90e5266a3a82933c31304aa38528aec3d50d86094c018888720c645723f6d31f208e1fb28a5c04f05fa4ccc8a5804f1d4a499c1db82fd0a2e53e42ea923b268b094c3e3933b88aa4eea933c04f05fa4ccc8a59267009d4ccea7b804725694cae9998ea4a5834c7c82382c726b919ce1448672a053112c1c185d525ce165c957902904a6356c080946aa4cf3a942ef85810c3f145c96042fd809e187c17e849989ca1cd217ec04f2676187c1be8ea5055639a42ef82f10ae64bfc2cb902d24ce126417e52678bbe12642f3871d0dc6) (q (ReplayFast.packedGroup 6 0x5ec6be4509854a1ce4284417b902e177c00a8e8d149218441ab82a702f644742cb87b5295a4b22524c0152256475426792d11ae5288e76c91d5062e53bc81b91c719722204126903104fd284e24282fc9403312c30349cf856e0ae45704817802a2e9a0bdc17b256a01d41c9463fa5aa365a24cc7050ef60f7a1c9c25507f6541474184171c250e1e31f839286af0c641798344869754048f5409980ee01ec259401581320bfc1a591d30a2a00542ea8357070627b21abc2ff0a2a0d2c04c8d9b002a175440b83571b36165cab4883b22de03b424c827f218205221abc0ed263e47140238357070e27bc13b835301120ac4866822b0ab1102e18d840a902f0bfc28a834b1b3614c400a80990baa0af41899139229e011c13e827f049a016415880ad24164d7415e91c91fea0e6496c8549244d17862ea84b7089619ac80a44578a960b8220dc31523110d2e5d582ff0b2e55a430584e529110bfe20d837b06d2005404c834b05fe0c6c8e9880b0bbe0c149fe43b385ee0eca1a5c41b06ee2eac89594610836145c04c82ab06964bfc2f38457247646dc62985e088af280400a441ba2560bfc04c80150bbe273c18d841b263a0e0c2c0853108ae21ea20dc2ff139e205c8958099002a17542ef931f14260c6c2c0841b21fa4a2413e4a1386360af48c490932272515ca14808f0a0a09fc02c8398939f205c5d54995825e0b92182cc69211d0bfe17f8015060a187c8958377269d193e25d921b09ca413497285850c150bfe00a83050c3e44ac04c8bab037a360407685d905fe273c6818a890212460222bc12f05ee51e21d9c31315264622182c457002a177c1d9830501da3a94a7c851720ca280432747d5822229921d9d2ff0faa115c076801525fe145c99985e70e3a1a8c3718a011c2a0ecc4ca824524512806832851729f21754272845126ba0afc3e3898708e9265623184271daa309449947d59ace06f417e8a888c9f2b1c93544579756026400a85d50bbe3a94a7c85170136115c0f0881706960dec1b483bf05560bdc40580e90ba20b941b0813125910d862c583610c15115e28b80990bbe205c1a582ab05ee057c91d91b71cd62aea132ce8f1cd902661328d9b013110c6264861703b21ce421840998faa026422b82a50b37184428244578faa115c18c85d504fe18448ca834889cf058486d445784ca366c89580990c22447476c8a110b4a077c1a4831717550d2e1e18530860b359c24489ce854708dc1a54265802a177c13282a3060a4cd4456843d8992242408b8464860b10f402d42a3802a3b6488e82650132177c89593350546284422b82a722b60c1222bced9223a284428a86110baa46ec27392310a224052151c6110546177c00a809904ca44ac22b9334887b414c21e8c3689c711241b7941108cb0e0c1b783e088af22b422b8a1308921604298836f070650449894457857a0c448f484e284cb026400a85d508ae119418c8611223a0a4c327913d21460ab48dd871111e2099406c8a032ac6166a327c0150132115c88e91d5052611942ef864f054e4c7c457883100ea19c2457ced9256605344578aca8c9f005404c846508ae447414988f10baa475430890a3055a14540ea80d92ac6193c9e993cb032123c689588b090ff132400c81190155166e2648319067652340cd81171401119622b8099002a166c3ea8317054e0a948ad827d00f20c1498f8267223a475447882bd29550c1618b827d00f214542ea838306de265440588312402080423283048b37115c04c8611223a0a4c8514457813200542ea84570a2a21fc18c87d504ee09fc45c808f0b360d5e98f838706ae0d4c95192011f961562509c5150baa4054132851090ff005422b8515013217543ea831704ee09fc45c804710fe27b61b7880b1fcd26561288f0290ff4c7c1c3909106ae4a8a3eac0991755144615f957488e339dc01885cf073e11f2132c64504ca3fec67a81ff25d211c417544e7857a4d747a244e3857a4acc9878b99097612862248909131e427c8344457a5fe177c2c094191d75106e2c0804728190b560ec84c505aa1f5204cc01529f2145c04c836f20550c1619e82e2813344ac28b94f9002a17542ef8099060a128499a837b06d2115c405841b27f20c649e988e1158e4f2c65782ad0c22334c961441b8bbe106c99a44a1860a53e4308911d295a1282182d12b0baa0c142669035060a177c00a912b01324cd41bd83690baa53e428b880b09c6174430890d11ff2489a271d1c704ba2382182c5df002a44ac04c8ea5060a15cc99a43058a2e53e42ea85df0b020dec1b4881a813302641bd94f9002a0da44058d9b0a2e1754182861121a217448db9226894331149644457a9f2471c12e845688370dec1b485d529f2145c40d430581321754a7c851706d200541bd881a81330264a0c8ea08133411c75280150baa177c9e58099062e160418284a1067a09fc047841a8943008c18b90470a2e3a942fa84bf1c2a4c8c250833b04da144419184a5a286420a250c31704fe3a5c1a44305802a026418b85d5060a0cf413f804708370e1c89c835714250c1604c912b002a3a942ef8581208e4f2c97f85f5099a179c151833b054e456c18291c905ba53e423b84790942139c20d43058e3a1b8c2668445094a11747688a8285470c5c2714099a08e4f2c98f85170baa) (ReplayFast.packedGroup 6 0x1aac31591571dda1bf4742408384460b440418fcd050a526477a86fd1d51020e07d822305a20a340418327035606847c58f7508de08dc154898f09123e22041c21104460b4435686ab213a18ac11082851cce081c7ba86fd01063bc212dd19904460c448e382bd296a4c3c12d950b29de4acc16885f31bfe37d48b8828d06521ab484e82851bba49946fc4329844637fc17c832d05a20ca28ccd4ef20e246642ea8bc8a3330c4499291818bf253bc8c094d900c546068c094ef296a4acc0c0831102fa06142fc82bd261e4b3a8c0c311256653bc2fa91710bf20af4a85815b1fea00640168a93190945c63889254a2b70db400a514d863217543088ffca2930c548729189070220cc12e8251116142ee2ea90ba90670db4419405b80b607648a446c38a2e008c12a92670d864cca8a5c44927360dbc8d5954ea2870c44878860523aa440450880af052e0d2413d9125a32a4032880d0f10a0943f6086848304d6436e34786e321b543e6306913ca1ef04240e09424a1e3008c50050db8596170496b50cd98e2126271fce3f23113e367c68b8c9c23383470882371c1d432e106820b006104562e6811495930a64a4995570a920b6c5644285850a08dc11050c18ba242462958eb0a0e707aca4c823729cd065e0cd819701ea0042835c615075141a6aa190d29fef013402391c49f0311b438a43938c220e4c50042cd8572051c166817b07920c04122910e9eff4a9c20342cd8222051c166925b0c712a36224836f07062a327bcc2550702144c404952a9ee3185c2ea8ff689133dc4247848916613dc64a6848112a137b62379024963b11b481245a7a20243e229bcb1f207214dc2c095690b2e2c4c7c083e90b4e3dea29bd03916423dfc5a485371206165c6f64537a0722c8458e855b04462d2446892ff1d5637b47b587210a6e3de26f6cf7f1f023dc446283551d4a512c0f9804d0a2e3dfc3e28ded116a46927b8c5ad1ee1390e150895c9c6706c494646b59c8641a435a813b1c6541a6ac68e1c9d4f0a845c34e5b9cb63a9a82ac24f04f9411e06190c0927324e4493503b9d4e38f671481371c793d160cd8f45033140c6aad80bf0dbd3ace14a8eb304f13f6600c8fd8a05f47ac1ef502b8dfa1dd40345029a78e49ba810d46d21a5404e8cc81c1037e33ca7fdcb8d27022efa31dc41d0c753f9e8da827a9f1b0a8456145ab8b563e147c685af1ee93e560e184fc98b3094428842e786f60da417387c680b309f402c827e932b17541b683810a523a4228cc51913291f36a048031041a1f324cac80b132a00c2173c12f05ce31641174f7da1ee40ba7b9c4bd25253d160d6955a9e13175428b838122b93c0e2e9860d20053bae43c82290ae60e742ea92a113f61f1a082c2c102093b8e22585d7009a4c0a76ac5171c113b2e0f88eca9da32ffc0e2897e902f145c78488170706202a75fc531009a238275dc51d1ff2483274cc36d0702202a0bad05502e93a5e6ce8111155d3a3e5da811114511cee2cb873a9d1b0c5c5014e69828e30e2173c2c105cd11f609881b1261a11f2726d1eb07c938ee1bc8f7c9c27132457f434786320d1a6cdd10b0711360615e8d6f062610dc2824d778a4618da4f7c20113dd35be15e88bc9acf559c90085569a4717248014d038b9e2382680c2530cf10f4e1e9803098eb132c18a8d01256e31d2680c15524f90b5625f906b05a933d618c8a02995f4a548414c798996474418c8611206a172464b8093230e523407a8c790691325e3088319262210dc8ea8e990c0931e63038605036a0a4c3c1908309560fda332cc7108510e4e1c9866498eb0f549cf40bd817a12242478c268a13142402d4c71805e4962612cc25106531a610880b6987f52f414a8c1281230c4c12a92b5012230de289888c984b097444645558b2e1552607c5d70e5d2e9628e8597297a0e74a5d4a27944e0bf45d943fb87aa0fea5ccc02d02b5193e00a8d7d002a30745cc8a87225635cc05b8d012562358c3278d6d183a2a1c5d39333198e1e4c4e54b99816e00545cc855b009e177c81e85690a3a165c9a8840c9733005405b8d01150e44ac6b98c77009e070c8b8831f198e4ccc5d34b619ac62cae96a89ca915f0b0c4574aa58c1e2a9258dc0ed06392a967ca92c90c092a4e28e88da9513133c39a435f8e4a122c1af4a838446325a53ecee327492926938912491e3174c81d48af8a4a552a40bc44b241d1ed60ff87428d1300b483945118a421442289c52323f5113605490ca878f0c6c22643038baa0c0a138c51704e10c96265868886470b1460742d581320c920bdc1110a25039e15f8b60816f05ec05b80151d1a292407382d5054e447414985df115e0c648ea85970ce2009c03a91c485ab44742cb829306320ab438888f103aa03646a3956305aa1ed40cd8a6303220c8c2fc82c10206555c17540e7a23a02dc1498ed9002a3a34524831901ce0f1c45481cf0f7a47621e3c2a7223a0a4c8ea95030ce1039e0bd80b7223a177c00a857b052618447468a4923aa0c64156871103aa039c06c80df2ac60f1c40b8a7d0f69205e0cd8191064617e471d800f022b045417547b5a50a466a1e3d1d506320af498782eb1a8e11cc1e38384816f005488e80b70b2e35f205bc0151d1a29243088c45223a0ea40e785df0af61ed400b80b68f6b4b246be417b802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2ea935d21a203862d2911c800f0ddc06e803f203602a41b493cb0f8e07cc0fa8373077221ec5f780b1015a02bc86a86fd0f0e21e48ff85d505ee4d7486885a52256001c531817b13b227ac79440dd8baa0ee4296933a81ab009401589fa800f001c29a84d681a31d1c405409f883a0312042c29d1259001e0039540807b001caa08e78806b232433240079796027c7d888a71ed603847d684f307fe0eb4063842b0db618ac04280351e3e229c7b58007015a058c0b383cc806b03847d6809f1f62229c7b584f307fe0eb4063803502d618cc0404007813e001c2e7849501a200f47a784b10bfa12f406a8ee902ce05a47b58f1f01ba038c09c80491cd609fc55d4139800e1254068803d1e9e035477481691e3e03dc04f876921fd035604f8007092a00f43b48f4f01a2058c06b8f6b02ca3c7c07b8122807b2f2c00380d102c6040405681591cf203747b5816b1e3e00f414f40d194ee3e9c04f8fb101c23eb406881cb065e3122068c09f1f62068c0708fad09e60ffc211409f81c23eb404f840107fa3ed47d495511f6639e407089f71f59027e53b8fa7037639e406f804106863ebc73c80df1f3e0cbc14381a1155e3ba40368007075a03847d680ad015213d404f813b02723c7c79e84730c963ea44058055069e0e1a04fc06d0e9a0732003ce79000e3ea406f8f9f072a03847d680b11be60d4c1dc8f810a15001e0708fad07fa03747b58faf072a0eb406886dd0db61b1c36b862b000e035477480dd1ed6027c78f80c7015a02040cf816302ce12541e6d41f1e9d067e06380ad013e02041e6819e872b03847d68fb109de0e52285c5b71f6513be2778fae872b3ec42858fa9155e3ba453b806d00aa03847d683ff075a031c60483950db1142e2858c09981231267cf80df1cf130261438fa68a17142c5e5cee9155f035473c450b8a1629de7b588a781ba39e2285cfb1034601b40708fad07fe0eb4063900f03760eb40708e790772142c45343ad81c23eb47d783a7075a39e47d48fb301be55447cf85af1f69067e78f819f1f5527de06f85b71f3d067e0b181671e9e03d40cf40e181c239e248dca7b26a924566f385fe910f174c30691ee902f17547fe47d198f240d48e881d5039e17149648e088f2724543d88c948ebb494c99a46df83320914943444f8572179c45f926d0dbe1c9a180d0a50d1a426c15c831b0cf21d8c122829b060249740a281bb089d04fe18f813e88b30dd4018415382a61164a37475598ea22c2355d4090aee4c7a26cce3303c912a6047827e863b081497f430386060db4784831c88831d744db8a770212302221cca0715a604244a6419d90160b8a0aac19d230e0c6c22780f502aa19e41be90b282ab06748c3831b089e03d403b815506da432a0aac19d230e0c6c22780f500ee4eb43b1815507020db40188251087105563b1828f06360674227918701ea11049d685d502aa4374aa64439a17e420a0cec19d087211042ea851721e911061b6838129f2432c680803088730db418d84cb012606640ce94f90baa145c220810320c506769d893ad0126132c18d91c1278e10e41b683e7070212a4a0487cd110e054c9f781992ab6079407b819d105d12a69d6852f23c510e664a80e5087111069d690cb23c510e664a837308811016a15868d20be426c31c928122cd05ee5e5817b19d2246c2548d8286670554202417b97960ccc0bd8d270872327418f8c49027e360a199c17b1a4e10e464e831f18922abc26c8db703861a8419981470d6e36bc34790a5020e246474b44d9955e05ec6938439193a0c7c62487931eee05140a38daf09b21da43558d9c887310e46df46df840a1afc71346ad8bea0c6c04494e1268104fe09f8107214a1a34347909b0d6e1d54886413f8996024c18d9187033206ec09f4439887218142f98bcb0dce246c6dd8d830a2e0e043218e9088732f2c48d859d0b3e1ab43e8831b0dbe36ec6c18e890b0e094c2ea8381099655cc64a836d06e63a64018926f087217423e8cc49155e1e4c8b381471b5e2f2c17c891b1b76360c1e88f088f2731243528691214a360c74b837d1b751ab62cf817b1a4e312412286ad0dbe2abc8958db70386429c6c18145028e551c6d746ad848a167c17d86ad0dbf2f2c18d817b123636ec6c18517239a19e441785d50702132c40590cb0ba21b7c21c46ad82f6349c62482f912362abc8958db703864bb46ce86ad1b5e205c6dd46ad989205ec693879313ed1aaea15868d213650f40a28147276e36ba0bdcd8302f633a45e5891b095336ec7bc8dbe885b18445004329885a0dd48de417b86522abc5e58dbb0baa0c5c3088c491b7e360c28b814b2ae619546d78db71b3a051c166817b22ce08141228e14865336ec8a68d8282eb042443981c102e90c9e3e884a885ff11d423d845503250a362a4829923610a1669c8c0b022229e212dc01b2921088672e8e61074e398a103cb711d0106ce04188b083573a3c5b14083a3320c448e3825d296a460404185d50a2e17fc2ea8311057a4c3ca8592b3190a3b8417585d1067e06cc85d935d1fea43241c082fe810746641118311296a4604a7790710af608440418df12649020ea5a8311057a4c3c17592b323024664a779071296a15ec12d9535062217fc11182bd261e542c17c832d05a23b8419e833f01063ee47d28f6d22aa) (ReplayFast.packedGroup 6 0x36023a2c8270a2a088c2ea85df0bce4f4c3a2801521960da43b58c0c8e8b0dcc3a740bd862e178c38e86e30baa18440a98c1b0caa45340a580b9017a28e4a8a8c308dbf0c643088c45069206c474a43d187a2457236ec145232d1b6ea808ec48db318148ea859709ca3d0236bc50f29d51b2e1c386c28d731214213469d9c8624fa31fc25d0a2116ce1b687cc85db16cc43780b919ba32dc1768ce327d215a45f582fd0d72297a176cb7d19ba3ffc1768ca917d6337c57e8cdd10ea267c14f863e85db2bf436582ed19ba0a844cf82430cfe1aec3a8869d14bd1b2e65b856d15f90bb61768cdd0d732df434ec1551989199630691f885db2fac43780b9196e0bb4243899e85db297c102866519c60bb466e8cb7215e337c2b38afc85db21bc05c8a5f02221a7417694191c5d0bb61028a5f0cca338c66e886f0172044434e8afd16fa331479485e901da45e425e8cd70e921bac35f8697287e3154176899f19524a5c90f469d90de337467085d50a2e251a332c86f017233749f492ff05fa2faa30dc61b096118fe62a821f0a6618fc1798ce124d200f231fd3c126e632dc40f80b9021a121c8f2456f930e081a28ccb7316c62ed450e8a2889af05e489044d1a5921db2258c37d0029054e219897712fe17540a984c709a1054e2588153225618f20a9c4d702a625dc26b837312ea10cc2ea8611130a4c2c392870312b240d4261897d084a15bc27b44d78866135c4bb85191ee6256228cc43312ee453449284d70a3225c44bd81470c22488c3a289591d1a25044c0843305da25bc810821f1ea9146621985d50c224e148a1895889af261425889751302176421985d509ae25f434f84cf23a9135e21989770986134681a8958886714644c2897712fe12c44ba84d726161c9c35f897309a210cc4a0451992fe4dcc4b9897712ea25fc4ac8f0312822494150837d0a3243944be863d283918ce177902105cd16c630692dd057a489a29ac611222d146607689588a17130c8bb44f3a7f2437a277c3691169135e1be8a7c89a305544ac44b186e625da219d21f22564452215cf0d0f19108e0268530880b0af498d4401828e1012186c5ff0b920c1a0edc5fb0b920c320e9c1db03a64af426f80c487ff0e74a2e919087fb042c0848bd6879f1bcc3529298879b177c0e48014878352b447143ad86e600521cac5d51e150e1e28b870504160834a7d83dd00610cc62ea81550eaa3b5c656804e82ff010c07a817f02350b9e10f803c82a73ffc4bf40e3855a2d7460e81bd18520cc40718d6f07f62f7483d8c3281c70ab461481bd183a25fc071810702a630cc83e85d9188652d41568c29183a06f407181531866111c19881070f4644ac61d8ed109fa16c49414153823e054c9e540e3855a2fb460e81bd01c60b9a1abd55d18650b9e51d918b12fe557461984d105cd038e1568c1d066220ac0de8b5d09960c6c0499187033206ec0d680e306ae2ffc3e88eb101550d5e5f6928f17ba088c2f387250e4e1c0c35f83350b6a13f4173d12b1875038e049831b0ec619e482a80e30f821e4c96483cf0c06408c30881e4855b2d841ab8387055a0b9c1988d6f0122081446b899125aa31fa1c3c63f13e50ab61988387020e0ab48c54387a48a292445f42ad96c20d5c049831b09960ae41988199028a0ab410282c911ae419c34b82450e4e179c5a494bd15050ab68c381bb09960c6c3ee834f0ec61a8c14d86b7066a22a4156435792d24b545d8434f89960c6c04986df0cf10cc68958f8685cf268496a8cd0855b2ffc68592d5135d073603c807b0b21072e261913a8173309c05c81cd199e072c684860d13aa174c5d78b3105423f5454790031ac107365d781cd057a22f46c841cb8396073214fc2ed1d1907366c681cd184d0a7697d902a839b364405c81cd0c2a45fc6b080b9039a31f414e933724d22754ac08381151e047c03381091c410a7605c81cd0c2a282a0e6cc7d166234241508d8d039a309c05c9107056e081419890af0d72363c99b869d2ac107365d780b9063e333c30681cc850f083485d41cda1e236420e5c0b905da234c7468bae8173364c0e58c7d0bb62ebc6138d8d0baa07346678d6102aa2a3c14394cb245e178c102871d0d4602e46848317206a12f46c3814722ce091413e83ef0d950a1e1b992cc839b309c0e58c7d1b262ebc0e6820529962cc45a48565034a363a0e6cbaf0d8636420e5cd91184e364c11181cb199e07342cb8d8f0bb235842f1871d0d1e428410281c91b1907360e58ccf184e36346b088c50792512c12285170baa2ebc46981551daa190c1c08a8f1b0e202c0a385d122ce111483041cb9ade2eba0d1cb1909062c520cecbc9034606720d4c4330351068e4b4848f033f44ac5df419d9f1a0aac17b8fc882d7130c262864e82b3184489782ac827328441ab40e181c204e40ac801b005e06720acc0e110f20b9c09cc0070271038600380e102731f1475140e18baa038428a80dd03e212449e987c681c3037475591b1016a07c417340dd86e6005475291ff1b09001e8ff800706e6005406e807900ea3c0440240dd81ba0f040038ea523fe550405780b105e60bdc77580e081bb0374003837b0a62482453d8519046103760038373002a47fcaa080df1f1e2cb2003c0dd007e406c054887b016202bc3c3887906e60da43e381f503e6)) (q (ReplayFast.packedGroup 6 0x42945ba81a31721067e47f8ec70aee246c83888d30ab625a45d88b6d043e14fc34686950dd2067c2df82d8833f4b5c241819e8a7f41c42bb88d316da49fc5d842d9856e177434c87090c320b6429f8445024e4122491c6150e5217aa48dcec70aee246c83891b9063224842628d7c92434c8409e44c58c2a52b488e93850989246e30a85d3200518de079863721e923feac088fe922f0564057850491ff185429990710632229c60e912b017a14cc9b98817229610ec31e93311f76087c5ea48f1876e4e82469c449273622fe1db8680914f41c481048939d6242ca43acf050eb121be85282ec8353130c0d441378b0e1692043c82b244a04dc043482ba0da38923a9ce471c9608dc72447199f263e8411c91f08d070a4c86946818892553a32dd45d00610d767a3835c8b4f39142d346598cb2248c4ae81c312cd19664d98b8b1431077675b89171e5d06b685082ec82f306b40bc81dc8c8f55ecab193fc83db0b4403b807900ea3da47e38efb1fc207b47e98f3883db3f743238f4305ba01e47e382df1f6e01dc9b88025004e0b440f690b3080e14b48ac41ed9f7e3e6c7e8868303d9191e03c8fc700ee3da401282d10e3203c432386810cb2196c79c8fe126e2446414581ed02c643ac7cd465b85a201dc7b480751df601e40b493710cb51d2e4d1831d23fe0c7430689a10ae2145c2bb89990a5e0e041b681130e9655744ce474b863a174c3a5849512b603b499d8ac70061081e0898206863b0c744d046338446178a166c5db05990c764cc89a502a60c74494895b01da439417692b106fa266a18ec15512b50b36348871f25760c742f1408582a602144e189c10ea610344da895f1ef2265c0aa892d13820df44db92b1080226ec47f89b8810b02140a985d3138210344af9293062e1b2c4cb8633040a26d4ab9914d1ee6131c4dd892d13720b344db4633810a27044af9293062e1d4c319827f20aa0a9c413c671251918ce1fa89b4810b02142068fff137e0b443198398810b257c4c481530ba627043068d6f132e209c4da840d22f255cc0aa84bd0caa021449689b92a4a26da413c9c11ade265c206860d02a61d4c18d892d136a0df418189b7080226e240fc3170ca91f7628b88f10c5d1f462468487017110e621c810b021a27f234ecec31cd60e622f6c9090bea17b21ccc39912a513162cf88e28913131486c4399873217544a5893f01da55ca1ccc489129a0e644a89373031211fc8ff85710d3a24844aa893f2af6253c0a9951b0f4e10044a1874912891a764a58155127d0e661cc848986fa252a1ccc94b12ae12244a6895102a64ac4490914d02aa0bdc155869d1f91016602c83988f4f1e9c42e46cb8c2243c226bd4f90d9506b60d684d6866331d419840d5803203523e6d54312351f0e7558eb2889714746bb43d788960f5a226c61708991f065a18c708a43148476743438686224a3d1cb030f1d138e1bb84e28f270cdc980478d8b9e489a096c3c30259182630483e48f0f145c9204143891a050a16bc5d505ad1db698c8c128dd70b6c98746ddaa5e48e21ebc02d07ad194e1d28fee889b02b4226443d81063d0218fc111088e4d349b141a3862a205c2064189929244ac58c81a3160a062429b8acf00fa1f0c306840d21fa10f458a41a3831241c429b418983122ae202dc615098a016a0c4c53703122c144a48615159e01f42e9840d225655ec9c290f91ffe068c58b8b150ca6450c57a418995ca062403e85370ba60c7c3068af523de2c4a0c4c9490eda2c6429b8acf00fa174c3e181890dba2c54264844908d6046408b9071020e2c148c682b505720aa457a88b113261d2236ec189159e1db458c807d021a1bac58b84bf09ca1b72375cacf0a6e4d6437590710d7e41bc58246dd959e1b7403e41898a6e062494646dda28245a436e8af4831350643c3853700fa174c74d8e5b20760bbc19f833903111e1e3b68acf00fa11bc239954f27362c540d18f2a80fb281429b876d16321e1c567907100fa2b923c3c76d160a25245898b19081a14dc306837d162a43f4567476d8a6e1da626d928c80fb25240ba807d0a6e10343e18ab9163e2c4c1c9837d2af62bd458a8401162d1d561aa88b48e9f24242fa85ea8a6f14dc589472f834a42e49734537881a2c8429b8acf15720c5c2ea8155140a3dc458c92b10e5e2c5229bc5371632103487280ed157114de2768b19160a25240e2874f03c20bdc29b474f881a055455c474d9aa635049588a7e8e8b2e7c0aa8d368d733ac40ad429f942602e205ecad7053e1ae461e80bd18762f6c0de821f24d20bcc01e46b9837a52d435c40bd988206f435c80bd296a30f205ec2230d722d6c2ec80bd18750a7e35c81bd16b60c5c60d94c30172560451c8f73186218549498827053e2f6c61d8fff21e20dcc56b8c3d24d20bb49118c0d0ac2087c0a38aa31eae0f3c372852f0a2e261c1f8812d16e2109a35ccc1b187606f45fe86b9187a2d6c56b82a102aa28e4a5e95691a7a06947ff8245079230c41768c41028e3e441be8bdb017241743a246b98e9a1d3c61d8c1b0eaa0df46208b5b02aa175460688270172475c802871d0dc606f428b838107a21ae4618475596b630ec60d815514721d3c176874d17fa55ec618837d0172054c31e942e8e9f30ec60d8b5b104e3de40de474d98760dcc60d47498c1a) (ReplayFast.packedGroup 6 0x20ac3888e29026600ac00c80eb27ee388471181ef1c36092c9758854812b46e48388033021e04f430a80ed06920a9c152882680c300cc838805b023e004c30a809722fe248c35a819f00c21f0c4f88991043e3882030c11f0c2a45fc2e9806118e2011413a83f507190186076907102ca0a9c3be9292806746e402d811f0026025c30a85eb20e20cec01983bd21aa0bfc0d881fe8067016c04b801320e246e430a917f023e0cec019821102d100ce02d810f20e246e404b861522fe004c08f833b027651540308095067205947558e1b05b2085c9498641006638847128e19043e032c38042d9a372174c06b8709251905964158fe904ed01860c980610275025671991b90676047c30a917f20e2025417f8165042207fe26d81fe858b51b47f4858c83ff52cc0ef82331055059604a847908a205920b4d0211055059683891b905fe0ce419d861522fe174c8198501102e133406b83750c8209fa04ac5d320e246e430a85eb22fe047c19d8339077a0e6c09d80950422059410982c7008a05a489f85d104f6079e2c3911c82d311b494641658ba62c7494640958ba620ac7f48231046654b400d80af03be025430987c3175104ee0158eb1046220aa087c05b012e41c418886150bd6174c8ea80cd2af6434c3d1810f21c50496896957708f5043e2e782c511e103360768615140255ec76085048027185404b917f00b6462c8dc9071012e18542f583b7077e0f0c02d917f021e041c1d285d308b611241b8890906f24bdc9d084790bfa545c075912d28a203340928013067613543a9827f1c2205a45124013802653cc72a87530276059449b40138072041c42a8a3d03ce0b6402a944d06a207fc36280131cfd0b6672e865d1cf507fe02a944d06a220fc3628e0f002707ac00941e79cfa197472f41258072314c19d94f303ce385c7578eb5107e3ada066c05b1ce6177c7368e711cde391ca2686c50d9218ac37680cd0926383409d84d51ca5043e758918b089223c204bc05b0c2a17ac2628925012d026ea6483fd149604345154097821e026c076809701b21df409241cb81fa0b6204bc1ff021e026c30a80ed20e20d2407680d70326407c00c81cb012d07fe083853f13b241c408786fd114e021c0a9898d043e11048c5879f130615bc855409b821e041ca918e450135043e08785bd021e46e4325833720e244b40ff830b0612173c07e93a10c5e469a0ffc64b20e2043c30a85eb0bba15f430a85eb20e2174c388813308aa14a42e8410fa372192c19b88a70c2a41c4780810f03fe196c30c8019246d196e30a9071005648da30cd1b90c2a17ac2be9071066e24842e988310a2e261c9e6933b006107fe89682510612173c07e93a10c323a2a087c6150bd615f41529101237214fc78082a5054e41c419b89210fba196c0ff810f2155196e8dc86150bd615f43cf9071066e24842e98831130e4f3432d47dd8c2a17ac2be90710036006441882c70fba19c423d464b94aa192c2de465d827624e2325c6150bd641c4325865d0326445a32ed0710c2a17ac3258311225a03f4184464b820e177491b952305b31154016801905b117762e780fd2a0217749d045bdaa4614fe22484790b7a11da262d0712042131204aca6b0129131630a85eb00b641c42e984c50a7e23fc32593a108f203f432e464b8c2a17ac2e9864a91ff23fc83884a9283220ac8dc83370c2a17ac06c857d122f1df48bc48ff8c2a17ac2be9071237212a4a0c891b11fe0cec19b86150ba6245c152827d125a52b4494492d8056517407e933b225a145caac4917a0e246e4254941912360cec30a85d30e2224a499d8517122d24a69d0813308a23fd435a885512712496297857c923741c42549419105623fe30a85eb0a5e234e30a890a902f46e483885d305fe1c2619c900c8cbb43049d0464b8b9e112429791108c6f427c08f83a3083211247ef462f815a02c432e81328c33006400e85dda7ae04ca1cac4c3072914fe30a8112898b016c2e984c506a614fc31b93828a7f506471044c5a83241c471084a98d02047a16ccf250a52366a0c6c7d11aa2120c69f405b80b656040c6420798a604ec41541dd81fa3712043c08718a5067e35a8968831b185483f85eb0ae235641c2405b80b656048958d75033e41c430a85eb0afa452c8959581087606344e68d6509060434699842503b9067e30a917f2b0235ea0c6c615063206340cf917f1885067e2f5857d102e307a0c6c6152b0217ac2b88c1c80b7067c47f818d00b5068e18c93c8831b46e418c818d067644dc262818d054a18542998504831b14cc30a85eb0afa0554838914b0d560c642e988b90346063428b80230ba25404163862f01fa51720d1c45308aa432c2548030831b14cc30a85eb0afa4364838914b02aa1aac1188319053a51cc0d185d3040e11dc0c681cf20d50636325813301fa1744295827f18a620ac0c6813b1ca9081e29986150bd615f486c815520e2452c35585d309d2450c3a18e9d293d068e21d81a3043e262a0d1c0850a66081a02dc5330c2a17ac2be831900b6205c4b0405b834614cc02d90710c2a17ac2be914b0632205c5d0405b8c2a17ac2be8319090e043440b805b0876368c0ee41a3a0e214cc30a85eb0afa452c2ad808517262d9410f81a30d1a1a5416c86e90b7e1fb45cb848325ad068e042810d0c2a))) (q (q (ReplayFast.packedGroup 6 0x784203851708f2112c1dc86b5139505a620385170a4a498c0d18449273603b42eb91db03ce05a40d441e7a1521a2483881a3109a42a420380ed0892175c8ed82a906fe145c292857f11a2092c0f3875a849702dca8c84af08763ae210ec4af1f0907fe018931d023507be05e8433222a070451741a38346101c28b80ed0892175c01a91db00960aa20e5cd4d010a305465f8d5521ee2a020d4c3790551068e08b81148343082433a40f581da11242eb940111ba095407a817f08523c020cbd4a91e2d05a608a810508aa04bc23b90d7190a558c3c7411588aa04bc23b84db02d2006401581150f42047a08ac11502d204bca2e83b7023e0dc4327819723fe064a0cbc12f28ba0b0401582eb2806447208ac169025e51741db83b508aa435c08f85d7025e517422a8115058200ac17594032926077c2d5411588aa04bc08a93d28327269c25a4169805a05a45c094750bae04bca2e84c709421154160932682d3175409782c1023e0df43cf914e82cb175474c909682773f0c13d412586e6230c054410fa1a22eaa07fcbb325aa25aa075c963017903862fa85f729ad037676c91d50c22175418b888104f60d2406b9124819b0dec1b4880b0baa0e742b985150a4239da054c37b06d2202c9b983730baa02a440d88e1019a43440f98253002a2eb2066c5d501520dec1b4880b11c24dcc1b980cd041600546c240cd86e62eaa054c52d0199001e99a80a9000e033629480dc800f4cd4054837b06d2202c2ea881b266a0dcc2ea85d106d2001c06682f727fa1f9430385f7060a518a066c611223a3b64304878d053238e42d240a986f60da440585d50a5e14b475f85d103e2038417b86110f19001e2ea839d0ae60dcc06a836906f6148400390270f8e4d4c054843e81974cd41ce80cb0c224af487180cd11c6049202fc4eb266a494c1ce82bd00be50cc17290d728ba08ac1149555061e0bdc1308c971fe9017e15e84e909d64cd402f93fd057a4cd49298611257a438c06688e324e9017e15e846f09d6494c097830f09d208ac114955505be19145f8927515960ca402f89db024237ea02fc0890452007402f80eb0c0a17cc2fa87e50a8a4d4c9b3804b268103ae8e4854926a6547c83c9564819b4cd41ce80cd2ac610f2066c8b1024a415a065c5cf137903266de8d8502aa2f3204fc2f31405025e8ea911d0b3e19c204ac1cf075102066f285fe80c306c404f405b977e25a40e08a248067047c37e872d032d004e2468096800b00141cc861520e217ac009803300b601847228439010215dc0c48095140e2ba442e86950e0644ac05c87d1012f10948b940958c2a17ac0408577031215c41cc805b20e201847228439090e025404b84c3097a121c06587a723ea2b8406680c881972bac59d885d084a1a54381917281932afc3d38ab4812f0e640c4848720e24ae44e7911e812b27fc3d3957b1411020602d90710c2a17ac0308e451666020402d907111a60e6457782b7035255ec5a08767167902061cc805b20e218542f580611c8a10e483f81890102121c57787a7167a3dcc56140818c2a016c83885eb00c2391459940618ba6047c254837106fe0184043405b9652430c27686150bd60e6483885770ae2062421d848d084a0204043811300b5021e31b84a881030e6408f84391e5d00ce00280332b02068c5934033800a00ccac086150bd615dc59440338c2a17ac002907100665604040857122962c8a040c6151ab22c8a019c005002656048388ae707320c6430a85d323f24ddc5924013800a2b4400295810c2a17ac00986150bd641c404084a9006618da040c18912460e640408ad30872121c71640819c8a2b4202dc4492742072c23c40338ae22b62009c57715b1001602d8013000a054c83886150bd615c42ba85d3081a28eca0c8033023e1a04386854b0a86020424680bd2936523a040d1b9023e054c2e98c5321ea0cec08d8e632936070405e40338c2a17ac2ba85712832054c2068033010238b2019c48d090e02f44268c28800b004c30a85eb0aea016ca0c86150bd6174c00291f7010e00cc025948e806718542f5844908f2152c2b88575237239142d380331395021e00280810c2a17ac2b88575081a46e4838811f010e1ad47168e19067638f4243922518fe0b4c71085490b5238c2043c6150bd600142b8907113ae264449b8a1d088e08744f04005a25641c48dc86150bd60204043811f012a15c42ba85d3012e0cec0c981df08aa3ac4002882a812f032404b8fd9224d025e08f912d081a46b423a809708aa04cc32b82211e6e13c427a8f308193047c896840d0a8611cc0ee91ad0266195c04b8f370fa211fc4eb409793d202e46488da10fa21e9a04ac5710aea0e12043c6150bd615c42ba903f098e41c430a9475246d020630a85eb0ae215d483891b92252041c8c58e4508921ca41c49475274201342a589cb246e00ca030c543291d014e28e91291c8a42a4263898f04b643d440482c680671ad419d80868027025c02d861520e217ac0098033117e0dc4224861522fe17ac8dc90710ba624241db83c306f25144092847925ee4e840db9517004a3ac409d833b29e621547148217147a387c01b8a2511020fe470e81a101920204710862900a6520a019c6150bd61ca48388061225a00cc087805b023e004c04b861522fe174c07f80950422) (ReplayFast.packedGroup 6 0x73490887810e9624ac7c88926813f0dfc0f181950052016400d8019058e175c22485d10a2e034c6bf4035832a03b401a81e30052027a01ac017006901660ca80590c22351c5004059832a09540768059012203d6289804d111901660ca825501da0c2c0ca8201208a01642e681f7093101661008151032a03b489584c9262e44f422485d71d8a0aa407a808f009a0162100c5d7089206549999025040212eca3587c9209908060ca8255004a03b42248a010bea11ac183923b25c617340fbc3550e090796698827683c740e4002802905dd0656014803b000a1f2a01dc03b0052013c07686110caa230c01480ed0076027c02740d3809a193a01dc0c92256009407681950c22195421d802901da06543088655004a0794069803b0032334c895804b05e612bc7af8f271562078c4fc41e5832a00a474f403b80520bcc01d4179911a2e64185403b81da065430886552256009422485d715964afc069922303ca12bc21d834d29e63d7c0bc803b1de5079607694ad218a3df20f1c109039506560ca912b0326078401482f5004a0dfc0bc41cb9cd22fca0cad12b005200940c981e105ea019c72c4179887612bc7bd40258052175c1b8837706f205e48c883ff0056009407e90e71af9061e366827e82f305e41bb8371005211246bf8c1d207a31dc4e5812b020e04249cd8a8682f300a42248005233a17d4484954f076e17ba0bbc027004a07fa0b4c02f008100d601394f90069010629280408087084c0fb804184a6068a014c029009a11242eb8167220a00a60b380610c9201040bb80290892175c02195572239010e0bb8169008214cc0b380d10052010c42684490bae51a40bc837f01da476c825873c82f302dc1c480470876240c257824b1f7a3e647e790731df101060b481770052010c42680d10892175c0bc84c70992463c0f0864f14b6064c02082f71cb105e6224804308d505de0bb84490086442a0bbc167005201842eb9233080d010e0b3802900c203b422485d702ee05e400d801d008647149728527264e061a0bcc17702f1061e0bb88a282f303b48ed8029089211e423b8353083211242eb840713b6102408a417781da476c0b380290892175c097804b21260e2401882010cf2046a0b4c1670b0603460688167805203b42248407239214b48ed84e281a303b406885d7027718342ff411b822a046a068c02900c203b422485d70bea131c26484bb08d217ac2039093027619ac83f80d11fee366a09dc527227e006c4f740d18a8a1012059d36507c6105c059403b82ce2ac2014c2c1057e03440148075006211941b58367007644ac09d907118e202dc21d8583095e240c75c413b81a20afc160802900ea00c41a98449027611e416e90388277034415f82c1005201d4018846522560d9c1a9803b06d60bdc21d8583143e1032014c0d100520b0415e8061089204ec26e884d02ee45ec08d413b81a20afc16081690062018415e813b01da31c48e2416982760afc06880ed006904ee01482c1057e0af403080ed08ca0ddc8e287c5096e14bc0f6874720e2544c45688f50ef2241c442883721ee1eaa068c2bf057a01840684029857e0af4030802901a303b47fb4029a25600a2059c2bf058200c41cf851f08ae29c2014c02901a244f40f0402980523a3405980d106760afc15e806101da11242eb913d0eb6077caa640b380520b04232402981a203b40598029227a431445c40358426476a014c0b5016600a407680d10caa0b0442684c122f24b8c01a8431023500d616084490bae00d48e940d181da112409d86170a0e11d41a980d0827703b409d880b11720d040ca413b8bae17d481a82bf005205a416082bd0b9a018407685d703c205e40e58187027602fc09881b11f860ba42388fe6839717d40f08169057a0184076844906d60d4c110847d09a604ee0f2955b015e04ea0bcc5f5057e078415e806101da11242eb817882d30b0415f80ed067e06540b4803082f347144d88add02f20d4c1104195a63a078a0b4c2bf00520cfc2fa81e11c760b041b5846506b101860b482bf0582065441081690b9a0afc1608061032a03b422485d70b16164403c803108d20d4c2ff860108e906a603d83d2832b012c030c919032a05a415e8061015617341c1837f0a06162c02695510c9e1d3c6bf419580c2013403080470329068e867858c832b01841bf8169057a02ac3278919043a2134076905504fe005c15e844906f201040e5847508f204c416e8783246902ae00b80ed227a023c43f804d0d5a41545864061909a05a416082bf057a173407684490346187c8ed803106d60d9c41083530b16164412781cd043a06a4264913d0d5a20b4055826d03ce065411081cf00c20cfc193889f05c239ac468857903123b9c7ed4221a6864ed498a41e785820af476693b5210506a60b482bf058203b40d191db00620d4c10e85cd1042162c1b3836b109a0af432783d7035207840e5819303cd087622493e50bd906a60b482bf058203b40d191db00620dac30f90710351079e0f381cd0441079e208911a839b00ec3ba80648353193c6bf41a382d217340e68169057e0b04232821282d305a40d1884d080e148c28b8525215203b4224939b221624242fa81a9025e498c8ed864f00620de40f085170876242c0c98ec911a208720d4c1a30892442c426939b02d2)) (q (ReplayFast.packedGroup 6 0x5fe03780730c72010446f417d8c220c5c035890d1052422443b839304aa2804a828185061905d635190890d1e198c024806f00da20e43c592bb22ea0814258886c82e721a41be886c82e301bc024871d0de21a8c331807300da1fec3ed8171002a12c43eb87ef211245d431c87df0efe0cc43f941718e3a1a3c10292bb0fad05b6a5a83cc82af207431c8822821304240604119837a422443e41098e3a042408c87d70e3a06f402482230de201ac03780730c2247542cc84cf017a054c24d81c71046102c3c241198e3a042435190890231048e0aa886882330124111871d0de2177c035806f00e6046443e861123aa133c3ef859905da0c7424d81c710e2102c3c541198baa01ac18882bd238e4acc0418611223a475421b90a30a2a200464b86d682131a8c414908910ee020c48640c18fc6042438e86a3018207746b7889c8213012406082230bce44ac01488970902223a060c8110fc620f4024804f00d6226416686a503ba3de444540498092046406087e2809303043eb8049018201bc036873f037e04240b686670d7a487c3d64049818201243bf40c18182078c895815700920464037807300da048c41188110f0a02f440e8447038605c2091d12b018218340ab8049023201bc039817303c2047c09188cf0172223c3af9165038604243308f0720be4ea2091c12311ce225487e8764824701bc039806d024505ce895815700921e643ce8795039a1cda0abd57b018104ee43484d711810306401891d018204ec330909b02ea220c1fd88ca8277030408c88a100921ea48b2815f1209030602487a902322284037806d11e603048b2890502e6041c09d884d11c904ee02487a900de01b40fb80c180de01cc330905f0c72055c40140498092200c41a813b11e605f437b86a90182422444140c18092030443188031ade03220bec06f00e618e40abc04111c904ee02480c110c604ec65688828277046402488a1106a200c0378071211206bc83386a3020e081435b8d1f1195030602488350092200c024891d009203044418023122103060248119114204fc4654049823244ac060804905f205fa096c10d0171030694680c1009204b409d8a3f265a1394123413b8c1a48c42c490d2825b030499680490ba64a3425581b5001e19ec65785d10a2e1fea060c049018218342e9806f00e601c4869812d1eb63d947fc9231193241447a881f3232a0e5c7a68f491eba08dc19787be825b0124060860d0ba6060c0c285fe818318342e9807300da01c47778a3d24624a34869800f20a22aaa024d28d02ae04b402480c1036a06c40db8a3d1a9e53c2024c157009204b4037806d00e23c0c09d9467005a3b3476d927921a504ee2e9807300da01c47778a3d210619ec007802b0ba2078c30687430a2e23e444c882911b243f43b74049910e055c0968049265e4ad40118e830b0a4332024c12d00da012410b8a3d0636174c039806d0c1a17fc0be8ee50eae01cc0368ef6809301240968a3d03020c6c2e9813a8093055c09681b9082a076c95a802307b2012402141b987c64ad40b4802322b1055e18d85d30cc904b618d85d30c1a47e4100860d00de01cc096887711d620a484486a7227a1bd431c88d8825b080430681570112024c18d85d300de01cc87c86ab232a08740dc826f1d4a15dc096916f1c9d06e6355821d0a2e174c035910f034616348f5932d0b3e06e4a80421d8c1a01bc0398071265e1d0c7ad420182ae024c18d8af9118d077643290891021055e306815683b71bec1f24157830a0c6c2e985fe8233001448e81191005048e31c86ef22e904660ee87a90232185c0368071062e43ec47282010d4e05d44418255043a12e40ed8de1106a055c09181111bc508763d4806f00e601b447986390dee19a40fb420183ba1ea4037806d0cce07de8ba883483bb04643f689108233001408c877682eb422441a4119aac6046400288f3106a07340ba88e4839b043424187fe82eb0464ab1800511e620d403685d71a8e00d43d4817521ee218c0318882835f23b484441958a924f120bfc7eb110e1f7a08cc005120902ae7f5916b04361b5204fc5df0339021e25e903480a721bc05e4041804a00a407685d72256065402c86db00a613246a38087008244b404f8f450156024c1368787297a21640d1409f808203b4029912b099206546a393170bae00a402c86db0892046408b817f03fe10a41298f00808303b4029912b099206546a393170bae00a402c86db0892384ca35809f022e07fc2148d010081027e264912b035d021e0768053225613240ca8d47262e175c01480590db6021c04f8e1328d605a40188117035f06bc9a19470813f06540298d470bae00a402c86db225603b404f8119022e05fc0c381fe813f021c0768053225613240ca8d47262e175c01480590db6009405587871aae101c08082c72196094c13b408780a6175c224876302aa0dfc8824053832a021c854809f005200940f185d700b21b6c07681cd1172165c3738031020251ac0ee915100a6140a0eed4bd0b2e52dca7f8582810f01640ca809f0052009404341cd813e00a402c8195004a0734043c5d70db611240438d9b0a7e145c2ee8406839b0a6c04f80350bae00a40ca80590db6078c895802501da165ca5e859321521474373824504d209b401881dd020243d4069c2f503c2) (q (ReplayFast.packedGroup 6 0x1ac084860d21fa4dcc8958da082134dcc4f040e7800a03549b98d1481ab035460580bf1a7226e430690fd2256351206ac00519e103069b08b88817f01045ca8377177102ce08892b1059e44c484c40a5884a4e32051c34b07bd028608690da813b170494140738c521b041e54071a4d614c2037cb6729962d52036caf30aba2bc2035d3731b11017e0ae815b003205e2024c3190c220e4c12a86071d06022418581b5259100b64fc89d1005a279c0a980490e96017c49e89f508020df44ee405f92da05544fa404993ea1de47bc896c80130bdc004402d88a213944e8889b13f10036083834e8013047c0f08193032d001e0ef87b080030124004871d000e18cc2ec87330446179c000802d001a491c3fb848f0e7d003602480090e3a001c31985d90e66000401492470092002438e8007044600342f3402d805a00042ea804900121c7400386330bb21ccc28e806b25ce55a4129805f0ae6039c1b9842308260b5c817405f8092002438e80070c661764399805f0446179c0008167248e229424088aa80bf000402480090e3a001c31985d90e66165c8168049000e002438e82230bce18cc2ec876b0e6500b602480090e3a001c31985d90e6600042cb924720b21fdc3f38ff30f59001e004871d00020124003802d0bb6178c2ad855d0e66147402f92ff08461cba02fc049005a002438e85db0bc615743998007000206943fd402d8f720124004871d22fa1ccc0038001034a45143ed400780121c7402480071072176c3ac87ba800f002438e869b00020124003802d0bb645ac2f182190ab6304c2ae8732805b002438e8001009201bc038880720ce081401685e30bce1764399924710a2122c42b83ad108100b6403807100de419c102804925fe215a004c02d0fae017c00486a32112116c0b9815680bf017c0168049001201b400a87fa80db1a3c1028c0325764b94422405f805a001c0248009065a177c1be819c805b0104004400b8d86081416482b511790026351800100d6002400588b702e221b47bc88d880170024378806f00e618e4005802d11d600041fd86a302ad00b6039806f0de218e43518663000201b445d8819211245d443483330f21002e039806f0de218e400486a3000201ac2ea8517005a05541c0800a805b000440c88bb211204ea005cf7907a2048a004c7ef0fd61f5c039806f0de218e43f986a30cc60004036908922ea1f7c63a877e8003000438e86a3023224342ea80010e3a198c0038801062605fc874890122ca1e940aa88c680030124003832d009e2d2431985e70bb21ccc895800900020af4005400d91f2120446c400b8092002c092805e801734ec8f4929a8013177c929875d0bc24a6a000c049000e0cb402786330bb21ccc2ef806f00e202cc00085110016002400681090092001c196804f005a17cc06a400d80922d240398071208255247e240098092001c196804f0c661764168807300e200340b0802d0be603548208f3f00123e72006c06f00e601b40388edb07763d6a005c049000e0cb402786330bb21ccc037807300e202fc06185a30456139c0ba8f5a80030124003832d009e4804000800b017e139a005c16124023f0c1754001a40202cc0248007065a013c31985d90e660b4400682632ace000482092790ab100060058001014601bc0398a3d1e9a3d4413682251eba19d411b8208801b0124003832d009e18cc2ec873305a2027405280a1014601bc03980c3051e168c30581751e9a3d747a88009046e3cec00684731ecd02ce0248007065a013c31985d90e6602cc06081f324024fcc8458fcb04de02fc06184e7147a05d682083630ab103060248007065a013c31985d90e662d24035807300e203042f9817502c203541cf90411f8a274c8fb8547008a48b446d40d582c2035425241758092001c19685df00de01c4084c2f71eb103060248007065a013c31985d90e6601bc039806d00e233940168deb1db63d6c13a908507cd00b60248007065a013c5a486330bb21ccc672807300e20584669810128ba00b422a9041073a37dc38a8fc4816744ac0248007065a013c31985d90e662d242f385df0bea17e4a16908b01660584669922328ba4f4c264839d0a2a3482059c5f90092001c196804f0c661764399806b00de01cc03680711db63d6c02283ef0166393202fc76f091e23e2003c0490212001c3ac87cf0092042400387590bc615a42ae87330f662d242ad817500de01c4752820520ce01245a4851d0ab6108c75281890f821eec1b981a3093242e2003c049018217643998007296a06f2003c0490bb21ccc2ed80c1000e44742cb885e800f001c02485d90e66042406082230bce05f40c080490bbe01ac30891d522561b64014805e8303030443e817d80921764a5a8732800f01bc03890890d4e1bd40be9067040a012408482230bce001c2dd8175018201bc03988eb23aa133c24f4007809212c402485df00d644ac003417da1121a9c37a80490bb616ec0ba806f00e612744254175aac603020b8d0891039055e414908910ed048e37886a300de01cc09181712112055a0b8c6f10d4621b4844812282af18e4438412380de01cc0ab41098e3a1bc435180c100de01cc08481710c2205f459c817f0d9605d40918d47081642240ab41758d4601bc0388175100e0aec406417f8de205fc47784bd118d) (ReplayFast.packedGroup 6 0x1540b08acb0bbe1ae49f8400180024472003c8c9115100060038001202e4752000c00700025214206937f23b9001e0008007062e184402d859b0b3a001c0638611062e3bf44408348818f1844a56405b85260d2202ac611108e14d4065889e800f44ac5ae8001000e10342b18b6d177e532c102864f0256041c51292b11c8a2ec2003c001290a088c8ea912b00aa031c0b881a70bfa001c02d84a11a75016e02d8f88834f47543088007069105c6a428c6902e20074206836b00ce0e2a0b8d419081a521476c800107461c4a08ad419143d031e634911d052644ac20880551db20004a42840d018e00bc1d18170818f4474895841100aa3b640009485081a0454063801d074644741498ed902e31c44a9d8712822b2b2c04182bd0f25031e88e829300aa0004ab186112446141484a8115020901568958223290a10343fc848b03d90006000859700aa2f1a000d02d00010156a8883170002137c30881d3069208844404001800210342ef86110c0a165c5a4876b0bce1c9438182251d3e2d242f3871d0d1e4a7c8c58d7d181e2f1a000d485081a558c308832d23aa4474a5a84cf000203c491180c718420bac3da876b00a9031e3089563290a03c4206800123aa52d495e832d018d03c6a5a91d50c221b6465c81711445031e206876b099e488c6b3805584460b447f08f431ed24dc47e380f105da1d2c14581c7217900060ad87250e06475426794b5223a088c16892bd2ac60cb493a8473036e4acc6b3876b1fc23da49b88fc703da3f8c0d390ed05da0a2c74a80550d5e13dc06384210001089651d8153002602f2110c4e123a9087685088d718ad082660e88d718ed05e60bc8b548403289c0de41f7a576428462741ad835a02f20eed0c70c0d06160c28acc83b71a3c37181db1486314417e8bce83b742845eb842717b10736245847f1b1505fe0bf8515057a40dc2ea817311c105f628b817c8363342c2ea81b911222fe46878cfd170e145c0aa83811ade299c1e88ca51a0e0ae40a381b11a22056c38e868f0d460b248b38205048a03b470a41b99a1633f45c38155035e34440d8c197225602e20d7cc5d17f20adc0d781b91a1a177c0d841c1862a30920dcc1b91a2231742ed81af19de013c2cb860b248e133c34f80b883733ffc68541af837206bc68841b99a160eb41028c5d161215aca658bf8836b23148328015070220820d8cb091a1614cc688858122fa1c7434782c9040a3a94687419789da47fc4d4819719de15dc68541afa6e6342a0cbc0b914ce2fe4aa287d10382047c0f08f1a830b30045e84183884642e20c0c38116a905fe1058c5882fb0c4c2ea82550ef61c147bc92c7205d05e68508b7682eb165c28a82bd06c247220add12b02b600a431985d902f22f040bc817502b600a4a5a8bc282f305d40ad80290446179c245848f010a04941b88c6882eb088c2f3815b02ea04941be8029242d05d60ad8029013d05ce106815d870200520add12b0446179c69d81251f0d04fe40980a917e9017e308831123aa415cab188b11d8213ac0ad92d300bd029e2ea89468003000405341398c1a174c1ae4119836a4a32084c00505dd032ea6085348167278487e8d8880af02fc084813b00ae04e489580b3019634b408c8023027d046600a820502ba532c0928c7281970dcc05f81552256351453c92b106fa34e2059d12b00ae02fc06581550166351453c92b1008234e2065c0bf00ae44ac6968015040a04640b981750d2e1c9c3ac85e501962cea0bad2bb12f105ce319816b8e3a1a3c8508cc28233176c08c85730c6a04fa059c13f075a08140ae80b3299604641b985730c6905762b5837702d62cea09fc125009d02ce1d6820506ee178c38e868f214229740598ccc8273042409d912b00ae02fc68a8d6d027236840208d892556120495881071536461c0dd8539191235bc6d54139808233646d08d8909024ac454d8d6d027e113c1118c88819712040208b2e80af02fc0658057081a336418b861102ba04e410280b70caa0ab209cd0a10d2e1c9c2f18139226105762ad8b490aba3a1c6d441398bce123c4f0405780ae032c05f813905da057495880411999057652e8155198504e605f8057062e04e41d682050c22428434b872702ba2c9459d8655229a05ae59792b1141105762b587590bce44c4240837706e6357a09cc0bf0c22015c18b806b1a8a14dc09c8205016e19548a68d39050a4aaa09cc0bf21421a5c88e87271a96165c8be8d4880af032c18b80bf185a015c2068cb516723dc40b582050271015e87d815d185a362402b89e082bb43ec61683170fda3dc41d6820502722bec52e8ccd0ad602ca09cd0a10d2e1e2459240cba2561a1402480bf00d6352c09c868500920c5c3088ec10a0a05748ea86110c0a107418b8ec10d0a14d4a6087b10f7a01040b080cb024a45b2065c685019605c635c92b28197032c6448a9b11fa27820b0d2130c9d05763428611062e3b040abd1d5054e19c209cc685062e18448ea8605192e10746918139257a1b7c47181b5283602da09cd1d50c22181420e868502ae012409c4157857a325a024c049085904ee0358d4d1b5a0dcc6b84123869e189c68f41198bb204946454109972a2ee41b98ba281cf532c5b54063a25606cc03140bf981630641b98c3280d703540359373186501ae05f80d501ce))))) (q (q (q (ReplayFast.packedGroup 6 0x146895800d0002177c06e87731a423b742ed8ba51ea6178c38e87270d1e1afc028848119a202746b14051817a38dc6b940398bbe00040ce912b001a00e4028855b0146178c0468205075a467a051c0dd2256177c2ed8c8106564abc43c408d8e3a1a3c0d68481019501468958039027a003406e85d5013e3a949e68205234643441b9808c8073003406e85d5013e00e42ad92ff0aaa08148d193cd21a20dcc2ae8b5f11ae15a463540398bce00e438e86e322564f7c05c40398bce1c9c35f871b0d3200040068051035e032c5bc8b6916ae176c095905b22d6086c01c867280a3179c38e86e3001a0004139805708ba118c2dd869f16d62dec0288b88813f003406e80af0186167c05b809f0baa145ca2588c504b2028c30284cb070217dc0d490f508aa174408082810331027e000800d01ba167c04f80b781861b9c127883b0b1e498c33c400d816e00042ef800d1ade067405b841b2256515c15e80010bbe058400a817523624ff20b0d5092291003689580b702b61c743718161001a17540aa851729f248540b8817902ba0eb440585d1088a467c22e417982c202dc0068155242a53e40ad871d0d1e08140bc82b510160b240c0417982c200340ad871d2256081405b851702aa05c434781ad0902175437185d1088a11720b8d12b0172145c2ef815b0e461b4438e868f04462de45ab90a1040a14c41d68963172610941d783910e760722006c1610002056c39386bf0e3a00340d88bb119a202763478c29214238d4852400d82c2003489580bd090202dc0ad871d237e0d5a006c16102b61c74351868f225602741028171177e0bb4006805282e300048958161013a081426592ab020e056418d80931e8a1d8a04ec15b0e3a1a3c0d6815b0e3a1a3c111809d0591058689580b702b61c743478171034e08140b0820502b61c74347817929f2145c2ea815b0e3a1a3c10281ad09021b8c106820b036e2a1420588d505aa18041608d5a836f056c38e868f059206ce15a88e0834f05c400a8b2b183905c60ad871d0d1e305c66090a1040a00546b1413d890a54ca05bc0b70002177c09e80e302fe0eca09ec0e302b61c743478155027a00520b6c15b0e3a1a3c00a820502f10566000809e820b081416490a1059e0ad4083842b020a0a1c663413d840a06f48508cc8822b53e485082cf0592534c15a817c821f06bc58794cb148a318457181110bb221d207fcbff17ba416c5f640e791ae2d9a06ec001009d032e5ab8077a9962da202dcee70311000e2a4911c800344ac02d800100062ce42ef807705e619da03bc003054e0a9430886050c0e0004065805b062e52b4338865f00ee1f143f0813d23b614bc7b140cb80b6177c74f405b80060c5c000861100b60af421b817f2201016e30880010006016c00a820b01961d0ca5688c301b9032e02d911d1db200040018b392ac61844a7c859f02ce52b4856405b8c22558c000914d2446000c40f85df024a047c02d810529f252d4063c5810b65016e30894ad00020494001881f04460c5c2ea8d3b00b603748ed852f03d9016e95f92010f19000e000805b00060df405bc0ff0379025e9588c508007000c88e859f000252d42ef805b039246c48ea94f90a2e1754054858108464dd485a816480070004a5a805b229a1754ab185df0c22000c18891d50c0a1e8c8718ff10a5e0722001c00102da52d400185db0bb22dba001c6110006181a046c5df235e4382001c05b00020234ab185d5012e44ac28b94b5000e453405381f3204a111491e83c9040a184491185df099e11b405b8057074a16041f483eb07da045419e800301ce475a05bd257092d025e000808d0baa451a046c0010a2e023491e845511ed023600085170baa45842e8405fa20647ca02dd5630002005402f924b210a043a02ad0b90345001e1b98e0a80031844a56805500020c642ef8611000e132c2ff874105e633d2003cc6900b600043088007169202340dd81d5012e447430384cf0cbe02c447d8d73074220ba058c44309f102360008611011a0ea404ac8810c0e1074302400780021844003808d0752481c440400780aa177c179800103aa0c643088345054a001c05b91db09960254062409780823e1a04ac0b120024b242e28603082a4872046c3191d79016e0008509000231a4046805b2059023630887110129016e30881d90632016c39c842f20a5015689580010632023475e808d0002475404b81cf223a075432f805510b620bc05b8c712a3d025e0468001223a3b6418c8611226e016c1e0408d80aa056c392870323aa133c000911d1db20c64ab1861118d206cc5df808d0752016c26583190e2205643db808b21623b32046c5df0376518c27c40559a8e000600080c7019605c489580550c22558c9118ed906ca0dc4a56811f020a481418b8ebd012e2204046818708b105c6065815b0e3a015432782050d1e058660e90a1198d032e89580c70bbe032c2cb851d239e52f2065c00100aa324c07180350bbe2e9c4b48b5d16fe0dc48c586dd1dfd031e0638ed9223a284430885052256077c1a48317178d031e30894ad0c2218142d092bd00aa558c0008bc7062e3af474a8881089a0d240d380d7004a05848458c71071e547a02ac05500bf177c8958acb00be020c1794055a3aa13a4a8384eb11020c4430883492ac63b0433880d7223a) (ReplayFast.packedGroup 6 0x365c5d880391b3230a46b78f0319a20c84548403d90e6480c009403981c600c601e912b007200c40368077168901b601e912b007200c4036806f00ef4ac40de406f807203745a4912b000202f414f812519e501b606e815b0e4e1afc38e86e30d1e487c0e180bd02224a9201ec03901ba056c39386bf225600040d8803101723d8459b4031801a00e40de8a950072037401880010bbe00f415e93fd236e462471f85f70532428a01ec00d225600e406e8125259600c42ef85810002056c38e86e30d1e2d2458d92d524e2421c85082050a6219bc2e684270402423c3238932807300c4006912b0002001c01c80b903622ccc5488d950aca17644294039800e000489580390bbe0034018803d05e201b45288aa914da283431282e714c2289411881fb117901b6958811119222d049548db2807b00e4003800d225600f403682ed25622982036c15b0e3a1b8c3478007225600e400690a128560814550864f090255742138a9a807b00042ef8d6f033900e689580bd00020034003803115b230a4a028bff216e310a003c00702b61c743478031079a081401c80010a2e0b2415a85df1d964ff201cc031079a001c0ad87270d7e1c7ca7c85170baa00348958001017a00e40b9820b1ade00f40d88be117ee0f445fd8a5903660f3a01ec00d000e056c39386bf225602f43928703007a27f48c18f950386492201ec00d0002001c0ad87270d7e44ac05e80391ade145c0b9871d0dc653e42ea921f038628d4519848107a2109c51b403995662d447b08a14800f177c89580010062003401c82f1079a49a401e820500de01dc047806d0132039c15c800724d9023e2ef82f1007a043c0c2407785da4ecc46b8097148501b6000912b001a00c401c806f079a08142ef80772142235c15c868f24da1adc507806d1ec22bb203bc51702e60004895800d006200e403783cd040a53e42ea80bd15b6179c38e87270d7e01dc5ea83d103b501de10d928f038627f2037c3cd040a320459a85e30e3a1a3c0d68481035e032c0378c2b23062f5c3128be680df532c08a403980720974a25859d001a0004a7c82c302fa443c97e912b0062529c2ef8517058a0bc41e68007007a081404c94cb00de01dc17e8a168073145ca7c85d50072443c04784230ea9023e2ef80310b02156c01c8031046a177c8958001001a0eb410282f1007a023c1558099021e01bc03b82fd126a3f22047c3ad289653e42ea800d22563de40be8387062613342ff860100fb0c2c93a94648073003400082550062177c89594f90a2e00e41d6808f00fa0bc485c803f1d4102665af8b4f043e2aca047c5d5084613ba03ec3ad040a156c075806f9902178c38e868f29960b3c03b8111142d00e601882550a2e177c1e68581030500c6006912b0bbe038c2ea85150072165c2c992e7118a01f4037808f29fe0d6c018825d116a057421182050ab6532c195809b25e500c607180390b2e4b9c04794ff00fa00c400685d5225600042ef8ff905560bc404c825f0e6a395c2399419266a0d0a04cd4530e69023e01880e3007201f4000800d0b2e01bc97385150baa177c0478ff901320afc9fe40999ff2056c38e868f0bbe06d4102930727f9023e2cb922b0c1617dc36b920a8063038c01c807d001a165c0378515118a164c2ea816f02e61b9c018815b1d2223840da871d07ba190c1cf845303ce1a3c08240318072165c37380e30a2a05cc0b7807d0002003403792e7048a177c89580a7118a164c2ea86db187e03b48e180310ab60ad407e8101011e081432783ed14aa0a6c069408f8bbe0b24a658697065648fa03ec59720b101be2ef80e3007244ac05e8001001a165c97391d700de53fc1c8807d2652023c5e88bf50bb61094369408f83862a24058407da256177c8eb80e300724b9c122800d000228bc515905b145a069450a406f817a00040ad87250e4e1c0c35f806f084a2a2427b406f817a28c409f8f6100f900e60de912b001a038c06e81250e9a44ac09e800101ba056c39287031692003401c813d02b61c7454a80a1127500e614f92b1252206c2006c00d0072010c18a80dd0002177c0ce94f900de02361c08c3704ba20ca037c001001a00e402185df033a005410280dd011a156c037408d8a2e175418a8ea508463fc49f0915f2172320c963859d186e0522021c31501ba00042ef8023066609540d2805104fa15ec5a382f118e23a8c01f8c370085014618a80750112023c57c8151029a134201cc09f0636003404680b70132014401c409981ba1cd46494039801a037401c80b7097e026404e808d0bca1c7434780a30186182c2cf8209040a09f40448b0c8187162430540a381ba12fc04c800109664f0c0a785cb0c0e162c2c892c9048a03fc10e80a3253d02de27280388147081408386ac813f02340ac409d801a00e4aae80dc811b00e42ef800d01ba145c046809d07aa34f491e81c8813b00e400680dd0a2e023400a923d07b6175404e94a7204902768af820f058e174425384ad01c2181a046c0dd02aa05cc00a820b09ca0b5201cc5df2256000400680dd013e00e40718155002a05a4178822d040a00f43b6808d013a028c2f385e515b616ec7f640a38e361a640518be5030a2f5460f8f9715a1028e38e868f03ed02766609347101e305a046cb351902178c38e868f035a120466090a1182d)) (q (ReplayFast.packedGroup 6 0x1dc0108dc880ff1754561407b8066000c2ea85d30af61a2c6fc85b51c0101ce2ea85d300e615ec3458ddc80e701dc03980331bba15246ef85af1bb101de0018dce80e7000c6e780330b6e3762019c077013202041da803300fe17e42ea85fb0bae01cc6eb835529ca0fa403d919b013e2bfc435819a80ff156c2e282990aa65332039c0730132000c6e780771b9208f404083b501361f142ad807f01b6533c21f816309da07446e380cf1ba501fe0398081076a375403b8dc90006373c1d280990baa174c6e0809f02c601fc31686c7011e520204fc0030bf609fc2ea85d70fa6174ca8e864f0356370a039c081076a37541a8840300ee37240018dcf07e6370403991568103020404c40338132156c2ea85c50ba600ca04dc5c7081e11d204cc099077e377204cc5d50ba602642c18e02813301dc01880030baa17ec2e985d7070a0fcc13f8652812b000c11d8dce811f14cc34540818baa174c481407b8baa175c1aa83e9071901de02680030baa17ec2eb821118e2454c1c683f3030d00ce2ab868a800701ec04a85c900060b8c19d803300ee17e42f985d30bae02041ce84732a32143499a8dda810302540018033026201dc2e285c70ab211d4149863b0102037c80d80172a75020604a8033025e175c6ed81d72796370a019c003012a1724175400380f601dc0018095043201ec14d85d300660cec16f80811bde37a4047802d0732056c391867f0481023e2fc85fb0be604d46ee9123122902062e9809500660b7c03b85d50b8e435c481403380ee025403d85f90baa17142fd85f30ba6175c6fe87c50446023c1539185120636641ce9351005a0434040811f250a0d1c769861d192a00cc8f0409580f61d0404282a502ad01ee03d8085208e17ec3a390bf00ee17cca16953b1ce902162e985d50bae00e45e4407b8b92174c03d829127f901ee7038e6480ef17542e9857b0be652b4042807b011e01dc2f98094811f17542e98bc8810b17542e9868b05ee37f203dc5d7007101de2ea85c500f201ec2c8890e806344ac04280770132023c60880310ba611243358815202a1032042c077011e00c4042809b20e233da04dc085081a026401880770ba617c48578515111201344f64085806210347ff807700620214047809e810b0214102809900ee023c018840d215e03445cd40858312428434786b701360a8499e808481370264206837d1a5d0266206809900ee023c018809b182234fc6a48085031a04348fa809f99761d245cd409d820e048a04dcfff00610266abd803080ef00c403b87ca811f01dc04c8b8500ee0264047912b19e5023e03b808f013200c420685330e9232840428bf5111218342e98ced1e06299487b80d502960c0c67c40998062062403b809901361adc04e8f03010a487c8959012813b026c38786b7013200c40c482a10ac201dc155921f0376434c3f48b9d0b2a16e420f808528321d4499e8a1b172e1dc4552409b81321a3c371809b16a6021404e8ca3172502761be840c8137026404780310a661d2404d809d081a0e040188f0314622f8c40a86630ba602141be81bf088241dc0de83d1017d027604780990062103429987490136145c0de409b80623c0c20681890136145c53f8cbd0642021204dc0311e061b8c20685d30702026c65e886707a2015c042837d0cda32cc3b0912b05d9026e20680311e061a3c852837d08810266018808f0a662e443a48cb10132301c01881890d1e42940428321021a29d487c8d2a813300c4206860d03122e4435b808505421d4499e8a75091234ba047c031011e078c03b8b8516ca01dc047840d0312557c53787e9173a2dd428b8a8d0819023e0478b6500ee023c018853303124084aaf82ab0ac2087c7d28fa312c644ac5cb408f881a023c0aa8099004634d204cc40d011e05540c48c6301320a845378cb0813301dc676408f806210340c480770c1a174c04c808f17ea22240d88a6519f233b428b8f79070232841e8831f00ad023e018840d0c1a14cc2e982a114de023c89590d3251a026c04e8a5724c20bb204ed1770626440414b8ec101760c2a047c40d054229bc5f1808f0379026e6a08c4b19650266018860d0ba62f4c6328a470132319c0af8057063e31348bb84c318c502666328bd3148e04442068c5b0542210c7b081c318c61adc92e868f189a3de40de8a7f18da50fc6a04097816a53e42824077800a00c2030d331017900c68958031173a103401880611aa634d40aa837d14fe01dc6a04031881a00c428b809700c2056c38e868f00723dfc258409780c201bc5a9403180622d94030806f808200e2018c06f031201848a287270d7e086c2b5803109620814a658b53011e2f8a018c03100c101be29b806100de15ac04b8bf5170a532c0958205020e005425891e70faa06c204bc00100c1023ea7c8f79180d01be0008c5a80c33054030808f15010186030912b1aa901862068d5d0a2e175403782f902c622cc5cf80611a6e0e041e84061812e33ec5cf8d5d081a01bc6a6814708021a846a1806118dd01be65f806f173d025e5cf8d371aba22cc0248cbf081a17543088317182a025c54080870caa353418f8d42812f10348a68d36811f1d14206406f916610346ae8f791a6d01b603680391b32042401c90391b3101b64eb8b3300de01b40d8406f807200146cc406d9ac6) (q (ReplayFast.packedGroup 6 0x29600186f88147000c80c409f8006420204ec003231d026e00190928133000c81a409580064092042c0030bfd020600185d080e72ab492f8c47284a339a035c71705d9017600185cb1a05005e00b879680b3000c9f285d080af00e4027c041007a037402b804f0a2e0dbc1c18059005607cc0fa8a73034501661c1820e80af0df401e404f807a12c401c4043897a001a01ed12b000200e40188041177e3fec04d40138f9a4ab2006c03100be10ec8818fe4800f00340028013000e345c0218bfb00622c2c2b389ab2256344c246803d0362043421280a10ca21b3c37f8141076213dc0938391269500f6009803c800f000c0068013000e06c468a804300622c2c2b685150ae22fec4d5810d283238bc87a93ca800f004c0068d15008600c4585856d0ae2001c1be8fd708763ab475c8b8906360a72021c3a500ad004e0098c33000e2d640aa8c18807f157c0184033891a00c2009d12b00260034196806b007e2edc060803312c900fe006860d000e055487c8d6b138e43f46af40139b4200343068bb9008202ca006c04f1776004c02c8043001a2bac56a809500ad0036009804300b200fc0068c5f228a1c74347803f0026001c5c48155004600541028072801b004c2b5804300b2001c00684b1040a01742ed94cb047e2d6410c821f02aa1db461a405d800e2dac0aa8c728087016401f8b3d033a322400991450e4e1afc38d86990e3a1a8c2ed803f1a2a010c66c86250155010e003804300250166003803f00b2004c0ad871d0d1e017468a8c331ade33648508205004235b202ec00700b2008c02e4073807e2fec8508ca680bb001c0aa8c1900260054102816b02b50166009815b0e4619fc111803f000e03040ce94f9174601641028ea502ba07248ad8e9903823aec9fe405984862afa027c06f002500fe0008013802635c2010c09d0601004e0038dad02aa2ef2005c02f04ba4342003d12b0016001c039802117f629a46538057007e346c027819728561a5438180131355013e039803c807f01cc01c803d9a2a0df467f40218016008451b81c300ae026c2128c39251a133c27d8ad509fe1c1a010c00700160084005805714120a844998033891a0292010c1c300ae109404d80210066561427e82a10dfe1a3c57d8b3d28562cbc1be8b248067109423f91ff0ab600cc0e18f6105421aec35e86210e062122019cb2f03c62afa010cdad19b635c401f81c324ba0a8459f400b800e277c0398d13017a2a6417683211675001e0038da111d22edc6b58f791b49001e0058007010a01cc02b860d084a00845fd8b0b1a2a15b40198197287e044423f88610d261a5438586e90e0613dc22f84cf0bd611142df92f90ae211d42ca853b1a2d00ce039802100b22e22010c00700ae0e94042800b006614cc02e80850016015c027803d13ca02140058057000e013c0e180210d1e4aec102943f084a01cc75286c3018256145d1837d0505013e4128c33037a30647bc8b58806700cc6198fff186900ce01e89e31ffe36ac0d28bb880431bfc02b928d084a1fc2005c085010201cc5ec8c5f190e2bac7b086b70d1e32340058c88800f02140408073009e00cc0038bd918be321c7b086b719121a3c005c00b16d5001e0278033010a02640398021013e001c05e409fa28a1c9c35f8073013e3d845fd409f80e6001c0104099809e00cc03980851a3630e46d38f610d6e2ef4347800b1b59013e0398081009e36c2019c085010201cc04c8bfb1a36317c68992b1004206e4019861a8133015c04c8c87191e070c04dc4250916188a04cc05700e6026c04c80211b59026e61c80bd0bb615a42f181c3084a0d7a04cc057167e025601c85690c35023e30d8038810b02040398a37149a021454f804f00422824003c56b0c36001a042ca9d0c1a2a6c8788a208103000c04082bd010a369c869928d012a2eda042c081010a023c0e180991b6235bc5de40998006015c21282bd00e6434c94684cf09f61c1c35f833501820256846952b080a1d242a686d6811f2a746b78a20810b01cc68c8d6f1711020601c802900ae056c392870300e62e245db929d144101ce002800100e501fe001850a80ef53e483283830b8501ce8958da7187201cc66d8077153d01ee37381a880ef04ec326802c80e72ef403982bd256635bc93a861123aa44ac827850f239203c2039c001000a36b40028001177a00140008d71000a000461c8a9f007e0e546d38317191e0adc02b8611084a19546c581cd167e0b2c2b686930d2a1c2c374870308be13dc2df84cf24f616546d8853d023a05ea01fc11106fa362a019c56906ee00c2010c0210ab60b440278c3f168d008601094cb040a193c09581071c8a00e2010c03900822d72001c0210bf6000c2ea8211007e454c0f990428007000c2fd803304fe0212019c6fd0043000c6e7808f000617ec2ea807f04221d6c0f4827b0ba6008403d853300e600cc6ec8dcb0b6e16bca738ddd1bbe19f42c185470d660e940404021811e01ec0398033000617542fd85d30042084413d80771bb2372c6e88dcd012a37742c183a50a66174c17982d11ca219f435985af1bbe151c040408f811e07cc0269152811f000c6e7807f8ba601cc010807b0a6600cc00185d50bf637246ec8dcb0b6e16bca748ddd1bbe19f42c1807f0a8e1acc1d2827f01033754a4091fc8043) (ReplayFast.packedGroup 6 0x3a944ca863f039101f603e868f0d6e043c3a8802c80bb017402a8107225600a4054808700fe01f40879260820f00a4049813f0245024e03591d4808309f41f68590805300a40108041020e00a600287cb022e00a404983770ae21a24224838306de14a41f080270c62016481c40298126045c002802908923f5c2f5874f0bea17dc7f8836f131e05dc8e484e2822f024c014810786fa0332049c0930052131c5d3409380521ff4049802916b9024e8958449005224240a380930096045c0a48005020e3e345c68bbf12d2071492e8b7e82934b7412488b0828f00a40884143880203b20a0c06b0c0d023601181050222033418a80cf011a22c209fc447010d008e011802080eb01d48d4413d818e0a8402b402380460092038d0cb00e100c61d38030826f0eac0184135890e00c2093c4250061046e23f803081eb15b401840e1892a420a003c3d5000d034e1ee80068193128c00340c5897e001a04ec451000d024e025811a80f301e40624091a9f205f2047c297026d01ee3b484d8809f08dca744013802649a201ed4f91ef1002e0de807b0b2e0474064805501ea00847bc804f02c6145c1c080e1024e04f404e8093007a0724527820b0122419400580d280f704f404e80c900aa06f407a80211ef2024c1c0804f1daa01ec093808f0dee1aa47bb8134811f032402a81bd01ea00847bc804f1daa23141e48127000e18e4020808e827b032402a81bd01ea00847bc80930a2e0e040278163072a02f40708b39000e131c047892f0059013e0278055019204ee0aa8020826b41940484131aaba001a095c76721fa0ae4655406b89ca001a000c00100d500260008008805b000401641278002072a092c0010325048e0008518823b00040bd411580023a3a088c0011791043e00087ae821300046bf410580021fd207ac001106d03b60008d6881a3000463d40cd80022eb2064c0011845031e0008d04818700046bc40b180022a2a055c001154d02a60008a28813b0004602409380022fca048c00117bd023e0008c2e810f00045da407f80022f1203ec001171d01de000880480e70004665406f80022e0a02fc00119a901760008b7280af0004596405580022d8a027c001148100f60008ade8073000454b403580023612012c001005a008401c8d29006a33ac0128acb1b3e44ac6dc80151562247c1798143015200c201ac001007234a401e8035179900f600080391a5218440de80151562367c0828001007600e469480871b0900860008020807300040de8039009e0af401d8687028a0054558912b1b72070c0128d9f2ada199c35e803c809f000401c804f1b72183c6c2807f1799013e00081bd002a2ac40128c9f1b3e50fc34786b7007b3d845a6403b80022f3201cc001007244ac6dc4039800233ac0de80151562070c0128d9f2a4a4bb400381451c82139497a4025800200ec5e6401580020322006c79b1981002ea7c8365018d0006037800d007a00942ef856b000200e40ce94f9079a0df48af8015011e2d9c0b68ee30016085200ac5df0002067401c837d16a9003600685df00de00040ce400d807a491c01e94f900ae0334018815b0e3a1bc4832822305a2147429980151d4a108c232813d001a0db42d9816501a202ac9f090b903d208a42228edf000e0f247a18fc71f7e1274144953c801b003405882db00bd00560398015009a01cc00a803d00ae147402e8077009e015202ec015040a53e4066803102b61c94381871d0d1e41940bf81670416432c0d6813d00ba0e7c83a847480f701ec4624073807a015c039803880ef42148ad407386d601da02bc057075a12440f88878809f14ac8ef9085015500f601c804100722f1c1be8baa804b00940378ac4804b00f40398517004a00e4972804e807b2ca401e803880e700e40398b2900e600f61b8803c804b00e41b88025157501ce01c837706fa00541028073009e056c38e868f21422bda039c03900822aca028c27709e609f2024c09d01a1008602880c30042012407a8bc900e636f2028c0c301da311a010c02100a2339a010c093188e0ae40108007005a36d43b3807d1b3101460288dbc80932f240488913009236f2048c091010e35fa048cc4719ce0c5c308800701222ab46bf8655063e3662048c6110121041618f80068043041425f8e41004236f2082cbc9097e026207acbc91b7a0fec6bf40ed9792339c15c89f501da01046cc86dd23c903b64fa810d00823662049c60f179202460598d7e80fb01045e440519792244c0d280511ade0e4c0bd87c319360bc41738b4a804301f40a28d25020a311c6bf8bc92aba03b402080071b3200840488ce68043024c01082052142419c34686950d1e091482f86e90d6e09ec8d0842705364d22048c09104aa03d203ec10509da2f24039955d1afd01ce5568c470082366408880ed000e01cc12a8c4b00fa22f2082cdb501872f2407680c31afd03fe076808481fb10e4a8d40c5a7120312078c15f000d000e0019302810f000c04340638006018a075c0031f81039e00181e481c7000c36b40e180060f4206fc003200103760018ac881ab000c6f640d380063a42068c0031525033e00193aa8197000c9f340c3800655ca060c00308c102fe001952c8177000c2a740b78006150205ac00311b502ce00190028163000c89c40ab8006206a053c00321e9)))) (q (q (ReplayFast.packedGroup 6 0x13405880950062084c004852d06d2025c05a400fa03a1bf400b80310b96033c0078191086a4a14060403f826a03c2001d12b01b6011421f810f000500d61cc80b1014209ac0464031807a0374063402d82222842011c11901c2048ca43400b8206002a002c047003600bc013880b000a021c0984009810e47ca002c0070036019428d80b1225600f406680090046049403d80050dd500260238007004e002408e82270ce2033a004c0070036019498f8031008e14bc00f8035007e0554016800904e2094c13c403f800e006c032931f008e14bc018801f006a00dc0938eb6806b00c429780b1006a258c01bd12b158100d60aa8101122e2952018c135014d00b601681bd26122c02011c047000e006c032852f020a146c0178027101222bc101825704a2028c00f8ac4800f001c00d80668027010c0094007808e008c2be8007015a02940184007805602bc0568007004600c401a80470a5e00dc00d802710f6049201bc233026601f434e4005800a018a01ac04700620364014936d0a5e01fc18992de8063011c0118007015e00a42be80b1006a00fc98f8031020202141fa80e900fe23342824035815a00ac017801b004e008c037857d10f602d404e80e100520484058912b000e036c21d819102020fc4042403182aa022c03f80e8804701bc114801b005e009c405802b0e620bac040846f019d001e0238007010e00a49b64007808e44ac06b80e5037602bc017802b004e006c2be887b00de02d404c84450052001a00fc01f0062314a003d12b01624c7c0aa81610fb20f2428280cf000e133c24b86f30dee1a4437286bf0046014c0128399243e024a011c0230156528c19a40218a8e031a008c011016201c401b8029002b54dc29480148023017c0148011006e2b0c594810f023d00460148011006e008473f805f007a224c08f92851ce2015c11b80c31d2601fc059919a802300dc00880f3016201c41de945c804300dc010872b015e00a4008843501f203dc11780bb01e611e2010c0370052017c025802101060a44a508035052a01c42fb807f022a09f201ac02101c60a4408f8035063600f416d8083009100d60768bbf12d200d40394021852210d41174005800a008203cc0050255000603c8000826b1a0c0004051800a014208cc119000104c609c8000825b00140f74129800a1962092c5b10001048e443800080f70004002807a823b41a4000411b800a40a208bc0052061045600290de82230014823410f9e060002084c0051d4d041e00290be820b40840004101800a2c6a07ec005277d03d60028d1c81e3001489a40ed800a4042071d39d0001034e9c2800081a341fc00040cfa51a0002066d007000103264858000818f434c00040c38bd20002058c60d000102ae00281b08153001458340a7800a0ac2051c005055d026600281e0812700144d64091800a2b32046c0051621021e2b88000810715d4000407f800a0aaa03ec00505dd01de2bb800080e700145c6404f800a2ada025c00100be52847388e93047a3ae42ba804f294246dc13c8277031e047a024c001000a0a4486f82ab239608a47eb804b08ce026c0ff804923923ac419191c480e317ac000406f800a0bbc01e4037806e011c1e18e2a809f00141508b8c808f47fc0004037806e3ccc3948e2a807f14bc8844037807e00dc79195191c5500fe79681371e5d00de01b8f1d25f638aa01bc23d00de08142ad8721009e15440238f21042e07ac01b803e80df16b479a404f86a61c840148a52807f00fc0274037806e068202fd373000100b60168a0680bb00b4498405780ae3ef411e8e7f22461c6202bc239046e3ae48918fce808300b451a403da072000201dc029221100e609a8033017100d60e28e60805b00b4036403180620992016c02d00024dcc002800101ea06c4150860d0ed202e40e18f61024e1aec35e86210e0616e480584fa805b0004599839901fa1da4002800126e6047c0d881bf017207840198f1a804b04b405e4005800a0002010c313062a196200ac0a72795000601480008027001c1fb400b82020202000c0010015002628b820b04a60102000d12b005a00940008013027602340868013002a01bc85286950dd204c49ac807e800300840128001015600d41768009063e0502004c611001100d601d8009159601741794001802600b4012810d0906000401c83111596475401a84cf00864d64370905f234205140944039823e07840928f1a806b18440514001804a00b424180a10dfe00040168025021a3812012c02d002602e4043803500720084012803d00be43dc09840358276004a000c01300020bb427e8373024d008e08d8426802704140848035019a145c009802300e6024438281a529f60b0c06980708047004c07880c3001601f401180c7027a00b408681c524b9008e03e8013019a002c04c8077018a02c2009c0350212002c01180b1002601cc01481428027033401a81091ade069436580d105e2004c08e82e700ad008e03e80cd0636033c061800b004601cc15c8767005901f601480ec80ef184418f809280c7398c73080311cb9017618982bd20e2023495991c700ba02648ea911d0c22213c06480e3290e1534825405da38e0934041859a80ab42ec109403b811a00ec031805c807700ec0148055022a02a403b805d0222033403e82cf040a) (ReplayFast.packedGroup 5 0xd40148013225603f405880090d6a000c8b1802d01a6031c00b8191007e01040278abd21fa00da01ac01b003a011c3948013225603f400780b10d6a458c01680d3018e005c0c8803f040e010401b81c5006a01ca020c1910636535403a4035802644ac07e804700ee00cc054837d011602ac9648034807f00f406782dd007d006e01e80132256007407e800f017a006c0e2809100121ad416e802d019e005c0c88207007f011409780d500a9002639480468007000c009800f0d6a00b406780171caa11cc028800900c5000e009800f008e0f1401f86b51caa00b406980cf032211bc001401b802644ac00e80fd008e02c402083c50d6a458c01680c700364b240de4041807a007400980470e521ad416e802d01a6026c899806300be02c402080b316b90106a0b806300be00a41c6402d8232005407d8027a326033a00ec03d01a6031c00e808f019e003c02380512266016200ec03d018e033c00a912b0132004c007804701620104024947b005a01dc014802700d60144040805905ba1ac4159801d221e019c35a805d0e960c7c49d402d80520134063802d00820054067804928f6012c007810101ce0146237818a809b00540678041009251ec0588029009603fca8b8590809744ac04c8013001e0b4403f82112a4604a478a8f071e223c4c78c82a31e1d012600782c101960baa020c0470162010429480c88083017c023802922561ca404c8013231603d470e4027a256026400982d102a602f4020812d09063dbc78d8f4b1f06042c0774015801e011c05882bd0c0e04940ee80d3018e0bac2e580b7011e4b6c20d92728027003c0588029023e005406880270026049420d9207011e031a009c049004e005402f80b10052047c023804b174e0314042818f0025012e0268049225600a400a805f177e02c40258968809b012400a805f16b9004e1df8012809300a400a805f023e043c60e80490052047c05880df018a005402f810f225601b403c8d72809701e403640498052005402f811f005f043c4e540278052005402f889301620344942811f086a003c29380eb024a4dec3a19113002a017c5e3401580520054023400f808e031c2a480b1053214140ca81fd03f200ac013828d019e44ac014803100d60294338843501c2001c02f800f0132040402881292a463c1c7898f1905f62dfa00dc0e501b60642007c03d005200c402380c7032a029406780bf001e01ac21a8027053219c4003805f2256027c2228549016214140fe81f9005e006c26782df071a164405983c9033e125c0dd86f10dfe2efc4b184f8808701ac0674031816252b200bd12b022e04d408a81908013)) (q (ReplayFast.packedGroup 4 0x602380030e520002001c015000600740098047016201fc0838135022a005c06f810f06360314070802b001642448e2851713950006023800121e6000c8958029003a011c087800500ee10ec4e489c51d6d001600189ca8003000c00e8005021e000402f89ca80030074002831b021e003c0018399225602c421d803114aa007c13b80891e8e0002002c047000a01dc344800f00060e6400e8013008e02c4002807700860024089801e801344ac08d843b21de008c0c8400592d2000e014800300f60394895901d001202f4002800d0c7a120c02f8c28801b44ac75b806100be3072002c01d00060024006807b01ca44ac08b901d001e011c05880b30022314c108915f00ee00141924011801244ac05e804709060a0a006c0b115a202cc5594009a256000c03d80e5022e40740dd801d0012043c006801b0022016c02f8b2880370434591400d803a000c0dd901d2256045c03d80e50012043c00a800f0162006c012810d015600b4629826b040a0032016c10d0066017c036401b803a000c0dd901d2256045c03d80e50012043c009801b00be38b4036912b090635ca00dc0391c590026009800f008e00240868011003643cc415401b806e049c02f8ac2801344ac02380b901562af408483350d7a033c38184cf050613e2001c01d0036) (q (ReplayFast.packedGroup 3 0xf1c0878384801300f4000804705ba031c067846f016d00160238001010e003c0028be9178d001e00080b101a2005400986fd203a01a403380ad0032001c0138190800f4024058800101a2000c895901d005200e497d86fd001e00145f4942d002a01a4003826704f2004ca9181291e35000e0078001000a2fa405880d1285a005400180090dfa402403492fb000e493a004d12b0002001405880d1008e021ca168009022e03c400580f500c5002e0008003008e021c0174009800644ac00083990162034400780050012007c21d83f314a900260238001010e02c4068803a800b0004010804680070004023808712d1) (ReplayFast.packedGroup 0 0x3780b12256011c00980150002021c0688003000e001400486b50132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31989 : (runProg 6 (evenMask 217) (s31989,get4 s31989 0) p31989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31989 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4239 u22 22) u53 53),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4907 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z5347 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z3245 127),Z6682,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4414,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,Z5000,Z1129,Z1129⟩,⟨Z2254,Z5468,Z2254,Z2254⟩,⟨Z3519,(R (R Z6814 u4 4) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5111 u53 53) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2484,(R (R Z5602 u38 38) u50 50),Z2484,Z2484⟩,⟨Z3760,Z7041,Z3760,Z3760⟩⟩,⟨⟨Z685,(R (R Z4794 u76 76) u90 90),Z685,Z685⟩,⟨(R u98 Z1757 98),(R (R Z5231 u22 22) u53 53),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5743 u38 38) u53 53),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4056 u22 22),(R Z7452 u28 28),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4282 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z4929 u22 22),Z938,Z938⟩,⟨Z2035,(R (R (R Z5369 u38 38) u53 53) u90 90),Z2035,Z2035⟩,⟨Z3335,(R Z6735 u4 4),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z308 7),Z4463,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1200 56),(R Z5036 u50 50),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2323,Z5509,Z2323,Z2323⟩,⟨Z3589,(R (R (R Z6844 u4 4) u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4733 u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1555,(R Z5136 u84 84),Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z5636,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,Z7102,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4820 u50 50) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1808 107),(R (R Z5258 u22 22) u38 38),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u127 Z2868 127),(R Z5817 u50 50),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z4100 u50 50),Z7583,(R Z4100 u50 50),(R Z4100 u50 50)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4323,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4950 u90 90),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z2081 u120 120),(R Z5401 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3412,(R Z6759 u4 4),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4531 u38 38) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R Z5066 u22 22) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),(R Z5532 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z6888,Z3620,Z3620⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1652,(R (R Z5172 u50 50) u84 84),Z1652,Z1652⟩,⟨Z2640,(R Z5668 u53 53),Z2640,Z2640⟩,⟨(R (R Z3984 u22 22) u76 76),(R (R Z7253 u28 28) u108 108),(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩,⟨⟨Z771,(R (R Z4845 u53 53) u76 76),Z771,Z771⟩,⟨(R u98 Z1857 98),(R Z5293 u22 22),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2947 57),(R Z5954 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4142 u84 84),(R (R Z7648 u28 28) u108 108),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4356 u53 53),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1072,(R Z4973 u50 50),Z1072,Z1072⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5438,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3451,(R Z6788 u4 4),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z367 71),Z4581,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R Z5088 u84 84),Z1381,Z1381⟩,⟨(R u127 Z2437 127),(R Z5568 u53 53),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3707,(R Z6928 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z651,(R (R (R Z4773 u22 22) u38 38) u76 76),Z651,Z651⟩,⟨(R u65 Z1703 65),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2673 56),(R Z5710 u38 38),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨(R Z4012 u76 76),(R (R Z7358 u28 28) u108 108),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4877 u50 50) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1920,(R Z5327 u90 90),Z1920,Z1920⟩,⟨(R (R Z3092 u58 58) u64 64),Z6054,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R Z4200 u22 22),(R (R Z7792 u95 95) u108 108),(R Z4200 u22 22),(R Z4200 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4256 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z4913 u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u7 Z1997 7),(R Z5353 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R Z6715 u4 4),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨Z287,Z4424,Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R Z5008 u38 38) u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z5482 u50 50),Z2258,Z2258⟩,⟨Z3547,(R (R Z6825 u4 4) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z452,(R Z4675 u50 50),Z452,Z452⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5117 u84 84),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2501 u108 108),Z5610,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3784,Z7055,Z3784,Z3784⟩⟩,⟨⟨Z691,(R Z4801 u76 76),Z691,Z691⟩,⟨(R u98 Z1761 98),(R Z5239 u22 22),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2761,(R Z5762 u50 50),Z2761,Z2761⟩,⟨Z4064,(R Z7484 u108 108),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4291 u50 50) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z4935 u22 22),Z958,Z958⟩,⟨(R u56 Z2050 56),(R (R Z5376 u50 50) u90 90),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3372,(R (R Z6739 u4 4) u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z318 71),Z4486,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5042 u50 50),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2334,Z5514,Z2334,Z2334⟩,⟨Z3596,(R (R Z6854 u4 4) u95 95),Z3596,Z3596⟩⟩,⟨⟨Z514,(R Z4737 u76 76),Z514,Z514⟩,⟨(R Z1575 u63 63),(R (R (R Z5142 u38 38) u50 50) u84 84),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u98 Z2589 98),(R Z5648 u53 53),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3866,(R (R Z7133 u28 28) u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z722 7),(R Z4828 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,(R (R Z5263 u22 22) u38 38),Z1824,Z1824⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z5823 u50 50),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨Z4115,(R Z7590 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4332,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4955 u38 38),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5410 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3425,(R Z6766 u4 4),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4540 u38 38) u53 53),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5073 u84 84) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),(R (R Z5538 u38 38) u53 53),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3647,(R Z6892 u95 95),Z3647,Z3647⟩⟩,⟨⟨Z620,(R (R Z4756 u76 76) u84 84),Z620,Z620⟩,⟨(R Z1656 u95 95),(R (R (R Z5179 u50 50) u53 53) u84 84),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2646,Z5682,Z2646,Z2646⟩,⟨(R Z3992 u76 76),Z7301,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z780,(R (R Z4852 u38 38) u76 76),Z780,Z780⟩,⟨Z1871,(R (R Z5301 u22 22) u50 50),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z5974 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4158 u84 84),(R (R Z7693 u28 28) u108 108),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4379 u38 38),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1103,Z4983,Z1103,Z1103⟩,⟨(R u98 Z2180 98),(R Z5448 u50 50),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3458,(R Z6795 u4 4),Z3458,Z3458⟩⟩,⟨⟨Z386,Z4624,Z386,Z386⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5092 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5579,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3713,(R Z6961 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z657,(R (R (R Z4778 u22 22) u50 50) u76 76),Z657,Z657⟩,⟨(R u98 Z1741 98),(R Z5212 u22 22),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u56 Z2683 56),(R Z5715 u38 38),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R Z4022 u76 76),(R Z7393 u108 108),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z811,(R (R Z4883 u50 50) u76 76),Z811,Z811⟩,⟨(R u98 Z1951 98),(R Z5332 u90 90),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3115,Z6226,Z3115,Z3115⟩,(R Z4208 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4263 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4917 u53 53) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5358 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6720 u4 4),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z292,Z4432,Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5015 u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,(R Z5488 u50 50),Z2262,Z2262⟩,⟨Z3566,(R Z6833 u4 4),Z3566,Z3566⟩⟩,⟨⟨Z459,(R Z4687 u50 50),Z459,Z459⟩,⟨(R u126 Z1530 126),(R (R Z5123 u53 53) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2506 u108 108),Z5615,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3829,Z7069,Z3829,Z3829⟩⟩,⟨⟨Z699,(R (R Z4807 u50 50) u76 76),Z699,Z699⟩,⟨Z1765,(R (R Z5247 u22 22) u38 38),Z1765,Z1765⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5770 u53 53),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4079 u38 38),(R Z7512 u28 28),(R Z4079 u38 38),(R Z4079 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4297 u53 53) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4940 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2061,(R Z5390 u90 90),Z2061,Z2061⟩,⟨Z3378,(R Z6747 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z322 71),(R Z4498 u53 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5052 u53 53),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),(R Z5521 u38 38),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3611,(R Z6866 u4 4),Z3611,Z3611⟩⟩,⟨⟨(R u107 Z538 107),(R Z4741 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5150 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u118 118),(R (R Z5657 u38 38) u50 50),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨(R Z3895 u76 76),Z7164,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4834 u53 53) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1843 u4 4),(R (R Z5271 u22 22) u50 50),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z5833 u53 53),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7594 u28 28),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4343,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R Z4960 u50 50),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5421,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3433,(R (R Z6775 u4 4) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z343 7),Z4562,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1341,Z1341⟩,⟨Z2403,(R Z5545 u50 50),Z2403,Z2403⟩,⟨Z3656,(R Z6897 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z631,(R (R Z4761 u76 76) u84 84),Z631,Z631⟩,⟨(R u1 Z1672 1),(R (R Z5195 u22 22) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z5688,Z2658,Z2658⟩,⟨(R Z4002 u76 76),Z7326,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z788,(R (R Z4857 u38 38) u76 76),Z788,Z788⟩,⟨Z1902,(R Z5314 u90 90),Z1902,Z1902⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z5990 u4 4) u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨(R (R Z4168 u50 50) u84 84),(R Z7728 u108 108),(R (R Z4168 u50 50) u84 84),(R (R Z4168 u50 50) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4391,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R Z4987 u53 53),Z1110,Z1110⟩,⟨(R u107 Z2230 107),(R Z5454 u38 38),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3489,(R Z6801 u4 4),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z398 1),Z4642,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5097 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2461,Z5590,Z2461,Z2461⟩,⟨Z3735,Z6990,Z3735,Z3735⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4785 u76 76) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 Z1749 98),(R (R Z5218 u22 22) u53 53),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2694,(R Z5730 u38 38),Z2694,Z2694⟩,⟨(R Z4030 u76 76),(R Z7434 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4889 u50 50) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1961 98),(R (R Z5336 u53 53) u90 90),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R Z3123 u108 108),Z6394,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4216 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4271 u38 38) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z4924 u22 22),Z917,Z917⟩,⟨(R u71 Z2021 71),(R (R Z5365 u38 38) u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z6731 u4 4),Z3319,Z3319⟩⟩,⟨⟨Z296,(R Z4447 u50 50),Z296,Z296⟩,⟨(R u71 Z1174 71),Z5029,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5495 u50 50) u53 53),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,(R Z6838 u4 4),Z3572,Z3572⟩⟩,⟨⟨Z484,Z4703,Z484,Z484⟩,⟨(R u126 Z1542 126),(R Z5131 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),(R Z5628 u53 53),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3854,(R Z7073 u95 95),Z3854,Z3854⟩⟩,⟨⟨Z703,(R (R Z4815 u38 38) u76 76),Z703,Z703⟩,⟨(R Z1791 u43 43),(R (R Z5252 u22 22) u50 50),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2863,(R Z5777 u50 50),Z2863,Z2863⟩,⟨Z4091,Z7559,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4315,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,(R Z4945 u90 90),Z974,Z974⟩,⟨Z2074,(R Z5395 u90 90),Z2074,Z2074⟩,⟨Z3385,(R Z6753 u4 4),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),(R Z4516 u38 38),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R (R Z5061 u22 22) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),(R Z5526 u50 50),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3616,(R Z6876 u4 4),Z3616,Z3616⟩⟩,⟨⟨Z553,(R Z4746 u76 76),Z553,Z553⟩,⟨Z1644,(R Z5155 u84 84),Z1644,Z1644⟩,⟨Z2632,Z5664,Z2632,Z2632⟩,⟨(R Z3976 u76 76),(R Z7168 u108 108),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R Z754 u95 95),(R Z4841 u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u98 Z1848 98),(R (R Z5286 u22 22) u50 50),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z5848 u53 53),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨(R Z4131 u84 84),(R Z7603 u95 95),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4348 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1062,(R Z4968 u38 38),Z1062,Z1062⟩,⟨(R u121 Z2128 121),Z5429,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,(R (R Z6783 u4 4) u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),(R Z4567 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5082 u50 50) u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 Z2430 127),(R Z5560 u50 50),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3689,Z6919,Z3689,Z3689⟩⟩,⟨⟨Z646,(R (R (R Z4768 u22 22) u76 76) u90 90),Z646,Z646⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5200 u22 22) u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2665 u123 123),(R (R Z5694 u50 50) u53 53),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨(R (R Z4008 u38 38) u76 76),(R Z7333 u28 28),(R (R Z4008 u38 38) u76 76),(R (R Z4008 u38 38) u76 76)⟩⟩,⟨⟨Z800,(R Z4863 u76 76),Z800,Z800⟩,⟨Z1909,(R Z5319 u90 90),Z1909,Z1909⟩,⟨(R u57 Z3020 57),(R Z6010 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4192 u22 22) u90 90),(R Z7753 u28 28),(R (R Z4192 u22 22) u90 90),(R (R Z4192 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4400 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),Z4994,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z5460 u38 38) u53 53),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3503,(R (R Z6808 u4 4) u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R Z4651 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5105 u84 84),Z1447,Z1447⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5594 u53 53),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3750,Z7029,Z3750,Z3750⟩⟩,⟨⟨Z680,(R (R Z4789 u76 76) u90 90),Z680,Z680⟩,⟨(R u98 Z1753 98),(R Z5225 u22 22),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2713 u120 120),(R Z5736 u38 38),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4044 u76 76),(R Z7446 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4899 u53 53) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5342 u90 90),Z1977,Z1977⟩,⟨(R u126 Z3205 126),Z6526,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4228 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4247 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z4908 u84 84),Z859,Z859⟩,⟨(R u7 Z1990 7),(R (R Z5348 u53 53) u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z6694 u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4415,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1132 7),(R Z5002 u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,(R Z5469 u53 53),Z2255,Z2255⟩,⟨Z3521,(R Z6815 u4 4),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1478,(R Z5113 u84 84),Z1478,Z1478⟩,⟨Z2488,(R (R Z5604 u38 38) u53 53),Z2488,Z2488⟩,⟨Z3762,(R Z7043 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z686,(R (R (R Z4795 u53 53) u76 76) u90 90),Z686,Z686⟩,⟨(R u98 Z1758 98),(R Z5233 u22 22),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5745 u38 38),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4058 u90 90),(R (R Z7457 u95 95) u108 108),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4283 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z4930 u22 22),Z940,Z940⟩,⟨(R u56 Z2038 56),(R (R Z5371 u38 38) u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3337,(R Z6736 u4 4),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z309 7),Z4474,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1203 u22 22),Z5037,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2325,(R Z5510 u38 38),Z2325,Z2325⟩,⟨Z3591,(R (R Z6846 u4 4) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4734 u22 22) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1556,(R (R Z5138 u38 38) u84 84),Z1556,Z1556⟩,⟨(R u121 Z2550 121),(R (R Z5639 u50 50) u53 53),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3862,Z7123,Z3862,Z3862⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4822 u53 53) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R (R Z5260 u22 22) u38 38),Z1814,Z1814⟩,⟨(R u127 Z2869 127),Z5818,(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z4103,(R Z7584 u108 108),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4952,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z2082 u120 120),(R (R Z5403 u50 50) u90 90),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3415,(R (R Z6760 u4 4) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4532 u38 38) u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2388 126),(R Z5534 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,Z6889,Z3642,Z3642⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4753 u76 76) u84 84),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1653 u95 95),(R Z5173 u84 84),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2642,Z5670,Z2642,Z2642⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7288 u108 108),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨Z774,(R Z4847 u76 76),Z774,Z774⟩,⟨(R u98 Z1860 98),(R (R Z5294 u22 22) u53 53),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5958 u4 4),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4144 u84 84),(R Z7650 u28 28),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4363,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1073,Z4977,Z1073,Z1073⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z5443 u38 38),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3452,(R (R Z6789 u4 4) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z368 71),Z4582,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5089 u84 84),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u107 Z2438 107),Z5570,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3708,(R Z6936 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z652,(R (R Z4774 u22 22) u76 76),Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z5206 u22 22) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R (R Z5711 u38 38) u50 50),Z2674,Z2674⟩,⟨(R Z4018 u76 76),(R Z7360 u28 28),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨Z808,(R Z4878 u76 76),Z808,Z808⟩,⟨Z1921,(R Z5328 u90 90),Z1921,Z1921⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6122,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R Z4203 u22 22),(R Z7828 u108 108),(R Z4203 u22 22),(R Z4203 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4258 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z4914 u84 84),Z897,Z897⟩,⟨(R u71 Z2007 71),(R Z5355 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z6716 u4 4),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z288,(R Z4427 u38 38),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5010 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,Z5483,Z2259,Z2259⟩,⟨Z3548,(R (R Z6829 u4 4) u28 28),Z3548,Z3548⟩⟩,⟨⟨Z453,(R Z4676 u50 50),Z453,Z453⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5119 u84 84),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2502 u108 108),(R Z5611 u50 50),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3789,(R Z7058 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z692,(R (R Z4802 u38 38) u76 76),Z692,Z692⟩,⟨(R u98 Z1762 98),(R Z5240 u22 22),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5766,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4067,Z7486,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4292 u50 50) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z4937 u90 90),Z961,Z961⟩,⟨(R Z2052 u38 38),(R Z5377 u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3373,(R Z6743 u4 4),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z319 71),Z4487,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5043 u50 50) u53 53),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2336,(R Z5515 u50 50),Z2336,Z2336⟩,⟨Z3608,(R Z6863 u4 4),Z3608,Z3608⟩⟩,⟨⟨(R Z515 u43 43),(R Z4738 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1579 u63 63),(R (R (R Z5144 u38 38) u53 53) u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2590,(R Z5653 u38 38),Z2590,Z2590⟩,⟨Z3868,(R (R Z7141 u95 95) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z725 7),(R Z4830 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1826,Z1826⟩,⟨(R u56 Z2884 56),(R (R Z5824 u50 50) u53 53),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z4116,(R Z7591 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4339,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1049 u53 53),Z4956,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2115 121),(R (R Z5413 u53 53) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,(R Z6768 u4 4),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z337 7),(R Z4547 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5074 u84 84) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2394 126),(R Z5540 u38 38),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3649,Z6894,Z3649,Z3649⟩⟩,⟨⟨Z621,(R (R (R Z4757 u38 38) u76 76) u84 84),Z621,Z621⟩,⟨(R Z1657 u95 95),(R (R Z5181 u50 50) u84 84),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2649,(R Z5683 u53 53),Z2649,Z2649⟩,⟨(R Z3996 u76 76),(R Z7303 u108 108),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z782,(R (R (R Z4853 u38 38) u50 50) u76 76),Z782,Z782⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5305 u22 22),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2961 121),(R Z5978 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4162 u84 84),(R Z7695 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z194,Z4382,Z194,Z194⟩,⟨Z1104,Z4984,Z1104,Z1104⟩,⟨(R Z2185 u108 108),Z5449,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3469,(R (R Z6796 u4 4) u28 28),Z3469,Z3469⟩⟩,⟨⟨Z387,(R Z4627 u50 50),Z387,Z387⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5094 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5582 u53 53),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3715,(R Z6967 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z663,(R (R (R Z4780 u22 22) u53 53) u76 76),Z663,Z663⟩,⟨(R u98 Z1743 98),(R Z5214 u22 22),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u56 Z2684 56),(R Z5725 u38 38),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨(R Z4024 u76 76),(R Z7413 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4884 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1955 98),(R Z5333 u90 90),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6246,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,(R (R Z4211 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4264 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4919 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z5359 u53 53) u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3302 126),(R (R Z6721 u4 4) u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z293,Z4438,Z293,Z293⟩,⟨(R u71 Z1165 71),Z5016,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2266 u43 43),Z5489,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3568,(R Z6834 u4 4),Z3568,Z3568⟩⟩,⟨⟨Z460,(R Z4688 u50 50),Z460,Z460⟩,⟨(R u126 Z1535 126),(R (R Z5127 u38 38) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z5625,Z2507,Z2507⟩,⟨Z3830,Z7070,Z3830,Z3830⟩⟩,⟨⟨Z700,(R (R Z4809 u53 53) u76 76),Z700,Z700⟩,⟨(R Z1787 u43 43),(R Z5248 u22 22),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2771 u125 125),Z5772,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4082,Z7517,Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4299 u53 53) u90 90),Z35,Z35⟩,⟨(R Z968 u84 84),(R (R Z4941 u38 38) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2067,(R (R Z5391 u50 50) u90 90),Z2067,Z2067⟩,⟨Z3380,(R Z6749 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z324 71),Z4508,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5057 u22 22) u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),Z5522,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3613,(R Z6867 u4 4),Z3613,Z3613⟩⟩,⟨⟨(R Z540 u76 76),(R Z4743 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5151 u50 50) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z5658 u38 38),Z2613,Z2613⟩,⟨Z3955,Z7165,Z3955,Z3955⟩⟩,⟨⟨(R u71 Z742 71),(R Z4836 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1844 u4 4) u34 34),(R (R Z5273 u22 22) u53 53),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z5838 u50 50),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7595 u28 28),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4344,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,Z4964,Z1056,Z1056⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5423,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3434,(R Z6779 u4 4),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z344 7),Z4564,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5078 u84 84) u90 90),Z1358,Z1358⟩,⟨(R Z2425 u63 63),Z5546,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3658,Z6898,Z3658,Z3658⟩⟩,⟨⟨Z632,(R (R (R Z4762 u50 50) u76 76) u84 84),Z632,Z632⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5196 u22 22) u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2660 u123 123),(R Z5689 u53 53),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨(R Z4004 u76 76),Z7327,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z794,(R Z4860 u76 76),Z794,Z794⟩,⟨Z1903,(R Z5315 u90 90),Z1903,Z1903⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5994 u4 4) u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4176 u53 53) u84 84),(R (R (R Z7737 u28 28) u95 95) u108 108),(R (R Z4176 u53 53) u84 84),(R (R Z4176 u53 53) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4392,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,Z4989,Z1116,Z1116⟩,⟨(R u107 Z2233 107),(R Z5456 u38 38),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3491,(R (R Z6802 u4 4) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z415 65),Z4643,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5100 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z5591,Z2463,Z2463⟩,⟨Z3737,(R Z6996 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4786 u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1750 98),(R Z5220 u22 22),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2695,(R (R Z5732 u38 38) u50 50),Z2695,Z2695⟩,⟨(R (R Z4036 u53 53) u76 76),Z7439,(R (R Z4036 u53 53) u76 76),(R (R Z4036 u53 53) u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4890 u50 50) u53 53) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1963 98),(R Z5338 u90 90),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 Z3200 126),(R Z6410 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4274 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z4925 u22 22),Z919,Z919⟩,⟨(R u71 Z2022 71),(R (R Z5366 u38 38) u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R Z6732 u4 4),Z3322,Z3322⟩⟩,⟨⟨Z298,Z4451,Z298,Z298⟩,⟨Z1182,(R Z5030 u50 50),Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5497 u50 50),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3574,(R (R (R Z6839 u4 4) u28 28) u95 95),Z3574,Z3574⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4704,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5132 u50 50) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z5630,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3858,(R Z7078 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z704,(R Z4816 u76 76),Z704,Z704⟩,⟨(R u107 Z1793 107),(R Z5253 u22 22),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2864,(R Z5779 u53 53),Z2864,Z2864⟩,⟨Z4092,(R Z7562 u108 108),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R (R Z4946 u50 50) u90 90),Z977,Z977⟩,⟨(R Z2077 u120 120),(R (R Z5397 u50 50) u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3386,(R (R Z6754 u4 4) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),(R Z4523 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),Z5527,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3617,(R (R Z6879 u4 4) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z559,(R (R Z4747 u53 53) u76 76),Z559,Z559⟩,⟨Z1649,(R Z5165 u84 84),Z1649,Z1649⟩,⟨Z2634,Z5665,Z2634,Z2634⟩,⟨(R (R Z3978 u76 76) u84 84),Z7182,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨Z758,(R Z4842 u76 76),Z758,Z758⟩,⟨Z1851,(R (R Z5288 u22 22) u53 53),Z1851,Z1851⟩,⟨(R u57 Z2940 57),(R Z5855 u50 50),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4135 u84 84),(R Z7623 u108 108),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,Z4969,Z1064,Z1064⟩,⟨Z2136,Z5431,Z2136,Z2136⟩,⟨Z3445,(R (R Z6784 u4 4) u95 95),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z364 71),Z4570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R (R Z5083 u84 84) u90 90),Z1369,Z1369⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5564,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3690,Z6920,Z3690,Z3690⟩⟩,⟨⟨Z647,(R (R Z4770 u22 22) u76 76),Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5201 u22 22) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z5696 u50 50),Z2666,Z2666⟩,⟨(R Z4009 u76 76),Z7337,(R Z4009 u76 76),(R Z4009 u76 76)⟩⟩,⟨⟨Z804,(R (R Z4864 u53 53) u76 76),Z804,Z804⟩,⟨Z1911,(R Z5320 u90 90),Z1911,Z1911⟩,⟨(R u57 Z3022 57),(R (R Z6014 u4 4) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4195 u22 22),(R Z7761 u28 28),(R Z4195 u22 22),(R Z4195 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4403,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),Z4995,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z5462 u38 38),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3505,(R Z6811 u4 4),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R Z4652 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5107 u84 84),Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),Z5596,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3754,(R Z7032 u108 108),Z3754,Z3754⟩⟩,⟨⟨Z681,(R (R Z4791 u76 76) u90 90),Z681,Z681⟩,⟨(R u98 Z1754 98),(R Z5227 u22 22),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5738 u38 38) u50 50),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4050 u84 84),(R Z7448 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4904 u22 22) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z5344 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3206 126),(R (R Z6554 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4248 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z4909 u84 84),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z5350 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z6713 u4 4),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4416,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1135 7),(R Z5005 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z5471,Z2256,Z2256⟩,⟨Z3522,(R Z6816 u4 4),Z3522,Z3522⟩⟩,⟨⟨Z436,Z4667,Z436,Z436⟩,⟨Z1490,(R Z5115 u84 84),Z1490,Z1490⟩,⟨Z2489,(R Z5606 u38 38),Z2489,Z2489⟩,⟨Z3763,(R Z7044 u95 95),Z3763,Z3763⟩⟩,⟨⟨Z687,(R (R Z4797 u76 76) u90 90),Z687,Z687⟩,⟨(R u98 Z1759 98),(R Z5235 u22 22),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2757,(R (R Z5748 u38 38) u53 53),Z2757,Z2757⟩,⟨(R Z4059 u90 90),Z7481,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4284 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R (R Z4931 u22 22) u50 50),Z943,Z943⟩,⟨(R u56 Z2047 56),(R Z5374 u90 90),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3339,(R Z6737 u4 4),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z310 7),Z4475,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1210,(R Z5038 u53 53),Z1210,Z1210⟩,⟨Z2328,Z5511,Z2328,Z2328⟩,⟨Z3593,(R (R Z6849 u4 4) u95 95),Z3593,Z3593⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4735 u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1564,(R (R Z5140 u38 38) u84 84),Z1564,Z1564⟩,⟨(R u121 Z2551 121),(R Z5641 u50 50),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3863,(R (R Z7128 u28 28) u95 95),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z716 7),(R Z4824 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R (R Z5261 u22 22) u38 38),Z1818,Z1818⟩,⟨(R Z2874 u120 120),(R Z5819 u53 53),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4107 u53 53),Z7586,(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4327 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z4953,Z1023,Z1023⟩,⟨Z2083,(R (R (R Z5404 u50 50) u53 53) u90 90),Z2083,Z2083⟩,⟨Z3422,(R Z6764 u4 4),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z333 71),(R Z4535 u38 38),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),(R Z5535 u38 38),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,Z6890,Z3644,Z3644⟩⟩,⟨⟨Z599,(R (R Z4754 u76 76) u84 84),Z599,Z599⟩,⟨(R Z1654 u95 95),(R (R Z5174 u53 53) u84 84),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2643,Z5680,Z2643,Z2643⟩,⟨(R (R Z3988 u76 76) u90 90),Z7294,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨Z777,(R (R Z4849 u38 38) u76 76),Z777,Z777⟩,⟨Z1863,(R Z5296 u22 22),Z1863,Z1863⟩,⟨(R u121 Z2951 121),(R Z5962 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4148 u38 38) u84 84),Z7676,(R (R Z4148 u38 38) u84 84),(R (R Z4148 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4371,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1074,Z4979,Z1074,Z1074⟩,⟨(R u98 Z2167 98),Z5444,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3454,(R Z6791 u4 4),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z369 71),Z4583,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5090 u84 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R Z5573 u50 50) u53 53),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3710,Z6940,Z3710,Z3710⟩⟩,⟨⟨Z653,(R (R Z4776 u22 22) u76 76),Z653,Z653⟩,⟨(R u98 Z1739 98),(R Z5210 u22 22),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2675,(R Z5712 u38 38),Z2675,Z2675⟩,⟨(R Z4019 u76 76),(R Z7364 u95 95),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4879 u53 53) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1922,(R (R Z5329 u38 38) u90 90),Z1922,Z1922⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6130 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4206 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4259 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R Z4915 u50 50) u84 84),Z909,Z909⟩,⟨(R u71 Z2010 71),(R Z5356 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6717 u4 4),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z289,Z4430,Z289,Z289⟩,⟨(R u7 Z1146 7),Z5013,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2260,(R Z5484 u53 53),Z2260,Z2260⟩,⟨Z3563,(R (R Z6830 u4 4) u95 95),Z3563,Z3563⟩⟩,⟨⟨Z456,(R (R Z4679 u50 50) u53 53),Z456,Z456⟩,⟨(R Z1498 u125 125),(R Z5120 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2503 u108 108),Z5612,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3823,(R Z7064 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z693,(R Z4803 u76 76),Z693,Z693⟩,⟨(R u98 Z1763 98),(R (R Z5241 u22 22) u50 50),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5768 u50 50),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4068,Z7488,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4295 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z4938 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2057,(R (R Z5378 u53 53) u90 90),Z2057,Z2057⟩,⟨Z3375,(R (R Z6744 u4 4) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z320 71),Z4488,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5045 u50 50),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2339,Z5516,Z2339,Z2339⟩,⟨Z3609,(R Z6864 u4 4),Z3609,Z3609⟩⟩,⟨⟨(R Z519 u43 43),(R Z4739 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1606,(R (R Z5146 u38 38) u84 84),Z1606,Z1606⟩,⟨(R u98 Z2596 98),(R Z5655 u38 38),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3875,Z7153,Z3875,Z3875⟩⟩,⟨⟨(R u71 Z733 71),(R Z4831 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1835,(R (R Z5266 u22 22) u38 38),Z1835,Z1835⟩,⟨(R u56 Z2885 56),(R Z5826 u50 50),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z4123 u22 22) u84 84),(R Z7592 u28 28),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4340,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1051,Z4958,Z1051,Z1051⟩,⟨(R u121 Z2117 121),Z5419,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,(R Z6772 u4 4),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z338 7),Z4558,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5075 u84 84) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2396,Z5543,Z2396,Z2396⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩,⟨⟨Z628,(R (R Z4758 u76 76) u84 84),Z628,Z628⟩,⟨Z1658,(R (R Z5188 u53 53) u84 84),Z1658,Z1658⟩,⟨Z2652,Z5685,Z2652,Z2652⟩,⟨(R Z3997 u76 76),Z7314,(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩,⟨⟨Z783,(R (R Z4854 u38 38) u76 76),Z783,Z783⟩,⟨(R Z1897 u53 53),(R (R Z5308 u22 22) u53 53),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2962 121),(R Z5982 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4166 u50 50) u84 84),(R Z7703 u95 95),(R (R Z4166 u50 50) u84 84),(R (R Z4166 u50 50) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4383,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z4985 u50 50),Z1105,Z1105⟩,⟨(R u107 Z2226 107),(R Z5450 u53 53),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3471,(R Z6799 u4 4),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z389 1),Z4631,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,(R Z5095 u84 84),Z1427,Z1427⟩,⟨Z2454,(R Z5587 u38 38),Z2454,Z2454⟩,⟨Z3729,Z6969,Z3729,Z3729⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4782 u22 22) u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 Z1744 98),(R (R Z5216 u22 22) u50 50),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u56 Z2685 56),(R (R Z5726 u38 38) u50 50),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨(R (R Z4026 u50 50) u76 76),Z7421,(R (R Z4026 u50 50) u76 76),(R (R Z4026 u50 50) u76 76)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4885 u53 53) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1957 98),(R (R Z5334 u50 50) u90 90),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6310 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4268 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R Z4921 u22 22) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),(R Z5361 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3303 126),(R Z6724 u4 4),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z294,Z4439,Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5017 u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z5492,Z2295,Z2295⟩,⟨Z3569,(R (R Z6835 u4 4) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z462,(R Z4695 u53 53),Z462,Z462⟩,⟨(R u126 Z1536 126),(R Z5128 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),(R Z5626 u50 50),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3833,Z7071,Z3833,Z3833⟩⟩,⟨⟨Z701,(R Z4813 u76 76),Z701,Z701⟩,⟨Z1788,(R Z5250 u22 22),Z1788,Z1788⟩,⟨Z2825,(R Z5774 u50 50),Z2825,Z2825⟩,⟨Z4083,(R (R Z7527 u28 28) u108 108),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4307 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z4942 u90 90),Z969,Z969⟩,⟨Z2069,(R Z5392 u90 90),Z2069,Z2069⟩,⟨Z3382,(R Z6750 u4 4),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),(R Z4514 u38 38),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5058 u22 22) u84 84),Z1235,Z1235⟩,⟨(R Z2346 u125 125),Z5524,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3614,(R (R Z6870 u4 4) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z547,(R Z4744 u76 76),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5152 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R (R Z5659 u38 38) u53 53),Z2620,Z2620⟩,⟨(R Z3974 u76 76),Z7166,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4838 u38 38) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1845 98),(R Z5275 u22 22),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z5841 u50 50),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7596 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4346 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,Z4966,Z1058,Z1058⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5424,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3437,(R Z6780 u4 4),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z361 71),(R Z4565 u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z5080 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5549,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3661,Z6899,Z3661,Z3661⟩⟩,⟨⟨Z635,(R (R (R Z4764 u53 53) u76 76) u84 84),Z635,Z635⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5197 u22 22) u38 38) u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2661 u123 123),Z5691,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨(R (R Z4006 u38 38) u76 76),(R Z7328 u108 108),(R (R Z4006 u38 38) u76 76),(R (R Z4006 u38 38) u76 76)⟩⟩,⟨⟨Z798,(R Z4861 u76 76),Z798,Z798⟩,⟨Z1905,(R (R Z5316 u38 38) u90 90),Z1905,Z1905⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6002 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4182 u84 84),(R (R Z7739 u28 28) u95 95),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4396,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z4991 u38 38),Z1119,Z1119⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5457 u38 38),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3500,(R Z6804 u4 4),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z418 65),Z4644,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5103 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2472,(R Z5592 u50 50),Z2472,Z2472⟩,⟨Z3739,(R Z7007 u95 95),Z3739,Z3739⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4787 u76 76) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u98 Z1751 98),(R Z5223 u22 22),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2700,(R Z5733 u38 38),Z2700,Z2700⟩,⟨(R Z4042 u76 76),Z7442,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4892 u50 50) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1968 98),(R Z5340 u90 90),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u126 Z3202 126),Z6442,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4224 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4275 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R Z4926 u22 22) u38 38),Z922,Z922⟩,⟨(R u71 Z2023 71),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z6733 u4 4),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z302 7),(R Z4455 u53 53),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1187,(R Z5032 u53 53),Z1187,Z1187⟩,⟨(R (R Z2320 u46 46) u61 61),Z5501,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3575,(R (R Z6841 u4 4) u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z488 u76 76),(R Z4715 u53 53),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1547 u90 90),(R Z5133 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2544 121),(R Z5632 u50 50),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3859,Z7090,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z707 7),(R Z4818 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1799 107),(R (R Z5254 u22 22) u53 53),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u127 Z2865 127),Z5781,(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z4095,Z7572,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,(R Z4947 u90 90),Z983,Z983⟩,⟨(R Z2079 u120 120),(R Z5398 u90 90),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3388,(R (R Z6755 u4 4) u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),(R Z4526 u38 38),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R (R Z5063 u22 22) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2382 126),(R Z5528 u53 53),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3618,Z6884,Z3618,Z3618⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4749 u76 76),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1650,(R (R Z5166 u50 50) u84 84),Z1650,Z1650⟩,⟨Z2635,(R Z5666 u50 50),Z2635,Z2635⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z7217 u28 28),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨Z768,(R (R Z4843 u50 50) u76 76),Z768,Z768⟩,⟨Z1854,(R Z5290 u22 22),Z1854,Z1854⟩,⟨(R u57 Z2941 57),(R (R Z5858 u50 50) u53 53),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4138 u84 84),Z7625,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,Z4971,Z1067,Z1067⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z5433,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨Z3446,(R Z6786 u4 4),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z365 71),Z4571,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1370,(R (R (R Z5084 u53 53) u84 84) u90 90),Z1370,Z1370⟩,⟨(R u107 Z2434 107),(R Z5566 u50 50),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3691,(R Z6922 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z649,(R (R Z4771 u22 22) u76 76),Z649,Z649⟩,⟨(R u65 Z1700 65),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),(R Z5703 u53 53),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R Z4010 u76 76),Z7347,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4866 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1914,(R (R Z5321 u50 50) u90 90),Z1914,Z1914⟩,⟨(R u57 Z3033 57),(R Z6022 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4196 u22 22),(R (R Z7764 u28 28) u108 108),(R Z4196 u22 22),(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨Z247,(R Z4407 u53 53),Z247,Z247⟩,⟨(R Z1127 u118 118),(R Z4996 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5466,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3506,(R Z6812 u4 4),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),Z4654,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5108 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5598 u38 38),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3756,Z7037,Z3756,Z3756⟩⟩,⟨⟨Z682,(R (R Z4792 u76 76) u90 90),Z682,Z682⟩,⟨(R u98 Z1755 98),(R Z5228 u22 22),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z5739 u38 38) u50 50) u53 53),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z4052 u84 84),(R (R Z7449 u28 28) u108 108),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4905 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R Z5345 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3209 126),(R Z6562 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4232 u22 22) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4255 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,(R Z4911 u84 84),Z878,Z878⟩,⟨(R u7 Z1996 7),(R (R Z5352 u38 38) u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R Z6714 u4 4),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4422,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z5006 u38 38) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2257,Z5481,Z2257,Z2257⟩,⟨Z3524,(R Z6818 u4 4),Z3524,Z3524⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5116 u38 38) u84 84),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2490,Z5609,Z2490,Z2490⟩,⟨Z3764,Z7053,Z3764,Z3764⟩⟩,⟨⟨Z689,(R Z4800 u76 76),Z689,Z689⟩,⟨(R u98 Z1760 98),(R Z5237 u22 22),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2758,Z5761,Z2758,Z2758⟩,⟨(R Z4060 u90 90),Z7482,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4288 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R (R Z4933 u22 22) u53 53),Z954,Z954⟩,⟨Z2048,(R Z5375 u90 90),Z2048,Z2048⟩,⟨Z3341,(R (R Z6738 u4 4) u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z317 7),Z4485,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z5040,Z1222,Z1222⟩,⟨Z2332,Z5513,Z2332,Z2332⟩,⟨Z3595,(R (R (R Z6852 u4 4) u95 95) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z493,(R Z4736 u76 76),Z493,Z493⟩,⟨Z1574,(R (R Z5141 u38 38) u84 84),Z1574,Z1574⟩,⟨Z2556,Z5645,Z2556,Z2556⟩,⟨Z3864,(R Z7132 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z719 7),(R Z4826 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1823,Z1823⟩,⟨(R u56 (R u54 Z2881 54) 56),Z5821,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨Z4114,(R (R Z7588 u28 28) u95 95),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4330,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1044 u22 22),Z4954,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 Z2089 57),(R (R Z5406 u50 50) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,(R Z6765 u4 4),Z3424,Z3424⟩⟩,⟨⟨Z334,(R (R Z4539 u38 38) u53 53),Z334,Z334⟩,⟨(R Z1282 u90 90),(R (R Z5071 u22 22) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2391 126),(R (R Z5536 u38 38) u50 50),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,(R Z6891 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z609,(R (R Z4755 u76 76) u84 84),Z609,Z609⟩,⟨(R Z1655 u95 95),(R (R Z5178 u50 50) u84 84),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2645,(R Z5681 u50 50),Z2645,Z2645⟩,⟨(R Z3990 u76 76),(R Z7297 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z778,(R (R Z4851 u38 38) u76 76),Z778,Z778⟩,⟨(R Z1869 u108 108),(R (R (R Z5299 u22 22) u50 50) u53 53),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2952 121),(R Z5970 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4150 u84 84),(R Z7683 u108 108),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4376,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1075,Z4981,Z1075,Z1075⟩,⟨(R u98 Z2171 98),Z5447,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3456,(R Z6793 u4 4),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z370 71),Z4623,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u123 123),(R (R Z5091 u38 38) u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2440 107),(R Z5575 u50 50),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3712,(R Z6942 u108 108),Z3712,Z3712⟩⟩,⟨⟨Z654,(R (R Z4777 u22 22) u76 76),Z654,Z654⟩,⟨(R u98 Z1740 98),(R (R Z5211 u22 22) u38 38),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2676,(R (R Z5713 u38 38) u53 53),Z2676,Z2676⟩,⟨(R Z4020 u76 76),Z7377,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4881 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1923,(R Z5330 u90 90),Z1923,Z1923⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6162,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4207 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4260 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4916 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R (R Z5357 u50 50) u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6718 u4 4),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z290,Z4431,Z290,Z290⟩,⟨(R u71 Z1158 71),Z5014,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,Z5486,Z2261,Z2261⟩,⟨Z3564,(R Z6832 u4 4),Z3564,Z3564⟩⟩,⟨⟨Z457,(R (R Z4680 u50 50) u53 53),Z457,Z457⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5122 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2505 u108 108),(R Z5613 u53 53),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3827,Z7068,Z3827,Z3827⟩⟩,⟨⟨Z695,(R Z4806 u76 76),Z695,Z695⟩,⟨(R u98 Z1764 98),(R Z5245 u22 22),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5769,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4074,(R Z7491 u28 28),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4296 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z4939 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2058,(R Z5380 u90 90),Z2058,Z2058⟩,⟨Z3376,(R Z6746 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),Z5049,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2342 u125 125),Z5519,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3610,(R (R Z6865 u4 4) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4740 u38 38) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,(R Z5149 u84 84),Z1614,Z1614⟩,⟨(R u98 Z2602 98),(R Z5656 u38 38),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3881,(R Z7163 u108 108),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4832 u50 50) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1839 u34 34),(R Z5270 u22 22),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u56 Z2888 56),Z5830,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z4124 u22 22) u84 84),(R (R Z7593 u28 28) u108 108),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4342,Z88,Z88⟩,⟨Z1053,Z4959,Z1053,Z1053⟩,⟨(R u121 Z2119 121),(R Z5420 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R Z6773 u4 4),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z342 7),Z4559,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5076 u84 84) u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z5544,Z2401,Z2401⟩,⟨Z3653,Z6896,Z3653,Z3653⟩⟩,⟨⟨Z629,(R (R Z4760 u76 76) u84 84),Z629,Z629⟩,⟨Z1659,(R (R Z5193 u22 22) u90 90),Z1659,Z1659⟩,⟨Z2655,(R Z5687 u50 50),Z2655,Z2655⟩,⟨(R Z4000 u76 76),(R Z7322 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z787,(R (R (R Z4855 u38 38) u53 53) u76 76),Z787,Z787⟩,⟨Z1900,(R Z5313 u90 90),Z1900,Z1900⟩,⟨(R u121 Z2963 121),(R Z5986 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4167 u50 50) u84 84),Z7725,(R (R Z4167 u50 50) u84 84),(R (R Z4167 u50 50) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4384,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨(R u107 Z2228 107),Z5452,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3472,(R Z6800 u4 4),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z392 1),(R Z4635 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5096 u50 50) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2459,Z5588,Z2459,Z2459⟩,⟨Z3733,Z6976,Z3733,Z3733⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4784 u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1746 98),(R Z5217 u22 22),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2686,(R (R Z5728 u38 38) u53 53),Z2686,Z2686⟩,⟨(R (R Z4027 u50 50) u76 76),(R Z7430 u108 108),(R (R Z4027 u50 50) u76 76),(R (R Z4027 u50 50) u76 76)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4887 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,(R Z5335 u90 90),Z1959,Z1959⟩,⟨(R (R Z3121 u108 108) u123 123),Z6342,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,(R Z4215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4270 u38 38) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4922 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z5363 u38 38) u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),(R (R Z6727 u4 4) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z295,Z4443,Z295,Z295⟩,⟨(R u71 Z1171 71),Z5019,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5494 u50 50),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,(R Z6837 u4 4),Z3570,Z3570⟩⟩,⟨⟨Z473,(R Z4696 u53 53),Z473,Z473⟩,⟨(R u126 Z1541 126),(R Z5130 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),Z5627,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3840,(R Z7072 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z702,(R Z4814 u76 76),Z702,Z702⟩,⟨(R Z1790 u43 43),(R Z5251 u22 22),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u127 Z2862 127),(R (R Z5775 u50 50) u53 53),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z4084,(R Z7529 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4308 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z4944 u90 90),Z971,Z971⟩,⟨Z2071,(R (R Z5393 u53 53) u90 90),Z2071,Z2071⟩,⟨Z3384,(R Z6751 u4 4),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),(R Z4515 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R (R Z5060 u22 22) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),Z5525,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3615,(R (R Z6874 u4 4) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z550,(R (R Z4745 u50 50) u76 76),Z550,Z550⟩,⟨Z1643,(R (R Z5153 u53 53) u84 84),Z1643,Z1643⟩,⟨Z2623,(R Z5661 u38 38),Z2623,Z2623⟩,⟨(R Z3975 u76 76),(R Z7167 u108 108),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4839 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1847 98),(R Z5285 u22 22),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2897 56),Z5845,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4130 u84 84),(R (R Z7601 u95 95) u108 108),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4347 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,Z4967,Z1060,Z1060⟩,⟨(R u121 Z2126 121),(R Z5425 u50 50),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3439,(R Z6782 u4 4),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z362 71),(R Z4566 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z5081 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2428 107),Z5559,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3663,Z6900,Z3663,Z3663⟩⟩,⟨⟨Z644,(R (R Z4766 u76 76) u84 84),Z644,Z644⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5198 u22 22) u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2663 u123 123),(R Z5693 u50 50),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨(R (R Z4007 u38 38) u76 76),Z7330,(R (R Z4007 u38 38) u76 76),(R (R Z4007 u38 38) u76 76)⟩⟩,⟨⟨Z799,(R (R Z4862 u50 50) u76 76),Z799,Z799⟩,⟨Z1908,(R Z5317 u90 90),Z1908,Z1908⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6006 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4191 u22 22) u90 90),(R Z7752 u28 28),(R (R Z4191 u22 22) u90 90),(R (R Z4191 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4399 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),Z4992,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z5458 u38 38) u50 50),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3501,(R Z6807 u4 4),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R Z4650 u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5104 u38 38) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5593,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3741,(R Z7023 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z679,(R (R (R Z4788 u38 38) u76 76) u90 90),Z679,Z679⟩,⟨(R u98 Z1752 98),(R (R Z5224 u22 22) u38 38),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2706,(R (R Z5734 u38 38) u53 53),Z2706,Z2706⟩,⟨(R Z4043 u76 76),Z7443,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4896 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1974 u118 118),(R (R Z5341 u38 38) u90 90),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3203 126),Z6470,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4276 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z4927 u22 22),Z926,Z926⟩,⟨Z2030,(R (R Z5368 u38 38) u90 90),Z2030,Z2030⟩,⟨Z3333,(R Z6734 u4 4),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z304 7),Z4462,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1199,Z5034,Z1199,Z1199⟩,⟨(R Z2321 u61 61),(R Z5504 u53 53),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3579,(R (R Z6843 u4 4) u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4716 u53 53),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1554,(R (R Z5134 u53 53) u84 84),Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z5634 u53 53),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3860,(R Z7097 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z710 7),(R Z4819 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1805 107),(R Z5256 u22 22),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u127 Z2866 127),(R Z5784 u53 53),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z4096,(R Z7578 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R (R Z4948 u53 53) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2080 u120 120),(R (R Z5399 u53 53) u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3390,(R Z6757 u4 4),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4530 u38 38) u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R (R Z5065 u22 22) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),Z5530,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3619,Z6886,Z3619,Z3619⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1651,(R Z5170 u84 84),Z1651,Z1651⟩,⟨Z2637,Z5667,Z2637,Z2637⟩,⟨(R (R Z3983 u22 22) u76 76),Z7232,(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩,⟨⟨Z770,(R Z4844 u76 76),Z770,Z770⟩,⟨(R u98 Z1856 98),(R (R Z5292 u22 22) u50 50),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u57 Z2945 57),(R Z5864 u53 53),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4139 u84 84),(R Z7628 u108 108),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨Z180,(R Z4355 u53 53),Z180,Z180⟩,⟨Z1070,Z4972,Z1070,Z1070⟩,⟨(R (R Z2159 u46 46) u58 58),Z5435,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3447,(R Z6787 u4 4),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z366 71),(R Z4575 u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R (R Z5086 u84 84) u90 90),Z1375,Z1375⟩,⟨(R u127 Z2435 127),Z5567,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3696,Z6926,Z3696,Z3696⟩⟩,⟨⟨Z650,(R (R Z4772 u22 22) u76 76),Z650,Z650⟩,⟨(R u65 Z1701 65),(R (R Z5203 u22 22) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),(R Z5709 u38 38),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z4011 u76 76),(R Z7357 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4876 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1919,(R Z5325 u90 90),Z1919,Z1919⟩,⟨Z3071,(R Z6026 u4 4),Z3071,Z3071⟩,⟨(R Z4199 u22 22),(R Z7768 u28 28),(R Z4199 u22 22),(R Z4199 u22 22)⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4408 u53 53),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1128 u118 118),(R Z4998 u53 53),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2253,(R Z5467 u50 50),Z2253,Z2253⟩,⟨Z3512,(R Z6813 u4 4),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5109 u50 50) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2482,(R Z5600 u38 38),Z2482,Z2482⟩,⟨Z3759,Z7038,Z3759,Z3759⟩⟩,⟨⟨Z683,(R (R (R Z4793 u50 50) u76 76) u90 90),Z683,Z683⟩,⟨(R u98 Z1756 98),(R (R Z5229 u22 22) u50 50),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2716 u84 84),(R (R Z5741 u38 38) u50 50),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z4055 u22 22),(R Z7451 u28 28),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4906 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R (R Z5346 u50 50) u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6594 u95 95),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,(R Z4235 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31989 ok31989)
