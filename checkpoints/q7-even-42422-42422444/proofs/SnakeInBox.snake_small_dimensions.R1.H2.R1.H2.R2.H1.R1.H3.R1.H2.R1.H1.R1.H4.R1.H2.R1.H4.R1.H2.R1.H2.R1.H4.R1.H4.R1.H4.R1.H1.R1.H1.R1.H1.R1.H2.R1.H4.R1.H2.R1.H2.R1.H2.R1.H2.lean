import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s14953 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130514567479771162) (lf 155653) (lf 155653)) (lf 11437512784544503578646) (lf 17249067201) (lf 7822239236948668891180)) (node (node (lf 3288473609) (lf 134702926594110) (lf 3288473609) (lf 3288473609)) (lf 59928551710733) (lf 3178833) (lf 139646433427508)) (node (lf 4228112407) (lf 6510321749) (lf 13691347020) (lf 954875277900152908)) (node (lf 1417261) (lf 974931) (lf 918828887084204072) (lf 1130493675819008012))) (node (node (node (lf 2483101701) (lf 1103492970386636836) (lf 2483101701) (lf 2483101701)) (lf 12886417560) (lf 3293449) (lf 918828888695078956)) (node (node (lf 7748434236364146507923) (lf 138001460691006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1513262256791076880) (lf 3514795) (lf 981884781439172662)) (node (lf 1581209) (lf 140202833862875) (lf 139646433263623) (lf 116555078467668)) (node (lf 3288719403) (lf 1728691) (lf 918834384642424872) (lf 1130488178797658132))) (node (node (node (lf 9740061023700435124228) (lf 1130514568285077542) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1144019871287591070) (lf 3227927) (lf 14227767348)) (node (node (lf 12282175639) (lf 138004682096728) (lf 12282175639) (lf 12282175639)) (lf 1098999269653364884) (lf 3252619) (lf 13691191372)) (node (lf 12013887651) (lf 7181492323) (lf 819738702179123224) (lf 138002266234954)) (node (lf 16040452267) (lf 2023607) (lf 954875276826345512) (lf 1130525562193559572))) (node (node (node (lf 13758734477) (lf 1130525563669954602) (lf 13758734477) (lf 13758734477)) (lf 11953868503918561476612) (lf 3309873) (lf 112157031759924)) (node (node (lf 1270064574955216906) (lf 792723700276658212) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 51133398212635) (lf 3359103) (lf 15033221216)) (node (lf 88859811120685952352403462) (lf 109412288167125515646877738) (lf 918817893578801176) (lf 16443179016)) (node (lf 12953460881) (lf 2056381) (lf 123152416636968) (lf 134700241387542)))) (node (node (node (node (lf 548899) (lf 1130534358689366042) (lf 548899) (lf 548899)) (lf 101717107859607) (lf 3187075) (lf 112161729380396)) (node (node (lf 11879456909) (lf 16443179088) (lf 11879456909) (lf 11879456909)) (lf 120960038027404) (lf 3277139) (lf 12214632502)) (node (lf 1302679) (lf 14832853205) (lf 819211) (lf 981896875664425036)) (node (lf 59926403964941) (lf 811091) (lf 94566053412904) (lf 1130507969470382092))) (node (node (node (lf 4630618117) (lf 1130525563267301412) (lf 4630618117) (lf 4630618117)) (lf 1564735) (lf 3244301) (lf 954857687056285740)) (node (node (lf 10182981059645284720644) (lf 16442392644) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1745107) (lf 3457381) (lf 1008906379203444790)) (node (lf 1843393) (lf 140202699612319) (lf 774702705502683160) (lf 1144030862041202772)) (node (lf 3154468903) (lf 958565) (lf 100063611633704) (lf 1130494775867523092))) (node (node (node (lf 352267) (lf 137999850078246) (lf 352267) (lf 352267)) (lf 21475369022) (lf 3195163) (lf 835636)) (node (node (lf 13745439023113) (lf 101166210138120) (lf 13745439023113) (lf 13745439023113)) (lf 1728663) (lf 3449251) (lf 14227898452)) (node (lf 29140078370853) (lf 107598678076771388835266596) (lf 116558433779736) (lf 134700106678280)) (node (lf 1450033) (lf 206716307144792) (lf 112157300195368) (lf 1130493676490096662))) (node (node (node (lf 81605370723245044590002182) (lf 1103486374122078256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 58829979623499) (lf 3522869) (lf 116554944118836)) (node (node (lf 981871590588432522) (lf 855785095410728998) (lf 981871590588432522) (lf 981871590588432522)) (lf 50033349713947) (lf 9328558120) (lf 983140)) (node (lf 26940786663461) (lf 7315693645) (lf 954846691000483864) (lf 16442228744)) (node (lf 3557187603) (lf 1810621) (lf 139646433263656) (lf 1103503964563554326)))) (node (node (node (node (lf 1335429) (lf 1130496975964553252) (lf 1335429) (lf 1335429)) (lf 9076626847213796245654) (lf 3260675) (lf 11543543852)) (node (node (lf 1812111379) (lf 134705074077790) (lf 1812111379) (lf 1812111379)) (lf 6376005711) (lf 3539285) (lf 7822338321638029361206)) (node (lf 12819095707) (lf 1843421) (lf 983051) (lf 112157300392012)) (node (lf 97318390292621) (lf 2023669) (lf 105557411659816) (lf 137998105182220))) (node (node (node (lf 10000375941) (lf 1103478676869480486) (lf 10000375941) (lf 10000375941)) (lf 140200686117047) (lf 3244303) (lf 1144008871808630828)) (node (node (lf 1237015) (lf 138002265997386) (lf 1237015) (lf 1237015)) (lf 48933972369429) (lf 3359083) (lf 12885721152)) (node (lf 2617548835) (lf 53332690051161) (lf 1008889885857579032) (lf 1144037459110953056)) (node (lf 7449468967) (lf 8523817079) (lf 15033172008) (lf 134702523645972))) (node (node (node (lf 1400971) (lf 1130500274902138922) (lf 1400971) (lf 1400971)) (lf 12953575601) (lf 3227943) (lf 918839882200645684)) (node (node (lf 10268893333) (lf 828753600296828940) (lf 10268893333) (lf 10268893333)) (lf 53332287332377) (lf 3187075) (lf 139652204838996)) (node (lf 94569074278532) (lf 1612353545167495266) (lf 10201530392) (lf 137999044263944)) (node (lf 11215841098488869093392) (lf 1007707) (lf 116554944118824) (lf 1103478675795738646))) (node (node (node (lf 1302667) (lf 1130514568956166192) (lf 1302667) (lf 1302667)) (lf 99740291179273090748661770) (lf 3350935) (lf 1008926169741606964)) (node (node (lf 12684845205) (lf 101166210547750) (lf 12684845205) (lf 12684845205)) (lf 9224371956933029675210) (lf 11543085063) (lf 17046683754)) (node (lf 1333091880732508196) (lf 69826438324327) (lf 83569729634328) (lf 16442392584)) (node (lf 1387172460461703188) (lf 14093884496544902529086) (lf 864785690750517292) (lf 1130493676758532122)))) (node (node (node (node (lf 89070240874628) (lf 101166076616740) (lf 89070240874628) (lf 89070240874628)) (lf 12886417590) (lf 3178761) (lf 7822284272944942678060)) (node (node (lf 5570256915) (lf 1103492972131467326) (lf 5570256915) (lf 5570256915)) (lf 7449862223) (lf 3277151) (lf 954863183272247350)) (node (lf 14966841503) (lf 1826911) (lf 981896878281670732) (lf 981901275053113428)) (node (lf 846773498580123788) (lf 2056439) (lf 6711312424) (lf 1130534357749841932))) (node (node (node (lf 188423) (lf 1103486373450989606) (lf 188423) (lf 188423)) (lf 140200551833759) (lf 3195157) (lf 1008906378532012084)) (node (node (lf 10256632915856673923078) (lf 16845045840) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 48933972254741) (lf 3285391) (lf 119860458373196)) (node (lf 11476967587) (lf 1585320401323098192) (lf 100065759117336) (lf 139646433312868)) (node (lf 12819243183) (lf 8523800631) (lf 918839882200645672) (lf 134700107169812))) (node (node (node (lf 81000834017446539126980612) (lf 1130514568553513002) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 5570601027) (lf 3244331) (lf 954875276826345524)) (node (node (lf 101165338640532) (lf 828753601236353050) (lf 101165338640532) (lf 101165338640532)) (lf 1794139) (lf 3416479) (lf 14630600794)) (node (lf 11544076420) (lf 61030076604459) (lf 864774698050256920) (lf 137999849668616)) (node (lf 12953460911) (lf 893021) (lf 1144030862041055272) (lf 1130507970141470742))) (node (node (node (lf 1187857) (lf 138000521166896) (lf 1187857) (lf 1187857)) (lf 14631395466) (lf 3547567) (lf 123153356161076)) (node (node (lf 990895282450497676) (lf 111063023157322) (lf 990895282450497676) (lf 990895282450497676)) (lf 1810525) (lf 1144008871808172039) (lf 954868681233039424)) (node (lf 783720904639398026) (lf 1958065) (lf 94561490010152) (lf 1103463281961631756)) (node (lf 34638307680295) (lf 9445881521099734106302) (lf 1008900880973856812) (lf 134702523695130))))) (node (node (node (node (node (lf 286725) (lf 137999044706330) (lf 286725) (lf 286725)) (lf 11437512780695877238806) (lf 2105569) (lf 8264961094718503436332)) (node (node (lf 5435957257) (lf 138001461477438) (lf 5435957257) (lf 5435957257)) (lf 44535388872717) (lf 3211601) (lf 105565330604086)) (node (lf 6375596055) (lf 6510321741) (lf 14228217940) (lf 954875278302806092)) (node (lf 26941055131685) (lf 974899) (lf 954857684640038952) (lf 1130496974353940492))) (node (node (node (lf 4630585349) (lf 134701180911652) (lf 4630585349) (lf 4630585349)) (lf 12953559213) (lf 3326217) (lf 918828889097732140)) (node (node (lf 1220629) (lf 1130525565012131902) (lf 1220629) (lf 1220629)) (lf 1728595) (lf 3375461) (lf 9371927874227233570870)) (node (lf 1843353) (lf 17114603743) (lf 10200875032) (lf 116555346903124)) (node (lf 3288719399) (lf 9224480056518695862450) (lf 954863182198259752) (lf 1103472078591655956))) (node (node (node (lf 9740061028098951421958) (lf 134701315129382) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1144019320927797406) (lf 3277079) (lf 14630469684)) (node (node (lf 12282159251) (lf 1130534363252768862) (lf 12282159251) (lf 12282159251)) (lf 134154714497172) (lf 3375481) (lf 139651667968076)) (node (lf 15235113123) (lf 13134604257418382426180) (lf 9371765728147973521432) (lf 138003608412254)) (node (lf 12819226791) (lf 1693419988264583256) (lf 981896874993221672) (lf 1130534358286712852))) (node (node (node (lf 253969) (lf 1130534359763107882) (lf 253969) (lf 253969)) (lf 11953940561512599404548) (lf 3391797) (lf 1144026463994478644)) (node (node (lf 10404368998033136959498) (lf 828755801064947750) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 52232909905995) (lf 3383707) (lf 15033253984)) (node (lf 100067236438178) (lf 7315742821) (lf 918817894920978456) (lf 16845832200)) (node (lf 864788446912544912) (lf 2105589) (lf 1144037459110920232) (lf 137998776270870)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103473179177041956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7010591510958326464662) (lf 3195139) (lf 116559775957036)) (node (node (lf 1450129) (lf 16443179096) (lf 1450129) (lf 1450129)) (lf 120960038027404) (lf 3391829) (lf 12214681654)) (node (lf 1564831) (lf 1810651) (lf 835595) (lf 981896877006602316)) (node (lf 26941055082509) (lf 811059) (lf 1144008871808172072) (lf 134699570200588))) (node (node (node (lf 2483200005) (lf 1103512761596231716) (lf 2483200005) (lf 2483200005)) (lf 69823350956087) (lf 3326221) (lf 1008900881242652716)) (node (node (lf 10268876947) (lf 138004682096708) (lf 10268876947) (lf 10268876947)) (lf 14698586323) (lf 3506533) (lf 100062672486454)) (node (lf 12953264273) (lf 17114587295) (lf 9371720692151699734552) (lf 1144030862041235540)) (node (lf 4228243499) (lf 958549) (lf 13690830888) (lf 1130496974890811412))) (node (node (node (lf 614411) (lf 1103503965637296166) (lf 614411) (lf 614411)) (lf 21475369008) (lf 3244315) (lf 868404)) (node (node (lf 48929945346069) (lf 91265370996744) (lf 48929945346069) (lf 48929945346069)) (lf 1826967) (lf 3473785) (lf 14227914836)) (node (lf 55528357437477) (lf 13134604257418382180388) (lf 123155503644696) (lf 137998641561608)) (node (lf 26941189365801) (lf 2056315) (lf 1144026463994478632) (lf 1103473178237517846))) (node (node (node (lf 1187979) (lf 1130507971886301232) (lf 1187979) (lf 1187979)) (lf 58829979639883) (lf 3359031) (lf 116555078336564)) (node (node (lf 1269909) (lf 101166210383910) (lf 1269909) (lf 1269909)) (lf 104576584825608357357961290) (lf 1138728) (lf 17046683748)) (node (lf 22542605918217) (lf 7315693613) (lf 1008889886126374936) (lf 138002265882632)) (node (lf 12282388643) (lf 1153058959936684220) (lf 139646433312808) (lf 1130525562327777302)))) (node (node (node (node (lf 1204363) (lf 1103478676735262756) (lf 1204363) (lf 1204363)) (lf 9076653869361651826838) (lf 3293443) (lf 11543593004)) (node (node (lf 5570207763) (lf 138003608961118) (lf 5570207763) (lf 5570207763)) (lf 7449747535) (lf 3277145) (lf 8265060179407863906358)) (node (lf 14966579355) (lf 14832804045) (lf 1138808) (lf 1144026463994675276)) (node (lf 95119232770189) (lf 2056437) (lf 112155286732840) (lf 134699570364428))) (node (node (node (lf 11074117765) (lf 1130500274633703462) (lf 11074117765) (lf 11074117765)) (lf 140200686117039) (lf 3260687) (lf 94566053920812)) (node (node (lf 84022336846697872777953286) (lf 1130525565817438282) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 51132995625029) (lf 3391851) (lf 12885770304)) (node (lf 2885984291) (lf 53332690018385) (lf 83569595023384) (lf 1144037459110969440)) (node (lf 7449600047) (lf 8121147495) (lf 819240) (lf 1130507970007253012))) (node (node (node (lf 1663115) (lf 138001058709546) (lf 1663115) (lf 1663115)) (lf 12953526449) (lf 3309863) (lf 954868679756480564)) (node (node (lf 101715094462613) (lf 101164465717260) (lf 101715094462613) (lf 101715094462613)) (lf 66526426865689) (lf 3219847) (lf 123159932829786)) (node (lf 11544076450) (lf 61030211084331) (lf 139648178307096) (lf 134701180551176)) (node (lf 11215908654132681310224) (lf 2089211) (lf 116555078336552) (lf 1130500273559961622))) (node (node (node (lf 1433739) (lf 134701986218032) (lf 1433739) (lf 1433739)) (lf 99740291233317385788735498) (lf 3408193) (lf 119853479051316)) (node (node (lf 1220749) (lf 999900283486847014) (lf 1220749) (lf 1220749)) (lf 9224371956933029675162) (lf 11543863340) (lf 17046683768)) (node (lf 1400875) (lf 69826438324303) (lf 1143997876692353048) (lf 134705073340424)) (node (lf 11363716796102272647188) (lf 14093884496544902398014) (lf 918828887084269612) (lf 1130494776270176282)))) (node (node (node (node (lf 1089541) (lf 138001058660388) (lf 1089541) (lf 1089541)) (lf 105565532897432) (lf 3211529) (lf 864785693166534700)) (node (node (lf 10134659219) (lf 1130514569895690302) (lf 10134659219) (lf 10134659219)) (lf 12396644407632502292496) (lf 3318163) (lf 954863183406465078)) (node (lf 1581215) (lf 69825498701915) (lf 112159515033676) (lf 9371927890719907987540)) (node (lf 846771849111306380) (lf 2023603) (lf 8053489704) (lf 1103464382010146836))) (node (node (node (lf 319495) (lf 1130507971215212582) (lf 319495) (lf 319495)) (lf 864796144030826654) (lf 3277077) (lf 100062269456436)) (node (node (lf 10256632915856606773254) (lf 138003608223824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 102762974726248130400632900) (lf 3482023) (lf 123158993305676)) (node (lf 12013838499) (lf 140752589668572) (lf 7822239225953552613400) (lf 137999045009434)) (node (lf 16040468655) (lf 7986798647) (lf 954868679756480552) (lf 137998642053140))) (node (node (node (lf 11611021453) (lf 138000118448170) (lf 11611021453) (lf 11611021453)) (lf 55531042021443) (lf 3309867) (lf 981896874993221684)) (node (node (lf 1269787) (lf 828753601907441700) (lf 1269787) (lf 1269787)) (lf 52233044189259) (lf 3441021) (lf 14630715482)) (node (lf 1368103) (lf 58830516477995) (lf 864774698452910104) (lf 138000118136840)) (node (lf 106114751766673) (lf 1711434936395595868) (lf 1008926169741606952) (lf 134700241289238))) (node (node (node (lf 1140957193) (lf 1103503966308384816) (lf 1140957193) (lf 1140957193)) (lf 1679437) (lf 3195205) (lf 1144037459110920244)) (node (lf 2080595991) (lf 6510321755) (lf 9328951348) (lf 1008911876358930496)) (node (lf 95669055742090) (lf 17181819056) (lf 819749693805658152) (lf 1103464381473275916)) (node (lf 34638307581975) (lf 9445881521099733975230) (lf 94566053478444) (lf 138001058578458))))) (node (node (node (node (node (lf 286739) (lf 137999044771866) (lf 286739) (lf 286739)) (lf 105015777091751) (lf 2105537) (lf 819749696892747820)) (node (node (lf 5436219409) (lf 16443179076) (lf 5436219409) (lf 5436219409)) (lf 14765629642) (lf 3244369) (lf 112162400469046)) (node (lf 6375858207) (lf 6241820749) (lf 14630871130) (lf 954875279242330188)) (node (lf 26941055131661) (lf 1007715) (lf 1008900880973791272) (lf 1130500272888872972))) (node (node (node (lf 1409392645) (lf 134701180977188) (lf 1409392645) (lf 1409392645)) (lf 1581245) (lf 3178765) (lf 9371864818334892130348)) (node (node (lf 46732801155093) (lf 1130534361105285182) (lf 46732801155093) (lf 46732801155093)) (lf 6107603027) (lf 3391845) (lf 1008906378800791606)) (node (lf 1581201) (lf 17114587355) (lf 83569594925080) (lf 1144030862041186388)) (node (lf 4228259887) (lf 2007157) (lf 1008906378532012072) (lf 1130493676355878932))) (node (node (node (lf 106507) (lf 137999850012710) (lf 106507) (lf 106507)) (lf 1581121) (lf 3293463) (lf 15033172020)) (node (node (lf 819742003801809042) (lf 101166075904008) (lf 819742003801809042) (lf 819742003801809042)) (lf 1098999269653364884) (lf 3408249) (lf 119860995244116)) (node (lf 1351717) (lf 13134604257418382426148) (lf 105563317338136) (lf 134699569741832)) (node (lf 16040452263) (lf 206716307161204) (lf 1008918473160097832) (lf 1130488178931875862))) (node (node (node (lf 253963) (lf 134702523875376) (lf 253963) (lf 253963)) (lf 11953940565910645915652) (lf 3424565) (lf 981901273039798324)) (node (node (lf 10671579283) (lf 828759099599880230) (lf 10671579283) (lf 10671579283)) (lf 52232909905947) (lf 3441023) (lf 15033368672)) (node (lf 11678310562) (lf 7315742797) (lf 8265096191712208519192) (lf 134702925594632)) (node (lf 1466419) (lf 2007261) (lf 7114358824) (lf 134700241453078)))) (node (node (node (node (lf 1138821) (lf 1130494776941264932) (lf 1138821) (lf 1138821)) (lf 9076653869361651925158) (lf 3227907) (lf 119858310889516)) (node (node (lf 1204243) (lf 12349038680) (lf 1204243) (lf 1204243)) (lf 14765629580) (lf 3424597) (lf 12214796342)) (node (lf 1826975) (lf 15101305045) (lf 868363) (lf 9371927886321861476428)) (node (lf 59926672416805) (lf 679987) (lf 100059182432296) (lf 1103492968776024076))) (node (node (node (lf 4630683653) (lf 1130534359360454692) (lf 4630683653) (lf 4630683653)) (lf 11732417495893667069982) (lf 3162383) (lf 94565114347564)) (node (node (lf 14295441557) (lf 138002265931850) (lf 14295441557) (lf 14295441557)) (lf 1794259) (lf 3539301) (lf 116561118134336)) (node (lf 15101075609) (lf 1144037465621479582) (lf 10200973336) (lf 123152148234336)) (node (lf 7449468971) (lf 958517) (lf 14227767336) (lf 1103478675661520916))) (node (node (node (lf 1155211) (lf 1130525563401519142) (lf 1155211) (lf 1155211)) (lf 106115691389105) (lf 3293467) (lf 983092)) (node (node (lf 48929945346057) (lf 101166881308680) (lf 48929945346057) (lf 48929945346057)) (lf 135254830104726) (lf 3506553) (lf 14227947604)) (node (lf 55528894308389) (lf 61029808365607) (lf 10201366552) (lf 134700240912392)) (node (lf 35737416605737) (lf 1040507) (lf 981901273039798312) (lf 1130494776001740822))) (node (node (node (lf 1302673) (lf 134701986119728) (lf 1302673) (lf 1302673)) (lf 58829979607107) (lf 3277119) (lf 116556286296116)) (node (node (lf 1269901) (lf 909828290939273254) (lf 1269901) (lf 1269901)) (lf 104576584816600607743361050) (lf 9328951336) (lf 983142)) (node (lf 26940786663433) (lf 7315497005) (lf 1008889886260592664) (lf 16442327048)) (node (lf 29140480991253) (lf 69826438225983) (lf 819749693805723692) (lf 1130534358420930582)))) (node (node (node (node (lf 1335435) (lf 1130500274499485732) (lf 1335435) (lf 1335435)) (lf 9076653868811560468630) (lf 3318163) (lf 11543707692)) (node (node (lf 1812127763) (lf 138004682702958) (lf 1812127763) (lf 1812127763)) (lf 6375989323) (lf 3391835) (lf 918834386253217846)) (node (lf 12819095703) (lf 1810645) (lf 17046790270) (lf 1144026463994724428)) (node (lf 97318390243469) (lf 2007251) (lf 116553870114856) (lf 1103503963892465676))) (node (node (node (lf 11074183301) (lf 134702523793446) (lf 11074183301) (lf 11074183301)) (lf 140200686117023) (lf 3293455) (lf 12214255668)) (node (node (lf 10256524826167014998022) (lf 1130534361910591562) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 51133264076869) (lf 3441003) (lf 12885884992)) (node (lf 2886000675) (lf 12986944728738600517712) (lf 83569729241112) (lf 8053899364)) (node (lf 11879702699) (lf 8121147447) (lf 868392) (lf 134700107071508))) (node (node (node (lf 9887652990688889487364) (lf 1130507971483648042) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 9445602264933595545776) (lf 3408169) (lf 1008911876090232884)) (node (node (lf 12416393367) (lf 828753600833699860) (lf 12416393367) (lf 12416393367)) (lf 66526963769369) (lf 3375485) (lf 14630551642)) (node (lf 94569074278532) (lf 59930564976683) (lf 7822284261949826400280) (lf 137999715434504)) (node (lf 106114751783085) (lf 2056411) (lf 116555346772008) (lf 134702523662358))) (node (node (node (lf 1433759) (lf 138000521101360) (lf 1433759) (lf 1433759)) (lf 119860459298954) (lf 3440961) (lf 123152013983796)) (node (node (lf 1548429) (lf 1071957877524906022) (lf 1548429) (lf 1548429)) (lf 9224371956933029609626) (lf 918828891312324652) (lf 918839883811356736)) (node (lf 10994466657705893576714) (lf 17114718383) (lf 1143997876692369432) (lf 138003608223752)) (node (lf 1387172460461588500) (lf 140203773386943) (lf 954857684640104492) (lf 1130496975293464602)))) (node (node (node (node (lf 872488965) (lf 1130507971080994852) (lf 872488965) (lf 872488965)) (lf 12416630936) (lf 3227913) (lf 864785693569187884)) (node (node (lf 10403094675) (lf 138001460625470) (lf 10403094675) (lf 10403094675)) (lf 1513254010252525584) (lf 3440993) (lf 954863183674900534)) (node (lf 1843359) (lf 12913153249393756454942) (lf 981901276328181844) (lf 1008922871475208276)) (node (lf 846773498580074636) (lf 2056403) (lf 139646432870440) (lf 1130485979774369812))) (node (node (node (lf 79790579942186610048679940) (lf 134701315031078) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1144019871287656622) (lf 3162391) (lf 12885426228)) (node (node (lf 100615582834835) (lf 138004682096720) (lf 100615582834835) (lf 100615582834835)) (lf 102762974726248130400632852) (lf 3359091) (lf 13691027532)) (node (lf 15235063971) (lf 6913040483) (lf 8264961083723387158552) (lf 138000521404464)) (node (lf 11745452199) (lf 2089207) (lf 105559827677224) (lf 134700107235348))) (node (node (node (lf 112711552868493) (lf 134701583630378) (lf 112711552868493) (lf 112711552868493)) (lf 55531042086981) (lf 3178801) (lf 1008918473160097844)) (node (node (lf 1270031589404983306) (lf 747687704002871332) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 52233044189211) (lf 3473789) (lf 139652607492186)) (node (lf 88858040197222780681601030) (lf 109412288176133265261609034) (lf 7822338305145354944536) (lf 134701985955848)) (node (lf 12953460909) (lf 2105595) (lf 119853479051304) (lf 1103492969447112726))) (node (node (node (lf 3288473613) (lf 1130525564072607792) (lf 3288473613) (lf 3288473613)) (lf 44535388921925) (lf 3227973) (lf 8053882932)) (node (lf 4228112411) (lf 6241869909) (lf 12214255623) (lf 105560230625344)) (node (lf 94569476931722) (lf 1007735) (lf 11543085096) (lf 1130485979237498892)) (node (lf 65425170161703) (lf 2105599) (lf 1144008871808237612) (lf 1130507970409906202))))) (node (node (node (node (node (lf 548883) (lf 1130525562596212762) (lf 548883) (lf 548883)) (lf 105015777091735) (lf 17248821441) (lf 819749697295401004)) (node (node (lf 1187981) (lf 138002266783818) (lf 1187981) (lf 1187981)) (lf 13758972044) (lf 3342673) (lf 119858981978166)) (node (lf 1302683) (lf 15101305051) (lf 15033524320) (lf 9371900864724097204300)) (node (lf 59926672416811) (lf 1007667) (lf 94564711235624) (lf 134702523580428))) (node (node (node (lf 2483134469) (lf 1103503965503078436) (lf 2483134469) (lf 2483134469)) (lf 1548461) (lf 3195149) (lf 954857685714108460)) (node (node (lf 10182981044251920580612) (lf 138002265882692) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12470404363979179180050) (lf 3424613) (lf 1008906378935009334)) (node (lf 1843345) (lf 14967070879) (lf 94568200896536) (lf 116555346919508)) (node (lf 7449485359) (lf 991349) (lf 100062269456424) (lf 1103473178103300116))) (node (node (node (lf 221195) (lf 134701315194918) (lf 221195) (lf 221195)) (lf 175926223028272) (lf 3162395) (lf 819252)) (node (node (lf 1253401) (lf 90165859352584) (lf 1253401) (lf 1253401)) (lf 134155184283796) (lf 3424633) (lf 123159530176596)) (node (lf 55528894275619) (lf 13134604253569890156580) (lf 112160387203096) (lf 137998104625160)) (node (lf 16040583343) (lf 1693419988264583256) (lf 112156897542184) (lf 1103472078725873686))) (node (node (node (lf 385055) (lf 138001058758704) (lf 385055) (lf 385055)) (lf 1663051) (lf 3473717) (lf 1008922871206674484)) (node (node (lf 14698143899) (lf 792724799788285990) (lf 14698143899) (lf 14698143899)) (lf 52232909840411) (lf 3539327) (lf 868452)) (node (lf 12215238823) (lf 7315742765) (lf 954846690597830680) (lf 138001460477960)) (node (lf 3691421747) (lf 2007229) (lf 8053882920) (lf 137998776336406)))) (node (node (node (node (lf 1204357) (lf 1103475378200330276) (lf 1204357) (lf 1204357)) (lf 9076653869361651925142) (lf 3252619) (lf 123156845821996)) (node (node (lf 1543675923) (lf 16845832280) (lf 1543675923) (lf 1543675923)) (lf 5436465227) (lf 3490133) (lf 139650191573046)) (node (lf 10671579287) (lf 15101305037) (lf 1138794) (lf 1008918473428697164)) (node (lf 97318390292645) (lf 111830139851395718072385586) (lf 426024) (lf 134699570298892))) (node (node (node (lf 4630814725) (lf 1130496976098770982) (lf 4630814725) (lf 4630814725)) (lf 11732696719070564040734) (lf 3211535) (lf 94566053871660)) (node (node (lf 954846693886673028) (lf 134703731114058) (lf 954846693886673028) (lf 954846693886673028)) (lf 1744981) (lf 3408231) (lf 123158187999296)) (node (lf 1335331) (lf 1843297) (lf 954846689523826712) (lf 123152416669792)) (node (lf 4228243495) (lf 2007253) (lf 14630469672) (lf 1130500273425743892))) (node (node (node (lf 1269899) (lf 1130534359494672422) (lf 1269899) (lf 1269899)) (lf 12953575609) (lf 3162407) (lf 17046683700)) (node (node (lf 48929945329673) (lf 96762929217544) (lf 48929945329673) (lf 48929945329673)) (lf 66526963769429) (lf 3539321) (lf 14228062292)) (node (lf 55528894341157) (lf 65428391780391) (lf 10201415704) (lf 137998775795720)) (node (lf 91880723694654925561987088) (lf 1007723) (lf 1008922871206674472) (lf 1130496975025029142))) (node (node (node (lf 1433745) (lf 1103492971191943216) (lf 1433745) (lf 1433745)) (lf 99739700883462732043010058) (lf 3309887) (lf 1144030862041055284)) (node (node (lf 10403094669) (lf 101166210482214) (lf 10403094669) (lf 10403094669)) (lf 122610245001371) (lf 94567328546860) (lf 983146)) (node (lf 26940786647049) (lf 1957999) (lf 1008889886529028120) (lf 16844980232)) (node (lf 1387172460461703204) (lf 14093884496544902529118) (lf 11543150636) (lf 1103472078994309146)))) (node (node (node (node (lf 1335443) (lf 134702523777060) (lf 1335443) (lf 1335443)) (lf 106115288719513) (lf 3449251) (lf 139649520484396)) (node (node (lf 3422773267) (lf 138001460527166) (lf 3422773267) (lf 3422773267)) (lf 7449731147) (lf 3440987) (lf 8265096208204882935862)) (node (lf 14966579351) (lf 1810637) (lf 954875280517398604) (lf 981901273710936148)) (node (lf 846773498580123812) (lf 2007219) (lf 123151745187880) (lf 1130525561656688652))) (node (node (node (lf 73735) (lf 138001058676774) (lf 73735) (lf 73735)) (lf 140200551833775) (lf 3178773) (lf 954863182198259764)) (node (node (lf 10256632912558071889926) (lf 16442392656) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 51133264076821) (lf 3457387) (lf 116561923440716)) (node (lf 11208532131) (lf 1585320401457348696) (lf 1143997876691959832) (lf 8053932132)) (node (lf 11879702695) (lf 8523800679) (lf 983080) (lf 1130514567077117972))) (node (node (node (lf 9887797105876965343236) (lf 1103492970789290026) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 5033730115) (lf 3195179) (lf 105559827677236)) (node (node (lf 12416393365) (lf 828753600967917590) (lf 12416393365) (lf 12416393365)) (lf 1549304248486494232) (lf 3391869) (lf 14630568026)) (node (lf 11074289796) (lf 61030076801067) (lf 8265006119719660945432) (lf 134701314785288)) (node (lf 11879702701) (lf 1007725) (lf 116556286296104) (lf 138001058545686))) (node (node (node (lf 95668115996810) (lf 134701986283568) (lf 95668115996810) (lf 95668115996810)) (lf 13691871370) (lf 3522881) (lf 123152148201524)) (node (node (lf 1810573) (lf 101166478983210) (lf 1810573) (lf 1810573)) (lf 9224362949183415074970) (lf 94567328989228) (lf 954868680830386240)) (node (lf 10994736874783047434250) (lf 17047609518) (lf 1143997876692402200) (lf 138004682096648)) (node (lf 1499191) (lf 9445881521099734106334) (lf 981879282806980652) (lf 1130500273828397082)))) (node (node (node (node (lf 1409359877) (lf 134701180813348) (lf 1409359877) (lf 1409359877)) (lf 105565532897432) (lf 3260681) (lf 9371810775139363586092)) (node (node (lf 10403111059) (lf 134702925807678) (lf 10403111059) (lf 10403111059)) (lf 12396644407632502292496) (lf 3490145) (lf 9371900852629469298742)) (node (lf 1253521) (lf 15101321435) (lf 1144030862041055239) (lf 1008922871877861460)) (node (lf 1433647) (lf 2056371) (lf 12214255656) (lf 1103466581033435156))) (node (node (node (lf 9739988966106397196292) (lf 1103492970520854566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1144019871287656606) (lf 3211543) (lf 13690830900)) (node (node (lf 10671562903) (lf 134705073340504) (lf 10671562903) (lf 10671562903)) (lf 134155184283858) (lf 3391859) (lf 13691076684)) (node (lf 11476983971) (lf 7181475939) (lf 819738701776470040) (lf 16442679364)) (node (lf 12819226795) (lf 17114783927) (lf 105560230330408) (lf 1103503964429336596))) (node (node (node (lf 13758472325) (lf 138000118513706) (lf 13758472325) (lf 13758472325)) (lf 55531042021381) (lf 3244337) (lf 112156897542196)) (node (node (lf 10404368998033136959498) (lf 828759099465662500) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 51133398278219) (lf 3539325) (lf 15033204832)) (node (lf 88859811084653856798556166) (lf 109412288176133265261609002) (lf 8265060162915189489688) (lf 138000520839176)) (node (lf 11879686289) (lf 2056413) (lf 123152013983784) (lf 1130514567211335702))) (node (node (node (lf 5435957261) (lf 1130534360165761072) (lf 5435957261) (lf 5435957261)) (lf 44535388921869) (lf 3195211) (lf 139646433263668)) (node (lf 6375596059) (lf 6241869901) (lf 12214951990) (lf 1144019866924908608)) (node (lf 95668988559498) (lf 974947) (lf 864785690750451752) (lf 1103472078054785036)) (node (lf 11437512784544503578662) (lf 17249067233) (lf 100067101294636) (lf 1103492969715548186))))))
set_option maxRecDepth 524288 in
private def p14953 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c1f0839f073203b44a58215037a06640db81648f4b0e9c4c5413f8f420454027810711fa03b400b813e8f43045449787a10ff61f244bc85b502260e7c1cc80ed01d61e94064881b0a9e048408f890d042a184c3c087f1102924364a28205102a05b440647fb822a044c3fd8151105b24bc1cf8399002e04dc41682149217033c066879c9023073412547fb809e0f54007810701d11fc60db81e28f4316d40a28115009e041c47e80ed002e192c0a48613027f0f840ce819b036a05fa08ac751027e04543fb81130b6a05b43fd87f304121f1440280cd0a9d04fe40887a101ae1fea08ac751022a260c08a8113073e0e6409f8253041d04fe08a8113073e0e6409f8253041904fe08982090ff5046624384710855045609f839907a60e740dc8241022a0464166413f90221e8408985b507be0e4c1cf8399073a022c09f820d0fe626140b5809b01a61fc444bc035057e02ba09fc1b710221e841f081e302ca04dc09f80f30335204608981f70b6a028c48580c70ff603543e287510072007c44b87fd0202204421e84d1083200fc0418802912f08144a2889688eb131c23a490b8ff608844858750837b04fc0de817e9217044c3fd85b50a9e03243e2820904a6225e3f9816d0fed00ce01980f88f830f14371c3db098a136426b41138f82225c3e281130583026c06881090189044e44b811313021acc1ef8393073a04a437182c1100a1b3416786ee912f03ac1ef8393073a0b0449787c10f3a044c4c086b30d9a192c05281210a9d1f0608989810d660484345811303f6260435985b50f821fec3f9825312a21fdc0e281630ea204dc0b787f08f8303ac44b83d50db224341e9810702521b8c18d832d0f81225e325854f07be0e4c1ce80a3014a0b0436641139266261c3fe80b102261ecc1ef8393073a228416086cd0572225a089c39d013a23f4089890a926716d41e9823d1312044412181c3037224cc4a4883710ce05a440d493387a624ca4c5c3b1078925263fd8945105a03b400b800f1292054224ac4d90929262612787fa898f13242634435886a01a24c3c7fd125e1f62245c4d9091526064c0890c930b1fcc3fe839f07321f1410a81fb0d15260e12687fa930308ac345497f926208ac0e9497d91360a5c4524979809e25e24bdc111048525e60be817b002e01d447e492f821e24ba48bc01d003e1e2407787b289c3138c2708916887310e4269841a92ef1fd41ac8800921324243a84975838e25ce1e98376928725440e38942902302cc04a808f0f411e0640887810f05103e1ea891110b1102601d81a700d210c42078451085a102422e8972924701440df817b02fe0604097892292e70f4c49881f7047a09140e94971898211424b7c0c9016525b6040807d0e8d25ae0b4816d0ea920460c58185102125a6260841c92bf00ec0b6895e92cf00e405a496587aa0a5c488884088c300e42304963810a01a24b0c3d512211e060c1878092bf007c01e495d89a6109a495c92b03a113561c783db09aa12f24adc2cb1175256621684d10849255e00b817e925f013c4974955922220024a9c03d000202ca4a8c3dd06f52536260844088c301a4218840f088202ea20ac41508c124f602380490fe924b604380769253134421e487f80d224a420c479987a60934102823c8327064c4a2887e8327064c3cc83e10392065c0df89431129248e0d1803b07a601a44968431048a103c11e845103ee05720c9c10b0325248649e844e8327248c0fb894d0f32065443f8777010200dc0c9886303420f4c4908241038603cc42787c302da24c400f844f0812106401e88950192081c3f6494f89a2113a4a6c799129725144a4c3e10332067402881bf128f04e40bf494582160f4c0dc825104811e6644a879912870f4c085824f0481250603484311273103c22080b4905b044447e479987a624cc0ac8863127206e443f8183105a06143cc81c3109e01d40fb82070fda00cc0a8801711fa03cc404809501f600ec3e187770192007c0b68081127f02cc01e843d127b134420c493b89a610e249cc93b112a093443f810b0afa0f4c0a9882d02d2213c49c8205048524ee08583d3048224e62be81c30372213c43f816902a620b20acc05102b112ce26c84b2926f114c0348415086924be1ea892e82b306fc0bd415382a600440ac493587a6081c499c24f047924c609a815c925f027c074492d839e24ae034845d12531344216492787aa0a54492c9111169248e1e9823d1243093c44a491f826e059247ec3d5009e03a211fc3b111f908f611f8075047907ae1e08217018207ac107491d875e0c4c15f491b824a01da48cc0c10421245e1d8891688c7131420bc4d908c504ee263841708ea091a00cc13b00310fce1dc83f288d7138c23540ad875e0aa418a80ad0581245e1e683f288cb0c541f5413d83e20f6c09e8464891b13242464915899211920f0c1e103b201da489c22507d50cd619a849d898e132424e491180a609e2487c3db094e04f626484da827704ec09e83a2853f0a3c14f490d87a61bc213ac05304e9242e1cc82cc92131dac173877488e70f6c12384d709b211ca483c317044e0faa482c39d072a089418b83ea89ab138c26a4903838205ea480c3a7078a0d1447fc4c5094b136425248fd878a0fc426188fb89c613821e3c3a7076a0f1a1e1c3a70785) (q (ReplayFast.packedGroup 6 0x1414b828f04d602e40e788bc81730f541e9839d065a08a418c839f07320b2c10a89810d6604b42a781bd019a22e2002c0b9035603f40c38047006e01a4217843109a613042248457088205dc00282cb0fbe025405a80cd116105de05c81ab008e03f401b80690862130422081870366073c097817702fa0b2c3ef41cf87a60d320d9c0370366025405a80cd118105de1ea818707a60e74196832f017206ac02380fd006e01a421884c1088210bc2698457085a13442408319025e04d40bb826902fa0a7c0dec95b0fc506ce16587ec82fb03f402381ce800b06ac07e8047000902e61ea8911037a02e41498297115902e60de81b301fa061c023803700d210c426084410172243416587cf012a02d4066885e817306f40c3824d069e061c07e81b3008e00dc03484310982110405c812f806e0b2c3e68095016a033442440b980a206cc01b806908621304220842d09a2117411482cb017205b4097835702f904be21884c108a210b42688419006e04bc09c815d03f60b9c3e440b9806e01d443c87d3019a02e21a7c051073a06d4174c08b00ed09360d9804701fa20bc165824c837b061c17488b5037a0a3c45e41bd90c601440de884f045221fc07e80470596073c3f642e987a60ba41a6c1c506ed0ba607e837905c20b2c121882f10be21443e780cd02da07ec0ea42e1834a06bc419424d839e1f3a121c3d303fb07041bb41cf812a07ec230418787aa24440fe8187010622ea0d8c1b51265061e0c381fd118622cc17088a3036221841ac81cf109a1e644a841cf83fa073c43e816d0b69073e1ce83d30372093412041b1873a00dc1e98051037a06fc0ac884d02fe090c1208181036204bc09c81f7048a20a40b5815d089e134422e81cf12710b860c381fd11860a5c023803701fa06cc034842f09a6112422b82e1121a2184002c35900090b860c381fd11860a5c02380fd006e06cc034842f09a6115c42682e110c20d6409a817685c307f4426818711860a5c02380fd006e06cc03482e105d20d4c43e816d00a206cc0348431098211443a183cb125606040be812f0272057c0ae8829069e0d340fc818d09a90d4e028842d09a210940fe8047036a24cc0bd83930f2d0b9e010804083fb0f5448881fc8327064c45242dd803a01620fec18705ce22d40a880ff008e00dc456808305ba067c0348433097211b41a9885903fa226c0e181b9108221c40b6840883fb0f740fe81b706f507f617381fd11690d4e1ee81b506f50b761738187073a0b7444d894512a10b7645a83d307ba0fb428a807701160dea0fec0ff035a0d4a0c3c3d512220b7445982e105d21d0c0238037079622ec041828f12e6067c0dd81c5038e070443e884d114621840b6813501fa01a4217843109a6130422b8451125605dc498818706b607f2207c07703be016c0ce424d849a224a172c08100f61e1216ec973038e225c4b981c50376067c16e82e505ce03fc02383d5081e24443a04937926e01a23a0c03707961d0445688711082020c148813502da01a40af842d085e10c426884d30982117422b845103a205dc0ae8367068207f2207c97303820b9c2074939928a21f249bc43112d2010249ac069085e134c22480e080131f643ef800904e5249e3f682970fbd0a6614c81ab035a25cc4524299921a21544b98298924b0f54492489787aa228c48882e711352256089880992ee2022139c35904e50a660d582988f331e64449426d92d21212004c1ab000e0024071826d02ed00160bb800501b9221e2168068873b04241ce429587aa0a544aa487f90fe06c40d9883a90ff213c0d788a490cf24444594357830207421a9c3d507960f4c1f686dd045e1bc417382e505ba0d5c1a988410e8207f60fe81f909a90e76086839c82bf24dc0af40df800e037a25fc4d908a712fc1c7444588a6126c22280ba873b0e641ce82cc90a7068c0e9481d806e05ac010803c902b25a422f439383020e4a021c87f0085203606e893908950e4e00e8054853306cc43142799222226a116c0610335075601b81d50936114c0ae8005000624fa0eac037084211144a941518532249a03ac86b03f61f4a039c3d5073e0e64063839302da05ac116881b10ce063c429880d00e601d40dc81bb1106083444a88150fae031400b800f04f2221c0a8835903aa2604359480d818e0e7c1cc89450116083440687d7102b0334447480d82120314009807688b7126c22d422d872605ac0b6822d033e06bc0d4880d102a251440e4815831e251442a480d902a21443d7c051128d08b61168392831f04e40c7422d82d605b40638949018e2054116886b049e0882116c80d0f5e03243e9892f0fee02440638221043a09140fb80fd008e08b2406c3e101e611f623e819902a511f601a813902ad1136260847c8727031c1ef8393073a20dc2268943126a026c4a4883302de225c406495982a6055c09c8198928725144a14935818e0e7c1cc8215043924ce026819102f5113641b80c70f5224cc06487cd125e24d43f9883b008e03f4110821d048a094c0fb8833034a08b611680dd08de126c226494b92b201a24a4c253044124ce048808f0fe624bc3e6490d80a206f247ec08903c5063e028818f02f920b60ee81988ff7035c11047f1806e01ec02a803f0f4325a4214413f809205d2089c115027e044c41687a1125e) (ReplayFast.packedGroup 6 0x25e1478962811b0b8407e804700021d643b7875b0ebe00ec042828f026a01a421784d30892115c0ba81850e8e03cc3a5809101b901ce000876680cb0f54345868704d21a12021c0010ea200043b3804706f2010c02881b502f606040d8818f01fa00043b580010eee0a5c3ac803b00021d643b787550e8e06bc013827f00fe252c02c404380ca0de4021809680cb24f4000808d06f2025c03a8767073e0e6410a807307a6019442087df116a00ec09a809503f61a3c3458371088a0582032c39f0732085405a809d03f601943eb8981013102d627e868b00ca025405c80ba813b213c1ac8981106e026612986b2811b01d41bc808c812f202408a408d80020f543b5877706b21b64165890880eb00043ad407380e606ac0d4883a80e7038442a4009897210ea002c1cf12a10006002895112ea0002002c94500030f5400282790002001408980091076243442a8359039e064a004c04b000200144c387fd07aa013c1ce80e9013a1ecc06480090132245c435895f0836134c213889d01da1e2413f8056800b0f54488800500122542032c12f0fd900160e78009073a0f54002804f125e03a404e8973038201cc03281010fa61e743e7801f01da1f9c3be890b030a1fc2039c009000a013c497839d01320f54074809d12e6070404682e1006e01d441787cd0f52210402480c9016a10f422184d109721064219807300d101d61ea839d00120014027892f013203a44b981c1011a003c00b82e107c201d40b680ed033205543c0857c80eb21c403a87d300961184147887480e700241478072800b0b8400087f710021fcc040816d000a0b2c3e28805020207ec06681d4800b000412187f5026a044c1aa835b00961fdc0b680810e7600dc1ea83cb07a60014403829502be01a404b84310982114449883bb03f21b7417182db09a9026607682e480e701cc42287e30f7621d4064895e8013000408983d506f202640c9800906b209e2004c099001206d442a409986f20e741ea812d121a06dc04c891102ed04b61ea891106f221fc0008113073a00dc1ea8187009e24bc0748099011a02740da812d033e0d6442087df0f6e07ec00f80c9116202dc21e84d1086e029c15c88a6833f24bc42c87cf0202067a096c7ed0f86040400f80c9025a230421e84d1086e029c15c88aa833f0f54027839d01d20274046892f0002044c01b804b052e0d6441787ab0f9e03240fd80b3088612e4219806900f603b43c14187873a070c0bbc00111290546074801702c904b601b87ed0f8604b4427412f86b21f3a096c1fb12dd03860d7882e8133013c1744073800201ec041879101da200a004c001073a0f543fe8855009e255c0744005820204143f5892f100d00060028001010201ec041800907aa21d445e81770db20d6404c40098002020c03d808100f20e7443a87910376013403b4001801225440048001000a0f5443a81cf00e5026648888ac812f00dc03484310982114421684d108ba05b44bf407380e62112000c00507aa0e7c1cc800105260a3c1378925025a25d448882cb1136210410a87df03f61a1a039c16d0b5d000600483dd06f625d40e78001008703f407d804305961f62000c073000a011c01b80011076068c49a400180e6011c01b81a500d210b421784d109a61064224800080e70dbc0048005008e00dc1ea83cb07a621ac39e80fd1222090c43881cf10a20b8436c86dd00d20d6c36b842f076e134c1a88449095e038c26c8099012e114a000c005008e00dc0718001008201cc01f40df87aa0f4c06f4009801206dc002839d07aa022c2828076808703f407f88a280132514004889d001200141ea839f07320f4c070804306f224441658215124e22f44b281fb0d460dcc350404387aa0de40a888c3052e219a004c12f0012010c023803706f221fc0cf417d89a611fa004c009025f0a4c14783791249002607e8043000a011c1ce803707aa0de443f8069085e10c426984c10892115c23f8441036604bc48882cb02fa00240e1824c80870014023803707aa09bc07088a301fe244444d837910fe064c034842f09a6112423f8043030d09be1ea8291051e219a070c37910fe011c07e803701c1070e0da805102f606f60ef8076830f09cc137885504fe06c43c440e180d210bc269844901fa001402380e081bf0fb436e4043800a011c06f4005800a010c0408083113a251443a404387a6010c14f829903860ddc4a840438086061c18c832d065e0a7c02383d5108a21d40de816d122203ec45682970812248c42d429f8086001414f432f865a0dbc00283d5065e24444be432d800a064c4ba8299800a2274021c043039e254402181b7128a001402181cf03260a4c14c832c808700141ee804303260a4c197894506f50cbe43f832d830e00140238037033f0b2c3ec88a1012a03ec066894080870f4c021819f06ed010e002837907aa25d40218911051e226a173c1c706ed010e0c38005008e00dc41d886b02da0b2c3ec88a101f60334021429f928a2272002c187073a001403c808100f6020c43a81770f220134135896104520c641cf8399115a256c0de8845042a07ec1bc868b06b222f2135c1b700ed05de3c881b110b500161ea8911000904b61e98293069a2492002c0fd030e011c01b800505961f7c4588095019a203205cc4410982112c06e4005830e))) (q (ReplayFast.packedGroup 6 0x1356202837a88130c44113840889a70da415344d186d22402264c33d05c2131425284bf07ae0a9a15dc2fd054a0aea260c0a308a112f6180833886a30d4421f44bb87fa0faa25cc08f12cd12de18b811280b3062c02c44b589960b12258c13102b9118e170846303e10e4e0b58392885b10b43d244af85520452222c2fd088912a61c181f0894f0f0c0d584c289430cfc1b1829e893f105c0fa449b87620b6a24cc0610519125e20b81ee8927053c1b582be892305a40b588ce891f117c0f74489902a0742243c1cf04c111fe11582f3048e11ee14a84e688f30c2c1f5447782da05ac46f43f387e602ba1a3c347090911d61df817685df0bbc13a447186460ffc19d401582ca005403b41f3871607ca237c33f054d11061c08383088110e61df8231087103de08580f685d30bec18d82e888db089c030819888af08ac1244453836224540f7444b8a260e9c27f84f308a604a42838457089613140da83cf0a1d112e18082fb0a0610f4282430f861e112a139c273057500360268013001a013c05780f885130c5c144444786da111a0aac30702a911a61b284f688c301340068051002a055c0cd445f849a119a140c223050111760f381f088af0ed4170445386ce143a228c30d025d113e2278149029e13b2227c4e9029613ea225c053009a0a22224c33f053d0556029804f06420552223c3670a35111615282bc887b014c02783090879110e18181b088830af40f88279092110f615581508877048410e44398802058221bc1b3049a0a9a160c00d002a055a140c04d00a220b20c4c279086d03ae00e803f0f420b72038c2c1002601c406280ad0a060eac27f804d00a203ac091850706020a0411384f30a260b3c1e388d311ee2234262818903690a06026804f01f20c5c18585010a0a0f4428983010756014c02682cf078e234c47c84c5050206d221bc4cf05c10e8e0db891e828705040a183a283c7022c12981e28867022c218c10b00ed10be045810d00ed10b627084c2884f23fc170434d806a02ba196c1b903c503ee016834c81ef01440df807681eb03dc07a40a7857200fc21c80a681bb03ec196844b01b908ee08881bf0475109619e829e883b0c341f54115861a0452209c29909691046030819c85c70e2c171440d83ce09e40f7440b86360bec19b404b86c6012a1c4c48b094a0a9c1c482ba825b0aa4096420183ce08ac100440988060faa1fdc497098e0b821fcc3c10182083a1fbc2a907e70c5408a43f1898a0f0a1f7c2ad02bd06f60eb81bc87db05d41ba811c87c30dd403b412788ea092208ec127023a01da1efc1c306fa0f0a1eec32502c105e609c81788097012c02483ca87b71b8c1e143cb867e0bc21e4c1bf12f50f16026892c81eb03d41f543bb861e0a121cec2a902290e3e0dc808b071d0e4e098881d124205721c7c25103c50dce1de83ff064605821b0c01d050600fc1afc7a100ad0d7601f835b884607e4150435785f606c21aac2a912390d4e113819a86a324ec053434f8506015a1a6c2b9014d0d161a2823a869700240cf434987ea08f21a3c96900810d160e38174868703ec04a8966865f243c171432d929a259a18ec1c3052a092207fc0ff052d084e1e082148417082c1cd821285ef007402a42f5808a1fc211fc3cd047d0b7602282dc85e70f341f94041806e010201ec037007900fe01b803e85e30f3c1b042ed879e0d7a175c3cf06b90ba61e882ea85cb0ea41a342e387520d2206ec04701b9057601d815c80b3011402c40e3808e038a02ac04500a909c60258270816f00e405b40b3807202ca02bc04500ad07ce1d681f283e30eb40f841f5875a07d215ec3ab057907be1d681ee85c30e9c1e242db879a0fba163c3d105d90b161d383c885770eac15d42c3879a0fc215fc3a906950a9e1d48342853f0ea41a242998992129a0dac4d90369064e2608192852f1344443429588f211da13cc47908d109de250849e84e71284247426f897612da126c4bb095106ae27181aa8487138c25841f988e2121a0d4c4b90351075625c8492831f134c0c741cf89a611ea0e1c4df07b506d626b83da836713741ed41b189b60f6a0d5c4bd071d06a624482a68017104c005419f8822002a0c9c40d0015063e205800a830f014c13b417f80a205fa0bcc05102f105ee028817a82ef0f4c1fc417587a60fda0b0c3d307f5057e1ea82f282ab0f5417a415187aa0bda09ac3d505e104be1d782c6825b0ebc1614115875e0afa089c3af05890006000876a820f00043ac40eb8212035406240e9883a130422f81d281c302044af40df8446065a04bc16903a101d624d846e80cb1344223400580ca0014000876b0ece012c07580ed125e00043af874f12da1d1c3a581a500720404012807500aa109c269842f012e1dba03ac001030206144bc875a80cb01940db8005009e0f54083815080cb0014497839f07320854000876701da24bc032407380021d8a032c00107be1d643b5874f03f60a240324043829a2402002c07300ea001402140bb826e02d60e2816480eb010c1bc8075036e00043b58777016a0d64086850f05d102e6084807680eb010c486807480d301a421984b909320c72021c04300021d42046c0511205010e039808d0086254205ac0011212037c3ba409d80021d7a046c243000202343b5409985960852046c0430119) (q (ReplayFast.packedGroup 6 0x47c00a40e183da031c10c8747048a093c07280e0816f07b406387d1011e12e405b886903ee093c1a440e98106020443940e588321084494841509721f843e587d1010605b442940e190d220e4040816d01c2068c07440a987ca0f9c04582c707220e5c06e825304d60392053c08f016d001e0f680d50ec215b44448083110a07b406a8761003e031c053803f000e024420d841f0ff2073c49d81d501da098413280a905ae1e1c1b4877505e915b60f680d5057222120c4c3b5031213f22a4c5970cea052c2fc447b8e8211ec31542d1871607ba0f6c1ed05a20b4c16a80cf075e1d8411081290d8d0b46067854905a20ebc367454982520ac6110876083db154429681ed075e15220f6c54d0f020ac415c81ed0ad91e0615c81290efb088444244c986d61dd20f6c33d07660b8426484c503da129417244b9820212e233cc0830cc9049e1da812685a30b44052867882130e441ca810d02120b322b6c2cf05a615b2232c3af044e11923bbc14b09411dd60a7848e87130e241f84735829a123a195c3bd06560582184c3af07aa0c241f543e987d20662396c07b008119f60e0817e8b37100411981608b13179c2cd814f0b1118ee0a4814b0cf917b62f6863b029218122f6c14d029617b2390c01d007d04d6133813484071cb439082cf0e6900ee01c803b04051d1e0e28166835f0c240d7448f8e8e0dfc24747478e8e0b823b7c08109120102253c3ad094d11be147829c85b70ecc1b882da82eb0ef40ba832504e909be19f824d04de11bc14f476b806e24da053c01f014d1d9e04080408ec70c0c1b4862c8ebf0c0c0da470b810a092a378c315122511be176814502e6065a144c06105110bae1b182ea85db0d8c176407d86c611ba013c07d004d0d3e1e6834e89930ea42644665804600fa255c3a909550c3617f81b0846b0c342384127824e0b820ddc1bb085d08ce11a81db846601da0a8c05b03b5013e027805302a1146617e83050a31196e13a80048cb3196c33282ff0cb103c6155815101e2044a1a7c3cf0de1043e1e886dc80db01b4196402980520d3a062c10f013e03122a5c1dd03390ee62a582cf0a910eae127800484030eb41d540e5842a0862050c0e5021202820afc3b90401039e073815e88ef007c01f42418e16231423b88da82e305240b8406d80de01b4120475b80de0dda385c75b0e151a8618c86a08eb705bc0b488c88e370f0448c420b8182082a385c8e508ee2332350c30b0269137e38586a10937137c24d46a18d421c6a3acc3b10752109c15a84a88eab0c4409780f305190bc60b9826705e10bae19f82ea8e3308ac123470b8e160bf417f87048e171c64182870a87db0ffc1f6448f891e0a7a25ac4b5053d173618085cc8e970ec41b5814f0e9513b61b184ec8c670dac1b186328b8b046414d457d810a0a7227dc3fd02ed12d612684b488eb0ff423a444988920b12253c3b5094d13b61e1844991fe1122272c375123513762e282ff0bb512360f384e4857b053c2be85fc827b0b4405281b1027a123415e42ed867e0bb226dc30105f6199222fc45f0891116626e84fa88830ea42764031806202ba1efc3a709b50f6e18183010cb1064e099819308b204fa1c1c2d308810cd619a83c28427030410942a3854609e40f7838707060f6a0ffc1e7076a07fa1c6c36709e50b1e027804d01f104f61d6813c8547133c1ef428b92220a2a0f8c2a3071a07c408940db81b60b1a3a8c14909f91d3e1da84f28e971e943a3c901098a0e2c24b448f8706123a3a1c0a3025d1c2618182fb0e111d060a7814d0b091cf60a7814d0b1110ce1d384328c5b0e9c1ed447b8292177a198c3630c590bce11584e30662092423d82f28e771cc41818712881b0eb42064473839a11ca38dc71b05fe1c1a388c36506c61c02347c3630d1d1c361d681b4827704ec17046e386de07241bd442786c6109c23746d78392092a255c36b036909ce13984aa8aff053c0a6857e8d470bf418287088cb70bf4182865a8d430bf4182870c8d1f0cfc0a6829e876f0dc41db82da894f079c253468784ba0e22338c2fd060219c2220c0a508811a1616786a48c5b0d9c30d4623891e1092229c3ad08a516be0a485d08afb05342c5451b867a0ecc4804515859e19da289c2951021143e1d982e08a0f0dbc1bd4503874e1f0227fc14f09fb079c0f744dd86c613721a0c34106e20baa14cc1b10532134a206c40d038513ee27d836b06d2188a27dc62d06da1c4226ec36706ca1882220c44109b913de1b283630e1d13ce1d683da89db0f3c19f836309d3243c14f44e38456138a0f8c0a303e1139605281f087970d8c1e544e18442205a161c3b904560b0a26fc4e109c913761e184c5082e122c26e42bd871a0af2254c3cd09bd0fee0da81b1098a245425482e085d30a9417483b107f5139e1c883ea83b7076c0ce449d893a0b12271c127078d138626387a487570e9c1d5866c89ab077426a44df836a13143d244dd857a0e340f844db879a0ec41ed44338dc60b1202cc2191115009e0138058869f01fc1a740dd837210ca04ac09501b90d8603f836085eb007417a423f874e08fa24cc31709310b7603d82dc89b3100426c446986da11a218fc31f06750456155811489b308c423a44d782960dac21243ef836e059a007c017001e055a0d7c32507dd04c609881af02b9) (ReplayFast.packedGroup 6 0x134e31c82cf0c6d12e60d1876e895319d41678668841f049410742ff8d461c0417f871689471b2418286bc864b1bec18086f684d702f4192826a893b14f41698696892f1ca4169857489131ca4167873288f7145433544498d4e0b3c34d40e781ce11221edc3db0cce0c1432e447988f21a4c182869688f30c0c180869086630cc430283630c0d0cc61b3836b0d550ac615883310df911be181874e88c71b7c18186bc86eb0f3c3094237846e0dd423a44078622101c489413586820c6409a44498ad60b3c2b3443f87620f343b1443186d21d7a156c30707d502f615680bc866b0bf418086d286370ec417d831b06690e0e1808382885b0c0c1808700883b0f341e7873887e30f3c37343ed85861b8c38c426f86c609ba06dc31701b50f761fe83af0de10e061e983fd08c90bb61de83dc8487128c12182ec864313f40a2832083e307c425343218dae0c9a17ac4490c9508b6113822c858f0efc1f6415582aa0c841634273860a097414c837f070209cc26941bf85ea0fc20bfc3fd07a6241c1c88013064e11b409c80f982fe19f40df817681b7089c030828901f2099c06d44138f5e0662208c1e70146118a1a3c1690ead0cde24e8336863b253c20c8194831b063418e430d87a20c3214cc369068d09c61b4833d053108e60b788ca828706fc0a1408f8472023a107c2710466083a1fdc41305d503fe23d8548808f011c07f43e18c7616da15ec2bd0b3a0eb60a5814d0bf90e8615682cc873f16942d482cf0b450e4e319862f06ce1cda0b0c3a707f5042e1de832302c2042c13543898346021433c816d09110e161b18734835f1adc16786ba82230c940d783bd02c2044413540c981921baa0a1c39b072e0e7c1d0814285eb0da417a435d852615f20a8c22502a1064613e819084231014108435b80f61c8206fc1dd01bd0d6600e872c86a70d8c3ac42a3875a0a8a078c30b01e10d46111854a803300d400c42f7830a0bda1a4c1c102f10d1e181825d059e0e22136c40104d90d1609c867c861308942028308864f089c20842f5860a1a1a16bc3a709510b1e1de83ec83f70ebc0fd41d7844610140eb42b186c60dac30e42a787aa11e2136c26d02c10a761da8502836705341d681b30386093413c829c853f0dac0a784a5082e0a76168829e827b0c041d6813c84e308cc04783e084db100412a81bb02ed09ae1a28160806700d4019426583620e14153425386d20d9439c421184460c22107c3bd09f50816167862c83e7129420b81f3053d07ee201841c83db0e1448041e18aba157c167856283af077412a41c7838e10c20e8c5390aa608ac2a24133804604ca02ac02300a90576199835b0265000e0b68195000605720cdc26d020102ce19980b2832b05b43b3413183f604c20a1c14302fd02e604580b883230a3c12b8270831f06840c181d08267020c0204101810a0a8204bc183012d018e1e780628093042c02440eb86d60da431240e785a60b5438e40c98d6208ac34440bd864e0252059c29103d9025618580e6811f0ff4195406387a21b62024c1c500920ff41bb405581060d1c0504049838a0cac1bb401383ba004c15881e10ec2004e05e81dd0442035406b80c700aa004c3cd80ed012a1e7a009c0bd03ba088406a821903ee031c02a81910026008401b800710ba1f940248133011e018c059843f031e01844548257030e22ba05ec05501e6019e3d88007111501560ee80550f0e1fec3bc80070f250156129810101060f9c009802103ba06040638221040a01542148969008205ac0cd88348027083c04180bd00ce0b040eb81dd0026081406380c90f16199421181f9053a0a442178794819309ec3c5827d030e1e32009c20f00ce0b0400981df03ae07740c080c905060652064c083075e03ac0638221069a084406480b90fa9098603d80ea84a7060417a420f817a0406080878e840b08843c3410183ba0604080419585ea031c3be410185ea031c110888880cf02f40ee818100ce1dfa05ec101017a06540c8806106f2207c407882b030e0a4c410825702c709f40508359090605f41384101832a208a05ec1950106208a033c06705e902ae41080a184fa11ba033c0c709c1004e0ee8067002602ac1104013817a003c40b802100ce026c3ea8013002e0e441cb81d703020374079820f11021e1c0b1807b00aa20d4214816b03f625c4098406780260e5c1ca81df03ae028403b406383ee019c03181010726227c1028846842308843d841ed81060d720eac0d703a902f60ee81d70562073c05e801707220e5c0b2821103c3035c3b881d5800e1d220e7c2190ec1046608c829c833724341d1819a823f18e4301814f0d4904262c8857f0b7901461e88504809b0134028835281cb146428e82ff0a2d0386188847081b30f6439a40a984ba01f2016c39107ce0f8c165859b03c20954173837a800f07b4051800701b2001c051802d021202a205bc4a5092e0e2c17240a786d2123a016c1ed000e031c1c883e3072a0424166837b014e1da43a682b9005a023c05b876506a212e205bc76d06320f941d78229038e0fd41e28745051a0a0c382842d0e0d029e003839507220f8c1bd82cd021207b4063801f01d200fc20c8929016e03840fb80e5040a071c1e280a707ca0a341d787e10f961f6c3bd816d05720a0c2e040e583da0e441cb8215038a)))) (q (q (ReplayFast.packedGroup 6 0x131425284c702861cbc38f836904ba0c1410241438016050c1b486e6828700ac056800b02860b3c3664143860600ac00583b502860a641f884f30c95050e05686cc8217002c35940db888a028c06d400b8216002c1b1804386ce1842005c02b024602b41da83cf053a050c0ae86df076a010c005803a828700ac09180ad02861b1c17982fb0da20ff40c486c483270cfc14784a083130ef4135414382160ac41e783b5005602b409182e103f6140c261832503561ab2085c499021604fe091802a821704fc01580ad02861b1c08581ae828706bc1e78365051104fe01580ad027e050c08583cf076a0a740ae83db00161c3a085c3cf021504fe1e78711053a0f6c005813e82bf0c0c281404d809a103a0a3c0ad0055010e1e783630086109a0a1c36302770d9435e412f80960bac1e581ad0325044e1cd867d028605da085c365060a0a72065c5f5060217e2049c3030d6d010e15a85028077190418086448057010c015803b0a820b4c16a869d095e1aa201dc02b00860ed4049855b05c2133c14a803b0ad20b3c2b780cb08ae15da065c3730452049a049c04305aa0b4c015803b0df21c7c070872b0456049a01dc02b076a0aa418a81130822192a015c02b007614fc01d802b00860fdc29d849d01c20d4c2a1403b80860b4c1fb802b00861274070869f0d320d8c16b86990c6e03642d1402b8086024c01d80cb07720ed417084c5094a0f3c015810b06ce0a7415a807d0a99042e29480e106a614aa015c0430076032c2b3802b0a5d032e01d810b00860b4c16a86c7076a0b84261846b098a105c16980ca8217010c169803b01260ed430c82e1098a105c0cf8652807700ec02183b505c2131420b8315025e028c085845d0a65042e015852c807712bc085804280570ed417084c5082e11740c484c308d6079c01d802a82170b541e7839d05f20c4c27b829c81270ed4021813b05c2130c47d810b07ee057c188809308e214dc16183710a69024e021813b02160fdc1da82e1099e0a54261846b098a105c0f384fd08ba0c8401d802b079e159c2b082b706ca0a72015c02b05c2131425983cf074e0cfc0258427028e12fc0498259069603ea0afc15f0a5e0b3c298415f876a0b842678295098a105c1e7845d064207841b2829d056e0c0c2b2410b876a04ec17084c308d6131420b804305a60fdc06582d505a61b1a065c64105a61174065815f02161b4209dc21b008604ec1fb8555059e155c070823d03a2220444184088277010c16986ad037e04ea0fdc1e70c7906fe3aa83af0702102411e83d50cb504ee02182d50d5d010e021868b0086153c09d83b50786131420b80430c9606a62da87510c2504ee021864b076a0f0c2628417037e1234021821f02761c8c0d485d482770ed41e184c5082e133c14a8321044e130c235838103f607fc09d81a904561ce20ffc5eb0bc2179421f85c8837f010c37e80430b7e0ed41e184c5082e192c0d4c14d09f9010e0d48043037d07c628984ce837f1a0c2cf82c5099e0a5440885fe8353087c02181bf0c6a06a434441bf858a131425983cf074e169c1b1833f096a05140da822d0b420c0c1eb85a483530cfc1b1814d096904ee1da84fd027605a40ff419f8ea216ea088c3ef0e8e0dea064c16d0971010e08886470192044402183b50786133c14a84c311f6131420b84fd033e06fc20183ed01c206a439241bf81fe15341c186c8833f0f3c19084a30e9e0d94388848d0ac104fe216871c81930444323811100860ed41e184cf052a131420b83cf08ba028c22880c907020c8409f874f06ca115c389413f89c61cea088c3b50786131425284a106c6010c2678295098623ec1e783f7001604fc2198111060203fc0f884030b1e0fb41d6413f87ee002c1da83c3098a12cc1788641037e18fa005c3b50786131425284a100fa12cc1b184c308d6105c1e784f309fe067c0054043843e010c09f86f706aa1bd41b2821f00860ed41e184c5094a105c1e3822705be1bec32b83cf08dd010e1da83c3098a129420b83c709660d8c19f84a1028a08b402183d780b2223c2044043867e0d8c1da83f707ae010c32a86510532194a1ebc5bb037e16e21e3c3c70b7a186c3a88656878f12841c6c57f0212052c2f841fb80e607ea08fc301023d0b7e44781fa83e30ed40cf83cf02ba042c32241a98cfe12342b9419f86c60f1c26183cf076a079c0d584f2827f0ed41e184c5082e1564246865682230f3c14e83b50786130c23584c50966105c252807d0942190427f800a81930ed41e184cf052a131420b813f0c8e0f3c1da845d01461144064838d0c2103261ff82490222032209fc315079e0d8c0f8829d095e191417d82f30c9e190c088c3fd0221002e017804b067e0f3c1da81e708ba051c253803b04b2024c005819f08b606a416f82eb079606b409f42f186c60bc217bc6370d32132430042f189da0ace19f828f828a08b2144c303053909ce167827284cb01ec17b41ed86fa07b2102c3a904c9058e147816282bb0c041024083810605720f6c3d703d9000e0d18002812f068404b422d845a0bc414441f1858a131420b83cf067e07c20d5c3a7067e109c15981aa8a2f1c9418087308a2b1a6418086a487ff1b7c17d86d4866b0cd436282fb0d8d042e1ff810a8a0b19dc180866a89f71984182866a893b127416782d50a75) (q (ReplayFast.packedGroup 6 0x6620dec22708c2076c0a28327017b02f40de41db87b2123c28d847a807700ec09c41ad824a1cd40d6403b835e0f6401d87350b6105461ec8150835f1b7c18086c882731b3c18086e480ef08dc03b4093812606bc35d40938602024a09ac327068a11b208bc60b0602183a07cc2f907b204d416d40a98cb60faa046c405121a08dc054843901f2023410a811702720f141a841d78b12075c31d873d0bf5075e2f3863b0c5d05a60d18169096104261c681090cae052430d41d38c4e16bc3344151891e0bd209bc13702a1071e1d48430835b06642e782fd0bb5066617d85cc8297053422040cb81fe0c04065814b0331032e115814d019506660a7859482c70ea418281e082c30f34368415f878a066205ac4d9046207ac05a820a82af19ec180866e82a302d41d1837a80bf0184113832700be25620a0c0330015017e18b805f0519049633884db0ccd00ce0198141080a0c244828317096e03cc1454033806610040a08317044a046c0908125001a08740a381db04d900ce0a08317044a05440af825108da0c9c1e481390066055a0afc12102a208740eb4151824a112c202815104a2071c1bd4151880a0aa40ec811b0896246a0a3c39909cd05062028001025e0b040ee82a9024a071c26a413f8992182a097c153000104b61b581fa823f099c097411386d20974073c3a7027e0dfc1be843681bf19ec33782730cc502a60a081128147100c147409d87a60f72002c25702c500060008225013a08dc002811b00990016000809d09b20dbc0908129014602a4002808f09c9001622c80050e6a13aa002c4ef0c96113c00240a980c6116436f87090866140c16a81ac8147089408d830b09ca10f4006409d8002100404e81dd0502054411982a8813b0004225820e800b047c31f82690c85000600080050252027405480a30b960e1438a40a384a60d3c39a85e30606028c0b040a9862a1c4c20e873b04a609c204ec129000a000406f86c3013a176413985e2813b0da439a4005815210140ee809d08ca084413a80050452141c11f409d813a000409487a5098a12941d880e7025a07fa073c7a5098a039c1d883cd06d2057a073c4a5079a039c35d80eb860a03aa073c71f0d1e173a04ec0a90252048406f809d0422177c0e985250b8e179416a836507bd037e05481210252037c0ee80e70b6624340a341d18ee221dc0b78824825b0534083c4a10d7d03ae1b4870c80030004054867f0b3a198c094867b04e619bc04ec40503ba037c232890d020e0272000c0a90002192c3d284cb044610140ee850704dd0006054865f01d6192c202821108ca19cc13a8269000103ae32f87a5098a122c33481290cea12a407586730b3210140ee80df053a243412140eb85d20c6c13e82ba815308f4054812d01d6132439a858a825b08f405480eb0b3a198c1d681290cf60c0c0f681d10a0502a611e80a9045a1d2c30481290e9604b41568584825b11643d284c5029a07cc051c0a3025908b611e822d02520dac3d284c5079a0e9c14487a5098a12943bb864a845b1e9426383cd074e17cc1b48129088617e2054c7a5098a0f3411e80a90e9608e411682b484731d2c15883690c1102a611c80a90f4a131425284d7079a13ec25542398f4a131425283b10be617d41b48129047108f611e80eb0cfe17a4318814902521cc439d82a305aa04842b9423d879a0ec414c823d04d6140c23182b70f4a131420b84c7074e0b0c2e3830d022a1772135c23d0252197c13586748587052426081f4856f08f425182d685331884094862b0606116416b42398532097407f82be815308b41e687a5098a129411c82b50e9616542c980a90c950ad62c085790b060c1438642398b8e1744182823885631cd416b85f5060a17ca144c2890b2d0ab618182388553089421d82548487211c43b8169104908b6121822c853b0894153428f860e0c7a144c75f0b2509c63a1816084d70c0c16b42598806067a121c36906d6160211ec6bd06da184211cc3b1079a1e9428184c5045a12ac1b48580845b161c1b685c6845716141808582843f08a423a421b87a612ea102c2430941074e0e984dc83ff16b42d882990b5507ee0a5818883c3097413841d385f60c0c2e1415987520cba046c08d02b205da04ac329012906b61d9857081d703ac0d641d186fe06220dfc6af06021ab20d7c3050d8d06b6389836d0c6106a6223846909e9067e1ea82ac83130ea4274410792d6041a0aec8f1019a235a0a3c1470922231c0b688e0828f239c11c88dc8287068c040816d007b074c40a803c823f0fec250410b86460b1a015c3d906820edc13386a08017002c015868a81070a44041402b8056048c0a183d9001600ac0858147015a145426982f7023e123a0a3c10b02860f64005802b015a145417b833f023e12d2085c14307b2042c005802b028e02b428a84d30e6a0e7a0a3c0ad058a131425983d90a2a0cfc14784b48287051c00583cf02ba050c269836303660e7a0aec10b00160f3c1d382c5098a06d424c83308217002c015810b015a11e20a1c6850d31042e005810b079e0e9c0a381b1098e0b8421983b30891042e1b183650d29002e005810b0c960ed417084c5082e06a209fc2e1098a131c25282048217002c1da810b05c213142678417052a04fc190864a827f04fc00586bf005602b400583b505c2) (ReplayFast.packedGroup 6 0x882019c33305220a82017c3e307ca0cec1998044804b0094017875302da202a017c16f068d0096002875d102605ac418402182de1d9a00bc005102602040ca803f1016031c0668817043a08243e3401380121da4017875280230ebc069800e8013008c010881e800b004400280090026054c270822103ae022c1c88397065a0834005400980260014004801107220e5c00b82510419005e00981d903c500260a9821d102e00cc0eb400582420014008801303920ebc0a98219039e0024444881703ae00e4010816b02120164006808308fe00da002c01100260f941cb83e3075e1c6c1098153042e06e419688fd00f20de4146806d001a05d40eb817b1042208c40f882b000a203a008c1b70026059c0b28011002e078c1cb83af00ce02bc1c783f8801b0094006404d87e206d2012c025044e118411b8227009900961d38025007601942628051036a014c308806f86c6184a029c02500560d9c373405186ea00ac1f8404d80de023c0ef804c804b003403284c5004a08dc1138461023900960aa83a702160c3c0728051035206d2006c00b0066009404e812109b208c41128401025e0c5c006805281670f441ab405b810a0a4402d40a780ca13141d381b505ae043a04fc22f00ea016a032c09f00ca0b841d982c50f4a029c2578496814f048c032409f81c2019603283f7058a0b841d987a509110196032804500760b1417083b3059e080c23d85d302961c9a032c2c5008a0b540568064812b04fc320404b80961daa02dc04b08690136026805b0825024e104874681231ef43a480cd0f3502360ee813509a9012e288804b0a1e142a025c4c509661424025850c80570234264864f07620b8426188fb098a12cc1b583cd0a061d2c048804505f6190c32482ab0056192a048c03b011a0dac26482d70c9d0236264804501220b1426284cf094a12cc14a809305f200ec17d808d0282192c035809504ce0f2c175818306de087c1234095875e086c0788642811b023431e409386d6024421983cf0c95024602282d50a5a0b3c0568640811b00cc02284c90c960f3c04682c5098a12ac04e803a811b0b5429682170169022608d891a810f070c13c81f50b6e052430a407f867a04b203dc9110755003e007834c80ef070c0ac827905a101ae250864a80d3153403483630a9d01a62a880690a5901962a8852d0a9a0194035406f811e01da035c4c9014e149c0bf854680d31cd42914065829a148a02ec369060606ca02bc3cf03550136113804c80a70cac272404f86c6064a023c021063a05a2013c48b092a009a022c6e50c8a011430784c90dbd011637083b30c8a011c02286de808f0b8426284170c8a07bc1c586df09a2126435d4045829a16c201cc5ed0b1a15ec0a785a6806f0af42f48631029219fa01ac145040900a638584bc804f0a9406d402583ba088c1188439077e08dc086808d02bd002647588f1006a2354464801f001223b401382b9005223ba00cc3f505cd002601a88eb11aa006446c809111de009c47880fb001200da00cc045004a23cc00c88c8804b23c401a88d51192007c01380b311dd0066029803511aa0094013835b007209ec13a82ef05b2006446c404581da234200cc03511aa024420c841b00ca2574071801901fa23a407b80dd11c60994472403986b601ec1af403591d600d44774037883e19e446440359192009c079836111a100a633c827d04ae121c20d402791de009c01480f311a900a601b88c8804f23ac4688283004e00d401c828300fe0464014403580a60a1c2804027919223944688035050610a424282dd004e0d740c0818511b623d41a488e2806b2324063896906b2090401b88d5006a01140ae82c907e5011646a809b02b900e6149829111ea06ec4794037819e23c200ec2830b8a00a200cc04f1192006401b801d00d60064037842f11ca232413081810316061404988da806f0b2c0ae401d812a23ba00cc8ef11e6006419988f0803323bc4798291003200dc476803911a2022446488e5034e068400e88f511c612140c3896900ba0d244758241026500e647988ef052200e421581f9003900e64798019119200dc47688ef0522021c00e8485030e25a413d835903960b7201bc8ef052200dc242848312d211340be8087034e068446488ef11d6008c13e813304ae0644131816f040900de4778079053609fc46880890202239200cc019009d007647780790541006647788f3052201e4022801911ae00e40818068803323bc479829100f201bc03580b91192239401b801d017a011c46c80190336010200cc8c9003a23bc03c806b048200641ad841b12ba025402b4019813e20d441b80c7018a0f0416488f10032033c46a40bd91de01e4240829b012b0a0c475409382f2238a034c29700d2120416c829b04f609fc13a88ec810f022c472404f810e234201dc117009e00ec1ec8095035e109425681bf0a2602f2027c04f0125025601d8181019603fc18081d2809f02f419a8139044a0be42028147120a013c07c8125012a145c06c8156812b08c404a4125806604e207cc405120a0cd409c87a5098a130c25988fb024a192c07c8504824b0f6439a81ae812b10140bb809509c9045e36583010dc102f62d883010b5900ee04981390076045c0d7822708c204940a88145064e02f41ec81ac824b0f640de81250e6a))) (q (q (ReplayFast.packedGroup 6 0xec03284c50036013200bc001074e01942638045002e0c24002801b0165005e00b80648037010c3734017801600360008611000207c4358400b8b6600061fb801b0002002c0088123044201ca005c00d0076002c00b82d700461cd42ec81130b95008e00680de802f0d8c1b4800b0d7d00060058001080a006c111800b004a009c1b48029002e008a014c065098a0514012802703da071c363402780161ada012c14500160194262802504ba12940834025894a02dc17282bf067a0da4330400b8016006c1aa802500ca131425984a500d2013c013849f014a1b32013c065098a12cc00d8025094a013c0a685b4804b019426284b3094a006c325806b06c60aca00dc02700de006c0138025069e01942618029096612941d381b50076185c30984f10bde182c1d8807d094203ac02b825b04be18240f4811f0775009e014829f094a192c3bb858e804b0d54014802d08b2009c1d38065098e00943044027803600a4015829f004d006e006835500ca131c014802f08b20e9c016830d003500be304829f0c7d00b60158051008a071c3044029898a0192013c4af004e18fc014866f04ba0c14073402985ae0c1404a402786d617ba012c30d022a0012011c00d000a019426383a7061a029c17f865905fa03642e0400b8242002c0908123015a003401d83a700ca131426784c7052a009401182cf0d5a05840d8824b0d9207240e38363012a02b402f8702804b048c0224023824602b4090802300ca133c14a84cd04ee07dc006803b06720cdc14880250052148437f824b049202140134029824602b403284cd04ee00ec19b831901820f04014402580ca133413b80ad024600ec19b831901820f04012802988160e840024025824202b4091803b001a019419b802b099a09dc19c8291099e0a540fb802509f2187c12580290492009e0d28105013d0096056812300760cdc18c80c107820e8405681230076003403284c504e60014053802706c61c52011c03b0d5a1b1c364833700ca133413b8339099e0a540fb800d0492092c0d281050046147c02d8075045d008e1ef83630d99008603983d500f5007e2028006803b101400ac2270029006e0aa80048007000c05440198006096200bc003033d005600182a68027000c203401180061022007c003120d002600180f4800f000c1f540058daa001c36d86dd001a0e0400482350009002600386db0dba00341c084c90c19001e003860d0db61b543a58642800f0fdc24c86db00ca13141e686d50c861ae407586c4800b17dc01586728007000c18c800507ce0f8c1d7800706f60dbc00480bb121a1d4c0cb81d7001a005a004c00507c60dec001801900060e441cb8099000e1dc400283e707c6073c12a81d50439001e001800507c60dec0748007115221dc45b8023001e2094004802100aa10844578415031e0064488885d05da07f2007c00510ee0f8c0a98137030203244234007800a0f9c00880070036004c4ac802502a5001e0088007000a03a41f1801f07ce003c20c8929002a054c09b8181005a007423e802580c2061a00ec00501221eb43dc83890f4d0056008800507c60dec1b7800306320f9c00a801912220bb40fe819703ae005e24d8036802b0044003801f00060f943d187c7019a0d0c3f782ef01de0a32007c005075e00fc06380cd01221f440078021002d004600283e306f60dbc074801f07ca0f9c1d78285003a004405d890d038a00540098197090a0ddc4b4800d03ae005a008c007000a03a41d78011090a25a4017803f0082031c048800f004900be0178012803b000c18c83e5075e00ec051847109bd005600283e306f60f9c1d780bb121a07140248197002a1d6c00681d7104602ac40f4011800a03a40088153030200bc016801d000a21cc050886e805b0014016402f800e00141f3801b0046256407987b4805b21b4064883c803b032441f80a11085004600280e900260094008801d005a00940208421082a10644a789290fba208441f80cd0686011c04b813102861ffc0fb88571132091411d4011800a03a40098025008210644a783a510da1cfc41e881f0fb6068c0648131019a0634008402d800a03a40128041084607e420c894f003a028442188230fc2068c0648131008e03340088181024e075a00fc2cb00050046040803c8007004400187708023000c00283e306f603a4008801f116e001443b88bf111622a4148821d0126008c1038847113e04140d2816d0095007e00880c100e202fc001805901aa04ac016401d800a21cc3ae805510dd00461c883950599002600281d080070e441ca800301620b32001c0050012000c07480850eb900263f08009000e1ee2004c09b0012034c4444009800a0f941f383af069a00c44448823051a0674110800103ad000e1d780030ee61d341488333000e1d2404d80d100621da400e8744800700bc00f8033090a25a44b88003018e19e423b888501ae03543cd4003800a0e441d78395059a001c001886500ce221404d834d0046008440b4003800a0f8c1bd821d012607dc00480110f5a000c3d34009804a0024041401f800a0f8c1bd83af10f61fa400f8891043a001c04981f701861efc425834d008e209a00fc0391122031c002887b07c6034c10b87bf0222007c0a1884a80730e5c4488219040e0824109402f848a00bc3f4889101aa) (ReplayFast.packedGroup 4 0xd8c00640159022006a007c25d00170ea403b400980120002002c3d50009001e070803f001e000419e8015055e00ec0058017000d002e007800a802b0054007800100420dac1aa802e8043003c01e803f001e005c0708001002a0cf40c4835500750056007803f08b200ac00a801780020e1c01980290086188a00ac00f007e0384000833d007a06241818044801f03841fe83d3001e0e0400a800100c600843638031002e00da010c3fd002a018c1e9800f000200fc0b1802a802f017400b401d83ce009a004c14d0065001e01e81888007003404684d50006093c20281dd06de00041118073000e00241f4835102e600d2001c22305020774202801d00420224004800303820fa2000c0010dd1010e00083e080830004043403f80021bb201ec00103ad00e600086b4806f0004382403380021932018c0010cd900be0008628805b0004379402b80021b02014c0010c29009e000868c804b0004367402380021a0200dc0010b6d006600085fa802f00042eb400d80021bba005c393000300041d38065098e0064002800b00360c3435e400b8016005c24c800d00c9005e09480168033019400b800b07aa004400c82250019006600c8017802e126400083a700ca131401186e70d7a0d9402640238002118a00dc13b0dcd005e00083a7002e)) (q (ReplayFast.packedGroup 3 0x89418b801e80172064004803b000a000c00b802b004a002c014400980360014004881b00250036094800480170004021800e800b00cc002803b004e005c003834f00360004004800a800b00940198001004e001c00b800d08ce09340168005092600a2006c0390002009c0038017005a0014014814f002a07bc25682e2800b0f340008011001a001419f82fd0042056200ac2950029009e01c80250066009c24c802b04ba0002013c201002e009c01e8001008a048c03480a503ea117c00640278052001c1a7813d00d20c040da8455007a1034229802703ca006c0e684730452084c0ad81708043053400d40178002) (ReplayFast.packedGroup 2 0x1fb8025006600240528069006600340008005042e0074003834f0076080400180170362245401e81ee801300cc003800500060d3c006803b0402005c0204001800a000c0a980050006001c00d80090076002c0118019079a000403f803e8017002c00280030079002e002881b0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14953 : (runProg 6 (evenMask 217) (s14953,get4 s14953 0) p14953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h78 h80 h84 h90 h93 h99 h100 h107 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u97 := (R u107 (R u100 (R u99 Z1793 99) 100) 107)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u116 (R u100 (R u99 Z1847 99) 100) 116)
  have u104 := (R u116 (R u100 (R u99 Z1850 99) 100) 116)
  have u108 := (R u116 (R u100 (R u99 Z1852 99) 100) 116)
  have u68 := (R u116 (R u100 (R u99 Z1854 99) 100) 116)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s14953 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6272,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1364 u28 28),(R u126 Z3294 126),Z5212⟩,⟨⟨(R u7 Z340 7),(R Z6534 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1934,Z3689,(R (R Z5417 u90 90) u124 124)⟩,⟨(R u7 Z722 7),(R u62 Z2360 62),(R (R Z4380 u29 29) u93 93),(R Z5711 u114 114)⟩,⟨Z1076,(R u57 Z2940 57),(R Z5062 u84 84),Z6048⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6378,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1446 u84 84) u90 90) u124 124),Z3357,(R Z5262 u114 114)⟩,⟨⟨Z436,(R Z6588 u108 108),Z436,Z436⟩,(R (R Z2055 u36 36) u56 56),Z3763,(R Z5484 u117 117)⟩,⟨(R u80 (R u78 Z796 78) 80),Z2430,(R Z4689 u114 114),(R (R Z5774 u114 114) u115 115)⟩,⟨(R u7 Z1132 7),(R u121 Z2963 121),(R Z5091 u84 84),Z6108⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6428,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1603 u93 93),Z3425,(R (R (R Z5330 u29 29) u90 90) u93 93)⟩,⟨⟨(R u107 Z529 107),(R Z6700 u108 108),(R u107 Z529 107),(R u107 Z529 107)⟩,(R Z2185 u108 108),Z3854,(R (R (R Z5540 u29 29) u93 93) u124 124)⟩,⟨(R u65 Z854 65),(R u57 Z2518 57),(R Z4809 u117 117),Z5930⟩,⟨(R u71 Z1171 71),(R u121 (R u107 Z3060 107) 121),(R Z5138 u84 84),Z6160⟩⟩,⟨⟨⟨(R u78 Z293 78),Z6484,(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1734 u36 36),Z3550,(R (R Z5368 u90 90) u115 115)⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z7518 u108 108),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,Z2304,Z3880,(R (R (R Z5567 u29 29) u93 93) u115 115)⟩,⟨Z943,Z2744,(R Z4853 u114 114),(R (R Z5990 u28 28) u68 68)⟩,⟨(R u120 Z1228 120),(R u126 Z3199 126),(R (R Z5174 u84 84) u117 117),(R Z6214 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6292,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1375,Z3318,(R (R Z5224 u29 29) u93 93)⟩,⟨⟨(R u71 Z363 71),(R (R Z6550 u28 28) u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1974 u104 104) u118 118),Z3703,(R (R (R Z5425 u29 29) u93 93) u114 114)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u126 Z2380 126),(R (R (R Z4399 u29 29) u93 93) u114 114),(R Z5726 u114 114)⟩,⟨Z1086,(R u57 Z2945 57),(R (R Z5071 u84 84) u124 124),Z6068⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6392,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1553,Z3375,(R Z5275 u124 124)⟩,⟨⟨(R Z466 u14 14),(R (R Z6614 u98 98) u108 108),(R Z466 u14 14),(R Z466 u14 14)⟩,(R u121 (R u107 Z2112 107) 121),Z3780,(R Z5490 u117 117)⟩,⟨(R u80 (R u78 Z800 78) 80),Z2443,(R Z4778 u114 114),(R Z5782 u115 115)⟩,⟨(R u7 Z1141 7),(R u62 (R u57 Z2970 57) 62),(R (R Z5100 u84 84) u124 124),Z6120⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6436 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3443,(R (R (R (R Z5335 u29 29) u90 90) u93 93) u115 115)⟩,⟨⟨Z548,(R (R Z6808 u28 28) u68 68),Z548,Z548⟩,(R u107 (R u99 Z2230 99) 107),Z3861,(R (R (R Z5545 u29 29) u93 93) u114 114)⟩,⟨Z875,Z2585,(R (R Z4816 u29 29) u93 93),(R Z5958 u68 68)⟩,⟨Z1182,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5144 u84 84) u117 117),Z6180⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6498,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1879,Z3570,(R (R Z5376 u90 90) u114 114)⟩,⟨⟨(R Z651 u93 93),(R Z7588 u28 28),(R Z651 u93 93),(R Z651 u93 93)⟩,Z2313,(R (R Z4128 u84 84) u90 90),(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124)⟩,⟨Z971,(R u62 Z2789 62),(R Z4864 u117 117),(R (R Z5998 u68 68) u98 98)⟩,⟨(R u57 Z1245 57),(R u126 Z3209 126),(R (R Z5182 u84 84) u114 114),Z6222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6356,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1391,Z3323,(R (R (R Z5229 u29 29) u93 93) u114 114)⟩,⟨⟨(R u1 Z392 1),(R Z6558 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1986 7),Z3715,Z5454⟩,⟨(R u71 Z745 71),(R u126 (R u78 Z2390 78) 126),(R (R (R Z4415 u29 29) u93 93) u124 124),(R (R Z5739 u114 114) u117 117)⟩,⟨Z1105,(R u121 Z2949 121),(R (R Z5075 u84 84) u90 90),(R Z6084 u104 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6406,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1586,Z3385,(R Z5302 u114 114)⟩,⟨⟨Z493,(R Z6660 u108 108),Z493,Z493⟩,Z2140,Z3801,(R (R (R Z5515 u29 29) u93 93) u114 114)⟩,⟨(R u1 Z814 1),Z2455,(R Z4792 u90 90),(R Z5842 u114 114)⟩,⟨(R u7 Z1148 7),(R u57 Z3019 57),(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6452,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u80 Z1640 80),Z3501,(R Z5341 u90 90)⟩,⟨⟨(R u80 Z573 80),(R Z6961 u28 28),(R u80 Z573 80),(R u80 Z573 80)⟩,Z2255,Z3866,(R (R Z5550 u29 29) u93 93)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2634 u35 35) u52 52),(R (R (R Z4824 u29 29) u93 93) u124 124),(R Z5968 u68 68)⟩,⟨(R Z1205 u56 56),(R u62 (R u57 Z3130 57) 62),(R (R Z5151 u84 84) u114 114),Z6190⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6512,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1894,Z3613,(R Z5390 u90 90)⟩,⟨⟨(R u78 Z684 78),(R (R Z7593 u28 28) u108 108),(R u78 Z684 78),(R u78 Z684 78)⟩,Z2342,(R (R Z4197 u29 29) u93 93),(R (R (R Z5583 u29 29) u93 93) u117 117)⟩,⟨(R (R Z992 u28 28) u52 52),Z2836,(R (R Z4889 u114 114) u115 115),(R (R Z6014 u68 68) u108 108)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z3233 u64 64),(R Z5195 u90 90),Z6240⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),(R Z6363 u28 28),(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),Z3351,Z5237⟩,⟨⟨(R u1 Z405 1),Z6578,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1997 7),Z3754,(R Z5467 u114 114)⟩,⟨(R u71 Z751 71),Z2401,Z4524,(R Z5766 u124 124)⟩,⟨(R Z1126 u118 118),(R u121 Z2954 121),(R (R (R Z5082 u84 84) u90 90) u114 114),Z6100⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6414,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1598,Z3413,(R Z5320 u90 90)⟩,⟨⟨(R Z518 u43 43),(R (R Z6676 u104 104) u108 108),(R Z518 u43 43),(R Z518 u43 43)⟩,Z2151,Z3823,(R (R Z5534 u29 29) u93 93)⟩,⟨(R u65 Z843 65),(R (R Z2480 u16 16) u64 64),(R (R Z4799 u29 29) u93 93),(R (R Z5859 u114 114) u117 117)⟩,⟨(R u71 Z1163 71),(R u57 Z3031 57),(R Z5116 u84 84),(R Z6150 u104 104)⟩⟩,⟨⟨⟨Z270,Z6472,Z270,Z270⟩,(R u1 Z1668 1),Z3521,(R Z5363 u90 90)⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z7322 u28 28),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,Z2295,Z3875,(R (R (R Z5562 u29 29) u93 93) u117 117)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z2735,(R Z4832 u114 114),(R Z5980 u68 68)⟩,⟨(R u120 Z1217 120),(R u62 Z3191 62),(R Z5156 u84 84),Z6200⟩⟩,⟨⟨⟨Z334,(R Z6520 u108 108),Z334,Z334⟩,(R (R (R Z1923 u97 97) u103 103) u117 117),Z3620,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨(R u78 Z703 78),(R (R Z7755 u28 28) u108 108),(R u78 Z703 78),(R u78 Z703 78)⟩,Z2348,Z4249,(R Z5613 u117 117)⟩,⟨(R Z1072 u117 117),(R u120 (R u116 Z2911 116) 120),(R (R Z5057 u84 84) u90 90),Z6030⟩,⟨Z1352,Z3259,(R Z5201 u90 90),(R Z6254 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6276 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1365 u28 28),(R u126 (R u120 Z3304 120) 126),Z5215⟩,⟨⟨(R u7 Z341 7),(R Z6536 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1937,Z3690,(R (R Z5418 u29 29) u93 93)⟩,⟨(R u7 Z723 7),(R u62 Z2362 62),(R (R Z4384 u29 29) u93 93),(R Z5713 u117 117)⟩,⟨Z1077,(R u57 Z2941 57),(R Z5063 u84 84),Z6056⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6382 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u126 Z1541 126),Z3359,(R Z5264 u117 117)⟩,⟨⟨Z440,Z6592,Z440,Z440⟩,Z2083,Z3775,Z5487⟩,⟨(R u80 (R u78 Z797 78) 80),(R u107 Z2433 107),(R (R (R Z4754 u29 29) u84 84) u93 93),(R (R Z5775 u114 114) u117 117)⟩,⟨(R u7 Z1135 7),(R u121 Z2964 121),(R Z5092 u84 84),Z6114⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z6430 u104 104),(R Z166 u36 36),(R Z166 u36 36)⟩,(R Z1605 u93 93),Z3427,(R (R (R Z5332 u29 29) u90 90) u93 93)⟩,⟨⟨(R u107 Z535 107),Z6708,(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R Z2186 u98 98) u108 108),Z3858,(R (R Z5541 u29 29) u93 93)⟩,⟨(R u65 Z856 65),(R Z2581 u52 52),Z4812,Z5942⟩,⟨(R u71 Z1172 71),(R (R Z3092 u52 52) u64 64),(R Z5140 u84 84),Z6168⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6492,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1735 u36 36),Z3564,(R Z5372 u90 90)⟩,⟨⟨(R Z625 u29 29),(R Z7568 u28 28),(R Z625 u29 29),(R Z625 u29 29)⟩,Z2306,Z3881,(R (R (R Z5568 u29 29) u93 93) u117 117)⟩,⟨(R (R Z964 u67 67) u84 84),(R u62 Z2777 62),(R Z4857 u124 124),(R (R Z5992 u28 28) u68 68)⟩,⟨(R Z1229 u84 84),(R u126 Z3200 126),(R Z5177 u84 84),(R Z6216 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6350,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1388,Z3319,(R (R Z5225 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z6554 u28 28) u108 108),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R (R Z1975 u98 98) u118 118),Z3708,(R (R (R Z5427 u29 29) u93 93) u117 117)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u126 (R u78 Z2384 78) 126),(R (R (R Z4403 u29 29) u93 93) u115 115),(R Z5730 u124 124)⟩,⟨Z1088,(R u57 Z2946 57),(R Z5072 u84 84),(R Z6070 u98 98)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6398,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1560,Z3380,(R Z5292 u114 114)⟩,⟨⟨(R u78 Z467 78),(R Z6628 u98 98),(R u78 Z467 78),(R u78 Z467 78)⟩,(R u121 Z2115 121),Z3782,(R (R Z5495 u114 114) u117 117)⟩,⟨(R u80 Z801 80),(R u107 Z2446 107),Z4783,(R Z5785 u117 117)⟩,⟨(R u7 Z1143 7),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5104 u29 29) u84 84) u93 93),Z6124⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6438,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3445,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117)⟩,⟨⟨Z550,(R (R Z6814 u68 68) u108 108),Z550,Z550⟩,(R u107 (R u99 Z2233 99) 107),Z3862,(R (R (R Z5546 u29 29) u93 93) u115 115)⟩,⟨Z877,(R Z2586 u52 52),(R (R Z4819 u29 29) u93 93),(R Z5960 u68 68)⟩,⟨Z1183,Z3124,(R Z5147 u84 84),Z6182⟩⟩,⟨⟨⟨(R u71 Z318 71),Z6500,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1885,Z3572,(R (R Z5377 u90 90) u115 115)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z7589 u28 28) u98 98),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,Z2316,(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R (R Z5576 u29 29) u93 93) u114 114)⟩,⟨Z973,(R u62 Z2790 62),(R Z4883 u114 114),(R Z6008 u68 68)⟩,⟨(R u121 Z1276 121),(R u126 (R Z3210 u118 118) 126),(R (R Z5189 u84 84) u117 117),Z6224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6358,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1392,Z3325,(R (R (R Z5231 u29 29) u93 93) u117 117)⟩,⟨⟨(R u1 Z396 1),(R Z6560 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1987 7),Z3729,Z5457⟩,⟨(R u71 Z746 71),(R u126 Z2391 126),(R (R (R Z4416 u29 29) u93 93) u124 124),(R Z5742 u114 114)⟩,⟨Z1108,(R u121 Z2950 121),(R (R Z5077 u84 84) u90 90),(R Z6086 u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6408,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1588,Z3386,(R (R Z5308 u117 117) u124 124)⟩,⟨⟨Z514,Z6664,Z514,Z514⟩,Z2141,Z3803,(R (R (R Z5517 u29 29) u93 93) u117 117)⟩,⟨(R u1 Z817 1),Z2459,(R (R Z4793 u90 90) u114 114),(R Z5846 u115 115)⟩,⟨(R u7 Z1149 7),(R u57 Z3020 57),(R (R (R (R Z5109 u29 29) u84 84) u93 93) u114 114),Z6136⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6456 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u80 Z1649 80),Z3505,(R Z5342 u90 90)⟩,⟨⟨Z575,(R (R Z6997 u28 28) u108 108),Z575,Z575⟩,Z2258,Z3868,(R (R Z5559 u29 29) u93 93)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z2723,(R (R Z4825 u29 29) u93 93),(R Z5974 u68 68)⟩,⟨(R Z1207 u56 56),(R u126 (R u121 Z3151 121) 126),(R (R Z5152 u84 84) u115 115),Z6192⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z6514 u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1897,Z3615,(R (R Z5391 u90 90) u114 114)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z7594 u28 28),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,Z2344,(R (R Z4200 u29 29) u93 93),(R (R (R Z5586 u29 29) u93 93) u124 124)⟩,⟨Z1023,Z2839,(R Z4893 u114 114),(R Z6018 u68 68)⟩,⟨(R Z1312 u28 28),(R Z3234 u64 64),(R Z5197 u90 90),Z6244⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6364 u28 28),Z35,Z35⟩,(R (R Z1443 u90 90) u124 124),Z3352,(R Z5241 u114 114)⟩,⟨⟨(R u65 Z415 65),Z6580,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z2052 u36 36),Z3756,(R Z5468 u115 115)⟩,⟨(R u80 (R u78 Z787 78) 80),Z2404,(R Z4540 u117 117),Z5767⟩,⟨(R Z1127 u118 118),(R u121 Z2957 121),(R (R (R Z5086 u84 84) u90 90) u124 124),Z6102⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6416,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1600 u93 93),Z3417,(R (R Z5321 u90 90) u114 114)⟩,⟨⟨(R Z519 u43 43),(R Z6680 u104 104),(R Z519 u43 43),(R Z519 u43 43)⟩,Z2157,Z3830,(R (R Z5535 u29 29) u93 93)⟩,⟨(R u65 Z845 65),(R (R Z2501 u104 104) u108 108),Z4803,Z5890⟩,⟨(R u71 Z1165 71),(R u57 Z3033 57),(R Z5117 u84 84),(R Z6152 u104 104)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z6476 u104 104),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1720,Z3524,(R Z5365 u90 90)⟩,⟨⟨Z599,(R Z7491 u28 28),Z599,Z599⟩,Z2297,Z3876,(R (R (R Z5564 u29 29) u93 93) u124 124)⟩,⟨Z917,Z2738,(R Z4834 u117 117),(R Z5984 u68 68)⟩,⟨Z1222,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5165 u84 84),(R Z6202 u98 98)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6522,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1924,Z3633,(R Z5402 u90 90)⟩,⟨(R u7 Z716 7),(R u62 Z2351 62),(R (R Z4292 u90 90) u114 114),(R Z5632 u114 114)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z5058 u84 84),Z6034⟩,⟨Z1358,Z3260,(R (R Z5206 u90 90) u124 124),(R Z6256 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6280 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1372,(R u126 (R u120 Z3305 120) 126),(R Z5216 u114 114)⟩,⟨⟨(R u7 Z344 7),(R (R Z6538 u28 28) u98 98),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1971 u98 98) u104 104) u118 118),Z3691,(R (R Z5420 u29 29) u93 93)⟩,⟨(R u7 Z725 7),(R u62 Z2365 62),(R (R Z4392 u29 29) u93 93),(R Z5715 u124 124)⟩,⟨Z1079,(R u57 Z2942 57),(R Z5066 u84 84),Z6060⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6386 u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u126 (R u78 Z1542 78) 126),Z3372,Z5267⟩,⟨⟨Z456,Z6600,Z456,Z456⟩,(R u57 Z2089 57),Z3776,(R Z5488 u114 114)⟩,⟨(R u80 (R u78 Z798 78) 80),(R u107 Z2439 107),(R (R Z4762 u84 84) u114 114),(R Z5778 u114 114)⟩,⟨(R u7 Z1137 7),Z2965,(R Z5095 u84 84),Z6116⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6432 u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1606,Z3428,(R (R (R Z5333 u29 29) u90 90) u93 93)⟩,⟨⟨(R Z540 u67 67),(R (R Z6796 u28 28) u68 68),(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z2187 u98 98),Z3859,(R (R Z5543 u29 29) u93 93)⟩,⟨Z864,(R Z2582 u52 52),(R (R Z4813 u29 29) u93 93),(R Z5954 u68 68)⟩,⟨(R u71 Z1174 71),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5141 u84 84),Z6172⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z6494 u28 28),(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1736 u36 36),Z3566,(R Z5374 u90 90)⟩,⟨⟨(R u78 Z626 78),(R Z7578 u28 28),(R u78 Z626 78),(R u78 Z626 78)⟩,Z2308,Z3883,(R (R (R Z5570 u29 29) u93 93) u124 124)⟩,⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R u62 Z2780 62),Z4861,(R Z5994 u68 68)⟩,⟨Z1235,(R u126 Z3205 126),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z6218 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6352,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1389,Z3321,(R (R Z5227 u29 29) u93 93)⟩,⟨⟨Z387,(R (R Z6555 u28 28) u108 108),Z387,Z387⟩,(R (R (R Z1976 u98 98) u104 104) u118 118),Z3710,(R (R (R Z5429 u29 29) u93 93) u124 124)⟩,⟨(R u80 (R u71 Z740 71) 80),(R u126 Z2386 126),(R (R (R Z4407 u29 29) u93 93) u117 117),Z5731⟩,⟨Z1089,(R u57 Z2947 57),(R (R Z5073 u84 84) u90 90),Z6078⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6400,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1574 u29 29),Z3382,(R (R Z5299 u114 114) u117 117)⟩,⟨⟨(R u78 Z479 78),(R Z6656 u104 104),(R u78 Z479 78),(R u78 Z479 78)⟩,(R u121 (R u107 Z2121 107) 121),Z3783,(R (R Z5511 u29 29) u93 93)⟩,⟨(R u80 Z803 80),(R Z2451 u103 103),(R (R (R Z4785 u29 29) u90 90) u93 93),(R (R Z5838 u114 114) u115 115)⟩,⟨(R u7 Z1145 7),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5105 u29 29) u84 84) u93 93),Z6126⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6440,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1637,Z3447,(R (R (R (R Z5338 u29 29) u90 90) u93 93) u124 124)⟩,⟨⟨Z555,(R (R Z6829 u28 28) u68 68),Z555,Z555⟩,(R (R u107 Z2238 107) u108 108),Z3863,(R (R (R Z5547 u29 29) u93 93) u117 117)⟩,⟨Z879,Z2626,(R (R (R Z4820 u29 29) u93 93) u114 114),(R Z5962 u68 68)⟩,⟨Z1193,(R u62 (R u57 Z3125 57) 62),(R Z5149 u84 84),Z6184⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6502 u98 98),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1888,Z3610,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z7591 u28 28),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,Z2320,(R (R Z4168 u84 84) u114 114),(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124)⟩,⟨Z976,(R u62 Z2792 62),(R Z4884 u115 115),(R (R Z6010 u68 68) u104 104)⟩,⟨Z1296,Z3231,(R Z5193 u90 90),Z6232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6360,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1393,Z3326,(R (R (R Z5233 u29 29) u93 93) u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z6568 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1992 7),Z3735,(R Z5458 u114 114)⟩,⟨(R u71 Z748 71),(R u126 (R u78 Z2393 78) 126),(R (R Z4420 u29 29) u93 93),(R Z5749 u117 117)⟩,⟨Z1114,(R u121 Z2952 121),(R (R Z5078 u84 84) u90 90),Z6090⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6410 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1589,Z3388,(R (R (R Z5313 u29 29) u90 90) u93 93)⟩,⟨⟨(R Z515 u43 43),Z6672,(R Z515 u43 43),(R Z515 u43 43)⟩,Z2147,Z3805,(R (R (R Z5519 u29 29) u93 93) u124 124)⟩,⟨(R u1 Z823 1),(R Z2475 u64 64),(R (R Z4794 u90 90) u115 115),(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨(R u71 Z1158 71),(R u57 Z3022 57),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z6138 u98 98)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z6460,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1654,Z3509,(R Z5345 u90 90)⟩,⟨⟨(R u80 Z578 80),(R Z7097 u28 28),(R u80 Z578 80),(R u80 Z578 80)⟩,Z2261,Z3873,(R (R (R Z5560 u29 29) u93 93) u114 114)⟩,⟨(R (R Z913 u84 84) u114 114),Z2729,Z4828,(R Z5976 u68 68)⟩,⟨Z1210,(R u126 (R u121 Z3156 121) 126),(R (R Z5153 u84 84) u117 117),(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6516 u104 104),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1919 u97 97) u103 103),Z3616,(R (R Z5397 u90 90) u114 114)⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z7596 u28 28),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,Z2345,Z4212,(R Z5602 u114 114)⟩,⟨(R Z1044 u29 29),(R u120 Z2860 120),(R Z4897 u115 115),(R Z6020 u68 68)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3257,(R Z5198 u90 90),Z6248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6368,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1444 u84 84) u90 90) u124 124),Z3353,(R Z5243 u117 117)⟩,⟨⟨(R u65 Z418 65),(R Z6584 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z2053 u36 36) u56 56),Z3760,(R Z5469 u117 117)⟩,⟨(R u80 (R u78 Z788 78) 80),(R Z2423 u43 43),Z4560,(R Z5768 u114 114)⟩,⟨(R Z1128 u118 118),(R u121 Z2959 121),(R (R Z5087 u84 84) u90 90),Z6104⟩⟩,⟨⟨⟨Z162,(R Z6418 u98 98),Z162,Z162⟩,(R Z1601 u93 93),Z3422,(R (R (R Z5327 u29 29) u90 90) u93 93)⟩,⟨⟨Z522,(R Z6688 u104 104),Z522,Z522⟩,Z2159,Z3833,(R (R (R Z5536 u29 29) u93 93) u114 114)⟩,⟨(R u65 Z847 65),(R u57 Z2509 57),Z4806,Z5910⟩,⟨(R u71 Z1167 71),(R u121 (R u107 Z3056 107) 121),(R (R Z5121 u84 84) u114 114),(R Z6154 u108 108)⟩⟩,⟨⟨⟨Z289,(R Z6478 u108 108),Z289,Z289⟩,Z1729,Z3545,(R Z5366 u90 90)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z7497 u108 108),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,Z2299,Z3877,(R (R Z5565 u29 29) u93 93)⟩,⟨Z938,Z2740,Z4849,(R Z5986 u68 68)⟩,⟨(R u120 Z1223 120),(R u126 Z3195 126),(R (R Z5166 u84 84) u114 114),Z6210⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6524,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1925,Z3635,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩,⟨(R u7 Z719 7),(R u62 Z2354 62),(R (R Z4313 u29 29) u93 93),(R (R Z5639 u114 114) u117 117)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u57 Z2938 57),(R (R (R Z5059 u29 29) u84 84) u93 93),Z6036⟩,⟨Z1359,(R u126 (R u120 Z3292 120) 126),(R Z5207 u90 90),Z6260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6284,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1373,(R u126 Z3306 126),(R Z5218 u117 117)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6548 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R (R (R Z1973 u98 98) u104 104) u118 118),Z3696,(R (R Z5423 u29 29) u93 93)⟩,⟨(R u80 (R u71 Z733 71) 80),(R u126 Z2377 126),(R (R Z4396 u29 29) u93 93),Z5716⟩,⟨Z1080,(R u57 Z2944 57),(R (R Z5067 u84 84) u114 114),(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6390,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u126 (R u78 Z1546 78) 126),Z3373,(R Z5271 u114 114)⟩,⟨⟨(R Z462 u14 14),(R Z6608 u98 98),(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z2105 u43 43),Z3778,(R Z5489 u115 115)⟩,⟨(R u80 (R u78 Z799 78) 80),(R u107 Z2440 107),(R (R Z4770 u29 29) u93 93),(R (R Z5779 u115 115) u117 117)⟩,⟨(R u7 Z1139 7),(R u62 (R u57 Z2966 57) 62),(R (R Z5096 u84 84) u114 114),Z6118⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6434 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3441,(R (R (R (R Z5334 u29 29) u90 90) u93 93) u114 114)⟩,⟨⟨Z546,(R (R Z6802 u68 68) u108 108),Z546,Z546⟩,(R (R Z2188 u98 98) u108 108),Z3860,(R (R Z5544 u29 29) u93 93)⟩,⟨Z873,(R Z2584 u52 52),(R (R Z4815 u29 29) u93 93),(R Z5956 u68 68)⟩,⟨(R u71 Z1175 71),(R (R Z3094 u28 28) u64 64),(R (R Z5142 u84 84) u114 114),Z6178⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6496 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1871,Z3568,(R Z5375 u90 90)⟩,⟨⟨(R u78 Z629 78),(R Z7584 u108 108),(R u78 Z629 78),(R u78 Z629 78)⟩,Z2310,Z3886,(R (R (R (R Z5573 u29 29) u93 93) u114 114) u117 117)⟩,⟨(R (R (R Z968 u67 67) u84 84) u115 115),(R u62 Z2781 62),(R Z4862 u114 114),(R Z5996 u68 68)⟩,⟨(R u57 Z1239 57),(R u126 Z3206 126),(R (R (R Z5181 u84 84) u114 114) u124 124),(R Z6220 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6354,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1390,Z3322,(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R u1 Z389 1),(R (R Z6556 u28 28) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1981 7),Z3713,(R (R Z5430 u29 29) u93 93)⟩,⟨(R u71 Z742 71),(R u126 Z2388 126),(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z5732 u114 114)⟩,⟨Z1103,(R u57 Z2948 57),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R Z6082 u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6404,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1579 u29 29),Z3384,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R Z490 u90 90),(R Z6658 u108 108),(R Z490 u90 90),(R Z490 u90 90)⟩,Z2136,Z3786,(R (R Z5514 u29 29) u93 93)⟩,⟨Z811,Z2454,(R Z4789 u90 90),(R (R Z5839 u114 114) u117 117)⟩,⟨(R u7 Z1146 7),(R u126 (R u121 Z2997 121) 126),(R (R (R Z5107 u29 29) u84 84) u93 93),Z6128⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6448,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u80 Z1638 80),Z3498,(R (R (R Z5339 u29 29) u90 90) u93 93)⟩,⟨⟨Z561,(R (R Z6835 u68 68) u108 108),Z561,Z561⟩,Z2254,Z3864,(R (R (R Z5549 u29 29) u93 93) u124 124)⟩,⟨Z882,Z2631,(R (R (R Z4822 u29 29) u93 93) u117 117),(R Z5964 u68 68)⟩,⟨Z1203,(R u62 (R u57 Z3129 57) 62),(R Z5150 u84 84),Z6188⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6510,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1893,Z3611,(R Z5381 u90 90)⟩,⟨⟨(R u78 Z683 78),(R (R Z7592 u28 28) u104 104),(R u78 Z683 78),(R u78 Z683 78)⟩,Z2336,(R Z4192 u90 90),(R (R (R (R Z5582 u29 29) u93 93) u117 117) u124 124)⟩,⟨Z982,Z2825,(R Z4885 u117 117),(R (R Z6012 u68 68) u104 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z3232 u64 64),(R (R (R Z5194 u29 29) u90 90) u93 93),Z6238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6362 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1426,Z3333,(R (R Z5234 u29 29) u93 93)⟩,⟨⟨(R u1 Z404 1),(R Z6572 u98 98),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u7 Z1993 7),Z3737,Z5466⟩,⟨(R u71 Z749 71),(R u126 (R u78 Z2394 78) 126),Z4516,(R Z5762 u114 114)⟩,⟨(R Z1124 u118 118),(R u121 Z2953 121),(R (R Z5081 u84 84) u90 90),Z6092⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6412 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1597,Z3412,(R Z5317 u90 90)⟩,⟨⟨(R Z517 u43 43),(R (R Z6674 u104 104) u108 108),(R Z517 u43 43),(R Z517 u43 43)⟩,Z2149,Z3806,(R (R Z5532 u29 29) u93 93)⟩,⟨(R u65 Z840 65),(R (R Z2477 u16 16) u64 64),(R Z4798 u90 90),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩,⟨(R u71 Z1161 71),(R u57 Z3029 57),(R (R (R (R Z5113 u29 29) u84 84) u93 93) u124 124),Z6148⟩⟩,⟨⟨⟨(R Z269 u14 14),Z6470,(R Z269 u14 14),(R Z269 u14 14)⟩,(R u1 Z1666 1),Z3519,(R (R Z5346 u90 90) u114 114)⟩,⟨⟨(R u80 Z584 80),(R Z7217 u28 28),(R u80 Z584 80),(R u80 Z584 80)⟩,(R (R Z2266 u36 36) u43 43),Z3874,(R (R (R Z5561 u29 29) u93 93) u115 115)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2732,Z4831,(R Z5978 u68 68)⟩,⟨(R u120 Z1212 120),(R u62 Z3181 62),(R (R Z5155 u84 84) u124 124),(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R Z6518 u108 108),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,(R (R (R Z1920 u97 97) u103 103) u117 117),Z3619,(R (R Z5398 u90 90) u115 115)⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z7648 u28 28) u108 108),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,Z2346,(R Z4240 u117 117),(R Z5611 u114 114)⟩,⟨(R Z1049 u29 29),(R (R (R Z2877 u103 103) u115 115) u117 117),(R Z4900 u117 117),(R Z6028 u68 68)⟩,⟨Z1341,Z3258,(R Z5200 u90 90),Z6252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6370 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1445 u84 84) u124 124),Z3355,Z5246⟩,⟨⟨(R u65 Z424 65),(R Z6586 u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z2054 u56 56),Z3762,Z5472⟩,⟨(R u80 (R u78 Z795 78) 80),(R u107 Z2428 107),Z4585,(R Z5770 u117 117)⟩,⟨Z1129,(R u121 Z2960 121),(R (R (R Z5088 u29 29) u84 84) u93 93),Z6106⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6426,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1602 u93 93),Z3424,(R (R (R Z5329 u29 29) u90 90) u93 93)⟩,⟨⟨(R u107 Z526 107),(R Z6690 u108 108),(R u107 Z526 107),(R u107 Z526 107)⟩,(R (R Z2183 u98 98) u108 108),Z3835,(R (R (R Z5538 u29 29) u93 93) u117 117)⟩,⟨(R u65 Z849 65),(R u57 Z2512 57),(R Z4807 u114 114),(R Z5923 u98 98)⟩,⟨(R u71 Z1169 71),(R u121 Z3057 121),(R (R Z5123 u84 84) u117 117),Z6158⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z6480 u108 108),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1732,Z3547,(R (R Z5367 u90 90) u114 114)⟩,⟨⟨(R Z621 u14 14),(R Z7512 u28 28),(R Z621 u14 14),(R Z621 u14 14)⟩,Z2300,Z3879,(R (R (R Z5566 u29 29) u93 93) u114 114)⟩,⟨Z940,Z2741,Z4852,(R Z5988 u68 68)⟩,⟨(R u120 Z1224 120),(R u126 Z3198 126),(R (R Z5172 u84 84) u114 114),Z6212⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6532,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1928,Z3663,(R (R Z5407 u90 90) u114 114)⟩,⟨(R u7 Z720 7),(R u62 Z2356 62),(R (R Z4316 u29 29) u93 93),(R Z5642 u114 114)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u57 Z2939 57),(R Z5060 u84 84),Z6046⟩,⟨(R Z1363 u28 28),(R u126 Z3293 126),(R (R Z5208 u29 29) u93 93),Z6270⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14953 ok14953)
